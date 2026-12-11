//! Turn text input into a sequence of tokens.
//!
//! We perform two levels of lexing:
//!
//! - [`lower`]: handles comments, annotations, spaces and newlines.
//!   Generates a sequence of [`lower::Lexeme`] instances.
//! - [`Lexer`]: pulls text from the lower-level lexer and recognizes tokens.
//!   Generates a sequence of [`Token`] instances.
use std::{
    fmt::{Display, Write},
    ops::Range,
    str::CharIndices,
};

use base::{Unsigned36Bit, charset::Script, error::StringConversionFailed};

use super::{
    glyph::{
        Elevated, Glyph, GlyphShape, Unrecognised, char_to_elevated_glyph, elevate, glyph_from_name,
    },
    parser::helpers,
    state::NumeralMode,
};

#[cfg(test)]
mod input_file_tests;
mod lower;
#[cfg(test)]
mod tests;

type Span = Range<usize>;

pub(crate) const DOT_CHAR: char = '·';
pub(crate) const DOT_STR: &str = "·";

#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) struct NumericLiteral {
    /// The digits comprising the literal.
    digits: String,

    // The glyph shapes actually used.
    glyphs: Vec<GlyphShape>,

    /// Indicates that the literal has a trailing dot.
    ///
    /// A trailing dot indicates that the literal has a non-default
    /// base (i.e. if the default is decimal, "." signals octal and if
    /// the default is otal, "." signals decimal).
    ///
    /// We don't know whether the base is decimal or octal within the
    /// lexer, because the state information that tracks the current
    /// default base belongs to the parser (as the parser has to
    /// interpret the meta commands which switch the default).
    has_trailing_dot: bool,
}

impl Display for NumericLiteral {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.digits.as_str())?;
        if self.has_trailing_dot {
            f.write_char(DOT_CHAR)?;
        }
        Ok(())
    }
}

impl NumericLiteral {
    pub(crate) fn make_num(
        &self,
        mode: NumeralMode,
    ) -> Result<Unsigned36Bit, StringConversionFailed> {
        helpers::make_num(self.digits.as_str(), self.has_trailing_dot, mode)
    }

    pub(crate) fn has_trailing_dot(&self) -> bool {
        self.has_trailing_dot
    }

    pub(crate) fn take_glyphs(self) -> Vec<GlyphShape> {
        self.glyphs
    }
}

/// Represents an item in the input we didn't recognise of which we
/// don't support.
#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) enum ErrorTokenKind {
    /// Use of a tab character causes an error diagnostic; we don't
    /// support tabs in the same way as M4 does, since the `☛☛T` meta
    /// command is not implemented.
    Tab,
    UnrecognisedGlyph(Unrecognised),
}

impl Display for ErrorTokenKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ErrorTokenKind::Tab => {
                const LONG_MSG: &str = concat!(
                    "Please do not use the TAB character. ",
                    "The differences between the M4 assembler's interpretation of tab and its interpreation of the space ",
                    "characer are complex, and these are not fully implemented.  If you want to ",
                    "prevent two adjacent symexes being joined together, please use parentheses ",
                    "or an explicit '+' operation instead.  That is, use (A)(B) or A+B instead of A<tab>B. ",
                    "If you intended to simply use TAB to produce some particular code layout, please ",
                    "use spaces instead.",
                );
                f.write_str(LONG_MSG)
            }
            ErrorTokenKind::UnrecognisedGlyph(e) => write!(f, "{e}"),
        }
    }
}

/// The parser consumes these tokens.
#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) struct Token(pub(crate) Elevated<TokenValue>);

pub(crate) const fn tokvalue(script: Script, value: TokenValue) -> Token {
    Token(elevate(script, value))
}

#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) enum TokenValue {
    // In order for the parser to recover from tokenization errors, we
    // need to be able to emit an error token.
    Error(ErrorTokenKind),
    LeftBrace,
    RightBrace,
    Newline,
    Tab,

    /// The parser currently only handled parenthesised expressions in
    /// normal script.
    LeftParen,

    /// The parser currently only handled parenthesised expressions in
    /// normal script.
    RightParen,

    /// Accept either 'h' or ':' signalling the hold bit (of the
    /// instruction word) should be set.  The documentation seems to
    /// use both, though perhaps ':' is the older usage.
    ///
    /// While h is indeed a letter, it is not one of the letters which
    /// can form part of a symex.  See the TX-2 Users Handbook,
    /// section 6-3.2, "RULES FOR SYMEX FORMATION".
    Hold,
    NotHold, // handled specially, there is no glyph for this.
    Arrow,
    Hand,
    Hash,
    Equals,

    /// Asterisk is used quite heavily (indicating deferred addressing)
    /// but while the TX-2 supports superscript and subscript
    /// asterisks, they don't seem to be used.  They are not valid as
    /// part of a symex (see User handbook, section 6-2.3) and are not
    /// macro terminators (6-4.5).  However, they are valid as part of
    /// a superposed character sequence making up a compound-character
    /// macro name.
    Asterisk,

    Pipe,
    DoublePipe,
    ProperSuperset,
    SubsetOf,
    IdenticalTo,
    Tilde,
    LessThan,
    GreaterThan,
    Query, // question mark, i.e. "?"
    Intersection,
    Union,

    /// Solidus is often called "slash" but people often confuse slash
    /// and backslash.  So we don't call it either.
    Solidus,

    // @plus@ is actually not the correct glyph name, following sub.py.
    Plus,
    Minus,
    Times,
    LogicalOr,
    LogicalAnd,
    LogicalXor,

    // Any unary "-" is handled in the parser.
    Digits(NumericLiteral),

    // Used as the index component of instructions like MKZ₄.₁₀
    BitPosition(String, String),

    // TODO: missing from this are: overbar, square, circle.
    /// The rules concerning which characters can be part of a symex
    /// are given in the TX-2 Users Handbook, section 6-3.2, "RULES
    /// FOR SYMEX FORMATION".
    ///
    /// We do not accept dot as part of this token becuase it behaves
    /// differently in some circumstances (it is a macro terminator).
    /// However it is part of a valid symex also, and so we will need
    /// to parse it as such.
    SymexSyllable(Vec<GlyphShape>),

    // If change the representation of the dot in the token
    // definition, please also change DOT_CHAR.
    //
    // The Dot token requires care in handling.  It is valid at the
    // end of a numeric literal (where it signals use of the alternate
    // base).  It is also valid in a symex.  But, it is also a macro
    // terminator.  To handle these complexities, we include the dot
    // in numeric literals (inside which spaces are not allowed).  But
    // we do not allow Dot inside Symex syllables - with the idea that
    // this will help us to correctly process them when used as macro
    // terminators.
    Dot,
    Comma,
}

impl TokenValue {
    fn push(self, g: GlyphShape) -> (TokenValue, Option<TokenValue>) {
        if matches!(g, GlyphShape::Space | GlyphShape::Tab) {
            return (self, None);
        }
        match self {
            non_combining @ (TokenValue::Tab
            | TokenValue::Newline
            | TokenValue::Error(_)
            | TokenValue::LeftBrace
            | TokenValue::RightBrace
            | TokenValue::LeftParen
            | TokenValue::RightParen
            | TokenValue::Hold
            | TokenValue::NotHold
            | TokenValue::Arrow
            | TokenValue::Hand
            | TokenValue::Hash
            | TokenValue::Equals
            | TokenValue::Asterisk
            | TokenValue::Pipe
            | TokenValue::DoublePipe
            | TokenValue::ProperSuperset
            | TokenValue::SubsetOf
            | TokenValue::IdenticalTo
            | TokenValue::Tilde
            | TokenValue::LessThan
            | TokenValue::GreaterThan
            | TokenValue::Query
            | TokenValue::Intersection
            | TokenValue::Union
            | TokenValue::Solidus
            | TokenValue::Plus
            | TokenValue::Times
            | TokenValue::LogicalOr
            | TokenValue::LogicalAnd
            | TokenValue::LogicalXor) => (non_combining, glyph_shape_to_token_value(g)),
            TokenValue::Minus => {
                if g == GlyphShape::GreaterThan {
                    // This is a convenient short-hand, though this
                    // does not match the behaviour of the TX-2's M4
                    // assembler.
                    (TokenValue::Arrow, None)
                } else {
                    (TokenValue::Minus, glyph_shape_to_token_value(g))
                }
            }
            TokenValue::Digits(literal) => combine_literal(literal, g),
            TokenValue::BitPosition(quarter, bit) => combine_bit_position(quarter, bit, g),
            TokenValue::SymexSyllable(glyphs) => match glyphs.as_slice() {
                &[GlyphShape::Overbar] if g == GlyphShape::h => (TokenValue::NotHold, None),
                _ => combine_symex(glyphs, g),
            },
            TokenValue::Dot => {
                let glyphs: Vec<GlyphShape> = vec![GlyphShape::Dot, g];
                (TokenValue::SymexSyllable(glyphs), None)
            }
            TokenValue::Comma => (self, glyph_shape_to_token_value(g)),
        }
    }
}

impl Display for Token {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let script: Script = self.0.script();
        let mut write_elevated = |s: &str| -> std::fmt::Result {
            let el = elevate(script, s);
            write!(f, "{el}")
        };
        let kind: &TokenValue = self.0.get();
        match kind {
            TokenValue::Error(msg) => write!(f, "(error: {msg})"),
            TokenValue::LeftBrace => write_elevated("{"),
            TokenValue::RightBrace => write_elevated("}"),
            TokenValue::Newline => f.write_char('\n'),
            TokenValue::Tab => f.write_char('\t'),
            TokenValue::LeftParen => write_elevated("("),
            TokenValue::RightParen => write_elevated(")"),
            TokenValue::Hold => f.write_char('h'),
            TokenValue::NotHold => f.write_char('ℏ'),
            TokenValue::Arrow => write_elevated("->"),
            TokenValue::Hand => write_elevated("☛"),
            TokenValue::Asterisk => write_elevated("*"),
            TokenValue::Dot => write_elevated(DOT_STR),
            TokenValue::Hash => write_elevated("#"),
            TokenValue::Equals => write_elevated("="),
            TokenValue::Pipe => write_elevated("|"),
            TokenValue::DoublePipe => write_elevated("‖"), // U+2016
            TokenValue::ProperSuperset => write_elevated("⊃"), // U+2283
            TokenValue::SubsetOf => write_elevated("⊂"),   // U+2282
            TokenValue::IdenticalTo => write_elevated("≡"),
            TokenValue::Tilde => write_elevated("~"),
            TokenValue::LessThan => write_elevated("<"),
            TokenValue::GreaterThan => write_elevated(">"),
            TokenValue::Query => write_elevated("?"),
            TokenValue::Intersection => write_elevated("∩"),
            TokenValue::Union => write_elevated("∪"),
            TokenValue::Solidus => write_elevated("/"),
            TokenValue::Plus => write_elevated("+"),
            TokenValue::Minus => write_elevated("-"),
            TokenValue::Times => write_elevated("×"),
            TokenValue::LogicalOr => write_elevated("∨"),
            TokenValue::LogicalAnd => write_elevated("∧"),
            TokenValue::LogicalXor => write_elevated("⊻"),
            TokenValue::Digits(numeric_literal) => {
                write!(f, "{}", elevate(script, numeric_literal.to_string()))
            }
            TokenValue::BitPosition(quarter, bit) => {
                let q_string = elevate(script, quarter.clone());
                let bit_string = elevate(script, bit.clone());
                let dotname = match script {
                    Script::Normal => "@dot@",
                    Script::Sub => "@sub_dot@",
                    Script::Super => "@sup_dot@",
                };
                write!(f, "{q_string}{dotname}{bit_string}")
            }
            TokenValue::SymexSyllable(name) => {
                write!(f, "{}", elevate(script, name.as_slice()))
            }
            TokenValue::Comma => write_elevated(","),
        }
    }
}

fn must_be_in_compound_symex(g: GlyphShape) -> bool {
    matches!(
        g,
        GlyphShape::Backspace
            | GlyphShape::Square
            | GlyphShape::Circle
            | GlyphShape::Overbar
            | GlyphShape::Underscore
    )
}

fn is_compound_symex(glyphs: &[GlyphShape]) -> bool {
    glyphs.iter().any(|g| must_be_in_compound_symex(*g))
}

fn combine_symex(
    mut glyphs: Vec<GlyphShape>,
    next_glyph: GlyphShape,
) -> (TokenValue, Option<TokenValue>) {
    let is_terminator = next_glyph.is_symex_terminator() || next_glyph.is_macro_terminator();
    let accept: bool = if is_terminator {
        // If the next glyph is a symex terminator, then it cannot be
        //  part of a symex.  See item 8 of section 6-2.3, "RULES FOR
        //  SYMEX FORMATION" in the TX-2 Users Handbook.
        false
    } else {
        // Apply the rules in item 7 of section 6-2.3, "RULES FOR
        // SYMEX FORMATION" in the TX-2 Users Handbook.
        if next_glyph == GlyphShape::Backspace && glyphs.contains(&GlyphShape::Backspace) {
            // Too many backspaces; there is a limit of one.
            false
        } else if is_compound_symex(&glyphs) {
            // Symexes containing a compound characer can be two or
            // three characters only.  We cannot apply the "at least
            // two" part of this rule here, though.
            glyphs.len() < 3
        } else {
            true
        }
    };
    if accept {
        // `next_glyph` can be part of the existing symex, so add it.
        glyphs.push(next_glyph);
        (TokenValue::SymexSyllable(glyphs), None)
    } else {
        // `next_glyph` cannot be part of the existing symex, to it
        // must be the first glyph in a new token (if it can be part
        // of a token at all).
        let current_token = TokenValue::SymexSyllable(glyphs);
        let maybe_next_token: Option<TokenValue> = glyph_shape_to_token_value(next_glyph);
        (current_token, maybe_next_token)
    }
}

fn digit_of_glyph(g: GlyphShape) -> Option<char> {
    match g {
        GlyphShape::Digit0 => Some('0'),
        GlyphShape::Digit1 => Some('1'),
        GlyphShape::Digit2 => Some('2'),
        GlyphShape::Digit3 => Some('3'),
        GlyphShape::Digit4 => Some('4'),
        GlyphShape::Digit5 => Some('5'),
        GlyphShape::Digit6 => Some('6'),
        GlyphShape::Digit7 => Some('7'),
        GlyphShape::Digit8 => Some('8'),
        GlyphShape::Digit9 => Some('9'),
        _ => None,
    }
}

fn combine_literal(
    literal: NumericLiteral,
    next_glyph: GlyphShape,
) -> (TokenValue, Option<TokenValue>) {
    if let Some(next_digit) = digit_of_glyph(next_glyph) {
        let NumericLiteral {
            mut digits,
            mut glyphs,
            has_trailing_dot,
        } = literal;
        if has_trailing_dot {
            let bit_pos_string: String = {
                let mut s = String::new();
                s.push(next_digit);
                s
            };
            (TokenValue::BitPosition(digits, bit_pos_string), None)
        } else {
            glyphs.push(next_glyph);
            digits.push(next_digit);
            (
                TokenValue::Digits(NumericLiteral {
                    digits,
                    glyphs,
                    has_trailing_dot,
                }),
                None,
            )
        }
    } else if next_glyph == GlyphShape::Dot && !literal.has_trailing_dot {
        let literal_with_dot = TokenValue::Digits(NumericLiteral {
            has_trailing_dot: true,
            ..literal
        });
        (literal_with_dot, None)
    } else {
        let symex: TokenValue = convert_literal_to_symex_token_value(literal.clone());
        match symex.push(next_glyph) {
            (_, Some(unmerged_token_value)) => {
                // We cannot actually append the glyph, so we actually
                // don't want to convert the literal to a symex after
                // all.
                (TokenValue::Digits(literal), Some(unmerged_token_value))
            }
            (t, None) => (t, None),
        }
    }
}

fn combine_bit_position(
    quarter: String,
    mut bit: String,
    next_glyph: GlyphShape,
) -> (TokenValue, Option<TokenValue>) {
    if let Some(digit) = digit_of_glyph(next_glyph) {
        bit.push(digit);
        (TokenValue::BitPosition(quarter, bit), None)
    } else {
        let symex: TokenValue = convert_bit_position_to_symex(&quarter, &bit);
        let (existing, maybe_next) = symex.push(next_glyph);
        if let Some(next) = maybe_next {
            // We were not able to merge `next_glyph` onto the end of the symex,
            // and so we should retain the original bit position specifier
            // instead of returning the symex.
            (TokenValue::BitPosition(quarter, bit), Some(next))
        } else {
            (existing, None)
        }
    }
}

impl Token {
    pub(crate) fn new(value: Elevated<TokenValue>) -> Token {
        Token(value)
    }

    pub(crate) fn script(&self) -> Script {
        self.0.script()
    }

    pub(crate) fn value(&self) -> &TokenValue {
        self.0.get()
    }

    pub(crate) fn take(self) -> (Script, TokenValue) {
        self.0.take()
    }

    fn push(self, g: Elevated<GlyphShape>) -> (Token, Option<Token>) {
        let existing_script: Script = self.script();
        let (new_script, new_shape) = g.take();
        let build = |value: TokenValue| Token(elevate(existing_script, value));
        let (script, token_value) = self.take();
        if script == g.script() {
            match token_value.push(new_shape) {
                (val, None) => (build(val), None),
                (val1, Some(val2)) => (build(val1), Some(build(val2))),
            }
        } else {
            (
                Token(elevate(script, token_value)),
                glyph_shape_to_token_value(new_shape)
                    .map(|new_token_val| Token(elevate(new_script, new_token_val))),
            )
        }
    }
}

/// Convert a string into a sequence of [`Elevated<&Glyph>`].
#[derive(Debug, Clone)]
struct GlyphRecognizer<'a> {
    it: CharIndices<'a>,
    pos: usize,
    glyph_start: usize,
}

impl<'a> GlyphRecognizer<'a> {
    fn new(input: &'a str) -> GlyphRecognizer<'a> {
        Self {
            it: input.char_indices(),
            pos: 0,
            glyph_start: 0,
        }
    }

    fn get_next_char(&mut self) -> Option<char> {
        match self.it.next() {
            None => None,
            Some((i, ch)) => {
                self.pos = i;
                Some(ch)
            }
        }
    }

    fn span(&self) -> Span {
        self.glyph_start..(self.it.offset())
    }

    fn next_named_glyph(&mut self) -> Option<Result<Elevated<&'static Glyph>, Unrecognised>> {
        let mut name: String = String::with_capacity(10);
        let mut got_anything = false;
        while let Some(ch) = self.get_next_char() {
            got_anything = true;
            if ch == '@' {
                break;
            }
            name.push(ch);
        }

        // If the input was @@, (that is, the glyph name is
        // zero-length) name is empty but got_anything is
        // (correctly) true.
        if got_anything {
            Some(match glyph_from_name(name.as_str()) {
                Some(g) => Ok(g),
                None => Err(Unrecognised::UnrecognisedGlyph(name)),
            })
        } else {
            None
        }
    }
}

impl Iterator for GlyphRecognizer<'_> {
    type Item = Result<Elevated<&'static Glyph>, Unrecognised>;

    fn next(&mut self) -> Option<Self::Item> {
        let ch = self.get_next_char()?;
        self.glyph_start = self.pos;
        match ch {
            '@' => match self.next_named_glyph() {
                None => {
                    // There actually was input, but it was only a
                    // single '@'.  That is not in the Lincoln
                    // Writer character set.
                    Some(Err(Unrecognised::InvalidChar('@')))
                }
                something => something,
            },
            ch => Some(char_to_elevated_glyph(ch)),
        }
    }
}

fn make_digits_token_value(shape: GlyphShape, ch: char) -> TokenValue {
    let literal = NumericLiteral {
        digits: {
            let mut s = String::with_capacity(12);
            s.push(ch);
            s
        },
        glyphs: {
            let mut v = Vec::with_capacity(12);
            v.push(shape);
            v
        },
        has_trailing_dot: false,
    };
    TokenValue::Digits(literal)
}

fn glyph_shape_to_token_value(shape: GlyphShape) -> Option<TokenValue> {
    let make_symex = || Some(TokenValue::SymexSyllable(vec![shape]));

    #[allow(clippy::match_same_arms)] // easier to read in existing order
    match shape {
        // In the grammar described in section 6 of the Users Handbook,
        // space and tab are not handled in quite the same way.  Space is
        // allowed in symexes, but tab is not (tab terminates a symex).
        GlyphShape::Space | GlyphShape::Tab => None,
        GlyphShape::Digit0 => Some(make_digits_token_value(shape, '0')),
        GlyphShape::Digit1 => Some(make_digits_token_value(shape, '1')),
        GlyphShape::Digit2 => Some(make_digits_token_value(shape, '2')),
        GlyphShape::Digit3 => Some(make_digits_token_value(shape, '3')),
        GlyphShape::Digit4 => Some(make_digits_token_value(shape, '4')),
        GlyphShape::Digit5 => Some(make_digits_token_value(shape, '5')),
        GlyphShape::Digit6 => Some(make_digits_token_value(shape, '6')),
        GlyphShape::Digit7 => Some(make_digits_token_value(shape, '7')),
        GlyphShape::Digit8 => Some(make_digits_token_value(shape, '8')),
        GlyphShape::Digit9 => Some(make_digits_token_value(shape, '9')),
        GlyphShape::Underscore
        | GlyphShape::Circle
        | GlyphShape::A
        | GlyphShape::B
        | GlyphShape::C
        | GlyphShape::D
        | GlyphShape::E
        | GlyphShape::F
        | GlyphShape::G
        | GlyphShape::H
        | GlyphShape::I
        | GlyphShape::J
        | GlyphShape::K
        | GlyphShape::L
        | GlyphShape::M
        | GlyphShape::N
        | GlyphShape::O
        | GlyphShape::P
        | GlyphShape::Q
        | GlyphShape::R
        | GlyphShape::S
        | GlyphShape::T
        | GlyphShape::U
        | GlyphShape::V
        | GlyphShape::W
        | GlyphShape::X
        | GlyphShape::Y
        | GlyphShape::Z
        | GlyphShape::Backspace => make_symex(),
        GlyphShape::LeftParen => Some(TokenValue::LeftParen),
        GlyphShape::RightParen => Some(TokenValue::RightParen),
        GlyphShape::Add => Some(TokenValue::Plus),
        GlyphShape::Minus => Some(TokenValue::Minus),
        GlyphShape::Comma => Some(TokenValue::Comma),
        GlyphShape::Dot => Some(TokenValue::Dot),
        GlyphShape::Hand => Some(TokenValue::Hand),
        GlyphShape::Sigma => {
            todo!("Sigma (which is a symex terminator) does not yet have a token")
        }
        GlyphShape::Pipe => Some(TokenValue::Pipe),
        GlyphShape::DoublePipe => Some(TokenValue::DoublePipe),
        GlyphShape::Solidus => Some(TokenValue::Solidus),
        GlyphShape::Times => Some(TokenValue::Times),
        GlyphShape::Hash => Some(TokenValue::Hash),
        GlyphShape::Arrow => Some(TokenValue::Arrow),
        GlyphShape::LessThan => Some(TokenValue::LessThan),
        GlyphShape::GreaterThan => Some(TokenValue::GreaterThan),
        GlyphShape::Overbar | GlyphShape::Square | GlyphShape::n => make_symex(),
        GlyphShape::SubsetOf => Some(TokenValue::SubsetOf),
        GlyphShape::Or => Some(TokenValue::LogicalOr),
        GlyphShape::q
        | GlyphShape::Gamma
        | GlyphShape::t
        | GlyphShape::w
        | GlyphShape::x
        | GlyphShape::i
        | GlyphShape::y
        | GlyphShape::z => make_symex(),
        GlyphShape::Query => Some(TokenValue::Query),
        GlyphShape::Union => Some(TokenValue::Union),
        GlyphShape::Intersection => Some(TokenValue::Intersection),
        GlyphShape::j | GlyphShape::k => make_symex(),
        GlyphShape::Alpha => make_symex(),
        GlyphShape::Delta => make_symex(),
        GlyphShape::p => make_symex(),
        GlyphShape::Epsilon => make_symex(),
        GlyphShape::h => Some(TokenValue::Hold),
        // Todo: TokenValue::NotHold.
        GlyphShape::SupersetOf => Some(TokenValue::ProperSuperset),
        GlyphShape::Beta => make_symex(),
        GlyphShape::And => Some(TokenValue::LogicalAnd),
        GlyphShape::Xor => Some(TokenValue::LogicalXor),
        GlyphShape::Lambda => make_symex(),
        GlyphShape::Tilde => Some(TokenValue::Tilde),
        GlyphShape::LeftBrace => Some(TokenValue::LeftBrace),
        GlyphShape::RightBrace => Some(TokenValue::RightBrace),
        GlyphShape::IdenticalTo => Some(TokenValue::IdenticalTo),
        GlyphShape::Equals => Some(TokenValue::Equals),
        GlyphShape::Apostrophe => make_symex(),
        GlyphShape::Asterisk => Some(TokenValue::Asterisk),
    }
}

fn convert_bit_position_to_symex(quarter: &str, bit: &str) -> TokenValue {
    fn decimal_digit_to_glyph_shape(ch: char) -> GlyphShape {
        char_to_elevated_glyph(ch)
            .expect("input should be decimal digits")
            .get()
            .shape
    }

    let shapes: Vec<GlyphShape> = quarter
        .chars()
        .map(decimal_digit_to_glyph_shape)
        .chain(std::iter::once(GlyphShape::Dot))
        .chain(bit.chars().map(decimal_digit_to_glyph_shape))
        .collect();
    TokenValue::SymexSyllable(shapes)
}

fn convert_literal_to_symex_token_value(literal: NumericLiteral) -> TokenValue {
    let NumericLiteral {
        digits: _,
        mut glyphs,
        has_trailing_dot,
    } = literal;
    if has_trailing_dot {
        glyphs.push(GlyphShape::Dot);
    }
    TokenValue::SymexSyllable(glyphs)
}

/// Tokenize a small part of the input, unifying the Unicode and
/// `@...@` representations.
#[derive(Debug, Clone)]
struct GlyphTokenizer<'a> {
    current: Option<(Token, Span)>,
    inner: GlyphRecognizer<'a>,
}

impl<'a> GlyphTokenizer<'a> {
    fn new(input: &'a str) -> GlyphTokenizer<'a> {
        GlyphTokenizer {
            current: None,
            inner: GlyphRecognizer::new(input),
        }
    }

    fn get_next_spanned_token(&mut self) -> Option<(Token, Span)> {
        loop {
            let maybe_new_spanned_glyph: Option<(Elevated<&'static Glyph>, Span)> =
                match self.inner.next() {
                    None => None,
                    Some(result) => {
                        let span = self.inner.span();
                        match result {
                            Err(Unrecognised::InvalidChar('ℏ')) => {
                                // ℏ is Unicode code point U+210F.  There
                                // is no glyph matching ℏ (because on the
                                // TX-2 this was produced with an overbar
                                // (which does not advance the carriage)
                                // and a regular h.  We accept it as a
                                // special case.
                                //
                                // Because there is no Glyph for this, we
                                // do not accept @...@ (e.g. @hbar@) for
                                // this.
                                return Some((
                                    Token(elevate(Script::Normal, TokenValue::NotHold)),
                                    span,
                                ));
                            }
                            Err(e) => {
                                // Since we do not recognise the next glyph, it is not something
                                // we will be able to merge onto the end of the current token,
                                // so we can immediately return the current token.  The error
                                // token describing the failure to recognise the next glyph
                                // will be saved to be returned in the next call.
                                let next: Option<(Token, Span)> = Some((
                                    Token(elevate(
                                        Script::Normal,
                                        TokenValue::Error(ErrorTokenKind::UnrecognisedGlyph(e)),
                                    )),
                                    span,
                                ));
                                let result = match self.current.take() {
                                    None => next,
                                    Some(existing) => {
                                        self.current = next;
                                        Some(existing)
                                    }
                                };
                                return result;
                            }
                            Ok(glyph) => {
                                let shape: GlyphShape = glyph.get().shape();
                                if matches!(shape, GlyphShape::Space | GlyphShape::Tab) {
                                    match self.current.take() {
                                        Some(r) => {
                                            return Some(r);
                                        }
                                        None => {
                                            continue;
                                        }
                                    }
                                }
                                Some((glyph, span))
                            }
                        }
                    }
                };
            if let Some((new_glyph, new_glyph_span)) = maybe_new_spanned_glyph {
                let new_script = new_glyph.script();
                if let Some((current_token, current_span)) = self.current.take() {
                    let existing_script = current_token.script();
                    let new_shape: Elevated<GlyphShape> = new_glyph.map(|glyph| glyph.shape);

                    if new_script != existing_script {
                        // The new glyph cannot be part of the
                        // same token.  We will return the
                        // current token, and save the new
                        // glyph as the start of the next
                        // token.
                        let (new_script, new_shape) = new_shape.take();
                        match glyph_shape_to_token_value(new_shape) {
                            Some(tok_value) => {
                                self.current =
                                    Some((Token(elevate(new_script, tok_value)), new_glyph_span));
                                return Some((current_token, current_span));
                            }
                            None => {
                                unreachable!(
                                    "newly read glyph {new_shape:?} cannot be tokenized, but has a different script to the existing token's script, {existing_script:?}"
                                );
                            }
                        }
                    }

                    match current_token.push(new_shape) {
                        (unchanged_current, Some(unmerged_next_token)) => {
                            // The new glyph cannot be part of the current token,
                            // so return the current token and consume the new
                            // glyph as the beginning of a new token.
                            let result = (unchanged_current, current_span);
                            self.current = Some((unmerged_next_token, new_glyph_span));
                            return Some(result);
                        }
                        (changed_current, None) => {
                            // The new glyph could be appended to the
                            // current token, so we preserve it.
                            let extended_span = current_span.start..new_glyph_span.end;
                            self.current = Some((changed_current, extended_span));
                        }
                    }
                } else {
                    // There is a new token but no existing token.
                    let (script, glyph) = new_glyph.take();
                    match glyph_shape_to_token_value(glyph.shape) {
                        Some(new_token_value) => {
                            self.current =
                                Some((Token(elevate(script, new_token_value)), new_glyph_span));
                        }
                        None => (
                            // There is nothing to construct a token from, yet.
                            // Keep reading.
                        ),
                    }
                }
            } else {
                // There is no next token, so the current token is
                // complete.
                return self.current.take();
            }
        }
    }
}

/// Tokenize the body of a source code file.
///
/// This is the lexer interface intended for use by the parser.
///
/// We use [`lower::LowerLexer`] to handle comments, line continuation
/// and nesting of RC-blocks, and we use [`GlyphTokenizer`] to unify
/// the several equivalent representations of some symbols (e.g. `₂`
/// and `@sub_2@`).
#[derive(Debug, Clone)]
pub(crate) struct Lexer<'a> {
    lower: lower::LowerLexer<'a>,
    upper: Option<GlyphTokenizer<'a>>,
    upper_span: Option<Span>,
}

impl<'a> Lexer<'a> {
    pub(crate) fn new(input: &'a str) -> Lexer<'a> {
        Lexer {
            lower: lower::LowerLexer::new(input),
            upper: None,
            upper_span: None,
        }
    }

    fn adjust_span(&self, span: Range<usize>) -> Range<usize> {
        match self.upper_span.as_ref() {
            None => span,
            Some(upper_span) => {
                let offset = span.start;
                (upper_span.start + offset)..(upper_span.end + offset)
            }
        }
    }

    pub(crate) fn span(&self) -> Range<usize> {
        self.adjust_span(self.lower.span())
    }

    pub(crate) fn spanned(&self) -> SpannedIter<'a> {
        let lexer: Lexer<'a> = self.clone();
        SpannedIter::new(lexer)
    }

    fn get_next(&mut self) -> Option<Token> {
        use lower::Lexeme;
        // If have more input from the upper lexer, use it.
        if let Some(upper_lexer) = self.upper.as_mut()
            && let Some((r, span)) = upper_lexer.get_next_spanned_token()
        {
            self.upper_span = Some(span);
            return Some(r);
        }

        // Fetch more text from the lower lexer.
        self.upper = None;
        self.upper_span = None;
        match self.lower.next() {
            Lexeme::EndOfInput => None,
            Lexeme::Tok(tok) => Some(tok),
            Lexeme::Text(text) => {
                let upper = GlyphTokenizer::new(text);
                self.upper = Some(upper);
                match self
                    .upper
                    .as_mut()
                    .expect("the option cannot be empty, we just filled it")
                    .get_next_spanned_token()
                {
                    Some((r, span)) => {
                        self.upper_span = Some(span);
                        Some(r)
                    }
                    None => None,
                }
            }
            Lexeme::Err(e) => Some(Token(elevate(
                Script::Normal,
                TokenValue::Error(ErrorTokenKind::UnrecognisedGlyph(e)),
            ))),
        }
    }
}

impl Iterator for Lexer<'_> {
    type Item = Token;

    fn next(&mut self) -> Option<Token> {
        self.get_next()
    }
}

#[derive(Debug, Clone)]
pub(crate) struct SpannedIter<'a> {
    lexer: Lexer<'a>,
}

impl<'a> SpannedIter<'a> {
    pub(crate) fn new(lexer: Lexer<'a>) -> SpannedIter<'a> {
        SpannedIter { lexer }
    }
}

impl Iterator for SpannedIter<'_> {
    type Item = (Token, Span);

    fn next(&mut self) -> Option<Self::Item> {
        let token = self.lexer.next();
        token.map(|t| (t, self.lexer.span()))
    }
}
