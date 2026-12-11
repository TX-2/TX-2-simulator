//! Implement the `@...@` constructs in the source code.
//!
//! We use `@...@` to represent the characters that ther TX-2 supports
//! but which Unicode does not.  For example, `@sub_A@` which
//! represents a subscripted letter A.
//!
//! We use the word "glyph" to denote the characters in the source
//! code.  This includes spacing characters (Tab, Backspace, Space but
//! not carriage return) but not shift codes (COLOR BLACK, SUPER,
//! NORMAL, SUB, COLOR RED) or special keys which would not appear in
//! source code (WORD EXAM, LINE FEED DOWN, LINE FEED UP, LOWER CASE,
//! UPPER CASE, STOP).
//!
//! We also do not include the NULLIFY character.  This would
//! certainly have been used in the input to the TX-2 assembler ("M4")
//! to indicate that a character on the paper tape was deleted (but
//! punching out all the holes, setting all the bits to 1).  But this
//! would have no role in the preparation of source code on a modern
//! computer system (e.g. with a text editor) so we don't currently
//! support this in the input.
//!
//! Due to the complexities of lexing and representing the TX-2's compound characters
//! (see for example [section 6-2.3 of the Users Handbook, "RULES FOR SYMEX FORMATION"](https://archive.org/details/tx-2-users-handbook-nov-63/page/n158/mode/1up)) we might later include additinal glyphs to represent compound characters.
//!
//! The [`base::charset`] module deals with similar things, but this
//! module deals with concerns that are unique to the assembler itself
//! (that is, concerns which are not relevant to the implementation of
//! the TX-2 emulator).
use std::collections::HashMap;
use std::error::Error;
use std::fmt::{self, Debug, Display, Formatter, Write};
use std::hash::Hash;
use std::sync::OnceLock;

use base::charset::{Script, subscript_char, superscript_char};

/// Identifies a Unicode character or a `@...@` glyph in the input
/// which does not correspond to something understood by the M4
/// assembler.
///
/// We make an exception for characters that appear only in comments
/// or annotations.
#[derive(Debug, PartialEq, Eq, Clone)]
pub(crate) enum Unrecognised {
    /// A Unicode character is unknown on the TX-2.
    InvalidChar(char),
    /// `@foo@` was used but we did not recognise `foo` as the name of
    /// a known glyph.
    UnrecognisedGlyph(String),
}

impl Display for Unrecognised {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Unrecognised::InvalidChar(ch) => write!(
                f,
                "'{ch}' is not part of the TX-2 assembler's character set"
            ),
            Unrecognised::UnrecognisedGlyph(name) => {
                write!(f, "'@{name}@' is not a recognised glyph name")
            }
        }
    }
}

impl Error for Unrecognised {}

/// Indicates the super/sub/normal script of something.
///
/// `Elevated<T>` indicates that a `T` appears in superscript,
/// subscript or normal script.  This changes the meaning (and
/// numerical value) of that item in the TX-2 assembly language.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Elevated<T> {
    pub(crate) inner: T,
    pub(crate) script: Script,
}

impl<T> Elevated<T> {
    pub(crate) fn script(&self) -> Script {
        self.script
    }

    pub(crate) fn get(&self) -> &T {
        &self.inner
    }

    pub(crate) fn take(self) -> (Script, T) {
        (self.script, self.inner)
    }

    pub(crate) fn map<F, U>(self, f: F) -> Elevated<U>
    where
        F: Fn(T) -> U,
    {
        Elevated {
            inner: f(self.inner),
            script: self.script,
        }
    }
}

trait AsStr {
    fn as_str(&self) -> &str;
}

impl AsStr for &str {
    fn as_str(&self) -> &str {
        self
    }
}

impl AsStr for String {
    fn as_str(&self) -> &str {
        self.as_str()
    }
}

impl<T: AsStr> Display for Elevated<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.script {
            Script::Normal => write!(f, "{}", self.inner.as_str()),
            Script::Super => {
                for ch in self.inner.as_str().chars() {
                    match superscript_char(ch) {
                        Ok(superchar) => {
                            f.write_char(superchar)?;
                        }
                        Err(_) => match char_to_elevated_glyph(ch) {
                            Ok(elevated_glyph) => {
                                let glyph = elevated_glyph.get();
                                if let Some(superchar) = glyph.superscript {
                                    f.write_char(superchar)?;
                                } else {
                                    write!(f, "@sup_{}@", glyph.name)?;
                                }
                            }
                            Err(_) => {
                                unimplemented!("superscript variant of {ch}")
                            }
                        },
                    }
                }
                Ok(())
            }
            Script::Sub => {
                for ch in self.inner.as_str().chars() {
                    match subscript_char(ch) {
                        Ok(subchar) => {
                            f.write_char(subchar)?;
                        }
                        Err(_) => match char_to_elevated_glyph(ch) {
                            Ok(elevated_glyph) => {
                                let glyph = elevated_glyph.get();
                                if let Some(superchar) = glyph.superscript {
                                    f.write_char(superchar)?;
                                } else {
                                    write!(f, "@sub_{}@", glyph.name)?;
                                }
                            }
                            Err(_) => {
                                unimplemented!("find subscript variant of {ch}")
                            }
                        },
                    }
                }
                Ok(())
            }
        }
    }
}

impl<T> From<(Script, T)> for Elevated<T> {
    fn from((script, inner): (Script, T)) -> Elevated<T> {
        Elevated { inner, script }
    }
}

/// Create an instance of [`Elevated<T>`].
pub(crate) const fn elevate<T>(script: Script, inner: T) -> Elevated<T> {
    Elevated { inner, script }
}

/// A character which might appear in source code.
///
/// We include mappings to Unicode representation where this exists.
/// However, there are also cases where more than one Unicode
/// character (in the assembler input) might get mapped to the same
/// Glyph; see [`canonicalise_char`].
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Glyph {
    /// Indicates the shape of the glyph without regard to its
    /// (superscript/subscript/normal) position with respect to the
    /// character baseline.
    pub(crate) shape: GlyphShape,
    /// The name of the glyph as we would use it inside `@...@`.
    pub(crate) name: &'static str,
    /// The Unicode representation of this glyph when in normal
    /// script.
    pub(crate) normal: Option<char>,
    /// The Unicode representation of this glyph when in superscript.
    pub(crate) superscript: Option<char>,
    /// The Unicode representation of this glyph when in subscript.
    pub(crate) subscript: Option<char>,
    /// When advance is false, this glyph does not advance the Lincoln
    /// Writer's print carriage.  This appears to be true for
    /// character codes 0o12 (underbar, overbar) and 0o13 (circle,
    /// square).  We should provide a reference for this, but just now
    /// I'm taking this info from the code in base/src/charset.rs
    /// which deals with these character codes.
    ///
    /// We try to use combining characters for these.
    pub(crate) advance: bool,
}

impl Glyph {
    pub(crate) fn shape(&self) -> GlyphShape {
        self.shape
    }

    pub(crate) fn get_char(&self, script: Script) -> Option<char> {
        match script {
            Script::Normal => self.normal,
            Script::Super => self.superscript,
            Script::Sub => self.subscript,
        }
    }
}

#[test]
fn test_subscript_char_agreement() {
    for g in ALL_GLYPHS {
        if let Some(ch) = g.normal
            && let Some(glyph_sub_ch) = g.subscript
            && let Ok(charset_sub_ch) = subscript_char(ch)
        {
            assert_eq!(
                glyph_sub_ch,
                charset_sub_ch,
                "glyph {g:?} maps {ch} to {glyph_sub_ch} ({}) but subscript_char maps it to {charset_sub_ch} ({})",
                glyph_sub_ch.escape_unicode(),
                charset_sub_ch.escape_unicode(),
            );
        }
    }
}

#[test]
fn test_superscript_char_agreement() {
    for g in ALL_GLYPHS {
        if let Some(ch) = g.normal
            && let Some(glyph_sup_ch) = g.superscript
            && let Ok(charset_sup_ch) = superscript_char(ch)
        {
            assert_eq!(
                glyph_sup_ch,
                charset_sup_ch,
                "glyph {g:?} maps {ch} to {glyph_sup_ch} ({}) but superscript_char maps it to {charset_sup_ch} ({})",
                glyph_sup_ch.escape_unicode(),
                charset_sup_ch.escape_unicode(),
            );
        }
    }
}

#[test]
fn test_glyph_names_do_not_contain_underscore() {
    // Because sup_ and sub_ use an underscore as a kind of separator,
    // it's probably too confusing to allow them in glyph names.  So
    // this test prevents someone using one.
    //
    // I am currently also considering a convention in which a
    // combining character is specified by including the name of the
    // second character inside @...@.  For example @square_minus@ to
    // denote a square (which does not advance the carriage) followed
    // by a minus sign (which does).  This plan would require us to
    // treat '_' as a glyph name separator.
    for g in ALL_GLYPHS {
        assert!(
            !g.name.contains('_'),
            "glyph name {} should not contain an underscore",
            g.name
        );
    }
}

// TODO: probably doesn't need to be a module.
mod shape {
    //! Used to limit effect of `allow(non_camel_case_types)`;
    //! probably not needed.

    /// Lincoln Writer character shapes.
    ///
    /// All character shapes in the character set table from page 2 of
    /// the documentation on the Lincoln Writer channels (65, 66).
    /// TX-2 Users Handbook, July 1961.
    #[allow(non_camel_case_types)]
    #[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
    pub(crate) enum GlyphShape {
        Digit0,
        Digit1,
        Digit2,
        Digit3,
        Digit4,
        Digit5,
        Digit6,
        Digit7,
        Digit8,
        Digit9,
        Underscore,
        Circle,
        A,
        B,
        C,
        D,
        E,
        F,
        G,
        H,
        I,
        J,
        K,
        L,
        M,
        N,
        O,
        P,
        Q,
        R,
        S,
        T,
        U,
        V,
        W,
        X,
        Y,
        Z,
        LeftParen,
        RightParen,
        Add,
        Minus,
        Comma,
        Dot,
        // No CARRIAGE RETURN
        Tab,
        Backspace,
        // No COLOR BLACK, SUPER, NORMAL, SUB, COLOR RED
        Space,
        // No WORD EXAM, LINE FEED DOWN, LINE FEED UP, LOWER CASE, UPPER
        // CASE, STOP, NULLIFY.
        //
        // If we add any of those we will need to update
        // GlyphShape::carriage_movement().
        Hand,
        Sigma,
        Pipe,
        DoublePipe,
        Solidus,
        Times,
        Hash,
        Arrow,
        LessThan,
        GreaterThan,
        Overbar,
        Square,
        n,
        SubsetOf,
        Or,
        q,
        Gamma,
        t,
        w,
        x,
        i,
        y,
        z,
        Query,
        Union,
        Intersection,
        j,
        k,
        Alpha,
        Delta,
        p,
        Epsilon,
        h,
        SupersetOf,
        Beta,
        And,
        Xor,
        Lambda,
        Tilde,
        LeftBrace,
        RightBrace,
        IdenticalTo, /* hamb */
        Equals,
        Apostrophe,
        Asterisk,
    }

    /// Direction of movement of the carriage when printing a character.
    /// Since we don't represent CARRIAGE RETURN, LINE FEED UP, NULLIFY we
    /// don't need to represent their carriage movements.
    #[derive(Debug, PartialEq, Eq)]
    pub(crate) enum CarriageMovement {
        Left,   // i.e. backspce,
        Static, // i.e. Circle, Square, Underbar, Overbar
        Right,  // most other characters
    }

    impl GlyphShape {
        pub(crate) fn carriage_movement(self) -> CarriageMovement {
            match self {
                GlyphShape::Square
                | GlyphShape::Circle
                | GlyphShape::Underscore
                | GlyphShape::Overbar => CarriageMovement::Static,
                GlyphShape::Backspace => CarriageMovement::Left,
                _ => CarriageMovement::Right,
            }
        }

        // Return true if the glyph shape is a symex terminator, as
        // listed in item 8 of section 6-2.3 "RULES FOR SYMEX
        // FORMATION" of the TX-2 Users Handbook.
        pub(crate) fn is_symex_terminator(self) -> bool {
            // We use the same ordering as the handbook, for
            // convenient code review.
            matches!(
                self,
                // Line 1:
                GlyphShape::Hand|GlyphShape::Solidus|GlyphShape::Times|GlyphShape::Or|GlyphShape::And|
                // Line 2:
                GlyphShape::SubsetOf|GlyphShape::IdenticalTo|GlyphShape::Tilde|GlyphShape::LessThan|GlyphShape::GreaterThan|GlyphShape::Union|GlyphShape::Intersection|
                // Line 3:
                GlyphShape::Comma|GlyphShape::Equals|GlyphShape::Arrow|GlyphShape::Pipe|
                // Line 4:
                GlyphShape::Hash|GlyphShape::h|GlyphShape::Add|GlyphShape::Minus|GlyphShape::Query|
                // Lines 5 and 6 only includes characters for which there is not a glyph.
                // Line 7:
                GlyphShape::LeftBrace|GlyphShape::RightBrace|GlyphShape::RightParen|GlyphShape::LeftParen|GlyphShape::DoublePipe|GlyphShape::Asterisk|GlyphShape::Sigma
            )
        }

        /// Return true for the glyph shapes listed in section 6-4.5
        /// "Macro Terminators" in the TX-2 Users Handbook.
        pub(crate) fn is_macro_terminator(self) -> bool {
            matches!(
                self,
                GlyphShape::Hand
                // The printing of the second listed glyph in (my
                // electronic copy of) the TX-2 Users Handbook is not
                // very clear.  It could be a dot or a comma.
                //
                // Sketchpad seems to use comma (in the NCONGENSP
                // macro for example), so we resolve the possible
                // ambiguity by assuming that the illegible symbol is
                // a Comma, not a Dot.
                    | GlyphShape::Comma
                    | GlyphShape::Equals
                    | GlyphShape::Arrow
                    | GlyphShape::Pipe
                    | GlyphShape::SupersetOf
                    | GlyphShape::IdenticalTo
                    | GlyphShape::Tilde
                    | GlyphShape::LessThan
                    | GlyphShape::GreaterThan
                    | GlyphShape::Intersection
                    | GlyphShape::Union
                    | GlyphShape::Solidus
                    | GlyphShape::Times
                    | GlyphShape::Or
                    | GlyphShape::And
            )
        }
    }
}

pub(crate) use shape::{CarriageMovement, GlyphShape};

/// Indicates that a Unicode character does not exist in the TX-2 character set.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy)]
pub(crate) struct NotInCharacterSet(pub char);

impl Display for NotInCharacterSet {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Character '{}' is not in the TX-2's Lincoln Writer character set",
            self.0
        )
    }
}

impl Error for NotInCharacterSet {}

/// Convert a superscript/subscript/normal Unicode character, if we
/// recognise it, into [`Elevated<&'static Glyph>`].
pub(crate) fn char_to_elevated_glyph(
    original: char,
) -> Result<Elevated<&'static Glyph>, Unrecognised> {
    let ch: char = canonicalise_char(original);
    let mapping = glyph_map();
    match mapping.get(ch) {
        Some(elevated) => Ok(elevated),
        None => Err(Unrecognised::InvalidChar(original)),
    }
}

#[test]
fn test_space_is_normal() {
    match char_to_elevated_glyph(' ') {
        Ok(elevated) => {
            assert_eq!(elevated.script(), Script::Normal);
        }
        Err(e) => {
            panic!("unexpected failure to look up space: {e:?}");
        }
    }
}

impl TryFrom<char> for Elevated<&'static Glyph> {
    type Error = NotInCharacterSet;

    fn try_from(ch: char) -> Result<Self, Self::Error> {
        char_to_elevated_glyph(ch).map_err(|_| NotInCharacterSet(ch))
    }
}

#[test]
fn test_glyph_of_dot() {
    assert_eq!(char_to_elevated_glyph('.'), char_to_elevated_glyph('·'));
}

//const fn code_point_of_shape(g: GlyphShape) -> (LwCase, Unsigned6Bit) {
//     use base::charset::LwCase;
//     use base::Pu6, Unsigned6Bit};
//    // Information taken from the character set table from page 2 of
//    // the documentation on the Lincoln Writer channels (65, 66).
//    // TX-2 Users Handbook, July 1961.
//    const L: LwCase = LwCase::Lower;
//    const U: LwCase = LwCase::Upper;
//    match g {
//        GlyphShape::Digit0 => (L, u6!(0)),
//        GlyphShape::Digit1 => (L, u6!(1)),
//        GlyphShape::Digit2 => (L, u6!(2)),
//        GlyphShape::Digit3 => (L, u6!(3)),
//        GlyphShape::Digit4 => (L, u6!(4)),
//        GlyphShape::Digit5 => (L, u6!(5)),
//        GlyphShape::Digit6 => (L, u6!(6)),
//        GlyphShape::Digit7 => (L, u6!(7)),
//        GlyphShape::Digit8 => (L, u6!(0o10)),
//        GlyphShape::Digit9 => (L, u6!(0o11)),
//        GlyphShape::Underscore => (L, u6!(0o12)),
//        GlyphShape::Circle => (L, u6!(0o13)),
//        GlyphShape::A => (L, u6!(0o20)),
//        GlyphShape::B => (L, u6!(0o21)),
//        GlyphShape::C => (L, u6!(0o22)),
//        GlyphShape::D => (L, u6!(0o23)),
//        GlyphShape::E => (L, u6!(0o24)),
//        GlyphShape::F => (L, u6!(0o25)),
//        GlyphShape::G => (L, u6!(0o26)),
//        GlyphShape::H => (L, u6!(0o27)),
//        GlyphShape::I => (L, u6!(0o30)),
//        GlyphShape::J => (L, u6!(0o31)),
//        GlyphShape::K => (L, u6!(0o32)),
//        GlyphShape::L => (L, u6!(0o33)),
//        GlyphShape::M => (L, u6!(0o34)),
//        GlyphShape::N => (L, u6!(0o35)),
//        GlyphShape::O => (L, u6!(0o36)),
//        GlyphShape::P => (L, u6!(0o37)),
//        GlyphShape::Q => (L, u6!(0o40)),
//        GlyphShape::R => (L, u6!(0o41)),
//        GlyphShape::S => (L, u6!(0o42)),
//        GlyphShape::T => (L, u6!(0o43)),
//        GlyphShape::U => (L, u6!(0o44)),
//        GlyphShape::V => (L, u6!(0o45)),
//        GlyphShape::W => (L, u6!(0o46)),
//        GlyphShape::X => (L, u6!(0o47)),
//        GlyphShape::Y => (L, u6!(0o50)),
//        GlyphShape::Z => (L, u6!(0o51)),
//        GlyphShape::LeftParen => (L, u6!(0o52)),
//        GlyphShape::RightParen => (L, u6!(0o53)),
//        GlyphShape::Add => (L, u6!(0o54)),
//        GlyphShape::Minus => (L, u6!(0o55)),
//        GlyphShape::Comma => (L, u6!(0o56)),
//        GlyphShape::Dot => (L, u6!(0o57)),
//        GlyphShape::Tab => (L, u6!(0o61)),
//        GlyphShape::Backspace => (L, u6!(0o62)),
//        // 0o63 is COLOR BLACK
//        //
//        // 0o64 is SUPER
//        //
//        // 0o65 is NORMAL
//        //
//        // 0o66 is SUB
//        //
//        // 0o67 is COLOR RED
//        GlyphShape::Space => (L, u6!(0o70)),
//        // 0o71 is WORD EXAM
//        //
//        // 0o72 is LINE FEED DOWN
//        //
//        // 0o73 is LINE FEED UP
//        //
//        // 0o74 is LOWER CASE
//        //
//        // 0o75 is UPPER CASE
//        //
//        // 0o76 is STOP
//        //
//        // 0o77 is NULLIFY
//        GlyphShape::Hand => (U, u6!(0)),
//        GlyphShape::Sigma => (U, u6!(1)),
//        GlyphShape::Pipe => (U, u6!(2)),
//        GlyphShape::DoublePipe => (U, u6!(3)),
//        GlyphShape::Solidus => (U, u6!(4)),
//        GlyphShape::Times => (U, u6!(5)),
//        GlyphShape::Hash => (U, u6!(6)),
//        GlyphShape::Arrow => (U, u6!(7)),
//        GlyphShape::LessThan => (U, u6!(0o10)),
//        GlyphShape::GreaterThan => (U, u6!(0o11)),
//        GlyphShape::Overbar => (U, u6!(0o12)),
//        GlyphShape::Square => (U, u6!(0o13)),
//        // 0o14 is "READ IN"
//        //
//        // 0o15 is "BEGIN"
//        //
//        // 0o16 is "NO"
//        //
//        // 0o17 is "YES"
//        GlyphShape::n => (U, u6!(0o20)),
//        GlyphShape::SubsetOf => (U, u6!(0o21)),
//        GlyphShape::Or => (U, u6!(0o22)),
//        GlyphShape::q => (U, u6!(0o23)),
//        GlyphShape::Gamma => (U, u6!(0o24)),
//        GlyphShape::t => (U, u6!(0o25)),
//        GlyphShape::w => (U, u6!(0o26)),
//        GlyphShape::x => (U, u6!(0o27)),
//        GlyphShape::i => (U, u6!(0o30)),
//        GlyphShape::y => (U, u6!(0o31)),
//        GlyphShape::z => (U, u6!(0o32)),
//        GlyphShape::Query => (U, u6!(0o33)),
//        GlyphShape::Union => (U, u6!(0o34)),
//        GlyphShape::Intersection => (U, u6!(0o35)),
//        GlyphShape::j => (U, u6!(0o36)),
//        GlyphShape::k => (U, u6!(0o37)),
//        GlyphShape::Alpha => (U, u6!(0o40)),
//        GlyphShape::Delta => (U, u6!(0o41)),
//        GlyphShape::p => (U, u6!(0o42)),
//        GlyphShape::Epsilon => (U, u6!(0o43)),
//        GlyphShape::h => (U, u6!(0o44)),
//        GlyphShape::SupersetOf => (U, u6!(0o45)),
//        GlyphShape::Beta => (U, u6!(0o46)),
//        GlyphShape::And => (U, u6!(0o47)),
//        GlyphShape::Lambda => (U, u6!(0o50)),
//        GlyphShape::Tilde => (U, u6!(0o51)),
//        GlyphShape::LeftBrace => (U, u6!(0o52)),
//        GlyphShape::RightBrace => (U, u6!(0o53)),
//        GlyphShape::IdenticalTo => (U, u6!(0o54)), // @hamb@
//        GlyphShape::Equals => (U, u6!(0o55)),
//        GlyphShape::Apostrophe => (U, u6!(0o56)),
//        GlyphShape::Asterisk => (U, u6!(0o57)),
//        // Code points 0o60 to 0o77 are non-graphinc characters.
//    }
//}

/// Used to save typing to provide defaults in the definitions in
/// [`ALL_GLYPHS`].
const GDEF: Glyph = Glyph {
    shape: GlyphShape::Hand,
    name: "",
    normal: None,
    superscript: None,
    subscript: None,
    advance: true,
};

#[cfg(test)]
const ALL_GLYPH_SHAPES: &[GlyphShape] = &[
    GlyphShape::A,
    GlyphShape::Add,
    GlyphShape::Alpha,
    GlyphShape::And,
    GlyphShape::Apostrophe,
    GlyphShape::Arrow,
    GlyphShape::Asterisk,
    GlyphShape::B,
    GlyphShape::Backspace,
    GlyphShape::Beta,
    GlyphShape::C,
    GlyphShape::Circle,
    GlyphShape::Comma,
    GlyphShape::D,
    GlyphShape::Delta,
    GlyphShape::Digit0,
    GlyphShape::Digit1,
    GlyphShape::Digit2,
    GlyphShape::Digit3,
    GlyphShape::Digit4,
    GlyphShape::Digit5,
    GlyphShape::Digit6,
    GlyphShape::Digit7,
    GlyphShape::Digit8,
    GlyphShape::Digit9,
    GlyphShape::Dot,
    GlyphShape::DoublePipe,
    GlyphShape::E,
    GlyphShape::Epsilon,
    GlyphShape::Equals,
    GlyphShape::F,
    GlyphShape::G,
    GlyphShape::Gamma,
    GlyphShape::GreaterThan,
    GlyphShape::H,
    GlyphShape::Hand,
    GlyphShape::Hash,
    GlyphShape::I,
    GlyphShape::IdenticalTo,
    GlyphShape::Intersection,
    GlyphShape::J,
    GlyphShape::K,
    GlyphShape::L,
    GlyphShape::Lambda,
    GlyphShape::LeftBrace,
    GlyphShape::LeftParen,
    GlyphShape::LessThan,
    GlyphShape::M,
    GlyphShape::Minus,
    GlyphShape::N,
    GlyphShape::O,
    GlyphShape::Or,
    GlyphShape::Overbar,
    GlyphShape::P,
    GlyphShape::Pipe,
    GlyphShape::Q,
    GlyphShape::Query, // A question mark.
    GlyphShape::R,
    GlyphShape::RightBrace,
    GlyphShape::RightParen,
    GlyphShape::S,
    GlyphShape::Sigma,
    GlyphShape::Solidus,
    GlyphShape::Space,
    GlyphShape::Square,
    GlyphShape::SubsetOf,
    GlyphShape::SupersetOf,
    GlyphShape::T,
    GlyphShape::Tab,
    GlyphShape::Tilde,
    GlyphShape::Times,
    GlyphShape::U,
    GlyphShape::Underscore,
    GlyphShape::Union,
    GlyphShape::V,
    GlyphShape::W,
    GlyphShape::X,
    GlyphShape::Xor,
    GlyphShape::Y,
    GlyphShape::Z,
    GlyphShape::h,
    GlyphShape::i,
    GlyphShape::j,
    GlyphShape::k,
    GlyphShape::n,
    GlyphShape::p,
    GlyphShape::q,
    GlyphShape::t,
    GlyphShape::w,
    GlyphShape::x,
    GlyphShape::y,
    GlyphShape::z,
];

pub(crate) const fn glyph_from_shape(shape: GlyphShape) -> &'static Glyph {
    match shape {
        GlyphShape::Digit0 => &Glyph {
            shape: GlyphShape::Digit0,
            name: "0",
            normal: Some('0'),
            superscript: Some('⁰'),
            subscript: Some('₀'),
            ..GDEF
        },
        GlyphShape::Digit1 => &Glyph {
            shape: GlyphShape::Digit1,
            name: "1",
            normal: Some('1'),
            subscript: Some('₁'),
            superscript: Some('¹'),
            ..GDEF
        },
        GlyphShape::Digit2 => &Glyph {
            shape: GlyphShape::Digit2,
            name: "2",
            normal: Some('2'),
            subscript: Some('₂'),
            superscript: Some('²'),
            ..GDEF
        },
        GlyphShape::Digit3 => &Glyph {
            shape: GlyphShape::Digit3,
            name: "3",
            normal: Some('3'),
            subscript: Some('₃'),
            superscript: Some('³'),
            ..GDEF
        },
        GlyphShape::Digit4 => &Glyph {
            shape: GlyphShape::Digit4,
            name: "4",
            normal: Some('4'),
            subscript: Some('₄'),
            superscript: Some('⁴'),
            ..GDEF
        },
        GlyphShape::Digit5 => &Glyph {
            shape: GlyphShape::Digit5,
            name: "5",
            normal: Some('5'),
            subscript: Some('₅'),
            superscript: Some('⁵'),
            ..GDEF
        },
        GlyphShape::Digit6 => &Glyph {
            shape: GlyphShape::Digit6,
            name: "6",
            normal: Some('6'),
            subscript: Some('₆'),
            superscript: Some('⁶'),
            ..GDEF
        },
        GlyphShape::Digit7 => &Glyph {
            shape: GlyphShape::Digit7,
            name: "7",
            normal: Some('7'),
            subscript: Some('₇'),
            superscript: Some('⁷'),
            ..GDEF
        },
        GlyphShape::Digit8 => &Glyph {
            shape: GlyphShape::Digit8,
            name: "8",
            normal: Some('8'),
            subscript: Some('₈'),
            superscript: Some('⁸'),
            ..GDEF
        },
        GlyphShape::Digit9 => &Glyph {
            shape: GlyphShape::Digit9,
            name: "9",
            normal: Some('9'),
            subscript: Some('₉'),
            superscript: Some('⁹'),
            ..GDEF
        },
        GlyphShape::Underscore => &Glyph {
            shape: GlyphShape::Underscore,
            name: "underscore",
            // This character does not advance the carriage, so instead of
            // representing it with ASCII \x5F (underscore) we use a
            // combining low line.
            normal: Some('\u{0332}'), // U+0332, combining low line
            advance: false,
            ..GDEF
        },
        GlyphShape::Circle => &Glyph {
            shape: GlyphShape::Circle,
            name: "circle",
            // U+25CB, Unicode white circle, '○', advances the cursor
            // position, which the Lincoln Writer code (0o13) doesn't do.
            // So we use a combining character.
            normal: Some('\u{20DD}'), // U+20DD, combining enclosing circle
            advance: false,
            ..GDEF
        },
        // 0o14 is "READ IN"
        //
        // 0o15 is "BEGIN"
        //
        // 0o16 is "NO"
        //
        // 0o17 is "YES"
        GlyphShape::A => &Glyph {
            shape: GlyphShape::A,
            name: "A",
            normal: Some('A'),
            superscript: Some('ᴬ'),
            ..GDEF
        },
        GlyphShape::B => &Glyph {
            shape: GlyphShape::B,
            name: "B",
            normal: Some('B'),
            superscript: Some('ᴮ'),
            ..GDEF
        },
        GlyphShape::C => &Glyph {
            shape: GlyphShape::C,
            name: "C",
            normal: Some('C'),
            superscript: Some('ꟲ'), // U+A7F2 (we don't use U+1D9C, that's the lower-case C)
            ..GDEF
        },
        GlyphShape::D => &Glyph {
            shape: GlyphShape::D,
            name: "D",
            normal: Some('D'),
            superscript: Some('ᴰ'),
            ..GDEF
        },
        GlyphShape::E => &Glyph {
            shape: GlyphShape::E,
            name: "E",
            normal: Some('E'),
            superscript: Some('ᴱ'),
            ..GDEF
        },
        GlyphShape::F => &Glyph {
            shape: GlyphShape::F,
            name: "F",
            normal: Some('F'),
            superscript: Some('ꟳ'),
            ..GDEF
        },
        GlyphShape::G => &Glyph {
            shape: GlyphShape::G,
            name: "G",
            normal: Some('G'),
            superscript: Some('ᴳ'),
            ..GDEF
        },
        GlyphShape::H => &Glyph {
            shape: GlyphShape::H,
            name: "H",
            normal: Some('H'),
            superscript: Some('ᴴ'),
            ..GDEF
        },
        GlyphShape::I => &Glyph {
            shape: GlyphShape::I,
            name: "I",
            normal: Some('I'),
            superscript: Some('ᴵ'),
            ..GDEF
        },
        GlyphShape::J => &Glyph {
            shape: GlyphShape::J,
            name: "J",
            normal: Some('J'),
            superscript: Some('ᴶ'),
            ..GDEF
        },
        GlyphShape::K => &Glyph {
            shape: GlyphShape::K,
            name: "K",
            normal: Some('K'),
            superscript: Some('ᴷ'),
            ..GDEF
        },
        GlyphShape::L => &Glyph {
            shape: GlyphShape::L,
            name: "L",
            normal: Some('L'),
            superscript: Some('ᴸ'),
            ..GDEF
        },
        GlyphShape::M => &Glyph {
            shape: GlyphShape::M,
            name: "M",
            normal: Some('M'),
            superscript: Some('ᴹ'),
            ..GDEF
        },
        GlyphShape::N => &Glyph {
            shape: GlyphShape::N,
            name: "N",
            normal: Some('N'),
            superscript: Some('ᴺ'),
            ..GDEF
        },
        GlyphShape::O => &Glyph {
            shape: GlyphShape::O,
            name: "O",
            normal: Some('O'),
            superscript: Some('ᴼ'),
            ..GDEF
        },
        GlyphShape::P => &Glyph {
            shape: GlyphShape::P,
            name: "P",
            normal: Some('P'),
            superscript: Some('ᴾ'),
            ..GDEF
        },
        GlyphShape::Q => &Glyph {
            shape: GlyphShape::Q,
            name: "Q",
            normal: Some('Q'),
            superscript: Some('ꟴ'),
            ..GDEF
        },
        GlyphShape::R => &Glyph {
            shape: GlyphShape::R,
            name: "R",
            normal: Some('R'),
            superscript: Some('ᴿ'),
            ..GDEF
        },
        GlyphShape::S => &Glyph {
            shape: GlyphShape::S,
            name: "S",
            normal: Some('S'),
            // There is no Unicode superscript 'S', U+2E2 is a superscript 's'.
            superscript: None,
            ..GDEF
        },
        GlyphShape::T => &Glyph {
            shape: GlyphShape::T,
            name: "T",
            normal: Some('T'),
            superscript: Some('ᵀ'),
            ..GDEF
        },
        GlyphShape::U => &Glyph {
            shape: GlyphShape::U,
            name: "U",
            normal: Some('U'),
            superscript: Some('ᵁ'),
            ..GDEF
        },
        GlyphShape::V => &Glyph {
            shape: GlyphShape::V,
            name: "V",
            normal: Some('V'),
            superscript: Some('ⱽ'),
            ..GDEF
        },
        GlyphShape::W => &Glyph {
            shape: GlyphShape::W,
            name: "W",
            normal: Some('W'),
            superscript: Some('ᵂ'),
            ..GDEF
        },
        GlyphShape::X => &Glyph {
            shape: GlyphShape::X,
            name: "X",
            normal: Some('X'),
            // There is no superscript X in Unicode.
            ..GDEF
        },
        GlyphShape::Y => &Glyph {
            shape: GlyphShape::Y,
            name: "Y",
            normal: Some('Y'),
            // There is no superscript Y in Unicode.
            ..GDEF
        },
        GlyphShape::Z => &Glyph {
            shape: GlyphShape::Z,
            name: "Z",
            normal: Some('Z'),
            // There is no superscript Z in Unicode.
            ..GDEF
        },
        GlyphShape::LeftParen => &Glyph {
            shape: GlyphShape::LeftParen,
            name: "lparen",
            normal: Some('('),
            subscript: Some('₍'),
            ..GDEF
        },
        GlyphShape::RightParen => &Glyph {
            shape: GlyphShape::RightParen,
            name: "rparen",
            normal: Some(')'),
            subscript: Some('₎'),
            ..GDEF
        },
        GlyphShape::Add => &Glyph {
            shape: GlyphShape::Add,
            name: "add", // following sub.py
            normal: Some('+'),
            superscript: Some('⁺'),
            subscript: Some('₊'),
            ..GDEF
        },
        GlyphShape::Minus => &Glyph {
            shape: GlyphShape::Minus,
            name: "minus", // following sub.py
            normal: Some('-'),
            superscript: Some('⁻'),
            subscript: Some('₋'),
            ..GDEF
        },
        GlyphShape::Comma => &Glyph {
            shape: GlyphShape::Comma,
            name: "comma",
            normal: Some(','),
            ..GDEF
        },
        GlyphShape::Dot => &Glyph {
            shape: GlyphShape::Dot,
            name: "dot",
            // This is a centre dot, not a period.  We use a centre dot so
            // that it's not confused with a subscript dot.
            normal: Some('\u{00B7}'), // ·

            // Using an ASCII full stop / period (".") would be too
            // confusing for the user, who (when preparing source code
            // input) might expect this to be interpreted as the
            // normal-script PERIOD.  So for subscript we instead use
            // U+2024, "One Dot Leader".
            subscript: Some('\u{2024}'), // "․" (not ASCII ".")
            superscript: None,
            ..GDEF
        },
        // CARRIAGE RETURN is missing.
        GlyphShape::Tab => &Glyph {
            shape: GlyphShape::Tab,
            name: "tab",
            normal: Some('\t'),
            ..GDEF
        },
        GlyphShape::Backspace => &Glyph {
            // backspace is used in some combining-character symexes.
            shape: GlyphShape::Backspace,
            name: "backspace",
            normal: None, // better to say @backspace@.
            ..GDEF
        },
        // 0o63 is COLOR BLACK
        //
        // 0o64 is SUPER
        //
        // 0o65 is NORMAL
        //
        // 0o66 is SUB
        //
        // 0o67 is COLOR RED
        GlyphShape::Space => &Glyph {
            shape: GlyphShape::Space,
            name: "space",
            normal: Some(' '),
            subscript: Some(' '),
            superscript: Some(' '),
            ..GDEF
        },
        // 0o71 is WORD EXAM
        //
        // 0o72 is LINE FEED DOWN
        //
        // 0o73 is LINE FEED UP
        //
        // 0o74 is LOWER CASE
        //
        // 0o75 is UPPER CASE
        //
        // 0o76 is STOP
        //
        // 0o77 is NULLIFY
        //
        //
        // Right-hand column of the character set table follows.
        GlyphShape::Hand => &Glyph {
            shape: GlyphShape::Hand,
            name: "hand",
            normal: Some('☛'), // U+261B
            ..GDEF
        },
        GlyphShape::Sigma => &Glyph {
            shape: GlyphShape::Sigma,
            name: "sigma",
            normal: Some('Σ'), // U+03A3
            ..GDEF
        },
        GlyphShape::Pipe => &Glyph {
            shape: GlyphShape::Pipe,
            name: "pipe",
            normal: Some('|'),
            ..GDEF
        },
        GlyphShape::DoublePipe => &Glyph {
            shape: GlyphShape::DoublePipe,
            name: "doublepipe",
            normal: Some('‖'),
            ..GDEF
        },
        GlyphShape::Solidus => &Glyph {
            shape: GlyphShape::Solidus,
            name: "solidus", // better known as "slash".
            normal: Some('/'),
            ..GDEF
        },
        GlyphShape::Times => &Glyph {
            shape: GlyphShape::Times,
            name: "times",
            normal: Some('×'),
            ..GDEF
        },
        GlyphShape::Hash => &Glyph {
            shape: GlyphShape::Hash,
            name: "hash",
            normal: Some('#'),
            ..GDEF
        },
        GlyphShape::Arrow => &Glyph {
            shape: GlyphShape::Arrow,
            // arr not arrow to follow Jurij's sub.py
            name: "arr",
            normal: Some('\u{2192}'), // →
            ..GDEF
        },
        GlyphShape::LessThan => &Glyph {
            shape: GlyphShape::LessThan,
            name: "lessthan",
            normal: Some('<'),
            ..GDEF
        },
        GlyphShape::GreaterThan => &Glyph {
            shape: GlyphShape::GreaterThan,
            name: "greaterthan",
            normal: Some('>'),
            ..GDEF
        },
        GlyphShape::Overbar => &Glyph {
            shape: GlyphShape::Overbar,
            name: "overbar",
            // This character does not advance the carriage, so we use a
            // combining character for it.
            normal: Some('\u{0305}'), // U+0305, combining overline
            superscript: None,
            subscript: None,
            advance: false,
        },
        GlyphShape::Square => &Glyph {
            shape: GlyphShape::Square,
            name: "square",
            // This character does not advance the carriage, so instead of
            // using a character like U+25A1 ('□'), we use a combining
            // character.
            normal: Some('\u{20DE}'), // U+20DE, combining enclosing square
            subscript: None,
            superscript: None,
            advance: false,
        },
        // 0o14 is "READ IN"
        //
        // 0o15 is "BEGIN"
        //
        // 0o16 is "NO"
        //
        // 0o17 is "YES"
        GlyphShape::n => &Glyph {
            shape: GlyphShape::n,
            name: "n",
            normal: Some('n'),
            superscript: Some('ⁿ'),
            subscript: Some('ₙ'), // U+2099
            ..GDEF
        },
        GlyphShape::SubsetOf => &Glyph {
            shape: GlyphShape::SubsetOf,
            name: "subsetof",
            normal: Some('\u{2282}'), // Subset of, ⊂
            ..GDEF
        },
        GlyphShape::Or => &Glyph {
            shape: GlyphShape::Or,
            name: "or",
            normal: Some('∨'), // U+2228
            ..GDEF
        },
        GlyphShape::q => &Glyph {
            shape: GlyphShape::q,
            name: "q",
            normal: Some('q'),
            superscript: None,
            // U+107A5 is a subscript q, but this is not widely supported,
            // so we don't use it.  Instead the user should use "@sub_q@".
            subscript: None,
            ..GDEF
        },
        GlyphShape::Gamma => &Glyph {
            shape: GlyphShape::Gamma,
            name: "gamma",
            normal: Some('γ'), // U+03B3, Greek small letter gamma
            superscript: Some('ᵞ'),
            subscript: Some('ᵧ'),
            ..GDEF
        },
        GlyphShape::t => &Glyph {
            shape: GlyphShape::t,
            name: "t",
            normal: Some('t'),
            superscript: Some('ᵗ'), // U+1D57
            subscript: Some('ₜ'),   // U+209C
            ..GDEF
        },
        GlyphShape::w => &Glyph {
            shape: GlyphShape::w,
            name: "w",
            normal: Some('w'),
            superscript: Some('ʷ'),
            subscript: None,
            ..GDEF
        },
        GlyphShape::x => &Glyph {
            shape: GlyphShape::x,
            name: "x",
            normal: Some('x'),
            superscript: Some('ˣ'),
            subscript: Some('ₓ'), // U+2093
            ..GDEF
        },
        GlyphShape::i => &Glyph {
            shape: GlyphShape::i,
            name: "i",
            normal: Some('i'),
            superscript: Some('ⁱ'),
            subscript: Some('ᵢ'),
            ..GDEF
        },
        GlyphShape::y => &Glyph {
            shape: GlyphShape::y,
            name: "y",
            normal: Some('y'),
            superscript: Some('ʸ'),
            subscript: None,
            ..GDEF
        },
        GlyphShape::z => &Glyph {
            shape: GlyphShape::z,
            name: "z",
            normal: Some('z'),
            subscript: None,
            superscript: Some('ᶻ'),
            ..GDEF
        },
        GlyphShape::Query => &Glyph {
            shape: GlyphShape::Query, // A question mark.
            name: "?",
            normal: Some('?'),
            superscript: Some('ˀ'), // dot is missing but it's the best we can do.
            // U+FE56, "Small Question Mark" is not really a subscript
            // character, but let's try it out.
            subscript: Some('﹖'),
            ..GDEF
        },
        GlyphShape::Union => &Glyph {
            shape: GlyphShape::Union,
            name: "union",
            normal: Some('∪'),
            superscript: None,
            subscript: None,
            ..GDEF
        },
        GlyphShape::Intersection => &Glyph {
            shape: GlyphShape::Intersection,
            name: "intersection",
            normal: Some('\u{2229}'),
            subscript: None,
            superscript: None,
            ..GDEF
        },
        GlyphShape::j => &Glyph {
            shape: GlyphShape::j,
            name: "j",
            normal: Some('j'),
            superscript: Some('ʲ'), // U+02B2
            subscript: Some('ⱼ'),   // U+2C7C
            ..GDEF
        },
        GlyphShape::k => &Glyph {
            shape: GlyphShape::k,
            name: "k",
            normal: Some('k'),
            superscript: Some('ᵏ'),
            subscript: Some('ₖ'), // U+2096
            ..GDEF
        },
        GlyphShape::Alpha => &Glyph {
            shape: GlyphShape::Alpha,
            name: "alpha",
            normal: Some('α'), // U+03B1, alpha
            // this is actually a Latin superscript alpha, but it will normally look the same.
            superscript: Some('ᵅ'),
            subscript: None,
            ..GDEF
        },
        GlyphShape::Delta => &Glyph {
            shape: GlyphShape::Delta,
            name: "delta",
            normal: Some('Δ'), // U+0395, capital delta
            ..GDEF
        },
        GlyphShape::p => &Glyph {
            shape: GlyphShape::p,
            name: "p",
            normal: Some('p'),
            superscript: Some('ᵖ'),
            subscript: Some('ₚ'), // U+209A
            ..GDEF
        },
        GlyphShape::Epsilon => &Glyph {
            shape: GlyphShape::Epsilon,
            name: "eps",
            normal: Some('ε'),      // U+03B5, Epsilon (not ∈, Element of)
            superscript: Some('ᵋ'), // U+1D4B
            subscript: None,
            ..GDEF
        },
        GlyphShape::h => &Glyph {
            shape: GlyphShape::h,
            name: "h",
            normal: Some('h'),
            superscript: Some('ʰ'),
            subscript: Some('ₕ'),
            ..GDEF
        },
        GlyphShape::SupersetOf => &Glyph {
            shape: GlyphShape::SupersetOf,
            name: "sup",       // name aligns with Jurij's sub.py
            normal: Some('⊃'), // U+2283, superset of
            superscript: None,
            subscript: None,
            ..GDEF
        },
        GlyphShape::Beta => &Glyph {
            shape: GlyphShape::Beta,
            name: "beta",
            normal: Some('β'),      // U+03B2, Greek beta symbol
            superscript: Some('ᵝ'), // U+1D5D
            subscript: Some('ᵦ'),   // U+1D66
            ..GDEF
        },
        GlyphShape::And => &Glyph {
            shape: GlyphShape::And,
            name: "and",
            normal: Some('∧'), // U+2227, Logical And
            superscript: None,
            subscript: None,
            ..GDEF
        },
        // M4 writes XOR as a compound circled logical-OR glyph.  U+22BB is
        // a readable Unicode and markup substitute for source input.
        GlyphShape::Xor => &Glyph {
            shape: GlyphShape::Xor,
            name: "xor",
            normal: Some('⊻'), // U+22BB, XOR
            superscript: None,
            subscript: None,
            ..GDEF
        },
        GlyphShape::Lambda => &Glyph {
            shape: GlyphShape::Lambda,
            name: "lambda",
            normal: Some('λ'), // U+3BB, Greek letter lambda
            superscript: None,
            subscript: None,
            ..GDEF
        },
        GlyphShape::Tilde => &Glyph {
            shape: GlyphShape::Tilde,
            name: "tilde",
            normal: Some('~'),
            ..GDEF
        },
        GlyphShape::LeftBrace => &Glyph {
            shape: GlyphShape::LeftBrace,
            name: "leftbrace",
            normal: Some('{'),
            ..GDEF
        },
        GlyphShape::RightBrace => &Glyph {
            shape: GlyphShape::RightBrace,
            name: "rightbrace",
            normal: Some('}'),
            ..GDEF
        },
        GlyphShape::IdenticalTo => &Glyph {
            shape: GlyphShape::IdenticalTo,
            name: "hamb",      // following Jurij's sub.py
            normal: Some('≡'), // U+2261, Identical to (Jurij used ☰, U+2630, Trigram For Heaven)
            ..GDEF
        },
        GlyphShape::Equals => &Glyph {
            shape: GlyphShape::Equals,
            name: "equals",
            normal: Some('='),
            subscript: Some('₌'),
            ..GDEF
        },
        GlyphShape::Apostrophe => &Glyph {
            shape: GlyphShape::Apostrophe,
            name: "apostrophe",
            normal: Some('\''),
            ..GDEF
        },
        GlyphShape::Asterisk => &Glyph {
            shape: GlyphShape::Asterisk,
            name: "asterisk",
            normal: Some('*'),
            subscript: None,
            superscript: None,
            ..GDEF
        },
        // Code points 0o60 to 0o77 are non-graphinc characters.
    }
}

#[test]
fn test_glyph_from_shape_succeeds_for_all_glyph_shapes() {
    for shape in ALL_GLYPH_SHAPES {
        let glyph = glyph_from_shape(*shape);
        assert_eq!(&glyph.shape, shape);
    }
}

/// Symbols understood by the M4 assembler (other than compound
/// symbols).
///
/// Information taken from the character set table from page 2 of
/// the documentation on the Lincoln Writer channels (65, 66).
/// TX-2 Users Handbook, July 1961.
const ALL_GLYPHS: &[Glyph] = &[
    Glyph {
        shape: GlyphShape::Digit0,
        name: "0",
        normal: Some('0'),
        superscript: Some('⁰'),
        subscript: Some('₀'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit1,
        name: "1",
        normal: Some('1'),
        subscript: Some('₁'),
        superscript: Some('¹'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit2,
        name: "2",
        normal: Some('2'),
        subscript: Some('₂'),
        superscript: Some('²'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit3,
        name: "3",
        normal: Some('3'),
        subscript: Some('₃'),
        superscript: Some('³'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit4,
        name: "4",
        normal: Some('4'),
        subscript: Some('₄'),
        superscript: Some('⁴'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit5,
        name: "5",
        normal: Some('5'),
        subscript: Some('₅'),
        superscript: Some('⁵'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit6,
        name: "6",
        normal: Some('6'),
        subscript: Some('₆'),
        superscript: Some('⁶'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit7,
        name: "7",
        normal: Some('7'),
        subscript: Some('₇'),
        superscript: Some('⁷'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit8,
        name: "8",
        normal: Some('8'),
        subscript: Some('₈'),
        superscript: Some('⁸'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Digit9,
        name: "9",
        normal: Some('9'),
        subscript: Some('₉'),
        superscript: Some('⁹'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Underscore,
        name: "underscore",
        // This character does not advance the carriage, so instead of
        // representing it with ASCII \x5F (underscore) we use a
        // combining low line.
        normal: Some('\u{0332}'), // U+0332, combining low line
        advance: false,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Circle,
        name: "circle",
        // U+25CB, Unicode white circle, '○', advances the cursor
        // position, which the Lincoln Writer code (0o13) doesn't do.
        // So we use a combining character.
        normal: Some('\u{20DD}'), // U+20DD, combining enclosing circle
        advance: false,
        ..GDEF
    },
    // 0o14 is "READ IN"
    //
    // 0o15 is "BEGIN"
    //
    // 0o16 is "NO"
    //
    // 0o17 is "YES"
    Glyph {
        shape: GlyphShape::A,
        name: "A",
        normal: Some('A'),
        superscript: Some('ᴬ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::B,
        name: "B",
        normal: Some('B'),
        superscript: Some('ᴮ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::C,
        name: "C",
        normal: Some('C'),
        superscript: Some('ꟲ'), // U+A7F2 (we don't use U+1D9C, that's the lower-case C)
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::D,
        name: "D",
        normal: Some('D'),
        superscript: Some('ᴰ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::E,
        name: "E",
        normal: Some('E'),
        superscript: Some('ᴱ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::F,
        name: "F",
        normal: Some('F'),
        superscript: Some('ꟳ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::G,
        name: "G",
        normal: Some('G'),
        superscript: Some('ᴳ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::H,
        name: "H",
        normal: Some('H'),
        superscript: Some('ᴴ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::I,
        name: "I",
        normal: Some('I'),
        superscript: Some('ᴵ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::J,
        name: "J",
        normal: Some('J'),
        superscript: Some('ᴶ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::K,
        name: "K",
        normal: Some('K'),
        superscript: Some('ᴷ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::L,
        name: "L",
        normal: Some('L'),
        superscript: Some('ᴸ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::M,
        name: "M",
        normal: Some('M'),
        superscript: Some('ᴹ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::N,
        name: "N",
        normal: Some('N'),
        superscript: Some('ᴺ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::O,
        name: "O",
        normal: Some('O'),
        superscript: Some('ᴼ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::P,
        name: "P",
        normal: Some('P'),
        superscript: Some('ᴾ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Q,
        name: "Q",
        normal: Some('Q'),
        superscript: Some('ꟴ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::R,
        name: "R",
        normal: Some('R'),
        superscript: Some('ᴿ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::S,
        name: "S",
        normal: Some('S'),
        // There is no Unicode superscript 'S', U+2E2 is a superscript 's'.
        superscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::T,
        name: "T",
        normal: Some('T'),
        superscript: Some('ᵀ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::U,
        name: "U",
        normal: Some('U'),
        superscript: Some('ᵁ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::V,
        name: "V",
        normal: Some('V'),
        superscript: Some('ⱽ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::W,
        name: "W",
        normal: Some('W'),
        superscript: Some('ᵂ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::X,
        name: "X",
        normal: Some('X'),
        // There is no superscript X in Unicode.
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Y,
        name: "Y",
        normal: Some('Y'),
        // There is no superscript Y in Unicode.
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Z,
        name: "Z",
        normal: Some('Z'),
        // There is no superscript Z in Unicode.
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::LeftParen,
        name: "lparen",
        normal: Some('('),
        subscript: Some('₍'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::RightParen,
        name: "rparen",
        normal: Some(')'),
        subscript: Some('₎'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Add,
        name: "add", // following sub.py
        normal: Some('+'),
        superscript: Some('⁺'),
        subscript: Some('₊'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Minus,
        name: "minus", // following sub.py
        normal: Some('-'),
        superscript: Some('⁻'),
        subscript: Some('₋'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Comma,
        name: "comma",
        normal: Some(','),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Dot,
        name: "dot",
        // This is a centre dot, not a period.  We use a centre dot so
        // that it's not confused with a subscript dot.
        normal: Some('\u{00B7}'), // ·

        // Using an ASCII full stop / period (".") would be too
        // confusing for the user, who (when preparing source code
        // input) might expect this to be interpreted as the
        // normal-script PERIOD.  So for subscript we instead use
        // U+2024, "One Dot Leader".
        subscript: Some('\u{2024}'), // "․" (not ASCII ".")
        superscript: None,
        ..GDEF
    },
    // CARRIAGE RETURN is missing.
    Glyph {
        shape: GlyphShape::Tab,
        name: "tab",
        normal: Some('\t'),
        ..GDEF
    },
    Glyph {
        // backspace is used in some combining-character symexes.
        shape: GlyphShape::Backspace,
        name: "backspace",
        normal: None, // better to say @backspace@.
        ..GDEF
    },
    // 0o63 is COLOR BLACK
    //
    // 0o64 is SUPER
    //
    // 0o65 is NORMAL
    //
    // 0o66 is SUB
    //
    // 0o67 is COLOR RED
    Glyph {
        shape: GlyphShape::Space,
        name: "space",
        normal: Some(' '),
        subscript: Some(' '),
        superscript: Some(' '),
        ..GDEF
    },
    // 0o71 is WORD EXAM
    //
    // 0o72 is LINE FEED DOWN
    //
    // 0o73 is LINE FEED UP
    //
    // 0o74 is LOWER CASE
    //
    // 0o75 is UPPER CASE
    //
    // 0o76 is STOP
    //
    // 0o77 is NULLIFY
    //
    //
    // Right-hand column of the character set table follows.
    Glyph {
        shape: GlyphShape::Hand,
        name: "hand",
        normal: Some('☛'), // U+261B
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Sigma,
        name: "sigma",
        normal: Some('Σ'), // U+03A3
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Pipe,
        name: "pipe",
        normal: Some('|'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::DoublePipe,
        name: "doublepipe",
        normal: Some('‖'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Solidus,
        name: "solidus", // better known as "slash".
        normal: Some('/'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Times,
        name: "times",
        normal: Some('×'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Hash,
        name: "hash",
        normal: Some('#'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Arrow,
        // arr not arrow to follow Jurij's sub.py
        name: "arr",
        normal: Some('\u{2192}'), // →
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::LessThan,
        name: "lessthan",
        normal: Some('<'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::GreaterThan,
        name: "greaterthan",
        normal: Some('>'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Overbar,
        name: "overbar",
        // This character does not advance the carriage, so we use a
        // combining character for it.
        normal: Some('\u{0305}'), // U+0305, combining overline
        superscript: None,
        subscript: None,
        advance: false,
    },
    Glyph {
        shape: GlyphShape::Square,
        name: "square",
        // This character does not advance the carriage, so instead of
        // using a character like U+25A1 ('□'), we use a combining
        // character.
        normal: Some('\u{20DE}'), // U+20DE, combining enclosing square
        subscript: None,
        superscript: None,
        advance: false,
    },
    // 0o14 is "READ IN"
    //
    // 0o15 is "BEGIN"
    //
    // 0o16 is "NO"
    //
    // 0o17 is "YES"
    Glyph {
        shape: GlyphShape::n,
        name: "n",
        normal: Some('n'),
        superscript: Some('ⁿ'),
        subscript: Some('ₙ'), // U+2099
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::SubsetOf,
        name: "subsetof",
        normal: Some('\u{2282}'), // Subset of, ⊂
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Or,
        name: "or",
        normal: Some('∨'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::q,
        name: "q",
        normal: Some('q'),
        superscript: None,
        // U+107A5 is a subscript q, but this is not widely supported,
        // so we don't use it.  Instead the user should use "@sub_q@".
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Gamma,
        name: "gamma",
        normal: Some('γ'), // U+03B3, Greek small letter gamma
        superscript: Some('ᵞ'),
        subscript: Some('ᵧ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::t,
        name: "t",
        normal: Some('t'),
        superscript: Some('ᵗ'), // U+1D57
        subscript: Some('ₜ'),   // U+209C
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::w,
        name: "w",
        normal: Some('w'),
        superscript: Some('ʷ'),
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::x,
        name: "x",
        normal: Some('x'),
        superscript: Some('ˣ'),
        subscript: Some('ₓ'), // U+2093
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::i,
        name: "i",
        normal: Some('i'),
        superscript: Some('ⁱ'),
        subscript: Some('ᵢ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::y,
        name: "y",
        normal: Some('y'),
        superscript: Some('ʸ'),
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::z,
        name: "z",
        normal: Some('z'),
        subscript: None,
        superscript: Some('ᶻ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Query, // A question mark.
        name: "?",
        normal: Some('?'),
        superscript: Some('ˀ'), // dot is missing but it's the best we can do.
        // U+FE56, "Small Question Mark" is not really a subscript
        // character, but let's try it out.
        subscript: Some('﹖'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Union,
        name: "union",
        normal: Some('∪'),
        superscript: None,
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Intersection,
        name: "intersection",
        normal: Some('\u{2229}'), // ∩
        subscript: None,
        superscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::j,
        name: "j",
        normal: Some('j'),
        superscript: Some('ʲ'), // U+02B2
        subscript: Some('ⱼ'),   // U+2C7C
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::k,
        name: "k",
        normal: Some('k'),
        superscript: Some('ᵏ'),
        subscript: Some('ₖ'), // U+2096
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Alpha,
        name: "alpha",
        normal: Some('α'), // U+03B1, alpha
        // this is actually a Latin superscript alpha, but it will normally look the same.
        superscript: Some('ᵅ'),
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Delta,
        name: "delta",
        normal: Some('Δ'), // U+0395, capital delta
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::p,
        name: "p",
        normal: Some('p'),
        superscript: Some('ᵖ'),
        subscript: Some('ₚ'), // U+209A
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Epsilon,
        name: "eps",
        normal: Some('ε'),      // U+03B5, Epsilon (not ∈, Element of)
        superscript: Some('ᵋ'), // U+1D4B
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::h,
        name: "h",
        normal: Some('h'),
        superscript: Some('ʰ'),
        subscript: Some('ₕ'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::SupersetOf,
        name: "sup",       // name aligns with Jurij's sub.py
        normal: Some('⊃'), // U+2283, superset of
        superscript: None,
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Beta,
        name: "beta",
        normal: Some('β'),      // U+03B2, Greek beta symbol
        superscript: Some('ᵝ'), // U+1D5D
        subscript: Some('ᵦ'),   // U+1D66
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::And,
        name: "and",
        normal: Some('∧'), // U+2227, Logical And
        superscript: None,
        subscript: None,
        ..GDEF
    },
    // M4 writes XOR as a compound circled logical-OR glyph.  U+22BB is
    // a readable Unicode and markup substitute for source input.
    Glyph {
        shape: GlyphShape::Xor,
        name: "xor",
        normal: Some('⊻'), // U+22BB, XOR
        superscript: None,
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Lambda,
        name: "lambda",
        normal: Some('λ'), // U+3BB, Greek letter lambda
        superscript: None,
        subscript: None,
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Tilde,
        name: "tilde",
        normal: Some('~'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::LeftBrace,
        name: "leftbrace",
        normal: Some('{'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::RightBrace,
        name: "rightbrace",
        normal: Some('}'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::IdenticalTo,
        name: "hamb",      // following Jurij's sub.py
        normal: Some('≡'), // U+2261, Identical to (Jurij used ☰, U+2630, Trigram For Heaven)
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Equals,
        name: "equals",
        normal: Some('='),
        subscript: Some('₌'),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Apostrophe,
        name: "apostrophe",
        normal: Some('\''),
        ..GDEF
    },
    Glyph {
        shape: GlyphShape::Asterisk,
        name: "asterisk",
        normal: Some('*'),
        subscript: None,
        superscript: None,
        ..GDEF
    },
    // Code points 0o60 to 0o77 are non-graphinc characters.
];

/// Maps Unicode characters onto [`Glyph`] instances describing them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct GlyphMapByChar {
    mapping: HashMap<char, Elevated<&'static Glyph>>,
}

/// Read-only shared instance of [`GlyphMapByChar`].
static GLYPH_MAP_BY_CHAR: OnceLock<GlyphMapByChar> = OnceLock::new();

impl Default for GlyphMapByChar {
    fn default() -> Self {
        let mut mapping = HashMap::new();
        for g in ALL_GLYPHS {
            for script in [Script::Sub, Script::Super, Script::Normal] {
                if g.normal == Some(' ') && script != Script::Normal {
                    // Note that the space character has the same
                    // representation in normal script, superscript
                    // and subscript.  We have a convention that space
                    // is always deemed to be in normal script.
                    continue;
                }
                if let Some(key) = g.get_char(script) {
                    let value = elevate(script, g);
                    if let Some(prev) = mapping.insert(key, value) {
                        panic!("duplicate glyph mapping for character '{key}': {g:?} and {prev:?}");
                    }
                }
            }
        }
        Self { mapping }
    }
}

impl GlyphMapByChar {
    fn get(&self, ch: char) -> Option<Elevated<&'static Glyph>> {
        self.mapping.get(&ch).copied()
    }
}

/// Return a reference to the shared instance of [`GlyphMapByChar`].
pub(crate) fn glyph_map() -> &'static GlyphMapByChar {
    GLYPH_MAP_BY_CHAR.get_or_init(GlyphMapByChar::default)
}

/// Additional mappings of Unicode input to prevent user confusion.
///
/// We use the centre dot ("·", U+00B7) as a decimal point, but also
/// accept "." U+002E, because the latter is likely to be a common
/// choice.
///
/// We also provide ":" as a synonym for "h" in setting the hold bit
/// in order to accept source code from earlier papers which used the
/// older convention, such as H. Philip Peterson's "[Some Examples of
/// TX-2
/// Programming](http://www.bitsavers.org/pdf/mit/tx-2/6M-5780_Some_Examples_of_TX-2_Programming_Jul1958.pdf)"
/// (Lincoln Lab memo 6M-5780, 23 July 1958).
fn canonicalise_char(ch: char) -> char {
    match ch {
        // We don't convert U+A7F2 (ꟲ) to U+1D9C because the former is
        // a majuscule (captial) letter and the latter is a minuscule
        // (lower-case) letter.
        '.' => '\u{00B7}', // . -> ·

        // The TX-2 character set doesn't include ':', but some of the
        // older sources use ':' to signal that the hold bit should be
        // set in an instruction.  In the Users Handbook (in 1961 at
        // least) this function is performed by 'h'.
        ':' => 'h',
        _ => ch,
    }
}

/// Convert a Unicode character into its `@...@` synonym.
pub(crate) fn name_from_glyph_char(mut ch: char) -> Option<&'static str> {
    // TODO: do we need both this and glyph_from_name?
    ch = canonicalise_char(ch);
    ALL_GLYPHS
        .iter()
        .find(|g| g.normal == Some(ch))
        .map(|g| g.name)
}

/// Convert a Unicode string into [`Elevated<&'static Glyph>`].
///
/// Return `None` if the name of the glyph is not recognised.
pub(crate) fn glyph_from_name(name: &str) -> Option<Elevated<&'static Glyph>> {
    let (script, glyph_base_name) = if let Some(suffix) = name.strip_prefix("sub_") {
        (Script::Sub, suffix)
    } else if let Some(suffix) = name.strip_prefix("sup_") {
        (Script::Super, suffix)
    } else {
        (Script::Normal, name)
    };
    ALL_GLYPHS
        .iter()
        .find(|g| g.name == glyph_base_name)
        .map(|g| elevate(script, g))
}

type GlyphWriterFunc = fn(&mut Formatter, &Glyph) -> fmt::Result;

fn glyph_writer_func(script: Script) -> GlyphWriterFunc {
    fn write_glyph_normal(f: &mut Formatter<'_>, g: &Glyph) -> fmt::Result {
        match g.normal {
            Some(ch) => f.write_char(ch),
            None => write!(f, "@{}@", g.name),
        }
    }

    fn write_glyph_sup(f: &mut Formatter<'_>, g: &Glyph) -> fmt::Result {
        match g.superscript {
            Some(ch) => f.write_char(ch),
            None => write!(f, "@sup_{}@", g.name),
        }
    }

    fn write_glyph_sub(f: &mut Formatter<'_>, g: &Glyph) -> fmt::Result {
        match g.subscript {
            Some(ch) => f.write_char(ch),
            None => write!(f, "@sub_{}@", g.name),
        }
    }

    match script {
        Script::Super => write_glyph_sup,
        Script::Normal => write_glyph_normal,
        Script::Sub => write_glyph_sub,
    }
}

impl Display for Elevated<GlyphShape> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let writer_fn = glyph_writer_func(self.script);
        let glyph: &Glyph = glyph_from_shape(self.inner);
        writer_fn(f, glyph)
    }
}

impl Display for Elevated<&[GlyphShape]> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let writer_fn = glyph_writer_func(self.script);
        for shape in self.inner {
            let glyph: &Glyph = glyph_from_shape(*shape);
            writer_fn(f, glyph)?;
        }
        Ok(())
    }
}

/// Return true if this character is allowed in a symex (symbol name).
///
/// Specified in Users Handbook section 6-2.3 item 6.
pub(crate) fn is_allowed_in_symex(g: GlyphShape) -> bool {
    match g {
        // Eeasier to understand if we don't re-order the match arms.
        #![allow(clippy::match_same_arms)]
        GlyphShape::Digit0 |
        GlyphShape::Digit1 |
        GlyphShape::Digit2 |
        GlyphShape::Digit3 |
        GlyphShape::Digit4 |
        GlyphShape::Digit5 |
        GlyphShape::Digit6 |
        GlyphShape::Digit7 |
        GlyphShape::Digit8 |
        GlyphShape::Digit9 |
        GlyphShape::A |
        GlyphShape::B |
        GlyphShape::C |
        GlyphShape::D |
        GlyphShape::E |
        GlyphShape::F |
        GlyphShape::G |
        GlyphShape::H |
        GlyphShape::I |
        GlyphShape::J |
        GlyphShape::K |
        GlyphShape::L |
        GlyphShape::M |
        GlyphShape::N |
        GlyphShape::O |
        GlyphShape::P |
        GlyphShape::Q |
        GlyphShape::R |
        GlyphShape::S |
        GlyphShape::T |
        GlyphShape::U |
        GlyphShape::V |
        GlyphShape::W |
        GlyphShape::X |
        GlyphShape::Y |
        GlyphShape::Z |
        GlyphShape::Alpha|
        GlyphShape::Beta |
        GlyphShape::Gamma |
        GlyphShape::Delta  |
        GlyphShape::Epsilon |
        GlyphShape::Lambda |
        // Note: h is not allowed.
        GlyphShape::i |
        GlyphShape::j |
        GlyphShape::k |
        GlyphShape::n |
        GlyphShape::p |
        GlyphShape::q |
        GlyphShape::t |
        GlyphShape::w |
        GlyphShape::x |
        GlyphShape::y |
        GlyphShape::z |
        GlyphShape::Dot |
        GlyphShape::Apostrophe |
        GlyphShape::Underscore |
        GlyphShape::Overbar |
        GlyphShape::Square |
        GlyphShape::Circle => true,
        GlyphShape::Space => {
            // Space bar is allowed in a symex, per section 6-2.3.
            // But that doesn't necessarily mean that other space
            // characters are.  However, we treat space and tab the
            // same, and don't include them in the symex syllable
            // token (instead we join symex syllables together in the
            // parser).
            true
        }
        // Backspaces are allowed as part of compound characters.
        // These are allowed to be part of symexes, as described in
        // section 6-2.3 of the TX-2 User's Handbook.
        GlyphShape::Backspace => true,
        _ => false,
    }
}
