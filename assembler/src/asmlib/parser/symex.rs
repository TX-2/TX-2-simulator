//! Helper functions for parsing symex names.
//!
//! See section 6-2.3 "RULES FOR SYMEX FORMATION".
//!
use base::charset::Script;
use chumsky::Parser;
use chumsky::input::ValueInput;
use chumsky::prelude::*;

use super::super::lexer::{DOT_STR, TokenValue};
use super::super::span::Span;
use super::super::{
    glyph::{Elevated, GlyphShape, elevate},
    symbol::SymbolName,
};
use super::helpers::{self};
use super::{ExtraWithoutContext, Tok, opcode_code};

/// Decide whether the passed in identifier is a reserved identifier
/// (i.e. an AE element name or an opcode name).
fn is_reserved_identifier(name: &SymbolName) -> bool {
    let canonical = name.canonical();
    helpers::is_arithmetic_element_register_name(canonical) || opcode_code(canonical).is_some()
}

pub(super) fn digits_as_symex<'a, I>(
    script_required: Script,
) -> impl Parser<'a, I, (Vec<GlyphShape>, Option<GlyphShape>), ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    select! {
        Tok(Elevated {
            inner: TokenValue::Digits(literal),
            script,
        }) if script == script_required => literal,
    }
    .map(|literal| {
        let maybe_dot: Option<GlyphShape> = if literal.has_trailing_dot() {
            Some(GlyphShape::Dot)
        } else {
            None
        };
        (literal.take_glyphs(), maybe_dot)
    })
}

fn append_possible_dot_glyph(
    mut prefix: Vec<GlyphShape>,
    maybe_dot: Option<GlyphShape>,
) -> Vec<GlyphShape> {
    if maybe_dot == Some(GlyphShape::Dot) {
        prefix.push(GlyphShape::Dot);
        prefix
    } else {
        assert_eq!(maybe_dot, None);
        prefix
    }
}

fn one_dot<'a, I>(
    script_required: Script,
) -> impl Parser<'a, I, GlyphShape, ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    just(Tok(elevate(script_required, TokenValue::Dot)))
        .to(GlyphShape::Dot)
        .labelled(DOT_STR)
}

fn maybe_dot<'a, I>(
    script_required: Script,
) -> impl Parser<'a, I, Option<GlyphShape>, ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    one_dot(script_required).or_not()
}

fn digits_as_symex_with_optional_dot<'a, I>(
    script_required: Script,
) -> impl Parser<'a, I, Vec<GlyphShape>, ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    let mapper = move |(digits, possible_dot): (Vec<GlyphShape>, Option<GlyphShape>)| {
        append_possible_dot_glyph(digits, possible_dot)
    };
    digits_as_symex(script_required).map(mapper)
}

pub(super) fn symex_syllable<'a, I>(
    script_required: Script,
) -> impl Parser<'a, I, SymbolName, ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    // The dot is a macro terminator.  So eventually we will need to
    // distinguish two meanings of "X@dot@".  The first being a symex
    // named "X@dot@" and the second being a reference to a macro
    // called X with the dot as its terminator.
    let without_dot = select! {
        Tok(Elevated {
            inner: TokenValue::SymexSyllable(name),
            script,
        }) if script == script_required => name,
    };

    choice((
        without_dot
            .then(maybe_dot(script_required))
            .map(move |(prefix, maybe_dot)| append_possible_dot_glyph(prefix, maybe_dot)),
        digits_as_symex_with_optional_dot(script_required),
        one_dot(script_required).map(|the_dot| vec![the_dot]),
    ))
    .map(|glyphs: Vec<GlyphShape>| SymbolName::from_glyph_sequence(glyphs))
    .labelled("symex syllable")
}

fn parse_symex_non_reserved_syllable<'a, I>(
    script_required: Script,
) -> impl Parser<'a, I, SymbolName, ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = SimpleSpan> + ValueInput<'a>,
{
    symex_syllable(script_required).try_map(move |syllable: SymbolName, span: Span| {
        if is_reserved_identifier(&syllable) {
            Err(Rich::custom(
                span,
                format!("'{syllable}' is a reserved identifier"),
            ))
        } else {
            Ok(syllable)
        }
    })
}

/// Distinguishes a single-syllable from a multi-syllable symex.
#[derive(Debug, Eq, PartialEq, Copy, Clone)]
pub(super) enum SymexSyllableRule {
    /// A single syllable symex (and so this includes reserved
    /// identifiers such as "A", "B", "ADD", "TLY").
    OneOnly,
    /// A multi syllable symex (which might include a reserved
    /// identifier, but not as the first syllable).
    Multiple,
}

pub(super) fn parse_multi_syllable_symex<'a: 'b, 'b, I>(
    rule: SymexSyllableRule,
    script_required: Script,
) -> Boxed<'a, 'b, I, SymbolName, ExtraWithoutContext<'a>>
where
    I: Input<'a, Token = Tok, Span = SimpleSpan> + ValueInput<'a>,
{
    // Pass by value here is harmless and simplifies the foldl below.
    #[allow(clippy::needless_pass_by_value)]
    fn concat_symbol_names(mut s: SymbolName, mut next: SymbolName) -> SymbolName {
        s.append(&mut next);
        s
    }

    match rule {
        SymexSyllableRule::OneOnly => symex_syllable(script_required)
            .labelled("single-syllable symex")
            .boxed(),
        SymexSyllableRule::Multiple => parse_symex_non_reserved_syllable(script_required)
            .foldl(
                symex_syllable(script_required).repeated(),
                concat_symbol_names,
            )
            .labelled("multi-syllable symex")
            .boxed(),
    }
}

/// Parse a symex having the specified script, according to `rule`.
///
/// If the input doesn't have the expected script, the parser fails.
pub(super) fn parse_symex<'a, I>(
    rule: SymexSyllableRule,
    script_required: Script,
) -> impl Parser<'a, I, SymbolName, ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    // We do not check the validity of the symex name here, as it
    // should not make a difference to how we parse the input (just on
    // whether the input it actually valid).
    choice((
        parse_multi_syllable_symex(rule, script_required),
        parse_symex_reserved_syllable(script_required),
    ))
    .labelled("symbol name")
}

pub(super) fn parse_symex_reserved_syllable<'a, I>(
    script_required: Script,
) -> impl Parser<'a, I, SymbolName, ExtraWithoutContext<'a>> + Clone
where
    I: Input<'a, Token = Tok, Span = SimpleSpan> + ValueInput<'a>,
{
    symex_syllable(script_required)
        .try_map(move |syllable, span| {
            if is_reserved_identifier(&syllable) {
                Ok(syllable)
            } else {
                Err(Rich::custom(span, "expected reserved syllable".to_string()))
            }
        })
        .labelled("reserved symex")
}
