use base::prelude::*;
use base::u36;
use std::fmt::Debug;
#[cfg(test)]
use std::ops::Range;

use chumsky::Parser;

#[cfg(test)]
use super::super::ast::InstructionSequence;
use super::super::ast::{
    Atom, HoldBit, InstructionFragment, LiteralValue, Origin, TaggedProgramInstruction,
};
use super::super::{
    eval::ScopeIdentifier,
    eval::{Evaluate, EvaluationContext, HereValue, make_empty_rc_block_for_test},
    manuscript::{ManuscriptBlock, ManuscriptMetaCommand, SourceFile},
    memorymap::MemoryMap,
    parser::symex::{parse_multi_syllable_symex, parse_symex},
    state::NumeralMode,
    symbol::SymbolName,
    symtab::{ExplicitSymbolTable, ImplicitSymbolTable, IndexRegisterAssigner},
};
use super::*;

#[cfg(test)]
use super::Span;

type ParseErrors<'a> = Vec<Rich<'a, Tok>>;

#[cfg(test)]
pub(super) fn notags() -> Vec<Tag> {
    Vec::new()
}

#[cfg(test)]
pub(crate) fn parse_with<'a, O, P, F>(
    input: &'a str,
    parser: P,
    state_setup: F,
) -> Result<O, ParseErrors<'a>>
where
    P: Parser<'a, super::Mi, O, ExtraWithoutContext<'a>>,
    O: Debug,
    F: FnMut(&mut State),
{
    let mut state = State::with_setup(input, state_setup);
    let (output, errors) = tokenize_and_parse_with(input, 0, &mut state, parser);
    if errors.is_empty() {
        Ok(output.expect("a successful parse should return an output"))
    } else {
        Err(errors)
    }
}

#[cfg(test)]
pub(crate) fn parse_successfully_with<'a, O, P, F>(input: &'a str, parser: P, state_setup: F) -> O
where
    P: Parser<'a, super::Mi, O, ExtraWithoutContext<'a>>,
    O: Debug,
    F: FnMut(&mut State),
{
    dbg!(&input);

    match parse_with(input, parser, state_setup) {
        Ok(out) => out,
        Err(errors) => {
            panic!(
                "{} unexpected parse errors for input '{input}': {:?}",
                errors.len(),
                errors.as_slice()
            );
        }
    }
}

#[cfg(test)]
pub(crate) fn parse_source_file_successfully(input: &str) -> SourceFile {
    match parse_source_file(input) {
        (None, errors) => {
            panic!("parse_source_file_successfully: parsing failed: {errors:?}");
        }
        (Some(sf), errors) => {
            assert_eq!(errors, vec![]);
            sf
        }
    }
}

#[cfg(test)]
pub(super) fn no_state_setup(_: &mut State) {}

#[cfg(test)]
fn set_decimal_mode(state: &mut State) {
    state.numeral_mode.set_numeral_mode(NumeralMode::Decimal);
}

#[cfg(test)]
pub(super) fn span(range: Range<usize>) -> Span {
    Span::from(range)
}

#[test]
fn test_normal_literal_oct_defaultmode() {
    // No trailing dot on a number indicates octal base (unless there
    // was a previous ☛☛DECIMAL).
    assert_eq!(
        parse_successfully_with("402", literal(Script::Normal), no_state_setup),
        LiteralValue::from((span(0..3), Script::Normal, u36!(0o402),))
    );
}

#[test]
fn test_normal_literal_oct_decmode() {
    // Simulate a previous ☛☛DECIMAL, so that the trailing dot selects octal.
    assert_eq!(
        parse_successfully_with("402@dot@", literal(Script::Normal), set_decimal_mode),
        LiteralValue::from((
            span(0..8),
            Script::Normal,
            Unsigned36Bit::from(0o402_u32), // note: octal
        ))
    );
}

#[test]
fn test_normal_literal_dec_defaultmode() {
    // A trailing dot on a number indicates decimal base (unless there
    // was a previous ☛☛DECIMAL).
    assert_eq!(
        parse_successfully_with("402·", literal(Script::Normal), no_state_setup),
        LiteralValue::from((span(0..5), Script::Normal, Unsigned36Bit::from(402_u32),))
    );
    assert_eq!(
        parse_successfully_with("402@dot@", literal(Script::Normal), no_state_setup),
        LiteralValue::from((span(0..8), Script::Normal, Unsigned36Bit::from(402_u32),))
    );
}

#[test]
fn test_normal_literald_ec_decmode() {
    assert_eq!(
        // Decimal is the default if there was a previous ☛☛DECIMAL
        parse_successfully_with("402", literal(Script::Normal), set_decimal_mode),
        LiteralValue::from((span(0..3), Script::Normal, Unsigned36Bit::from(402_u32),))
    );
}

#[test]
fn test_superscript_literal_oct() {
    // No trailing dot on a number indicates octal base (unless there
    // was a previous ☛☛DECIMAL).
    assert_eq!(
        parse_successfully_with("³⁶", literal(Script::Super), no_state_setup),
        LiteralValue::from((span(0..5), Script::Super, Unsigned36Bit::from(0o36_u32),))
    );
}

#[test]
fn test_superscript_unary_plus_expression() {
    // A leading + isn't part of the literal.  That is, +36 is a valid
    // arithmetic expression, but not a literal.
    let input = "\u{207A}³⁶";
    dbg!(input.len());
    assert_eq!(
        // U+207A: superscript plus
        parse_superscript_arithmetic_expression(input),
        Ok(ArithmeticExpression::from(SignedAtom {
            span: span(0..8),
            negated: false,
            magnitude: Atom::from(LiteralValue::from((
                span(3..8),
                Script::Super,
                Unsigned36Bit::from(0o36_u32)
            )))
        }))
    );
}

#[test]
fn test_superscript_literal_dec_defaultmode() {
    // A trailing dot on a number indicates decimal base (unless there
    // was a previous ☛☛DECIMAL).
    assert_eq!(
        parse_successfully_with("³⁶@sup_dot@", literal(Script::Super), no_state_setup),
        LiteralValue::from((
            span(0..14),
            Script::Super,
            Unsigned36Bit::from(36_u32), // decimal
        ))
    );
}

#[test]
fn test_superscript_literal_oct_defaultmode() {
    // No trailing dot on a number indicates octal base (unless there
    // was a previous ☛☛DECIMAL).
    assert_eq!(
        parse_successfully_with("³⁶", literal(Script::Super), no_state_setup),
        LiteralValue::from((
            span(0..5),
            Script::Super,
            Unsigned36Bit::from(0o36_u32), // octal
        ))
    );
}

#[test]
fn test_superscript_literal_dec_decmode() {
    // Simulate a previous ☛☛DECIMAL.
    assert_eq!(
        parse_successfully_with("³⁶", literal(Script::Super), set_decimal_mode),
        LiteralValue::from((
            span(0..5),
            Script::Super,
            Unsigned36Bit::from(36_u32), // decimal
        ))
    );
}

#[test]
fn test_subscript_literal_oct_defaultmode_nosign() {
    // No trailing dot on a number indicates octal base (unless there
    // was a previous ☛☛DECIMAL).
    assert_eq!(
        parse_successfully_with("₃₁", literal(Script::Sub), no_state_setup),
        LiteralValue::from((span(0..6), Script::Sub, Unsigned36Bit::from(0o31_u32),))
    );
}

#[test]
fn test_subscript_unary_plus() {
    assert_eq!(
        // This is actually not a valid literal (as they don't have a
        // leading sign), but it is a valid arithmetic expression.
        parse_subscript_arithmetic_expression("₊₁₃"),
        Ok(ArithmeticExpression::from(SignedAtom {
            span: span(0..9),
            negated: false,
            magnitude: Atom::from(LiteralValue::from((
                span(3..9),
                Script::Sub,
                Unsigned36Bit::from(0o13_u32)
            )))
        }))
    );
}

#[test]
fn test_subscript_literal_oct_decmode() {
    // Simulate a previous ☛☛DECIMAL, so that the trailing dot selects octal.
    assert_eq!(
        parse_successfully_with("₃₁@sub_dot@", literal(Script::Sub), set_decimal_mode),
        LiteralValue::from((span(0..15), Script::Sub, Unsigned36Bit::from(0o31_u32),))
    );
    assert_eq!(
        parse_successfully_with("₃₁․", literal(Script::Sub), set_decimal_mode),
        LiteralValue::from((span(0..9), Script::Sub, Unsigned36Bit::from(0o31_u32),))
    );
}

#[test]
fn test_subscript_literal_dec() {
    // A trailing dot on a number indicates decimal base (unless there
    // was a previous ☛☛DECIMAL).
    assert_eq!(
        parse_successfully_with("₃₁@sub_dot@", literal(Script::Sub), no_state_setup),
        LiteralValue::from((span(0..15), Script::Sub, Unsigned36Bit::from(31_u32),))
    );
}

#[cfg(test)]
fn parse_single_instruction_fragment(input: &str) -> InstructionFragment {
    let parser = grammar().instruction_fragment;
    parse_successfully_with(input, parser, no_state_setup)
}

#[cfg(test)]
fn parse_multiple_instruction_fragments(input: &str) -> Vec<InstructionFragment> {
    let parse_result = parse_untagged_program_instruction(input);
    parse_result
        .fragments
        .into_iter()
        .map(|comma_delimited_insn| comma_delimited_insn.fragment)
        .collect()
}

#[test]
fn test_assemble_octal_superscript_literal() {
    let input = "⁺³⁶"; // 36, superscript
    assert_eq!(input.len(), 8);
    assert_eq!(
        parse_superscript_arithmetic_expression(input),
        Ok(ArithmeticExpression::from(SignedAtom {
            span: span(0..8),
            negated: false,
            magnitude: Atom::from(LiteralValue::from((
                span(3..8),
                Script::Super,
                Unsigned36Bit::from(0o36_u32)
            )))
        }))
    );
}

#[test]
fn test_assemble_octal_subscript_literal_nosign() {
    let input = "₁₃"; // without sign
    assert_eq!(
        parse_subscript_arithmetic_expression(input),
        Ok(ArithmeticExpression::from(SignedAtom {
            span: span(0..6),
            negated: false,
            magnitude: Atom::from(LiteralValue::from((
                span(0..6),
                Script::Sub,
                Unsigned36Bit::from(0o13_u32)
            )))
        }))
    );

    assert_eq!(
        parse_single_instruction_fragment(input),
        InstructionFragment::from((span(0..6), Script::Sub, Unsigned36Bit::from(0o13_u32)))
    );
}

#[test]
fn test_assemble_octal_subscript_literal_plussign() {
    let input = "₊₁₃"; // with optional + sign
    assert_eq!(input.len(), 9);

    let expression_expected = ArithmeticExpression::from(SignedAtom {
        span: span(0..9),
        negated: false,
        magnitude: Atom::from(LiteralValue::from((
            span(3..9),
            Script::Sub,
            Unsigned36Bit::from(0o13_u32),
        ))),
    });

    // Parse it as an arithmetic expression
    assert_eq!(
        parse_subscript_arithmetic_expression(input),
        Ok(expression_expected.clone())
    );

    // Verify that it parses identically as part of a larger syntactic
    // unit.
    assert_eq!(
        parse_single_instruction_fragment(input),
        InstructionFragment::from(expression_expected),
    );
}

#[test]
fn test_program_instruction_fragments() {
    assert_eq!(
        parse_single_instruction_fragment("₃₁"),
        InstructionFragment::from((span(0..6), Script::Sub, Unsigned36Bit::from(0o31_u32),)),
    );
    assert_eq!(
        parse_single_instruction_fragment("⁶³"),
        InstructionFragment::Config(ConfigValue {
            already_superscript: true,
            expr: ArithmeticExpression::from(Atom::from((
                span(0..5),
                Script::Super,
                Unsigned36Bit::from(0o63_u32)
            )))
        }),
    );
    assert_eq!(
        parse_single_instruction_fragment("6510"),
        InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from((
            span(0..4),
            Script::Normal,
            Unsigned36Bit::from(0o6510_u32)
        ))))
    );
}

#[test]
fn test_assemble_octal_literal() {
    assert_eq!(
        parse_single_instruction_fragment(" 177777 "),
        InstructionFragment::from((
            span(1..7),
            Script::Normal,
            Unsigned36Bit::from(0o177_777_u32)
        )),
    );
}

#[test]
fn test_program_instruction() {
    assert_eq!(
        parse_multiple_instruction_fragments("⁶673₃₁"),
        vec![
            InstructionFragment::Config(ConfigValue {
                already_superscript: true,
                expr: ArithmeticExpression::from(SignedAtom::from(Atom::from((
                    span(0..3),
                    Script::Super,
                    u36!(0o6)
                ))))
            }),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(SignedAtom::from(
                Atom::from((span(3..6), Script::Normal, Unsigned36Bit::from(0o673_u32)))
            ))),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(SignedAtom::from(
                Atom::from((span(6..12), Script::Sub, Unsigned36Bit::from(0o31_u32)))
            ))),
        ]
    );
}

#[test]
fn test_program_instruction_negative_config_value() {
    assert_eq!(
        parse_multiple_instruction_fragments("⁻⁶673₃₁"),
        vec![
            InstructionFragment::Config(ConfigValue {
                already_superscript: true,
                expr: ArithmeticExpression::from(SignedAtom {
                    span: span(0..6),
                    negated: true,
                    magnitude: Atom::from((span(3..6), Script::Super, u36!(0o6)))
                })
            }),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(SignedAtom::from(
                Atom::from((span(6..9), Script::Normal, Unsigned36Bit::from(0o673_u32)))
            ))),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(SignedAtom::from(
                Atom::from((span(9..15), Script::Sub, Unsigned36Bit::from(0o31_u32)))
            ))),
        ]
    );
}

#[test]
fn test_parse_multi_syllable_symex() {
    struct Case(&'static str, &'static [&'static str]);

    const TEST_CASES: &[Case] = &[
        Case("Q", &["Q"]),
        Case("SOMENAME", &["SOMENAME"]),
        Case("SOME NAME", &["SOMENAME"]),
        // OK to use a reserved identifier if it is not the first
        // syllable in the symex.
        Case("TEST A", &["TESTA"]),
        // If there's no space after it, it's not reserved
        Case("ATEST", &["ATEST"]),
        // Otherwise, the reserved identifier is the whole of it.
        Case("B", &["B"]),
        // For reserved identifier, we don't join the first syllable
        // of the symex with one that follows (unlike for example the
        // "TEST A" case above).
        Case("B Z", &["B", "Z"]),
        // A symex can contain digits and can even start with one.
        Case("HOP2", &["HOP2"]),
        Case("HOP2IT", &["HOP2IT"]),
        Case("HOP 2", &["HOP2"]),
        Case("HOP 2@dot@", &["HOP2·"]),
        Case("HOP 2 IT", &["HOP2IT"]),
        Case("4REAL", &["4REAL"]),
        // Some lower case letters are supported
        Case("j2", &["j2"]),
        // Dot.  We don't use underscore because on the Lincoln Writer
        // this character does not advance the carriage.  IOW it
        // generates a combined symex.
        Case("@dot@x", &["\u{00B7}x"]),
        Case("q@dot@q", &["q\u{00B7}q"]),
        // Single quotes are allowed too
        Case("@dot@'X", &["\u{00B7}'X"]),
        Case("SCRATCH 'N' SNIFF", &["SCRATCH'N'SNIFF"]),
        Case(
            "SCRATCH @apostrophe@N@apostrophe@ SNIFF",
            &["SCRATCH'N'SNIFF"],
        ),
        Case("F '", &["F'"]),
    ];
    let zero_or_more_symexes = parse_symex(SymexSyllableRule::Multiple, Script::Normal)
        .repeated()
        .collect();
    for Case(input, expected) in TEST_CASES {
        let got: Vec<SymbolName> =
            parse_successfully_with(input, zero_or_more_symexes.clone(), no_state_setup);
        let got_canonicals: Vec<String> =
            got.into_iter().map(|symbol| symbol.to_string()).collect();
        let expected_canonicals: Vec<String> = expected.iter().map(ToString::to_string).collect();
        assert_eq!(got_canonicals, expected_canonicals);
    }
}

#[test]
fn test_symex_rejects_circled_compound_chars() {
    let parse_one_symex = parse_symex(SymexSyllableRule::Multiple, Script::Normal);
    let input = "@circle@@circle@@circle@Z";
    let result = parse_with(input, parse_one_symex, no_state_setup);
    match result {
        Ok(symbol) => {
            panic!("expected parse to fail, but it succeeded and returned {symbol:?}");
        }
        Err(errors) => match errors.as_slice() {
            [one] => {
                assert!(
                    one.to_string().contains("two or three characters only"),
                    "error message should state that the symbolic expression has the wrong number of characters: {one}"
                );
            }
            other => {
                panic!(
                    "expected parsing of {input} to fail with exactly one error but got {}:  {other:?}",
                    other.len()
                );
            }
        },
    }
}

#[test]
fn test_parse_single_multi_syllable_symex() {
    // Here we deliberately do not use .repeated().
    let parser = parse_multi_syllable_symex(SymexSyllableRule::Multiple, Script::Normal);

    let symex1 = parse_successfully_with("Q", &parser, no_state_setup);
    assert_eq!(symex1, SymbolName::from("Q"));

    let symex2 = parse_successfully_with("Q ** comment", &parser, no_state_setup);
    assert_eq!(symex2, SymbolName::from("Q"));
}

#[test]
fn test_parse_single_syllable_symex() {
    struct Case(&'static str, &'static [&'static str]);

    const TEST_CASES: &[Case] = &[
        Case("Q", &["Q"]),        // there's only one syllable anyway
        Case("A", &["A"]),        // there's only one syllable anyway
        Case("A A", &["A", "A"]), // special symexes are never joined anyway
        Case("Q Q", &["Q", "Q"]), // Use of OneOnly forces these syllables not to be joined.
    ];
    let zero_or_more_symexes = parse_symex(SymexSyllableRule::OneOnly, Script::Normal)
        .repeated()
        .collect();
    for Case(input, expected) in TEST_CASES {
        let got: Vec<SymbolName> =
            parse_successfully_with(input, zero_or_more_symexes.clone(), no_state_setup);
        let got_canonicals: Vec<String> =
            got.into_iter().map(|symbol| symbol.to_string()).collect();
        let expected_canonicals: Vec<String> = expected.iter().map(ToString::to_string).collect();
        assert_eq!(got_canonicals, expected_canonicals);
    }
}

#[test]
fn test_empty_manuscript() {
    assert_eq!(
        parse_source_file_successfully(""),
        SourceFile {
            blocks: Vec::new(),
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None,
        }
    );
}

#[test]
fn test_blank_lines_manuscript() {
    assert_eq!(
        parse_source_file_successfully("\n\n"),
        SourceFile {
            blocks: Default::default(),
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None,
        }
    );
}

#[test]
fn test_comments_only_manuscript() {
    assert_eq!(
        parse_source_file_successfully(concat!(
            "** THIS PROGRAM CONTAINS ONLY BLANK LINES\n",
            "\n",
            "** AND SOME LINES CONTAINING ONLY SPACES\n",
            "    \n",
            "    \n",
            "** AND SOME COMMENTS.\n",
            "    ** SOME COMMENTS ARE PRECEDED BY BLANKS\n",
        ),),
        SourceFile {
            blocks: Default::default(),
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None,
        }
    );
}

#[test]
fn test_manuscript_line_with_bare_literal() {
    let g = grammar();
    assert_eq!(
        parse_successfully_with("1", manuscript_line(&g), no_state_setup),
        ManuscriptLine::StatementOnly(TaggedProgramInstruction::single(
            notags(),
            HoldBit::Unspecified,
            span(0..1),
            span(0..1),
            InstructionFragment::from((span(0..1), Script::Normal, Unsigned36Bit::from(1_u32),))
        ))
    );
}

#[test]
fn test_manuscript_with_bare_literal() {
    assert_eq!(
        parse_source_file_successfully("1\n"),
        SourceFile {
            punch: None,
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        notags(),
                        HoldBit::Unspecified,
                        span(0..1),
                        span(0..1),
                        InstructionFragment::from((
                            span(0..1),
                            Script::Normal,
                            Unsigned36Bit::from(1_u32),
                        )),
                    )]
                }],
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
        }
    );
}

#[test]
fn test_terminated_manuscript_line_with_bare_literal() {
    let g = grammar();
    let expected_line = ManuscriptLine::StatementOnly(TaggedProgramInstruction::single(
        notags(),
        HoldBit::Unspecified,
        span(0..1),
        span(0..1),
        InstructionFragment::from((span(0..1), Script::Normal, Unsigned36Bit::from(1_u32))),
    ));

    assert_eq!(
        parse_successfully_with("1", manuscript_line(&g), no_state_setup),
        expected_line
    );
    assert_eq!(
        parse_successfully_with("1\n", terminated_manuscript_line(&g), no_state_setup),
        Some((span(0..1), expected_line))
    );
    assert_eq!(
        parse_successfully_with("\n", terminated_manuscript_line(&g), no_state_setup),
        None
    );
}

#[test]
fn test_manuscript_without_tag() {
    assert_eq!(
        parse_source_file_successfully("673 ** This is a comment\n71\n"),
        SourceFile {
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![
                        TaggedProgramInstruction::single(
                            notags(),
                            HoldBit::Unspecified,
                            span(0..3),
                            span(0..3),
                            InstructionFragment::from((
                                span(0..3),
                                Script::Normal,
                                Unsigned36Bit::from(0o673_u32),
                            )),
                        ),
                        TaggedProgramInstruction::single(
                            notags(),
                            HoldBit::Unspecified,
                            span(25..27),
                            span(25..27),
                            InstructionFragment::from((
                                span(25..27),
                                Script::Normal,
                                Unsigned36Bit::from(0o71_u32),
                            )),
                        ),
                    ]
                }]
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None,
        }
    );
}

/// Comments can appear both inside and outside RC-blocks (see TX-2
/// User Handbook section 6-2.8 "Special Symbols").
#[test]
fn test_comment_in_rc_block() {
    assert_eq!(
        parse_source_file_successfully("{1 ** ONE} ** EXTERNAL COMMENT\n",),
        SourceFile {
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        notags(),
                        HoldBit::Unspecified,
                        span(0..10),
                        span(0..10),
                        // The output is an RC-reference to a location containing the value 1.
                        InstructionFragment::from(ArithmeticExpression::from(Atom::RcRef(
                            span(0..10),
                            RegistersContaining::from_words(OneOrMore::new(
                                RegisterContaining::from(TaggedProgramInstruction {
                                    span: span(1..2),
                                    tags: notags(),
                                    instruction: UntaggedProgramInstruction::from(OneOrMore::new(
                                        CommaDelimitedFragment {
                                            leading_commas: None,
                                            holdbit: HoldBit::Unspecified,
                                            span: span(1..2),
                                            fragment: InstructionFragment::Arithmetic(
                                                ArithmeticExpression::from(Atom::from(
                                                    LiteralValue::from((
                                                        span(1..2),
                                                        Script::Normal,
                                                        Unsigned36Bit::ONE
                                                    ))
                                                ))
                                            ),
                                            trailing_commas: None,
                                        }
                                    ))
                                })
                            )),
                        )))
                    )]
                }]
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None,
        }
    );
}

#[test]
fn test_symbol_name_one_syllable() {
    assert_eq!(
        parse_successfully_with(
            "START4",
            named_symbol(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup
        ),
        SymbolName::from("START4")
    );
}

#[test]
fn test_symbol_name_two_syllables() {
    assert_eq!(
        parse_successfully_with(
            "TWO WORDS",
            named_symbol(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup
        ),
        SymbolName::from("TWOWORDS")
    );
}

#[test]
fn test_manuscript_with_single_syllable_tag() {
    assert_eq!(
        parse_source_file_successfully("START4 -> 205 ** comment here\n",),
        SourceFile {
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        vec![Tag {
                            name: SymbolName::from("START4"),
                            span: span(0..6),
                        }],
                        HoldBit::Unspecified,
                        span(0..13),
                        span(10..13),
                        InstructionFragment::from((
                            span(10..13),
                            Script::Normal,
                            Unsigned36Bit::from(0o205_u32),
                        )),
                    )]
                }]
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None
        }
    );
}

#[test]
fn test_manuscript_with_multiple_tags() {
    assert_eq!(
        parse_source_file_successfully("START4 -> START5 -> 205\n"),
        SourceFile {
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        vec![
                            Tag {
                                name: SymbolName::from("START4"),
                                span: span(0..6),
                            },
                            Tag {
                                name: SymbolName::from("START5"),
                                span: span(10..16),
                            },
                        ],
                        HoldBit::Unspecified,
                        span(0..23),
                        span(20..23),
                        InstructionFragment::from((
                            span(20..23),
                            Script::Normal,
                            Unsigned36Bit::from(0o205_u32),
                        )),
                    )]
                }]
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None
        }
    );
}

#[test]
fn test_manuscript_with_origin() {
    assert_eq!(
        parse_source_file_successfully("100 | 202 ** literal value\n",),
        SourceFile {
            punch: None,
            blocks: vec![ManuscriptBlock {
                origin: Some(Origin::Literal(span(0..5), Address::new(u18!(0o100)))),
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        notags(),
                        HoldBit::Unspecified,
                        span(6..9),
                        span(6..9),
                        InstructionFragment::from((
                            span(6..9),
                            Script::Normal,
                            Unsigned36Bit::from(0o202_u32),
                        ))
                    )]
                }]
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
        }
    );
}

#[cfg(test)]
fn parse_tagged_instruction(input: &str) -> TaggedProgramInstruction {
    parse_successfully_with(input, tagged_instruction(), no_state_setup)
}

#[cfg(test)]
fn parse_untagged_program_instruction(input: &str) -> UntaggedProgramInstruction {
    let stmt = parse_successfully_with(input, tagged_instruction(), no_state_setup);
    stmt.instruction
}

#[test]
fn test_arrow() {
    assert_eq!(
        parse_tagged_instruction("FOO->0"),
        TaggedProgramInstruction {
            span: span(0..6),
            tags: vec![Tag {
                name: SymbolName::from("FOO"),
                span: span(0..3),
            }],
            instruction: UntaggedProgramInstruction::from(OneOrMore::new(CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(5..6),
                fragment: InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
                    LiteralValue::from((span(5..6), Script::Normal, Unsigned36Bit::ZERO))
                ))),
                trailing_commas: None
            }))
        }
    );
    assert_eq!(
        parse_tagged_instruction("BAR  -> 1"),
        TaggedProgramInstruction {
            span: span(0..9),
            tags: vec![Tag {
                name: SymbolName::from("BAR"),
                span: span(0..3),
            }],
            instruction: UntaggedProgramInstruction::from(OneOrMore::new(CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(8..9),
                fragment: InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
                    LiteralValue::from((span(8..9), Script::Normal, u36!(1),))
                ))),
                trailing_commas: None
            }))
        }
    );
}

#[test]
fn test_multi_syllable_tag() {
    assert_eq!(
        parse_tagged_instruction("CODE HERE->205 "),
        TaggedProgramInstruction::single(
            vec![Tag {
                name: SymbolName::from("CODEHERE"),
                span: span(0..9),
            }],
            HoldBit::Unspecified,
            span(0..14),
            span(11..14),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
                LiteralValue::from((span(11..14), Script::Normal, u36!(0o205)))
            )))
        )
    );
}

#[test]
fn test_infix_minus_interpreted_as_subtraction() {
    let head = SignedAtom::from(Atom::from(LiteralValue::from((
        span(0..1),
        Script::Normal,
        u36!(4),
    ))));
    for (input, rhs_span) in [("4 - 2", 4..5), ("4-2", 2..3), ("4 -2", 3..4)] {
        let tail = vec![(
            Operator::Subtract,
            SignedAtom::from(Atom::from(LiteralValue::from((
                span(rhs_span),
                Script::Normal,
                u36!(2),
            )))),
        )];
        assert_eq!(
            parse_normal_arithmetic_expression(input),
            Ok(ArithmeticExpression::with_tail(head.clone(), tail)),
            "incorrect parse for '{input}'"
        );
    }
}

#[test]
fn test_manuscript_with_multi_syllable_tag() {
    assert_eq!(
        parse_source_file_successfully("CODE HERE->205 ** Also a comment\n",),
        SourceFile {
            punch: None,
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        vec![Tag {
                            name: SymbolName::from("CODEHERE"),
                            span: span(0..9),
                        }],
                        HoldBit::Unspecified,
                        span(0..14),
                        span(11..14),
                        InstructionFragment::from((
                            span(11..14),
                            Script::Normal,
                            Unsigned36Bit::from(0o205_u32),
                        ))
                    )]
                }]
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
        }
    );
}

pub(super) fn atom_to_fragment(atom: Atom) -> InstructionFragment {
    InstructionFragment::Arithmetic(ArithmeticExpression::from(atom))
}

#[test]
fn test_manuscript_line_with_real_arrow_tag() {
    const INPUT: &str = "HERE→207"; // real Unicode rightward arrow (U+2192).

    let g = grammar();
    assert_eq!(
        parse_successfully_with(INPUT, manuscript_line(&g), no_state_setup),
        ManuscriptLine::StatementOnly(TaggedProgramInstruction::single(
            vec![Tag {
                name: SymbolName::from("HERE"),
                span: span(0..4),
            }],
            HoldBit::Unspecified,
            span(0..10),
            span(7..10),
            atom_to_fragment(Atom::from((span(7..10), Script::Normal, u36!(0o207)))),
        ))
    );
}

#[test]
fn test_manuscript_with_real_arrow_tag() {
    const INPUT: &str = "HERE→207\n"; // real Unicode rightward arrow (U+2192).
    assert_eq!(
        parse_source_file_successfully(INPUT),
        SourceFile {
            punch: None,
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        vec![Tag {
                            name: SymbolName::from("HERE"),
                            span: span(0..4),
                        }],
                        HoldBit::Unspecified,
                        span(0..10),
                        span(7..10),
                        InstructionFragment::from((
                            span(7..10),
                            Script::Normal,
                            Unsigned36Bit::from(0o207_u32),
                        )),
                    )]
                }]
            }],
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
        }
    );
}

#[cfg(test)]
pub(super) fn assignment_of_literal(
    name: &str,
    assignment_span: Span,
    literal: LiteralValue,
) -> Equality {
    Equality {
        span: assignment_span,
        name: SymbolName::from(name),
        value: EqualityValue::from((
            literal.span(),
            UntaggedProgramInstruction::from(OneOrMore::new(CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: literal.span(),
                fragment: atom_to_fragment(Atom::from(literal)),
                trailing_commas: None,
            })),
        )),
    }
}

#[test]
fn test_assignment_literal() {
    const INPUTS: &[(&str, usize)] = &[
        ("FOO=2", 4),
        ("FOO =2", 5),
        ("F O O = 2", 8), // spaces are also allowed inside symexes.
    ];
    let assignment = grammar().assignment;
    for (input, begin) in INPUTS {
        dbg!(&input);
        dbg!(&begin);
        assert_eq!(
            parse_successfully_with(input, assignment.clone(), no_state_setup),
            assignment_of_literal(
                "FOO",
                span(0..(*begin + 1)),
                LiteralValue::from((span(*begin..(*begin + 1)), Script::Normal, u36!(2))),
            )
        );
    }
}

#[test]
fn test_assignment_superscript() {
    const INPUTS: &[(&str, usize, usize)] = &[
        // Unicode code point B2 is a superscript 2.
        ("ZOO=\u{00B2}", 4, 6),
        ("ZOO =\u{00B2}", 5, 7),
        ("Z O O = \u{00B2}", 8, 10), // spaces are also allowed inside symexes.
    ];
    for (input, val_begin, val_end) in INPUTS {
        dbg!(input);
        let val_span = span(*val_begin..*val_end);
        let assignment = grammar().assignment;
        assert_eq!(
            parse_successfully_with(input, assignment, no_state_setup),
            Equality {
                span: span(0..*val_end),
                name: SymbolName::from("ZOO"),
                value: EqualityValue::from((
                    val_span,
                    UntaggedProgramInstruction::from(OneOrMore::new(CommaDelimitedFragment {
                        leading_commas: None,
                        holdbit: HoldBit::Unspecified,
                        span: span(*val_begin..*val_end),
                        fragment: InstructionFragment::Config(ConfigValue {
                            already_superscript: true,
                            expr: ArithmeticExpression::from(Atom::from((
                                span(*val_begin..*val_end),
                                Script::Super,
                                u36!(0o2)
                            )))
                        }),
                        trailing_commas: None
                    }))
                ))
            }
        );
    }
}

#[test]
fn test_assignment_subscript() {
    const INPUTS: &[(&str, usize, usize)] = &[
        // Unicode code point 2083 is a subscript 3.
        ("FOO=\u{2083}", 4, 7),
        ("FOO =\u{2083}", 5, 8),
        ("F O O = \u{2083}", 8, 11), // spaces are also allowed inside symexes.
    ];
    let assignment = grammar().assignment;
    for (input, val_begin, val_end) in INPUTS {
        dbg!(&input);
        dbg!(&input.len());
        dbg!(input.char_indices().collect::<Vec<_>>());
        dbg!(&val_begin);
        dbg!(&val_end);
        assert_eq!(
            parse_successfully_with(input, assignment.clone(), no_state_setup),
            assignment_of_literal(
                "FOO",
                span(0..*val_end),
                LiteralValue::from((span(*val_begin..*val_end), Script::Sub, u36!(3))),
            ),
            "Incorrect parse of input {input:?}"
        );
    }
}

#[test]
fn test_assignment_lines() {
    assert_eq!(
        parse_source_file_successfully(concat!(
            "FOO=2\n",
            // The trailing space on the next line is there to ensure we don't
            // have a regression in end_of_line (which previously didn't permit
            // trailing spaces).
            "    BAR = 1 \n", // leading and trailing spaces are allowed.
            // we also want to make sure we can parse a comment
            // preceded by a space, and regular instructions
            // following an assignment.
            "6 ** WE PUT A NON-ASSIGNMENT HERE TO CHECK WE CAN PARSE REGULAR INSTRUCTIONS\n"
        ),),
        SourceFile {
            punch: None,
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        Vec::new(),
                        HoldBit::Unspecified,
                        span(19..20),
                        span(19..20),
                        atom_to_fragment(Atom::from(LiteralValue::from((
                            span(19..20),
                            Script::Normal,
                            u36!(6)
                        ))))
                    )]
                }]
            }],
            global_equalities: vec![
                assignment_of_literal(
                    "FOO",
                    span(0..5),
                    LiteralValue::from((span(4..5), Script::Normal, u36!(2))),
                ),
                assignment_of_literal(
                    "BAR",
                    span(10..17),
                    LiteralValue::from((span(16..17), Script::Normal, u36!(1))),
                )
            ],
            macros: Default::default(),
        }
    );
}

#[test]
fn test_assignment_origin() {
    const INPUT: &str = concat!("FOO=1000\n", "1000|4\n",);
    let tree = parse_source_file_successfully(INPUT);
    assert_eq!(
        tree,
        SourceFile {
            punch: None,
            blocks: vec![ManuscriptBlock {
                origin: Some(Origin::Literal(span(9..14), Address::new(u18!(0o1000)))),
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        Vec::new(),
                        HoldBit::Unspecified,
                        span(14..15),
                        span(14..15),
                        InstructionFragment::from((span(14..15), Script::Normal, u36!(4),))
                    )]
                }]
            }],
            global_equalities: vec![assignment_of_literal(
                "FOO",
                span(0..8),
                LiteralValue::from((span(4..8), Script::Normal, u36!(0o1000))),
            )],
            macros: Default::default(),
        }
    );
}

#[test]
fn test_symbolic_origin() {
    const INPUT: &str = "BEGIN|2\n";
    let tree = parse_source_file_successfully(INPUT);
    assert_eq!(
        tree,
        SourceFile {
            punch: None,
            blocks: vec![ManuscriptBlock {
                // One of the key things to check here is that the pipe
                // symbol is included in the origin's span.  We do
                // this in order to include the pipe symbol in the
                // output listing.
                origin: Some(Origin::Symbolic(span(0..6), SymbolName::from("BEGIN"))),
                sequences: vec![InstructionSequence {
                    local_symbols: None,
                    instructions: vec![TaggedProgramInstruction::single(
                        Vec::new(),
                        HoldBit::Unspecified,
                        span(6..7),
                        span(6..7),
                        InstructionFragment::from((span(6..7), Script::Normal, u36!(2),))
                    )]
                }]
            }],
            global_equalities: Default::default(),
            macros: Default::default(),
        }
    );
}

#[test]
fn test_metacommand_decimal() {
    assert_eq!(
        parse_successfully_with("☛☛DECIMAL", metacommand(), no_state_setup),
        ManuscriptMetaCommand::BaseChange(NumeralMode::Decimal)
    );
}

#[test]
fn test_metacommand_dec() {
    assert_eq!(
        parse_successfully_with("☛☛DEC", metacommand(), no_state_setup),
        ManuscriptMetaCommand::BaseChange(NumeralMode::Decimal)
    );
}

#[test]
fn test_metacommand_oct() {
    assert_eq!(
        parse_successfully_with("☛☛OCT", metacommand(), no_state_setup),
        ManuscriptMetaCommand::BaseChange(NumeralMode::Octal)
    );
}

#[test]
fn test_metacommand_octal() {
    assert_eq!(
        parse_successfully_with("☛☛OCTAL", metacommand(), no_state_setup),
        ManuscriptMetaCommand::BaseChange(NumeralMode::Octal)
    );
}

fn parse_normal_arithmetic_expression(
    input: &str,
) -> Result<ArithmeticExpression, ParseErrors<'_>> {
    let g = grammar();
    parse_with(
        input,
        g.normal_arithmetic_expression_allowing_spaces,
        no_state_setup,
    )
}

fn parse_superscript_arithmetic_expression(
    input: &str,
) -> Result<ArithmeticExpression, ParseErrors<'_>> {
    let g = grammar();
    parse_with(
        input,
        g.superscript_arithmetic_expression_allowing_spaces,
        no_state_setup,
    )
}

fn parse_subscript_arithmetic_expression(
    input: &str,
) -> Result<ArithmeticExpression, ParseErrors<'_>> {
    let g = grammar();
    parse_with(
        input,
        g.subscript_arithmetic_expression_allowing_spaces,
        no_state_setup,
    )
}

#[test]
fn test_opcode() {
    let expected_instruction = Instruction::from(&SymbolicInstruction {
        held: false,
        configuration: Unsigned5Bit::ZERO,
        opcode: Opcode::Aux,
        index: Unsigned6Bit::ZERO,
        operand_address: OperandAddress::direct(Address::ZERO),
    });
    assert_eq!(
        parse_single_instruction_fragment("AUX"),
        InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
            LiteralValue::from((span(0..3), Script::Normal, expected_instruction.bits(),))
        ))),
    );
}

#[test]
fn test_multi_syllable_symex() {
    assert_eq!(
        parse_successfully_with(
            "FOO",
            parse_multi_syllable_symex(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup
        ),
        SymbolName::from("FOO")
    );
    assert_eq!(
        parse_successfully_with(
            "FOO BAR",
            parse_multi_syllable_symex(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup
        ),
        SymbolName::from("FOOBAR"),
    );
    assert_eq!(
        parse_successfully_with(
            "FOO  BAR",
            parse_multi_syllable_symex(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup
        ),
        SymbolName::from("FOOBAR"),
    );
}

#[test]
fn program_instruction_with_opcode() {
    let mut nosyms = ExplicitSymbolTable::default();
    let mut implicit_symbols = ImplicitSymbolTable::default();
    let input = "²¹IOS₅₂ 30106";
    let mut memory_map = MemoryMap::new([(span(0..input.len()), None, u18!(1))]);
    let mut index_register_assigner = IndexRegisterAssigner::default();
    let mut rc_block =
        make_empty_rc_block_for_test(Address::from(Unsigned18Bit::from(0o20_000u16)));
    let mut ctx = EvaluationContext {
        explicit_symtab: &mut nosyms,
        implicit_symtab: &mut implicit_symbols,
        memory_map: &mut memory_map,
        here: HereValue::Address(Address::ZERO),
        index_register_assigner: &mut index_register_assigner,
        rc_updater: &mut rc_block,
        lookup_operation: Default::default(),
    };
    let scope = ScopeIdentifier::global();

    assert_eq!(
        parse_tagged_instruction(input).evaluate(&mut ctx, scope),
        Ok(u36!(0o210_452_030_106))
    );
    assert!(
        index_register_assigner.is_empty(),
        "No index register should have been default-assigned"
    );
}

#[test]
fn test_end_of_line() {
    fn good(s: &str) {
        parse_successfully_with(s, end_of_line(), no_state_setup);
    }
    good("\n");
    good(" \n");
    good("\n\n");
    good("\n \n");
    good("**COMMENT\n");
    good("**COMMENT \n");
    good(" **COMMENT \n");
    good(" **COMMENT1 \n**COMMENT2\n");
    good(" **COMMENT1 \n**COMMENT2\n\n");
}

/// Verify that the substitutions in Jurij's assembler -> HTML
/// converter are correctly understood.
#[test]
fn test_subs() {
    fn check(input: &str, expected: &SymbolName) {
        let got: SymbolName = parse_successfully_with(
            input,
            parse_multi_syllable_symex(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup,
        );
        assert_eq!(
            &got, expected,
            "Parsing '{input}' with parse_multi_syllable_symex, expected '{expected}', got '{got}'"
        );
    }

    check(
        "@beta@",
        &SymbolName::from_pairs(&[('β', GlyphShape::Beta)]),
    );
    check(
        "@gamma@",
        &SymbolName::from_pairs(&[('γ', GlyphShape::Gamma)]),
    );
    check(
        "@alpha@",
        &SymbolName::from_pairs(&[('α', GlyphShape::Alpha)]),
    );
    check(
        "@delta@",
        &SymbolName::from_pairs(&[('Δ', GlyphShape::Delta)]),
    );
    check(
        "@eps@",
        &SymbolName::from_pairs(&[('ε', GlyphShape::Epsilon)]),
    );
    check(
        "@lambda@",
        &SymbolName::from_pairs(&[('λ', GlyphShape::Lambda)]),
    );
    for (ch, expected_shape) in [
        ('A', GlyphShape::A),
        ('B', GlyphShape::B),
        ('C', GlyphShape::C),
        ('D', GlyphShape::D),
        ('E', GlyphShape::E),
    ] {
        // We use a leading X here to avoid collisions with register
        // names.
        let input: String = format!("X{ch}");
        let expected = SymbolName::from_pairs(&[('X', GlyphShape::X), (ch, expected_shape)]);
        check(&input, &expected);
    }
    for (ch, shape) in [
        ('F', GlyphShape::F),
        ('G', GlyphShape::G),
        ('H', GlyphShape::H),
        ('I', GlyphShape::I),
        ('J', GlyphShape::J),
        ('K', GlyphShape::K),
        ('L', GlyphShape::L),
        ('M', GlyphShape::M),
        ('N', GlyphShape::N),
        ('O', GlyphShape::O),
        ('P', GlyphShape::P),
        ('Q', GlyphShape::Q),
        ('R', GlyphShape::R),
        ('S', GlyphShape::S),
        ('T', GlyphShape::T),
        ('U', GlyphShape::U),
        ('V', GlyphShape::V),
        ('W', GlyphShape::W),
        ('X', GlyphShape::X),
        ('Y', GlyphShape::Y),
        ('Z', GlyphShape::Z),
        ('0', GlyphShape::Digit0),
        ('1', GlyphShape::Digit1),
        ('2', GlyphShape::Digit2),
        ('3', GlyphShape::Digit3),
        ('4', GlyphShape::Digit4),
        ('5', GlyphShape::Digit5),
        ('6', GlyphShape::Digit6),
        ('7', GlyphShape::Digit7),
        ('8', GlyphShape::Digit8),
        ('9', GlyphShape::Digit9),
    ] {
        let input = format!("{ch}");
        check(&input, &SymbolName::from_pairs(&[(ch, shape)]));
    }
    // @dot@ expands to a center dot, not a full stop as in Jurij's script.
    check(
        "@dot@",
        &SymbolName::from_pairs(&[('\u{00B7}', GlyphShape::Dot)]),
    );
    // untested: @+@, @hamb@, @times@, @arr@, @hand@, @pipe@, @rect_dash@, @circled_v@, @sup@, @minus@
}

#[test]
fn test_greek_letters() {
    fn check(input: &str, expected: &SymbolName) {
        let got = parse_successfully_with(
            input,
            parse_multi_syllable_symex(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup,
        );
        assert_eq!(
            &got, expected,
            "Parsing '{input}' with parse_multi_syllable_symex, expected '{expected:?}', got '{got:?}'"
        );
    }
    check("β", &SymbolName::from_pairs(&[('β', GlyphShape::Beta)]));
    check("γ", &SymbolName::from_pairs(&[('γ', GlyphShape::Gamma)]));
    check("α", &SymbolName::from_pairs(&[('α', GlyphShape::Alpha)]));
    check("Δ", &SymbolName::from_pairs(&[('Δ', GlyphShape::Delta)]));
    check("ε", &SymbolName::from_pairs(&[('ε', GlyphShape::Epsilon)]));
    check("λ", &SymbolName::from_pairs(&[('λ', GlyphShape::Lambda)]));
}

#[test]
fn test_annotation() {
    assert_eq!(
        parse_successfully_with(
            "[hello] FOO",
            parse_symex(SymexSyllableRule::Multiple, Script::Normal),
            no_state_setup
        ),
        SymbolName::from("FOO".to_string()),
    );
}

#[test]
fn test_logical_or_naked() {
    assert_eq!(
        parse_successfully_with("∨", operator(Script::Normal), no_state_setup),
        Operator::LogicalOr
    );
}

#[test]
fn test_logical_or_glyph_normal() {
    assert_eq!(
        parse_successfully_with("@or@", operator(Script::Normal), no_state_setup),
        Operator::LogicalOr
    );
}

#[test]
fn test_logical_or_glyph_subscript() {
    assert_eq!(
        parse_successfully_with("@sub_or@", operator(Script::Sub), no_state_setup),
        Operator::LogicalOr
    );
}

#[test]
fn test_logical_or_glyph_superscript() {
    assert_eq!(
        parse_successfully_with("@sup_or@", operator(Script::Super), no_state_setup),
        Operator::LogicalOr
    );
}

#[test]
fn test_arithmetic_expression_head_only() {
    assert_eq!(
        parse_normal_arithmetic_expression("6"),
        Ok(ArithmeticExpression::from(Atom::from(LiteralValue::from(
            (span(0..1), Script::Normal, u36!(6))
        ))))
    );
}

#[test]
fn test_arithmetic_expression_two_atoms() {
    let head = SignedAtom::from(Atom::from(LiteralValue::from((
        span(0..1),
        Script::Normal,
        u36!(4),
    ))));
    let tail = vec![(
        Operator::LogicalOr,
        SignedAtom::from(Atom::from(LiteralValue::from((
            span(6..7),
            Script::Normal,
            u36!(2),
        )))),
    )];
    assert_eq!(
        parse_normal_arithmetic_expression("4 ∨ 2"),
        Ok(ArithmeticExpression::with_tail(head, tail)),
    );
}

#[test]
fn test_parenthesised_expression() {
    assert_eq!(
        parse_normal_arithmetic_expression("(1)"),
        Ok(ArithmeticExpression::from(Atom::Parens(
            span(0..3),
            Script::Normal,
            Box::new(ArithmeticExpression::from(Atom::from(LiteralValue::from(
                (span(1..2), Script::Normal, u36!(1))
            ))))
        )))
    );
}

#[test]
fn test_asterisk_for_deferred_addressing() {
    // This instruction is taken from the code for Leonard
    // Kleinrock's network simulation, at address 200762.
    assert_eq!(
        parse_multiple_instruction_fragments("@sup_1@DPX@sub_0@ *B"),
        vec![
            InstructionFragment::Config(ConfigValue {
                already_superscript: true,
                expr: ArithmeticExpression::from(Atom::from(LiteralValue::from((
                    span(0..7),
                    Script::Super,
                    u36!(0o1)
                ))))
            }),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
                LiteralValue::from((span(7..10), Script::Normal, u36!(0o001_600_000_000)))
            ))),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
                LiteralValue::from((span(10..17), Script::Sub, Unsigned36Bit::ZERO))
            ),)),
            InstructionFragment::DeferredAddressing(span(18..19)),
            InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from((
                span(19..20),
                Script::Normal,
                SymbolName::from("B"),
            ))),)
        ]
    );
}

#[test]
fn test_double_pipe_config_symbolic() {
    // The input "‖4" sets the configuration syllable of the
    // instruction word to 4.  This is described in section 6-2.1 of
    // the Users Handbook.  Spaces are not allowed in the
    // configuration syllable, so "‖X Y" should be parsed as a
    // configuration syllable X followed by the symbolic value Y
    // (which would therefore go into the address portion of the
    // instruction word).
    let input_xy = "‖X Y";
    let got = parse_tagged_instruction(input_xy);
    let expected = TaggedProgramInstruction {
        tags: notags(),
        span: span(0..6),
        instruction: UntaggedProgramInstruction::from(OneOrMore::with_tail(
            CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(0..4),
                fragment: InstructionFragment::Config(ConfigValue {
                    already_superscript: false,
                    expr: ArithmeticExpression::from(Atom::from((
                        span(3..4),
                        Script::Normal,
                        SymbolName::from("X"),
                    ))),
                }),
                trailing_commas: None,
            },
            vec![CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(5..6),
                fragment: InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
                    (span(5..6), Script::Normal, SymbolName::from("Y")),
                ))),
                trailing_commas: None,
            }],
        )),
    };
    assert_eq!(got, expected);
}

#[test]
fn test_double_pipe_config_expression() {
    // Asd described in section 6-2.1 of the Users Handbook, "‖Q Y"
    // should be parsed as a configuration syllable Q followed by the
    // symbolic value Y (which would therefore go into the address
    // portion of the instruction word).  Spaces are not allowed in
    // the configuration syllable, but the syllable can contain
    // expressions.  See for example the use of unary minus in Leonard
    // Kleinrock's network simulator (e.g. the body of the TAKE macro
    // on page 14 of the PDF).
    let input_qy = "‖-(Q×2) Y";
    assert_eq!(input_qy.len(), 12);
    let got = parse_tagged_instruction(input_qy);
    let expected = TaggedProgramInstruction {
        tags: notags(),
        span: span(0..12),
        instruction: UntaggedProgramInstruction::from(OneOrMore::with_tail(
            CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(0..10),
                fragment: InstructionFragment::Config(ConfigValue {
                    already_superscript: false,
                    expr: ArithmeticExpression {
                        first: SignedAtom {
                            span: span(3..10),
                            negated: true,
                            magnitude: Atom::Parens(
                                span(4..10),
                                Script::Normal,
                                Box::new(ArithmeticExpression {
                                    first: SignedAtom {
                                        span: span(5..6),
                                        negated: false,
                                        magnitude: Atom::from((
                                            span(5..6),
                                            Script::Normal,
                                            SymbolName::from("Q"),
                                        )),
                                    },
                                    tail: vec![(
                                        Operator::Multiply,
                                        SignedAtom {
                                            span: span(8..9),
                                            negated: false,
                                            magnitude: Atom::from((
                                                span(8..9),
                                                Script::Normal,
                                                u36!(2),
                                            )),
                                        },
                                    )],
                                }),
                            ),
                        },
                        tail: Vec::new(),
                    },
                }),
                trailing_commas: None,
            },
            vec![CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(11..12),
                fragment: InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
                    (span(11..12), Script::Normal, SymbolName::from("Y")),
                ))),
                trailing_commas: None,
            }],
        )),
    };
    assert_eq!(got, expected);
}

#[test]
fn test_double_pipe_config_expression_disallows_spaces() {
    // Spaces are not allowed in config expressions.  First we verify
    // that an expression without spaces is valid:
    let input_qy_unspaced = "‖-(Q×2) Y";
    assert!(
        dbg!(parse_with(
            input_qy_unspaced,
            tagged_instruction(),
            no_state_setup
        ))
        .is_ok()
    );

    // Now we verify that a similar expression with spaces is
    // rejected:
    let input_qy_spaced = "‖-(Q × 2) Y";
    assert_eq!(input_qy_spaced.len(), 14);
    let result = parse_with(input_qy_spaced, tagged_instruction(), no_state_setup);
    dbg!(&result);
    assert!(result.is_err());
}

#[test]
fn test_double_pipe_config_literal() {
    let input = "‖10"; // 10 octal = 8 decimal.
    let got = parse_tagged_instruction(input);
    let expected = TaggedProgramInstruction::single(
        notags(),
        HoldBit::Unspecified,
        span(0..5),
        span(0..5),
        InstructionFragment::Config(ConfigValue {
            already_superscript: false,
            expr: ArithmeticExpression::from(Atom::from((span(3..5), Script::Normal, u36!(8)))),
        }),
    );
    assert_eq!(got, expected);
}

#[test]
fn test_superscript_configuration_literal() {
    let input = "@sup_1@AUX";
    let config = InstructionFragment::Config(ConfigValue {
        already_superscript: true,
        expr: ArithmeticExpression::from(Atom::from((span(0..7), Script::Super, u36!(0o1)))),
    });
    let aux = InstructionFragment::Arithmetic(ArithmeticExpression::from(Atom::from(
        LiteralValue::from((
            span(7..10),
            Script::Normal,
            // AUX is opcode 0o10.
            u36!(0o10 << 24),
        )),
    )));

    assert_eq!(
        parse_untagged_program_instruction(input),
        UntaggedProgramInstruction::from(OneOrMore::with_tail(
            CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(0..7),
                fragment: config,
                trailing_commas: None,
            },
            vec![CommaDelimitedFragment {
                leading_commas: None,
                holdbit: HoldBit::Unspecified,
                span: span(7..10),
                fragment: aux,
                trailing_commas: None,
            },]
        ))
    );
}

#[test]
fn test_normal_hash() {
    assert_eq!(
        parse_single_instruction_fragment("#"),
        InstructionFragment::Arithmetic(ArithmeticExpression::from(SignedAtom {
            negated: false,
            span: span(0..1),
            magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Here(Script::Normal, span(0..1))),
        }))
    );
}

#[test]
fn test_negated_normal_hash() {
    assert_eq!(
        parse_single_instruction_fragment("-#"),
        InstructionFragment::Arithmetic(ArithmeticExpression::from(SignedAtom {
            negated: true,
            span: span(0..2),
            magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Here(Script::Normal, span(1..2))),
        }))
    );
}

#[test]
fn test_superscript_configuration_hash() {
    assert_eq!(
        parse_single_instruction_fragment("@sup_hash@"),
        InstructionFragment::Config(ConfigValue {
            already_superscript: true,
            expr: ArithmeticExpression::from(SignedAtom {
                negated: false,
                span: span(0..10),
                magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Here(Script::Super, span(0..10))),
            })
        }),
    );
}

#[test]
fn test_superscript_configuration_negated_hash() {
    assert_eq!(
        parse_single_instruction_fragment("@sup_minus@@sup_hash@"),
        InstructionFragment::Config(ConfigValue {
            already_superscript: true,
            expr: ArithmeticExpression::from(SignedAtom {
                negated: true,
                span: span(0..21),
                magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Here(
                    Script::Super,
                    span(11..21)
                )),
            })
        }),
    );
}

#[test]
fn test_pipe_construct() {
    let input = "@sub_alpha@@sub_pipe@@sub_beta@DISPTBL";
    let got = parse_single_instruction_fragment(input);
    let expected = InstructionFragment::PipeConstruct {
        index: SpannedArithmeticExpression {
            item: ArithmeticExpression::from(Atom::SymbolOrLiteral(SymbolOrLiteral::Symbol(
                Script::Sub,
                SymbolName::from("α"),
                span(0..11),
            ))),
            span: span(0..11),
        },
        rc_word_span: span(21..38),
        rc_word_value: RegisterContaining::from(TaggedProgramInstruction {
            span: span(21..38),
            tags: notags(),
            instruction: UntaggedProgramInstruction::from(OneOrMore::with_tail(
                CommaDelimitedFragment {
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    span: span(31..38),
                    fragment: InstructionFragment::Arithmetic(ArithmeticExpression {
                        first: SignedAtom {
                            negated: false,
                            span: span(31..38),
                            magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Symbol(
                                Script::Normal,
                                SymbolName::from("DISPTBL".to_string()),
                                span(31..38),
                            )),
                        },
                        tail: Vec::new(),
                    }),
                    trailing_commas: None,
                },
                vec![CommaDelimitedFragment {
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    span: span(21..31),
                    fragment: InstructionFragment::Arithmetic(ArithmeticExpression {
                        first: SignedAtom {
                            negated: false,
                            span: span(21..31),
                            magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Symbol(
                                Script::Sub,
                                SymbolName::from("β"),
                                span(21..31),
                            )),
                        },
                        tail: Vec::new(),
                    }),
                    trailing_commas: None,
                }],
            )),
        }),
    };
    assert_eq!(got, expected, "incorrect parse of input {input}");
}

#[test]
fn test_pipe_construct_without_address_part_is_accepted() {
    let input = "INX@sub_beta@@sub_pipe@@sub_alpha@";
    parse_untagged_program_instruction(input);
}

#[test]
fn test_pipe_construct_without_address_part_has_zero_address_part() {
    let g = grammar();
    let input = "INX@sub_beta@@sub_pipe@@sub_alpha@0";

    let actual = parse_successfully_with(input, manuscript_line(&g), no_state_setup);

    let rc_word_value = RegisterContaining::Unallocated(Box::new(TaggedProgramInstruction {
        span: span(23..35),
        tags: Vec::new(),
        instruction: UntaggedProgramInstruction {
            fragments: OneOrMore::with_tail(
                CommaDelimitedFragment {
                    span: span(34..35),
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    fragment: InstructionFragment::Arithmetic(ArithmeticExpression {
                        first: SignedAtom {
                            negated: false,
                            span: span(34..35),
                            magnitude: Atom::from(LiteralValue::from((
                                span(34..35),
                                Script::Normal,
                                Unsigned36Bit::ZERO,
                            ))),
                        },
                        tail: Vec::new(),
                    }),
                    trailing_commas: None,
                },
                vec![CommaDelimitedFragment {
                    span: span(23..34),
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    fragment: InstructionFragment::Arithmetic(ArithmeticExpression {
                        first: SignedAtom {
                            negated: false,
                            span: span(23..34),
                            magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Symbol(
                                Script::Sub,
                                SymbolName::from("α"),
                                span(23..34),
                            )),
                        },
                        tail: Vec::new(),
                    }),
                    trailing_commas: None,
                }],
            ),
        },
    }));

    let expected = ManuscriptLine::StatementOnly(TaggedProgramInstruction {
        span: span(0..35),
        tags: Vec::new(),
        instruction: UntaggedProgramInstruction {
            fragments: OneOrMore::with_tail(
                CommaDelimitedFragment {
                    span: span(0..3),
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    fragment: InstructionFragment::Arithmetic(ArithmeticExpression {
                        first: SignedAtom {
                            negated: false,
                            span: span(0..3),
                            magnitude: Atom::from(LiteralValue::from((
                                span(0..3),
                                Script::Normal,
                                u36!(0o021_200_000_000),
                            ))),
                        },
                        tail: Vec::new(),
                    }),
                    trailing_commas: None,
                },
                vec![CommaDelimitedFragment {
                    span: span(3..35),
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    fragment: InstructionFragment::PipeConstruct {
                        index: SpannedArithmeticExpression {
                            item: ArithmeticExpression::from(Atom::SymbolOrLiteral(
                                SymbolOrLiteral::Symbol(
                                    Script::Sub,
                                    SymbolName::from("β"),
                                    span(3..13),
                                ),
                            )),
                            span: span(3..13),
                        },
                        rc_word_span: span(23..35),
                        rc_word_value,
                    },
                    trailing_commas: None,
                }],
            ),
        },
    });
    assert_eq!(actual, expected);
}

#[test]
fn test_pipe_construct_with_omitted_index() {
    let got = parse_single_instruction_fragment("@sub_pipe@@sub_beta@LIST");
    let InstructionFragment::PipeConstruct { index, .. } = got else {
        panic!("expected a pipe construct");
    };
    assert_eq!(index.item.to_string(), "₀");
}

#[test]
fn test_comments_without_newline_manuscript() {
    assert_eq!(
        parse_source_file_successfully("** NO NEWLINE AFTER COMMENT",),
        SourceFile {
            blocks: Default::default(),
            global_equalities: Default::default(), // no equalities
            macros: Default::default(),
            punch: None,
        }
    );
}

#[test]
fn test_commas_instruction() {
    let input = "200,200,,200,200";
    let got = parse_tagged_instruction(input);
    let expected = TaggedProgramInstruction::multiple(
        notags(),
        span(0..16),
        CommaDelimitedFragment {
            leading_commas: None,
            holdbit: HoldBit::Unspecified,
            span: span(0..4),
            fragment: InstructionFragment::from((
                span(0..3),
                Script::Normal,
                Unsigned36Bit::from(0o200u8),
            )),
            trailing_commas: Some(Commas::One(span(3..4))),
        },
        vec![
            CommaDelimitedFragment {
                leading_commas: Some(Commas::One(span(3..4))),
                holdbit: HoldBit::Unspecified,
                span: span(3..9),
                fragment: InstructionFragment::from((
                    span(4..7),
                    Script::Normal,
                    Unsigned36Bit::from(0o200u8),
                )),
                trailing_commas: Some(Commas::Two(span(7..9))),
            },
            CommaDelimitedFragment {
                leading_commas: Some(Commas::Two(span(7..9))),
                holdbit: HoldBit::Unspecified,
                span: span(7..13),
                fragment: InstructionFragment::from((
                    span(9..12),
                    Script::Normal,
                    Unsigned36Bit::from(0o200u8),
                )),
                trailing_commas: Some(Commas::One(span(12..13))),
            },
            CommaDelimitedFragment {
                leading_commas: Some(Commas::One(span(12..13))),
                holdbit: HoldBit::Unspecified,
                span: span(12..16),
                fragment: InstructionFragment::from((
                    span(13..16),
                    Script::Normal,
                    Unsigned36Bit::from(0o200u8),
                )),
                trailing_commas: None,
            },
        ],
    );
    assert_eq!(got, expected);
}

#[cfg(test)]
mod comma_tests {
    use super::super::super::ast::{
        CommaDelimitedFragment, Commas, CommasOrInstruction, FragmentWithHold, HoldBit,
        InstructionFragment,
    };
    use super::super::super::span::{Span, Spanned, span};
    use super::super::instructions_with_comma_counts as parent_instructions_with_comma_counts;
    use std::fmt::Formatter;

    #[derive(Clone, Eq)]
    struct Briefly(CommaDelimitedFragment);

    impl From<(Option<Commas>, Span, InstructionFragment, Option<Commas>)> for Briefly {
        fn from(
            (leading_commas, span, upi, trailing_commas): (
                Option<Commas>,
                Span,
                InstructionFragment,
                Option<Commas>,
            ),
        ) -> Self {
            Self(CommaDelimitedFragment::new(
                leading_commas,
                FragmentWithHold {
                    span,
                    holdbit: HoldBit::Unspecified,
                    fragment: upi,
                },
                trailing_commas,
            ))
        }
    }

    fn brieflyh(v: Vec<(Option<Commas>, FragmentWithHold, Option<Commas>)>) -> Vec<Briefly> {
        v.into_iter()
            .map(|v| {
                let FragmentWithHold {
                    span,
                    holdbit: _,
                    fragment: frag,
                } = v.1;
                Briefly::from((v.0, span, frag, v.2))
            })
            .collect()
    }

    impl PartialEq<CommaDelimitedFragment> for Briefly {
        fn eq(&self, other: &CommaDelimitedFragment) -> bool {
            &self.0 == other
        }
    }

    impl PartialEq<Briefly> for Briefly {
        fn eq(&self, other: &Briefly) -> bool {
            self.0 == other.0
        }
    }

    fn instructions_with_comma_counts(input: Vec<CommasOrInstruction>) -> Vec<Briefly> {
        dbg!(&input);
        let output = parent_instructions_with_comma_counts(input.into_iter());
        output.into_iter().map(Briefly).collect()
    }

    impl std::fmt::Debug for Briefly {
        fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
            let u = &self.0.fragment;
            let span = u.span();
            write!(
                f,
                "({0:?},UntaggedProgramInstruction{{span:{1:?},holdbit:{2:?},inst:{3:?}}}{4:?})",
                self.0.leading_commas, span, self.0.holdbit, u, self.0.trailing_commas
            )
        }
    }

    fn null_insth(sp: Span) -> FragmentWithHold {
        FragmentWithHold {
            span: sp,
            holdbit: HoldBit::Unspecified,
            fragment: InstructionFragment::Null(sp),
        }
    }

    fn insth(sp: Span, n: u16) -> FragmentWithHold {
        use super::*;
        FragmentWithHold {
            span: sp,
            holdbit: HoldBit::Unspecified,
            fragment: InstructionFragment::from(ArithmeticExpression::from(Atom::from(
                LiteralValue::from((sp, Script::Normal, n.into())),
            ))),
        }
    }

    #[test]
    fn test_instructions_with_comma_counts_len_0_with_0_instructions() {
        assert_eq!(instructions_with_comma_counts(Vec::new()), brieflyh(vec![]));
    }

    #[test]
    fn test_instructions_with_comma_counts_len_1_with_1_instructions() {
        assert_eq!(
            instructions_with_comma_counts(vec![CommasOrInstruction::I(insth(span(0..1), 1))]),
            brieflyh(vec![(None, insth(span(0..1), 1), None),])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_1_with_0_instructions() {
        assert_eq!(
            instructions_with_comma_counts(vec![CommasOrInstruction::C(Some(Commas::One(span(
                0..1
            ))))]),
            brieflyh(vec![]),
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_2_with_0_instructions() {
        assert_eq!(
            instructions_with_comma_counts(vec![
                CommasOrInstruction::C(Some(Commas::One(span(0..1)))),
                CommasOrInstruction::C(Some(Commas::Two(span(3..5)))),
            ]),
            brieflyh(vec![(
                Some(Commas::One(span(0..1))),
                null_insth(span(3..3)),
                Some(Commas::Two(span(3..5))),
            )])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_2_with_1_instruction_a() {
        assert_eq!(
            instructions_with_comma_counts(vec![
                CommasOrInstruction::I(insth(span(0..1), 1)),
                CommasOrInstruction::C(Some(Commas::One(span(1..2)))),
            ]),
            brieflyh(vec![(
                None,
                insth(span(0..1), 1),
                Some(Commas::One(span(1..2))),
            )])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_2_with_1_instruction_b() {
        assert_eq!(
            instructions_with_comma_counts(vec![
                CommasOrInstruction::C(Some(Commas::Two(span(0..2)))),
                CommasOrInstruction::I(insth(span(2..3), 3)),
            ]),
            brieflyh(vec![(
                Some(Commas::Two(span(0..2))),
                insth(span(2..3), 3),
                None,
            )])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_2_with_2_instructions() {
        use CommasOrInstruction::*;
        assert_eq!(
            instructions_with_comma_counts(vec![I(insth(span(0..1), 1)), I(insth(span(2..3), 2))]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), None),
                (None, insth(span(2..3), 2), None,),
            ])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_3_with_0_instructions() {
        use CommasOrInstruction::*;
        assert_eq!(
            instructions_with_comma_counts(vec![
                C(Some(Commas::One(span(0..1)))),
                C(Some(Commas::Two(span(2..3)))),
                C(Some(Commas::Three(span(4..5)))),
            ]),
            brieflyh(vec![
                (
                    Some(Commas::One(span(0..1))),
                    null_insth(span(2..2)),
                    Some(Commas::Two(span(2..3))),
                ),
                (
                    Some(Commas::Two(span(2..3))),
                    null_insth(span(4..4)),
                    Some(Commas::Three(span(4..5))),
                ),
            ])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_3_with_1_instructions() {
        use CommasOrInstruction::*;
        // CCI cases
        assert_eq!(
            instructions_with_comma_counts(vec![
                C(Some(Commas::One(span(0..1)))),
                C(Some(Commas::Two(span(2..3)))),
                I(insth(span(3..4), 3))
            ]),
            brieflyh(vec![
                (
                    Some(Commas::One(span(0..1))),
                    null_insth(span(2..2)),
                    Some(Commas::Two(span(2..3))),
                ),
                (Some(Commas::Two(span(2..3))), insth(span(3..4), 3), None,),
            ])
        );

        // CIC cases
        assert_eq!(
            instructions_with_comma_counts(vec![
                C(Some(Commas::One(span(0..1)))),
                I(insth(span(1..2), 2)),
                C(Some(Commas::One(span(2..3)))),
            ]),
            brieflyh(vec![(
                Some(Commas::One(span(0..1))),
                insth(span(1..2), 2),
                Some(Commas::One(span(2..3))),
            )])
        );
        assert_eq!(
            instructions_with_comma_counts(vec![
                C(Some(Commas::One(span(0..1)))),
                I(insth(span(1..2), 2)),
                C(Some(Commas::Three(span(2..3))))
            ]),
            brieflyh(vec![(
                Some(Commas::One(span(0..1))),
                insth(span(1..2), 2),
                Some(Commas::Three(span(2..3))),
            )])
        );
        assert_eq!(
            instructions_with_comma_counts(vec![
                C(None),
                I(insth(span(0..1), 2)),
                C(Some(Commas::Three(span(1..4))))
            ]),
            brieflyh(vec![(
                None,
                insth(span(0..1), 2),
                Some(Commas::Three(span(1..4)))
            )])
        );

        // ICC cases
        assert_eq!(
            instructions_with_comma_counts(vec![
                I(insth(span(0..1), 1)),
                C(Some(Commas::One(span(1..2)))), // 2..3 is a space
                C(Some(Commas::Two(span(3..4))))
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), Some(Commas::One(span(1..2)))),
                (
                    Some(Commas::One(span(1..2))),
                    null_insth(span(3..3)),
                    Some(Commas::Two(span(3..4)))
                )
            ])
        );
        assert_eq!(
            instructions_with_comma_counts(
                // "1,, ,,,"
                vec![
                    I(insth(span(0..1), 1)),
                    C(Some(Commas::Two(span(1..3)))),
                    C(Some(Commas::Three(span(4..7))))
                ]
            ),
            brieflyh(vec![
                (None, insth(span(0..1), 1), Some(Commas::Two(span(1..3)))),
                (
                    Some(Commas::Two(span(1..3))),
                    null_insth(span(4..4)),
                    Some(Commas::Three(span(4..7)))
                ),
            ])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_3_with_2_instructions() {
        use CommasOrInstruction::*;
        // IIC cases
        assert_eq!(
            instructions_with_comma_counts(vec![
                I(insth(span(0..1), 1)),
                I(insth(span(2..3), 2)),
                C(Some(Commas::Two(span(3..5)))),
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), None),
                (None, insth(span(2..3), 2), Some(Commas::Two(span(3..5)))),
            ])
        );
        assert_eq!(
            instructions_with_comma_counts(vec![
                I(insth(span(0..1), 1)),
                // span 1..2 is a space.
                I(insth(span(2..3), 2)),
                C(None)
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), None,),
                (None, insth(span(2..3), 2), None,)
            ])
        );

        // ICI cases
        assert_eq!(
            instructions_with_comma_counts(vec![
                I(insth(span(0..1), 1)),
                C(Some(Commas::Two(span(1..3)))),
                I(insth(span(3..4), 2)),
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), Some(Commas::Two(span(1..3)))),
                (Some(Commas::Two(span(1..3))), insth(span(3..4), 2), None)
            ])
        );
        assert_eq!(
            instructions_with_comma_counts(vec![
                I(insth(span(0..1), 1)),
                C(Some(Commas::Three(span(1..4)))),
                I(insth(span(4..5), 2)),
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), Some(Commas::Three(span(1..4)))),
                (Some(Commas::Three(span(1..4))), insth(span(4..5), 2), None)
            ])
        );
        assert_eq!(
            instructions_with_comma_counts(vec![
                I(insth(span(0..1), 1)),
                C(Some(Commas::One(span(1..2)))),
                I(insth(span(2..3), 2)),
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), Some(Commas::One(span(1..2)))),
                (Some(Commas::One(span(1..2))), insth(span(2..3), 2), None)
            ])
        );

        // CII cases
        assert_eq!(
            instructions_with_comma_counts(vec![
                C(Some(Commas::Two(span(0..2)))),
                I(insth(span(2..3), 1)),
                I(insth(span(4..5), 2)),
            ]),
            brieflyh(vec![
                (Some(Commas::Two(span(0..2))), insth(span(2..3), 1), None),
                (None, insth(span(4..5), 2), None)
            ])
        );
        assert_eq!(
            instructions_with_comma_counts(vec![
                C(None),
                I(insth(span(0..1), 1)),
                I(insth(span(1..3), 2)),
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), None),
                (None, insth(span(1..3), 2), None)
            ])
        );
    }

    #[test]
    fn test_instructions_with_comma_counts_len_3_with_3_instructions() {
        use CommasOrInstruction::*;
        assert_eq!(
            instructions_with_comma_counts(vec![
                I(insth(span(0..1), 1)),
                I(insth(span(2..3), 2)),
                I(insth(span(4..5), 3)),
            ]),
            brieflyh(vec![
                (None, insth(span(0..1), 1), None),
                (None, insth(span(2..3), 2), None),
                (None, insth(span(4..5), 3), None),
            ])
        );
    }
}

#[test]
fn test_mnemonic_suz() {
    // SUZ is an alternate mnemonic for SMK (opcode 0o17) which also
    // sets the configuration syllable to 0o12.
    let input = "START -> SUZ 200013";
    dbg!(input.len());
    let insn = parse_tagged_instruction(input);
    assert_eq!(
        insn,
        TaggedProgramInstruction {
            span: span(0..19),
            tags: vec![Tag {
                name: SymbolName::from("START"),
                span: span(0..5),
            }],
            instruction: UntaggedProgramInstruction::from(OneOrMore::with_tail(
                CommaDelimitedFragment {
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    span: span(9..12),
                    fragment: InstructionFragment::from((
                        span(9..12),
                        Script::Normal,
                        u36!(0o121_700_000_000)
                    )),
                    trailing_commas: None,
                },
                vec![CommaDelimitedFragment {
                    leading_commas: None,
                    holdbit: HoldBit::Unspecified,
                    span: span(13..19),
                    fragment: InstructionFragment::from((
                        span(13..19),
                        Script::Normal,
                        u36!(0o000_000_200_013)
                    )),
                    trailing_commas: None,
                },]
            ))
        }
    );
}

#[test]
fn test_opcode_to_literal() {
    assert_eq!(
        opcode_to_literal(
            u6!(0o17), // SKM
            u5!(0o12), // as if the mnemonic were SUZ
            span(0..3)
        ),
        LiteralValue::from((span(0..3), Script::Normal, u36!(0o121_700_000_000)))
    );
}

#[test]
fn symbol_or_literal_accepts_normal_digits_as_literal() {
    assert_eq!(
        parse_successfully_with("402", symbol_or_literal(Script::Normal), no_state_setup),
        SymbolOrLiteral::Literal(LiteralValue::from((
            span(0..3),
            Script::Normal,
            u36!(0o402),
        )))
    );
}

#[test]
fn symbol_or_literal_accepts_superscript_digits_as_literal() {
    assert_eq!(
        parse_successfully_with(
            "@sup_4@@sup_0@",
            symbol_or_literal(Script::Super),
            no_state_setup
        ),
        SymbolOrLiteral::Literal(LiteralValue::from(
            (span(0..14), Script::Super, u36!(0o40),)
        ))
    );
}

#[test]
fn test_bit_designator_example_from_handbook() {
    // The TX-2 Users Handbook states (in the table on page 6-7) that
    // bit designator 2.10 in normal script produces the bit patern
    // 0b0101010, or in octal 0o52.
    let span = span(0..4);
    assert_eq!(
        make_bit_designator_literal(Script::Normal, 2, 10, span),
        BitDesignatorValidation::Suspect(
            2_u8,
            10_u8,
            LiteralValue::from((span, Script::Normal, u36!(0o52)))
        )
    );
}

#[test]
fn test_make_bit_designator_literal() {
    for script in [Script::Sub] {
        const MASK: u64 = 0o77;
        fn makename(q: u8, b: u8) -> String {
            format!("{q}\u{00B7}{b}")
        }
        let mut seen = std::collections::HashMap::new();
        for q in 1..=4 {
            for bit in 1..=10 {
                if bit == 10 && q != 4 {
                    continue;
                }
                let what = makename(q, bit);
                let span: Span = span(0..what.len());
                match make_bit_designator_literal(script, q, bit, span) {
                    BitDesignatorValidation::Good(literal) => {
                        dbg!(&literal);
                        let n = literal.unshifted_value();
                        assert_eq!(
                            (n & (!MASK)),
                            0,
                            "bit designator {what} produced output {n:o} but that has bits set outside the allowed mask {MASK:o}"
                        );
                        if let Some((prevq, prevb)) = seen.insert(n, (q, bit)) {
                            panic!(
                                "two distinct bit designators both evaluate to {n}: {what} and {}",
                                makename(prevq, prevb)
                            );
                        }
                        assert_eq!(literal.span(), span);
                    }
                    do_not_like @ BitDesignatorValidation::Suspect(..) => {
                        panic!("unexpectedly suspect bit designator {what}: {do_not_like:?}");
                    }
                }
            }
        }
        assert_eq!(seen.len(), 4 * 9 + 1);
    }
}
