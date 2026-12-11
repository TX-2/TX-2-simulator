use std::collections::HashMap;

use chumsky::{
    DefaultExpected,
    error::LabelError,
    extension::v1::{Ext, ExtParser},
    extra::{Full, ParserExtra},
    input::{Cursor, InputRef, Stream, ValueInput},
    prelude::*,
};

use base::charset::Script;

use super::{
    super::{
        ast::{ArithmeticExpression, Operator},
        glyph::{Elevated, GlyphShape, elevate},
        manuscript::{
            MacroBodyLine, MacroDefinition, MacroDummyParameters, MacroInvocation, MacroParameter,
            MacroParameterBindings, MacroParameterValue,
        },
        span::Spanned,
        state::State,
        symbol::SymbolName,
    },
    ExtraWithoutContext, Grammar, HoldBit, MacroBody, Metacommand, Mi, MyError, MyErrorVec, Span,
    arithmetic_expression_in_any_script_allowing_spaces, end_of_line, grammar, lexer, maybe_defer,
    maybe_hold, named_metacommand, named_symbol,
    symex::{self, SymexSyllableRule},
    tokenize, tokenize_and_parse_with,
};

pub(crate) struct UnparsedMacroDefinitionsParser_;

use lexer::Token as Tok;
use lexer::TokenValue;

const META_COMMAND_DEF: [GlyphShape; 3] = [GlyphShape::D, GlyphShape::E, GlyphShape::F];
const META_COMMAND_EMD: [GlyphShape; 3] = [GlyphShape::E, GlyphShape::M, GlyphShape::D];

fn discard_to_eol<'src, 'p, I, E>(inp: &mut InputRef<'src, 'p, I, E>)
where
    I: Input<'src, Token = Tok, Span = chumsky::span::SimpleSpan>,
    E: extra::ParserExtra<'src, I>,
{
    while let Some(t) = inp.next_maybe().as_deref() {
        if t.value() == &TokenValue::Newline {
            return;
        }
    }
}

// Read and discard tokens until we find ☛☛ at the start of a line or
// at the start of input.  Return the position of the first ☛.
fn advance_to_double_hand<'src, 'p, I, E>(
    inp: &mut InputRef<'src, 'p, I, E>,
) -> Option<Cursor<'src, 'p, I>>
where
    I: Input<'src, Token = Tok, Span = chumsky::span::SimpleSpan>,
    E: extra::ParserExtra<'src, I>,
{
    use super::Script;

    loop {
        let before = inp.cursor();
        match inp.next_maybe().as_deref() {
            None => {
                return None;
            }
            Some(first_tok) => {
                if first_tok.script() != Script::Normal {
                    discard_to_eol(inp);
                }
                match first_tok.value() {
                    TokenValue::Newline => {
                        // Since we found a newline, we don't want to
                        // call discard_to_eol.
                    }
                    TokenValue::Hand => {
                        match inp.next_maybe().as_deref() {
                            None => {
                                return None;
                            }
                            Some(second_tok) => {
                                if second_tok.script() != Script::Normal {
                                    discard_to_eol(inp);
                                }
                                match second_tok.value() {
                                    TokenValue::Newline => {
                                        // Since we found a newline, we don't
                                        // want to call discard_to_eol.
                                    }
                                    TokenValue::Hand => {
                                        return Some(before);
                                    }
                                    _other => {
                                        discard_to_eol(inp);
                                    }
                                }
                            }
                        }
                    }
                    _other => {
                        discard_to_eol(inp);
                    }
                }
            }
        }
    }
}

// Read and discard tokens until we find ☛☛<expected_cmd> at the start
// of a line or at the start of input. The expected_cmd argument is
// the literal command name we expect to find.
fn advance_to_meta<'src, 'p, I, E>(
    expected_cmd: [GlyphShape; 3],
    inp: &mut InputRef<'src, 'p, I, E>,
) -> Result<Option<Cursor<'src, 'p, I>>, E::Error>
where
    I: Input<'src, Token = Tok, Span = chumsky::span::SimpleSpan>,
    E: extra::ParserExtra<'src, I>,
{
    use super::Script;
    loop {
        let Some(before) = advance_to_double_hand(inp) else {
            // There are no more ☛☛
            return Ok(None);
        };
        match inp.next_maybe().as_deref() {
            found @ Some(Tok(Elevated {
                inner: TokenValue::SymexSyllable(actual_cmd),
                script: Script::Normal,
            })) => {
                if actual_cmd.as_slice() == expected_cmd.as_slice() {
                    return Ok(Some(before));
                } else if actual_cmd.as_slice() == META_COMMAND_EMD.as_slice() {
                    // We know we were not looking for EMD.  Hence
                    // we have seen ☛☛EMD before ☛☛DEF.  This is
                    // an error.
                    return Err(LabelError::<I, _>::expected_found(
                        [DefaultExpected::SomethingElse],
                        found.cloned().map(Into::into),
                        inp.span_since(&before),
                    ));
                }
                // Otherwise some other metacommand
                // (e.g. ☛☛DECIMAL).  Ignore.
            }
            None => {
                return if expected_cmd.as_slice() == META_COMMAND_EMD.as_slice() {
                    // EOF inside a macro body.  This is an error.
                    Err(LabelError::<I, _>::expected_found(
                        [DefaultExpected::SomethingElse],
                        None,
                        inp.span_since(&before),
                    ))
                } else {
                    // EOF while looking for ☛☛DEF.
                    Ok(None)
                };
            }
            Some(_other_tok) => {
                discard_to_eol(inp);
            }
        }
    }
}

impl<'src, I, E> ExtParser<'src, I, Vec<SimpleSpan>, E> for UnparsedMacroDefinitionsParser_
where
    I: Input<'src, Token = Tok, Span = chumsky::span::SimpleSpan>,
    E: extra::ParserExtra<'src, I>,
{
    fn parse(&self, inp: &mut InputRef<'src, '_, I, E>) -> Result<Vec<SimpleSpan>, E::Error> {
        let mut macros = Vec::new();
        while let Some(before) = advance_to_meta(META_COMMAND_DEF, inp)? {
            let found_end_of_definition = advance_to_meta(META_COMMAND_EMD, inp)?.is_some();
            macros.push(inp.span_since(&before));
            if !found_end_of_definition {
                break;
            }
        }
        Ok(macros)
    }
}

pub(crate) type UnparsedMacroDefinitionsParser = Ext<UnparsedMacroDefinitionsParser_>;

pub(crate) fn unparsed_macro_definitions_parser() -> UnparsedMacroDefinitionsParser {
    Ext(UnparsedMacroDefinitionsParser_)
}

fn parse_unparsed_macro_definitions<'src, 'state>(
    source_file_body: &'src str,
    mut macros: Vec<SimpleSpan>,
    state: &'state mut State<'src>,
) -> Result<MyErrorVec<'src>, MyErrorVec<'src>>
where
    'src: 'state,
{
    fn convert_errors<T>(input: HashMap<SimpleSpan, Vec<T>>) -> Vec<T> {
        let mut tmp: Vec<(SimpleSpan, Vec<T>)> = input.into_iter().collect();
        tmp.sort_by_key(|(span, _)| span.start);
        tmp.into_iter().flat_map(|(_span, errs)| errs).collect()
    }

    let macro_count: usize = macros.len();
    let full_definition_parser = macro_definition();
    let mut per_definition_errors: HashMap<SimpleSpan, MyErrorVec<'src>> = HashMap::new();

    // `macros` contains the spans of all the macro definitions in the
    // input.  Programs are not required to define a macro before
    // calling it, so we may not be able, yet, to parse the body of
    // the first macro definition.  Instead, we try to parse them one
    // by one, and when we find one that we can parse, we accept it.
    //
    // If we cannot parse a macro, we continue, trying to parse the
    // remaining macro definitions.  We loop until either all
    // definitions were parsed or we cannot parse any of the remaining
    // macro definitions.
    let mut iteration_number: usize = 0;
    while !macros.is_empty() {
        assert!(
            iteration_number < macro_count,
            "algorithm is not making progress; this is iteration {iteration_number} but there were only {macro_count} macros to parse"
        );
        iteration_number += 1;

        let mut still_todo: Vec<SimpleSpan> = Vec::with_capacity(macros.len());
        let mut any_success = false;
        // Try to parse each of the macro definitions we have not yet
        // been able to parse (or have not yet attempted to parse).
        for macro_def_span in macros.drain(0..) {
            let (maybe_parsed, errors): (Option<MacroDefinition>, MyErrorVec) =
                parse_single_macro_definition(
                    &full_definition_parser,
                    source_file_body,
                    macro_def_span,
                    state,
                );
            per_definition_errors.insert(macro_def_span, errors);
            if let Some(macro_def) = maybe_parsed {
                // We parsed this one; record the fact that we made
                // progress in this iteration and record the
                // definition itself.
                any_success = true;
                // We record the macro definition in `state` so that
                // later invocations of `full_definition_parser` can
                // use the known macro definitions in its attempt to
                // parse this macro definition.
                state.define_macro(macro_def);
            } else {
                // Not successful this time; try again in the next
                // iteration if there is one.
                still_todo.push(macro_def_span);
            }
        }
        if any_success {
            // We made progress, so there will be another iteration.
            macros.extend(still_todo);
        } else {
            // We can no longer make progress.  There are macro
            // definitions that we cannot parse.
            return Err(convert_errors(per_definition_errors));
        }
    }
    // We have parsed all the macro definitions.  But we may still
    // have diagnostics, so return those.
    Ok(convert_errors(per_definition_errors))
}

/// Extract macrs defined in `source_file_body` and record them in
/// `state`.  Return Ok if all macro definitions can be parsed, Err if
/// at least one cannot.  In both the success and failure case, return
/// any diagnostics the parsers produced.
pub(crate) fn parse_unparsed_macro_definitions_only<'src, 'state>(
    source_file_body: &'src str,
    state: &'state mut State<'src>,
) -> Result<MyErrorVec<'src>, MyErrorVec<'src>>
where
    'src: 'state,
{
    let span_extraction_parser = unparsed_macro_definitions_parser();
    match tokenize_and_parse_with(source_file_body, 0, state, span_extraction_parser) {
        (None, errors) => Err(errors),
        (Some(macros), mut errors) => {
            match parse_unparsed_macro_definitions(source_file_body, macros, state) {
                Ok(mut new_errors) => {
                    errors.extend(new_errors.drain(0..));
                    Ok(errors)
                }
                Err(mut new_errors) => {
                    errors.extend(new_errors.drain(0..));
                    Err(errors)
                }
            }
        }
    }
}

// Exposed for testing.
fn macro_definition_dummy_parameter<'a, I>()
-> impl Parser<'a, I, MacroParameter, ExtraWithoutContext<'a>>
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    // The TX-2 Users Handbook section 6-4.4 ("DUMMY PARAMETERS")
    // doesn't disallow spaces in macro argument names.
    (macro_terminator().then(named_symbol(SymexSyllableRule::Multiple, Script::Normal))).map_with(
        |(terminator, symbol), extra| MacroParameter {
            name: symbol,
            span: extra.span(),
            preceding_terminator: terminator,
        },
    )
}

fn macro_definition_dummy_parameters<'a, I>()
-> impl Parser<'a, I, MacroDummyParameters, ExtraWithoutContext<'a>>
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    choice((
        macro_definition_dummy_parameter()
            .repeated()
            .at_least(1)
            .collect::<Vec<_>>()
            .map(MacroDummyParameters::OneOrMore),
        macro_terminator().map(MacroDummyParameters::Zero),
        empty().to(MacroDummyParameters::Bare),
    ))
}

/// Macros are described in section 6-4 of the TX-2 User Handbook.
pub(super) fn macro_definition<'src, I>()
-> impl Parser<'src, I, MacroDefinition, ExtraWithoutContext<'src>> + use<'src, I>
where
    I: Input<'src, Token = Tok, Span = Span> + ValueInput<'src>,
{
    let g = grammar();
    named_metacommand(Metacommand::DefineMacro)
        .ignore_then(
            named_symbol(SymexSyllableRule::Multiple, Script::Normal).labelled("macro name"), // the macro's name (# is not allowed)
        )
        .then(macro_definition_dummy_parameters())
        .then_ignore(end_of_line())
        .then(macro_body(&g))
        .then_ignore(named_metacommand(Metacommand::EndMacroDefinition))
        .try_map(|((name, params), body), span| {
            Ok(MacroDefinition {
                name,
                params,
                body,
                span,
            })
        })
    // We don't parse end-of-line here because all metacommands are supposed
    // to be followed by end-of-line.
}

fn parse_single_macro_definition<'source, 'state, P>(
    macro_definition_parser: &P,
    whole_source: &'source str,
    macro_definition_span: SimpleSpan,
    state: &'state mut State<'source>,
) -> (Option<MacroDefinition>, Vec<MyError<'source, Mi>>)
where
    P: Parser<'source, Mi, MacroDefinition, ExtraWithoutContext<'source>>,
{
    let macro_def_span_begin: usize = macro_definition_span.start;
    let macro_def_span_end: usize = macro_definition_span.end;
    let macro_definition_source_fragment = &whole_source[macro_def_span_begin..macro_def_span_end];

    let spanned_tokens = tokenize(
        macro_definition_source_fragment,
        macro_definition_span.start,
    );
    let end_span: SimpleSpan = spanned_tokens
        .iter()
        .map(|(_, span)| span.end)
        .max()
        .map_or_else(
            || SimpleSpan::new(macro_definition_span.end, macro_definition_span.end),
            |end| SimpleSpan::new(end, end),
        );
    let token_stream: Mi = Stream::from_iter(spanned_tokens).map(end_span, |unchanged| unchanged);
    macro_definition_parser
        .parse_with_state(token_stream, state)
        .into_output_errors()
}

/// Macro terminators are described in section 6-4.5 of the TX-2 User Handbook.
fn macro_terminator<'a, I>() -> impl Parser<'a, I, Tok, ExtraWithoutContext<'a>>
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    fn normal_tok(value: TokenValue) -> Tok {
        Tok::new(elevate(Script::Normal, value))
    }

    // This list of 16 allowed terminators is exhaustive, see section
    // 6-4.5 of the TX-2 User Handbook.
    //
    // ☛ , = →  | ⊃ ≡ ~ < > ∩ ∪ / × ∨ ∧
    //
    // The second symbol, in my scanned copy of the Users Handbook
    // (page 6-31 of the Nov 1963 Users Handbook), looks like either a
    // comma or a dot/full-stop/period.  Since a dot is valid in a
    // symex name, and because the symbol seems to be taller than it
    // is wide, I'm going to assume it is a comma.
    //
    // They are actually hard to distinguish in the copy of the Users
    // Handbook I have.  But, looking at page 011 of Leonard
    // Kleinrock's listing for his network simulator, the `HP OS`
    // macro is definitely using as a separator a symbol that lives on
    // the line.  If you look a little further below on the same
    // page, the third instruction in the body of the `MV MX` macro
    // body contains both a dot and a comma.  The dot is definitely
    // above the line and looks rounder.  So I conclude that the
    // separator character is a comma.
    choice((
        just(normal_tok(TokenValue::Hand)),
        just(normal_tok(TokenValue::Comma)),
        just(normal_tok(TokenValue::Equals)),
        just(normal_tok(TokenValue::Arrow)),
        just(normal_tok(TokenValue::Pipe)),
        just(normal_tok(TokenValue::ProperSuperset)),
        just(normal_tok(TokenValue::IdenticalTo)),
        just(normal_tok(TokenValue::Tilde)),
        just(normal_tok(TokenValue::LessThan)),
        just(normal_tok(TokenValue::GreaterThan)),
        just(normal_tok(TokenValue::Intersection)),
        just(normal_tok(TokenValue::Union)),
        just(normal_tok(TokenValue::Solidus)),
        just(normal_tok(TokenValue::Times)),
        just(normal_tok(TokenValue::LogicalOr)),
        just(normal_tok(TokenValue::LogicalAnd)),
    ))
    .labelled("macro terminator")
}

fn macro_body<'a, 'b, I>(
    grammar: &Grammar<'a, 'b, I>,
) -> impl Parser<'a, I, MacroBody, ExtraWithoutContext<'a>> + use<'a, 'b, I>
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    let parser = (macro_body_line(grammar).then_ignore(end_of_line()))
        .repeated()
        .collect::<Vec<MacroBodyLine>>()
        .map(MacroBody::from);
    parser.labelled("macro body")
}

fn macro_body_line<'a, 'b, I>(
    grammar: &Grammar<'a, 'b, I>,
) -> impl Parser<'a, I, MacroBodyLine, ExtraWithoutContext<'a>> + use<'a, 'b, I>
where
    I: Input<'a, Token = Tok, Span = Span> + ValueInput<'a>,
{
    choice((
        macro_invocation().map(MacroBodyLine::Expansion),
        grammar.assignment.clone().map(MacroBodyLine::Equality),
        grammar
            .tagged_program_instruction
            .clone()
            .map(MacroBodyLine::Instruction),
    ))
}

pub(super) fn macro_invocation<'src, I>()
-> impl Parser<'src, I, MacroInvocation, ExtraWithoutContext<'src>>
where
    I: Input<'src, Token = Tok, Span = Span> + ValueInput<'src>,
{
    Ext(MacroInvocationParser::default())
}

type ParsedMacroArg = Option<MacroParameterValue>;

fn macro_terminator_operator(token: &Tok, script_ecpected: Script) -> Option<Operator> {
    if token.script() == script_ecpected {
        match token.value() {
            TokenValue::Solidus => Some(Operator::Divide),
            TokenValue::Times => Some(Operator::Multiply),
            TokenValue::LogicalOr => Some(Operator::LogicalOr),
            TokenValue::LogicalAnd => Some(Operator::LogicalAnd),
            _ => None,
        }
    } else {
        None
    }
}

fn split_macro_argument(
    script: Script,
    expr: ArithmeticExpression,
    later_params: &[MacroParameter],
) -> Vec<ArithmeticExpression> {
    let mut later_params = later_params.iter();
    let mut next_param = later_params.next();
    let mut current = ArithmeticExpression::from(expr.first);
    let mut result = Vec::new();

    for (operator, atom) in expr.tail {
        if next_param.is_some_and(|param| {
            macro_terminator_operator(&param.preceding_terminator, script) == Some(operator)
        }) {
            result.push(current);
            current = ArithmeticExpression::from(atom);
            next_param = later_params.next();
        } else {
            current.tail.push((operator, atom));
        }
    }
    result.push(current);
    result
}

fn is_macro_argument_boundary(token: &Tok) -> bool {
    matches!(
        (token.script(), token.value()),
        (_, TokenValue::Newline)
            | (
                Script::Normal,
                TokenValue::RightBrace | TokenValue::RightParen
            )
    )
}

pub(super) struct MacroInvocationParser<'src, I>
where
    I: Input<'src, Token = Tok, Span = Span> + ValueInput<'src>,
{
    expr_parser: Boxed<'src, 'src, I, (Span, ParsedMacroArg), ExtraWithoutContext<'src>>,
    defined_macro_name_parser: Boxed<'src, 'src, I, MacroDefinition, ExtraWithoutContext<'src>>,
}

impl<'src, I> MacroInvocationParser<'src, I>
where
    I: Input<'src, Token = Tok, Span = Span> + ValueInput<'src>,
{
    pub(super) fn new(
        expr_parser: Boxed<'src, 'src, I, (Span, ParsedMacroArg), ExtraWithoutContext<'src>>,
        defined_macro_name_parser: Boxed<'src, 'src, I, MacroDefinition, ExtraWithoutContext<'src>>,
    ) -> Self {
        Self {
            expr_parser,
            defined_macro_name_parser,
        }
    }
}

impl<'src, I> Default for MacroInvocationParser<'src, I>
where
    I: Input<'src, Token = Tok, Span = Span> + ValueInput<'src>,
{
    fn default() -> Self {
        Self {
            expr_parser: maybe_hold()
                .then(maybe_defer())
                .then(arithmetic_expression_in_any_script_allowing_spaces())
                .then(maybe_defer())
                .or_not()
                .map_with(|got, extra| match got {
                    Some((((maybe_hold, leading_defer), (span, script, expr)), trailing_defer)) => {
                        let holdbit = maybe_hold.unwrap_or(HoldBit::Unspecified);
                        let defer_span = leading_defer.or(trailing_defer);
                        if holdbit == HoldBit::Unspecified && defer_span.is_none() {
                            (span, Some(MacroParameterValue::Value(script, expr)))
                        } else {
                            (
                                extra.span(),
                                Some(MacroParameterValue::Fragments {
                                    holdbit,
                                    defer_span,
                                    fragments: vec![(script, expr)],
                                }),
                            )
                        }
                    }
                    None => (extra.span(), None),
                })
                .boxed(),
            defined_macro_name_parser: defined_macro_name().boxed(),
        }
    }
}

struct MacroArgValue(HoldBit, Option<Span>, Vec<(Script, ArithmeticExpression)>);

impl<'src, I> ExtParser<'src, I, MacroInvocation, ExtraWithoutContext<'src>>
    for MacroInvocationParser<'src, I>
where
    I: Input<'src, Token = Tok, Span = Span> + ValueInput<'src>,
{
    fn parse(
        &self,
        inp: &mut InputRef<'src, '_, I, ExtraWithoutContext<'src>>,
    ) -> Result<
        MacroInvocation,
        <Full<Rich<'src, Tok>, State<'src>, ()> as ParserExtra<'src, I>>::Error,
    > {
        const NO_FRAGMENTS: [(Script, ArithmeticExpression); 0] = [];

        let before = inp.cursor();
        let macro_def: MacroDefinition = inp.parse(&self.defined_macro_name_parser)?;
        let param_defs: Vec<MacroParameter> = match macro_def.params {
            MacroDummyParameters::Zero(ref expected) => {
                if let Some(got) = inp.next_maybe().as_deref() {
                    if got == expected {
                        Vec::new()
                    } else {
                        return Err(Rich::custom(
                            inp.span_since(&before),
                            format!(
                                "expected macro name {} to be followed a terminator {} but got {}",
                                macro_def.name, expected, got
                            ),
                        ));
                    }
                } else {
                    return Err(Rich::custom(
                        inp.span_since(&before),
                        format!(
                            "expected macro name {} to be followed a terminator {}",
                            macro_def.name, expected
                        ),
                    ));
                }
            }
            MacroDummyParameters::Bare => Vec::new(),
            MacroDummyParameters::OneOrMore(ref params) => params.clone(),
        };
        let mut param_values: MacroParameterBindings = Default::default();
        let mut param_index = 0;
        while param_index < param_defs.len() {
            let param_def = &param_defs[param_index];
            let before = inp.cursor();
            if let Some(got) = inp.peek_maybe().as_deref() {
                if is_macro_argument_boundary(got) {
                    param_values.insert(param_def.name.clone(), inp.span_since(&before), None);
                    param_index += 1;
                    continue;
                }

                if got != &param_def.preceding_terminator
                    && param_defs[param_index + 1..]
                        .iter()
                        .any(|later| got == &later.preceding_terminator)
                {
                    param_values.insert(param_def.name.clone(), inp.span_since(&before), None);
                    param_index += 1;
                    continue;
                }

                let got = inp
                    .next_maybe()
                    .expect("peek_maybe returned a token")
                    .into_inner();

                let span = inp.span_since(&before);
                if got == param_def.preceding_terminator {
                    let parsed_arg = if inp.peek_maybe().as_deref()
                        == Some(&Tok(Elevated {
                            script: Script::Normal,
                            inner: TokenValue::LeftParen,
                        })) {
                        let checkpoint = inp.save();
                        let nested_start = inp.cursor();
                        inp.next_maybe();
                        match self.parse(inp) {
                            Ok(invocation)
                                if inp.peek_maybe().as_deref()
                                    == Some(&Tok(Elevated {
                                        script: Script::Normal,
                                        inner: TokenValue::RightParen,
                                    })) =>
                            {
                                inp.next_maybe();
                                (
                                    inp.span_since(&nested_start),
                                    Some(MacroParameterValue::Expansion(Box::new(invocation))),
                                )
                            }
                            Ok(_) | Err(_) => {
                                inp.rewind(checkpoint);
                                inp.parse(&self.expr_parser)?
                            }
                        }
                    } else {
                        inp.parse(&self.expr_parser)?
                    };
                    match parsed_arg {
                        (
                            _,
                            Some(
                                value @ (MacroParameterValue::Value(_, _)
                                | MacroParameterValue::Fragments { .. }),
                            ),
                        ) => {
                            let (argument_holdbit, argument_defer_span, script, expr) = match value
                            {
                                MacroParameterValue::Value(script, expr) => {
                                    (HoldBit::Unspecified, None, script, expr)
                                }
                                MacroParameterValue::Fragments {
                                    holdbit,
                                    defer_span,
                                    mut fragments,
                                } => {
                                    let (script, expr) = fragments
                                        .pop()
                                        .expect("parsed macro argument has one fragment");
                                    assert_eq!(fragments, NO_FRAGMENTS);
                                    (holdbit, defer_span, script, expr)
                                }
                                MacroParameterValue::Expansion(_) => unreachable!(),
                            };
                            let split_expressions =
                                split_macro_argument(script, expr, &param_defs[param_index + 1..]);
                            let split_count = split_expressions.len();
                            let mut argument_values: Vec<MacroArgValue> = split_expressions
                                .into_iter()
                                .enumerate()
                                .map(|(index, expr)| {
                                    let hold = if index == 0 {
                                        argument_holdbit
                                    } else {
                                        HoldBit::Unspecified
                                    };
                                    let defer_span = if index + 1 == split_count {
                                        argument_defer_span
                                    } else {
                                        None
                                    };
                                    MacroArgValue(hold, defer_span, vec![(script, expr)])
                                })
                                .collect();
                            let next_param_index = param_index + argument_values.len();
                            while inp
                                .peek_maybe()
                                .as_deref()
                                .is_some_and(|token| !is_macro_argument_boundary(token))
                                && param_defs.get(next_param_index).is_none_or(|next_param| {
                                    inp.peek_maybe().as_deref()
                                        != Some(&next_param.preceding_terminator)
                                })
                            {
                                let checkpoint = inp.save();
                                match inp.parse(&self.expr_parser)? {
                                    (_, Some(MacroParameterValue::Value(script, expr))) => {
                                        argument_values
                                            .last_mut()
                                            .expect("there is at least one argument")
                                            .2
                                            .push((script, expr));
                                    }
                                    (
                                        _,
                                        Some(MacroParameterValue::Fragments {
                                            holdbit,
                                            defer_span,
                                            fragments,
                                        }),
                                    ) => {
                                        let current = argument_values
                                            .last_mut()
                                            .expect("there is at least one argument");
                                        current.0 = match (current.0, holdbit) {
                                            (HoldBit::Unspecified, supplied) => supplied,
                                            (body, HoldBit::Unspecified) => body,
                                            (body, supplied) if body == supplied => body,
                                            (body, supplied) => panic!(
                                                "macro argument hold bit {body:?} conflicts with {supplied:?}"
                                            ),
                                        };
                                        current.1 = current.1.or(defer_span);
                                        current.2.extend(fragments);
                                    }
                                    _ => {
                                        inp.rewind(checkpoint);
                                        break;
                                    }
                                }
                            }
                            for MacroArgValue(holdbit, defer_span, fragments) in argument_values {
                                let argument_start = fragments
                                    .first()
                                    .expect("argument is not empty")
                                    .1
                                    .span()
                                    .start;
                                let argument_end = defer_span.map_or_else(
                                    || {
                                        fragments
                                            .last()
                                            .expect("argument is not empty")
                                            .1
                                            .span()
                                            .end
                                    },
                                    |span| span.end,
                                );
                                let argument_span = Span::from(argument_start..argument_end);
                                let value = if fragments.len() == 1
                                    && holdbit == HoldBit::Unspecified
                                    && defer_span.is_none()
                                {
                                    let (script, expr) = fragments
                                        .into_iter()
                                        .next()
                                        .expect("argument is not empty");
                                    MacroParameterValue::Value(script, expr)
                                } else {
                                    MacroParameterValue::Fragments {
                                        holdbit,
                                        defer_span,
                                        fragments,
                                    }
                                };
                                param_values.insert(
                                    param_defs[param_index].name.clone(),
                                    argument_span,
                                    Some(value),
                                );
                                param_index += 1;
                            }
                        }
                        (span, Some(expansion @ MacroParameterValue::Expansion(_))) => {
                            param_values.insert(param_def.name.clone(), span, Some(expansion));
                            param_index += 1;
                        }
                        (span, None) => {
                            // Record the fact that this parameter was missing.
                            param_values.insert(param_def.name.clone(), span, None);
                            param_index += 1;
                        }
                    }
                } else {
                    return Err(Rich::custom(
                        span,
                        format!(
                            "in invocation of macro {}, expected macro terminator {} before parameter {} but got {}",
                            macro_def.name, param_def.preceding_terminator, param_def.name, got
                        ),
                    ));
                }
            } else {
                let span = inp.span_since(&before);
                param_values.insert(param_def.name.clone(), span, None);
                param_index += 1;
            }
        }
        Ok(MacroInvocation {
            macro_def,
            param_values,
        })
    }
}

pub(super) fn defined_macro_name<'src, I>()
-> impl Parser<'src, I, MacroDefinition, ExtraWithoutContext<'src>>
where
    I: Input<'src, Token = Tok, Span = Span> + ValueInput<'src>,
{
    fn mapping<'a>(
        name: &SymbolName,
        state: &State,
        span: Span,
    ) -> Result<MacroDefinition, chumsky::error::Rich<'a, Tok>> {
        match state.get_macro_definition(name) {
            None => Err(Rich::custom(span, format!("unknown macro {name}"))),
            Some(macro_def) => Ok(macro_def.clone()),
        }
    }

    symex::parse_symex(SymexSyllableRule::OneOnly, Script::Normal).try_map_with(|name, extra| {
        let span: Span = extra.span();
        let state: &State = extra.state();
        mapping(&name, state, span)
    })
}

#[cfg(test)]
mod tests {
    use chumsky::prelude::SimpleSpan;

    use crate::collections::OneOrMore;
    use base::{Unsigned36Bit, charset::Script, u36};

    use super::{
        super::{
            super::{
                ast::{
                    ArithmeticExpression, Atom, CommaDelimitedFragment, ConfigValue, EqualityValue,
                    HoldBit, InstructionFragment, InstructionSequence, LiteralValue,
                    SymbolOrLiteral, Tag, TaggedProgramInstruction, UntaggedProgramInstruction,
                },
                glyph::elevate,
                manuscript::{
                    MacroBody, MacroBodyLine, MacroDefinition, MacroDummyParameters,
                    MacroInvocation, MacroParameter, MacroParameterBindings, MacroParameterValue,
                    ManuscriptBlock, SourceFile,
                },
                state::State,
                symbol::SymbolName,
                symtab::{ExplicitDefinition, ExplicitSymbolTable},
            },
            SignedAtom, grammar,
            lexer::{Token, TokenValue},
            tests::{
                assignment_of_literal, atom_to_fragment, no_state_setup, notags,
                parse_source_file_successfully, parse_successfully_with, parse_with, span,
            },
        },
        macro_body, macro_definition, macro_definition_dummy_parameter,
        macro_definition_dummy_parameters, macro_invocation,
    };

    #[test]
    fn test_macro_body_accepts_two_lines() {
        let g = grammar();
        parse_successfully_with("SOMETHING\nWORLD\n", macro_body(&g), no_state_setup);
    }

    #[test]
    fn test_macro_body_accepts_empty_macro_body() {
        let input = "";
        let g = grammar();
        let result = parse_with(input, macro_body(&g), no_state_setup);
        assert!(
            result.is_ok(),
            "expected input '{input}' to be accepted but got {result:?}"
        );
    }

    #[cfg(test)]
    fn check_macro_body_symex_span(input: &str, span_expected: SimpleSpan) {
        dbg!(input, &span_expected);
        let g = grammar();
        let parsed_body = parse_successfully_with(input, macro_body(&g), no_state_setup);
        let lines = parsed_body.parsed_body_lines();
        dbg!(&lines);
        match &lines[0] {
            MacroBodyLine::Instruction(TaggedProgramInstruction { span: the_span, .. }) => {
                assert_eq!(the_span, &span_expected, "incorrect span");
            }
            other => {
                panic!("expected first line to be an instruction, got {other:?}");
            }
        }
    }

    #[test]
    fn test_macro_body_generates_symexes_whose_span_does_not_include_newline() {
        check_macro_body_symex_span("R\n", span(0..1));
    }

    #[test]
    fn test_macro_body_generates_symexes_whose_span_does_not_include_comments() {
        check_macro_body_symex_span("W ** this is a comment\n", span(0..1));
    }

    #[test]
    fn test_macro_arg() {
        assert_eq!(
            parse_successfully_with(
                "@hand@A01",
                macro_definition_dummy_parameter(),
                no_state_setup
            ),
            MacroParameter {
                name: SymbolName::from("A01".to_string()),
                span: span(0..9),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Hand))
            }
        );

        assert_eq!(
            parse_successfully_with(
                "@comma@A02",
                macro_definition_dummy_parameter(),
                no_state_setup
            ),
            MacroParameter {
                name: SymbolName::from("A02".to_string()),
                span: span(0..10),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Comma)),
            }
        );

        assert_eq!(
            parse_successfully_with("=A03", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A03".to_string()),
                span: span(0..4),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Equals)),
            }
        );

        assert_eq!(
            parse_successfully_with(
                "@arr@A04",
                macro_definition_dummy_parameter(),
                no_state_setup
            ),
            MacroParameter {
                name: SymbolName::from("A04".to_string()),
                span: span(0..8),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Arrow)),
            }
        );

        assert_eq!(
            // Alternative form for convenience (and consistency with
            // what we allow for tags).
            parse_successfully_with("->A04", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A04".to_string()),
                span: span(0..5),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Arrow)),
            }
        );

        assert_eq!(
            parse_successfully_with("|A05", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A05".to_string()),
                span: span(0..4),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Pipe)),
            }
        );

        assert_eq!(
            parse_successfully_with("⊃A06", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A06".to_string()),
                span: span(0..6),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::ProperSuperset)),
            }
        );

        assert_eq!(
            parse_successfully_with("≡A07", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A07".to_string()),
                span: span(0..6),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::IdenticalTo)),
            }
        );

        assert_eq!(
            parse_successfully_with(
                "@hamb@A07",
                macro_definition_dummy_parameter(),
                no_state_setup
            ),
            MacroParameter {
                name: SymbolName::from("A07".to_string()),
                span: span(0..9),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::IdenticalTo)),
            }
        );

        assert_eq!(
            parse_successfully_with("~A08", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A08".to_string()),
                span: span(0..4),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Tilde)),
            }
        );

        assert_eq!(
            parse_successfully_with("<A09", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A09".to_string()),
                span: span(0..4),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::LessThan)),
            }
        );

        assert_eq!(
            parse_successfully_with(">A10", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A10".to_string()),
                span: span(0..4),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::GreaterThan)),
            }
        );

        assert_eq!(
            parse_successfully_with("∩A11", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A11".to_string()),
                span: span(0..6),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Intersection)),
            }
        );

        assert_eq!(
            parse_successfully_with("∪A12", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A12".to_string()),
                span: span(0..6),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Union)),
            }
        );

        assert_eq!(
            parse_successfully_with("/A13", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A13".to_string()),
                span: span(0..4),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Solidus)),
            }
        );

        assert_eq!(
            parse_successfully_with("×A14", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A14".to_string()),
                span: span(0..5),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Times)),
            }
        );

        assert_eq!(
            parse_successfully_with("∨A15", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A15".to_string()),
                span: span(0..6),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::LogicalOr)),
            }
        );

        assert_eq!(
            parse_successfully_with("∧A16", macro_definition_dummy_parameter(), no_state_setup),
            MacroParameter {
                name: SymbolName::from("A16".to_string()),
                span: span(0..6),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::LogicalAnd)),
            }
        );
    }

    #[test]
    fn test_macro_args() {
        assert_eq!(
            parse_successfully_with(
                "=X@hand@YZ@arr@P",
                macro_definition_dummy_parameters(),
                no_state_setup
            ),
            MacroDummyParameters::OneOrMore(vec![
                MacroParameter {
                    name: SymbolName::from("X".to_string()),
                    span: span(0..2),
                    preceding_terminator: Token(elevate(Script::Normal, TokenValue::Equals)),
                },
                MacroParameter {
                    name: SymbolName::from("YZ".to_string()),
                    span: span(2..10),
                    preceding_terminator: Token(elevate(Script::Normal, TokenValue::Hand)),
                },
                MacroParameter {
                    name: SymbolName::from("P".to_string()),
                    span: span(10..16),
                    preceding_terminator: Token(elevate(Script::Normal, TokenValue::Arrow)),
                },
            ])
        );
    }

    #[test]
    fn test_macro_definition_with_empty_body() {
        // TBD: where in a macro definition are comments allowed?
        let input = concat!("☛☛DEF MYMACRO≡\n", "☛☛EMD"); // deliberately no terminating newline, see comment in macro_definition().
        dbg!(&input[21..]);
        let got = parse_successfully_with(input, macro_definition(), no_state_setup);
        let expected = MacroDefinition {
            name: SymbolName::from("MYMACRO".to_string()),
            params: MacroDummyParameters::Zero(Token(elevate(
                Script::Normal,
                TokenValue::IdenticalTo,
            ))),
            body: MacroBody::default(),
            span: span(0..30),
        };
        assert_eq!(got, expected);
    }

    #[test]
    fn test_macro_definition_with_trivial_body() {
        let input = concat!(
            "☛☛DEF JUST|Q\n",
            // This macro definition has a one-line body.
            "Q ** This is the only line in the body.\n",
            "☛☛EMD" // deliberately no terminating newline, see comment in macro_definition().
        );
        dbg!(&input[0..57]);
        dbg!(&input[0..66]);
        let got = parse_successfully_with(input, macro_definition(), no_state_setup);
        let expected = MacroDefinition {
            name: SymbolName::from("JUST".to_string()),
            params: MacroDummyParameters::OneOrMore(vec![MacroParameter {
                name: SymbolName::from("Q".to_string()),
                span: span(14..16),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Pipe)),
            }]),
            body: vec![MacroBodyLine::Instruction(
                TaggedProgramInstruction::single(
                    notags(),
                    HoldBit::Unspecified,
                    span(17..18),
                    span(17..18),
                    InstructionFragment::Arithmetic(ArithmeticExpression::from(
                        Atom::SymbolOrLiteral(SymbolOrLiteral::Symbol(
                            Script::Normal,
                            SymbolName::from("Q"),
                            span(17..18),
                        )),
                    )),
                ),
            )]
            .into(),
            span: span(0..66),
        };
        assert_eq!(got, expected);
    }

    #[test]
    fn test_macro_definition_as_entire_source_file() {
        let got = parse_source_file_successfully("☛☛DEF JUST|Q\nQ\n☛☛EMD\n");
        let expected = SourceFile {
            blocks: Default::default(),            // empty
            global_equalities: Default::default(), // no equalities
            macros: [(
                SymbolName::from("JUST".to_string()),
                MacroDefinition {
                    name: SymbolName::from("JUST"),
                    params: MacroDummyParameters::OneOrMore(vec![MacroParameter {
                        name: SymbolName::from("Q"),
                        span: span(14..16),
                        preceding_terminator: Token(elevate(Script::Normal, TokenValue::Pipe)),
                    }]),
                    body: vec![MacroBodyLine::Instruction(
                        TaggedProgramInstruction::single(
                            notags(),
                            HoldBit::Unspecified,
                            span(17..18),
                            span(17..18),
                            InstructionFragment::Arithmetic(ArithmeticExpression::from(
                                Atom::from((span(17..18), Script::Normal, SymbolName::from("Q"))),
                            )),
                        ),
                    )]
                    .into(),
                    span: span(0..28),
                },
            )]
            .into_iter()
            .collect(),
            punch: None,
        };
        assert_eq!(got, expected);
    }

    #[test]
    fn test_parse_macro_invocation() {
        let macro_definition_foo = MacroDefinition {
            name: SymbolName::from("FOO"),
            params: MacroDummyParameters::OneOrMore(vec![MacroParameter {
                name: SymbolName::from("A1"),
                span: span(10..12),
                preceding_terminator: Token(elevate(Script::Normal, TokenValue::Tilde)),
            }]),
            body: vec![MacroBodyLine::Instruction(TaggedProgramInstruction {
                span: span(0..24),
                tags: notags(),
                instruction: UntaggedProgramInstruction::from(OneOrMore::new(
                    CommaDelimitedFragment {
                        leading_commas: None,
                        holdbit: HoldBit::Unspecified,
                        span: span(16..20),
                        fragment: InstructionFragment::Config(ConfigValue {
                            already_superscript: false,
                            expr: ArithmeticExpression::from(Atom::from((
                                span(4..5),
                                Script::Normal,
                                SymbolName::from("X"),
                            ))),
                        }),
                        trailing_commas: None,
                    },
                )),
            })]
            .into(),
            span: span(20..40),
        };
        let set_up_macro_definition = |state: &mut State| {
            state.define_macro(macro_definition_foo.clone());
        };
        let got = parse_successfully_with("FOO~X", macro_invocation(), set_up_macro_definition);

        let mut bindings: MacroParameterBindings = Default::default();
        bindings.insert(
            SymbolName::from("A1"),
            span(4..5),
            Some(MacroParameterValue::Value(
                Script::Normal,
                ArithmeticExpression::from(Atom::from((
                    span(4..5),
                    Script::Normal,
                    SymbolName::from("X"),
                ))),
            )),
        );

        assert_eq!(
            got,
            MacroInvocation {
                macro_def: macro_definition_foo,
                param_values: bindings,
            }
        );
    }

    #[test]
    fn test_parse_macro_invocation_with_omitted_leading_parameter() {
        let parameter = |name: &str, preceding_terminator: Token| MacroParameter {
            name: SymbolName::from(name),
            span: span(0..0),
            preceding_terminator,
        };
        let macro_definition_moveb = MacroDefinition {
            name: SymbolName::from("MOVEB"),
            params: MacroDummyParameters::OneOrMore(vec![
                parameter("A", Token(elevate(Script::Normal, TokenValue::Pipe))),
                parameter("B", Token(elevate(Script::Normal, TokenValue::Times))),
                parameter("C", Token(elevate(Script::Normal, TokenValue::Arrow))),
                parameter("D", Token(elevate(Script::Normal, TokenValue::Times))),
            ]),
            body: MacroBody::from(Vec::new()),
            span: span(0..0),
        };
        let set_up_macro_definition = |state: &mut State| {
            state.define_macro(macro_definition_moveb.clone());
        };

        let got = parse_successfully_with(
            "MOVEB×DESIGNATED→22×PAGE1",
            macro_invocation(),
            set_up_macro_definition,
        );

        assert!(matches!(
            got.param_values.get(&SymbolName::from("A")),
            Some((_, None))
        ));
        let supplied_value = |name: &str| match got.param_values.get(&SymbolName::from(name)) {
            Some((_, Some(MacroParameterValue::Value(_, expr)))) => expr.to_string(),
            _ => panic!("parameter {name} was not supplied"),
        };
        assert_eq!(supplied_value("B"), "DESIGNATED");
        assert_eq!(supplied_value("C"), "22");
        assert_eq!(supplied_value("D"), "PAGE1");
    }

    #[test]
    fn test_macro_parameter_in_pipe_index() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF INDEX|P\n",
            "REX@sub_P@@sub_pipe@@sub_2@0\n",
            "☛☛EMD\n",
            "INDEX|@sub_1@\n",
        ));

        assert_eq!(got.blocks.len(), 1);
        assert_eq!(got.blocks[0].sequences.len(), 1);
        assert_eq!(got.blocks[0].sequences[0].instructions.len(), 1);
    }

    #[test]
    fn test_macro_expansion_inside_macro_body() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF INNER|X\n",
            "LDA X\n",
            "☛☛EMD\n",
            "☛☛DEF OUTER|Y\n",
            "INNER|Y\n",
            "☛☛EMD\n",
            "OUTER|123\n",
        ));

        assert_eq!(got.blocks.len(), 1);
        assert_eq!(got.blocks[0].sequences.len(), 1);
        assert_eq!(got.blocks[0].sequences[0].instructions.len(), 1);
    }

    #[test]
    fn test_mixed_script_macro_parameter() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF MOVE|A→B\n",
            "hLDE A\n",
            "STE B\n",
            "☛☛EMD\n",
            "MOVE|PSPL→VA@sub_alpha@\n",
        ));

        assert_eq!(got.blocks.len(), 1);
        assert_eq!(got.blocks[0].sequences.len(), 1);
        assert_eq!(got.blocks[0].sequences[0].instructions.len(), 2);
        assert_eq!(
            got.blocks[0].sequences[0].instructions[1]
                .instruction
                .fragments
                .len(),
            3
        );
    }

    #[test]
    fn test_nested_macro_as_parameter() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF INNER|P\n",
            "P\n",
            "☛☛EMD\n",
            "☛☛DEF SUBR☛A\n",
            "A\n",
            "☛☛EMD\n",
            "SUBR☛(INNER|4)\n",
        ));

        assert_eq!(got.blocks.len(), 1);
        assert_eq!(got.blocks[0].sequences.len(), 1);
        assert_eq!(got.blocks[0].sequences[0].instructions.len(), 1);
    }

    #[test]
    fn test_nested_sketchpad_macro_as_parameter() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF LGORR☛N×XR=XR2→SUBR→LEXIT\n",
            "0\n",
            "☛☛EMD\n",
            "☛☛DEF SUBR☛A\n",
            "A\n",
            "☛☛EMD\n",
            "SUBR☛(LGORR☛PICBLKS×α=S→CONSOUTSUB)\n",
        ));

        assert_eq!(got.blocks.len(), 1);
        assert_eq!(got.blocks[0].sequences.len(), 1);
        assert_eq!(got.blocks[0].sequences[0].instructions.len(), 1);
    }

    #[test]
    fn test_tagged_macro_invocation() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF FOO|A\n",
            "A\n",
            "☛☛EMD\n",
            "EARLY→\n",
            "LATE→FOO|1\n",
        ));

        let instructions = &got.blocks[0].sequences[0].instructions;
        assert_eq!(instructions.len(), 1);
        assert_eq!(instructions[0].tags.len(), 2);
        assert_eq!(instructions[0].tags[0].name, SymbolName::from("EARLY"));
        assert_eq!(instructions[0].tags[1].name, SymbolName::from("LATE"));
    }

    #[test]
    fn test_hold_bit_in_macro_parameter() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF MOVE|A→B\n",
            "hLDE A\n",
            "STE B\n",
            "☛☛EMD\n",
            "MOVE|LIST+1@sub_beta@→hLIST+1@sub_alpha@\n",
        ));

        let instructions = &got.blocks[0].sequences[0].instructions;
        assert_eq!(instructions.len(), 2);
        assert_eq!(
            instructions[0].instruction.fragments.first().holdbit,
            HoldBit::Hold
        );
        assert_eq!(
            instructions[1]
                .instruction
                .fragments
                .iter()
                .filter(|fragment| fragment.holdbit == HoldBit::Hold)
                .count(),
            1
        );
    }

    #[test]
    fn test_defer_bit_in_macro_parameter() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF JUMP→TARGET\n",
            "JPQ TARGET\n",
            "☛☛EMD\n",
            "JUMP→DEST*\n",
        ));

        let fragments = &got.blocks[0].sequences[0].instructions[0]
            .instruction
            .fragments;
        assert!(fragments.iter().any(|fragment| matches!(
            fragment.fragment,
            InstructionFragment::DeferredAddressing(_)
        )));
    }

    #[test]
    fn test_parse_macro_invocation_with_equality() {
        let got = parse_source_file_successfully(concat!(
            "☛☛DEF MYMACRO≡\n",
            "     X = 1\n",
            // Although this tag ends up in the program twice,
            // this is valid since each the tags in the two macro
            // expansions are separate.
            " T-> 2\n",
            "☛☛EMD",
            "\n",
            // We expand the macro twice.
            "MYMACRO≡\n",
            "MYMACRO≡\n",
        ));

        let symtab: ExplicitSymbolTable = {
            let mut st = ExplicitSymbolTable::default();
            st.define(
                SymbolName::from("X"),
                ExplicitDefinition::Equality(EqualityValue::from((
                    span(30..31),
                    UntaggedProgramInstruction::from(OneOrMore::new(CommaDelimitedFragment {
                        leading_commas: None,
                        holdbit: HoldBit::Unspecified,
                        span: span(30..31),
                        fragment: atom_to_fragment(Atom::from(LiteralValue::from((
                            span(30..31),
                            Script::Normal,
                            u36!(1),
                        )))),
                        trailing_commas: None,
                    })),
                ))),
            )
            .expect("assignment should be valid");
            st
        };

        let the_instruction = TaggedProgramInstruction::single(
            vec![Tag {
                name: SymbolName::from("T"),
                span: span(33..34),
            }],
            HoldBit::Unspecified,
            span(33..38),
            span(37..38),
            InstructionFragment::from((span(37..38), Script::Normal, u36!(2))),
        );

        let expected = SourceFile {
            blocks: vec![ManuscriptBlock {
                origin: None,
                sequences: vec![
                    // The first macro expansion
                    InstructionSequence {
                        local_symbols: Some(symtab.clone()),
                        instructions: vec![the_instruction.clone()],
                    },
                    // The second macro expansion
                    InstructionSequence {
                        local_symbols: Some(symtab.clone()),
                        instructions: vec![the_instruction.clone()],
                    },
                ],
            }],
            // There are no global equalities since the only equality
            // is local to the macro body.
            global_equalities: Default::default(),
            macros: [(
                SymbolName::from("MYMACRO"),
                MacroDefinition {
                    name: SymbolName::from("MYMACRO"),
                    params: MacroDummyParameters::Zero(Token(elevate(
                        Script::Normal,
                        TokenValue::IdenticalTo,
                    ))),
                    body: vec![
                        MacroBodyLine::Equality(assignment_of_literal(
                            "X",
                            span(26..31),
                            LiteralValue::from((span(30..31), Script::Normal, u36!(1))),
                        )),
                        MacroBodyLine::Instruction(the_instruction.clone()),
                    ]
                    .into(),
                    span: span(0..48),
                },
            )]
            .into_iter()
            .collect(),
            punch: None,
        };

        assert_eq!(got, expected,);
    }

    #[test]
    fn test_parse_macro_used_before_defined() {
        // In this test we do not actually invoke OUTER because
        // recursive macros are not yet supported.
        parse_source_file_successfully(concat!(
            "☛☛DEF INNER≡P\n",
            "     P+2\n",
            "☛☛EMD\n",
            "☛☛DEF OUTER≡P\n",
            "     INNER≡(P+1)\n",
            "☛☛EMD\n",
        ));
    }

    #[test]
    fn test_parse_macro_defined_before_used() {
        // In this test we do not actually invoke OUTER because
        // recursive macros are not yet supported.
        parse_source_file_successfully(concat!(
            "☛☛DEF OUTER≡P\n",
            "     INNER≡(P+1)\n",
            "☛☛EMD\n",
            "☛☛DEF INNER≡P\n",
            "     P+2\n",
            "☛☛EMD\n",
        ));
    }

    /// Verify that we can re-define a macro and that the updated
    /// definition takes effect.
    #[test]
    fn test_parse_macro_redefined() {
        fn parse_for_value(first_def: &str, second_def: &str, expression: &str) -> Unsigned36Bit {
            let body: String = format!("{first_def}{second_def}{expression}\n");
            let source_file = parse_source_file_successfully(body.as_str());
            match &source_file.blocks[0].sequences[0].instructions[0]
                .instruction
                .fragments[0]
                .fragment
            {
                InstructionFragment::Arithmetic(ArithmeticExpression {
                    first:
                        SignedAtom {
                            magnitude: Atom::SymbolOrLiteral(SymbolOrLiteral::Literal(literal)),
                            ..
                        },
                    ..
                }) => literal.value(),
                other => {
                    panic!(
                        "Unexpected to get a parse result containing an artithmetic expression, got {other:?}"
                    );
                }
            }
        }

        fn make_macro_def(value: Unsigned36Bit) -> String {
            format!("☛☛DEF MAC≡P\n{value:o}\n☛☛EMD\n")
        }

        // Two different definitions for a macro of the same name,
        // having different bodies.
        let red_val = u36!(0o135);
        let yellow_val = u36!(0o135);
        let to_evaluate = "MAC≡6\n";
        assert_eq!(
            parse_for_value(
                &make_macro_def(red_val),
                &make_macro_def(yellow_val),
                to_evaluate
            ),
            yellow_val
        );
        assert_eq!(
            parse_for_value(
                &make_macro_def(yellow_val),
                &make_macro_def(red_val),
                to_evaluate
            ),
            red_val
        );
    }
}
