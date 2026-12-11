use super::super::glyph::{Elevated, elevate};
use super::*;

const HOLD_NORMAL: Token = Token(Elevated {
    inner: TokenValue::Hold,
    script: Script::Normal,
});
const NOTHOLD_NORMAL: Token = Token(Elevated {
    inner: TokenValue::NotHold,
    script: Script::Normal,
});

fn token_bitposition(script: Script, quarter: String, bit: String) -> Token {
    Token(elevate(script, TokenValue::BitPosition(quarter, bit)))
}

fn token_symex(script: Script, glyphs: Vec<GlyphShape>) -> Token {
    Token(elevate(script, TokenValue::SymexSyllable(glyphs)))
}

fn is_error_token(t: &Token) -> bool {
    matches!(
        t,
        Token(Elevated {
            inner: TokenValue::Error(_),
            ..
        })
    )
}

fn fail_if_error_token(
    accumulator: Result<Vec<Token>, ErrorTokenKind>,
    token: Token,
) -> Result<Vec<Token>, ErrorTokenKind> {
    match (accumulator, token) {
        (Err(e), _)
        | (
            Ok(_),
            Token(Elevated {
                inner: TokenValue::Error(e),
                ..
            }),
        ) => Err(e),
        (Ok(mut tokens), non_error) => {
            tokens.push(non_error);
            Ok(tokens)
        }
    }
}

fn scan_slices(input: &str) -> Result<Vec<(Token, &str)>, ErrorTokenKind> {
    fn fail_if_stringy_error_token<'a>(
        accumulator: Result<Vec<(Token, &'a str)>, ErrorTokenKind>,
        token_and_str: (Token, &'a str),
    ) -> Result<Vec<(Token, &'a str)>, ErrorTokenKind> {
        match (accumulator, token_and_str) {
            (Err(e), _)
            | (
                Ok(_),
                (
                    Token(Elevated {
                        inner: TokenValue::Error(e),
                        ..
                    }),
                    _,
                ),
            ) => Err(e),
            (Ok(mut tokens), non_error) => {
                tokens.push(non_error);
                Ok(tokens)
            }
        }
    }

    dbg!(input);
    dbg!(input.len());

    let mapping = |(t, span): (Token, Span)| -> (Token, &str) { (t, &input[span]) };

    Lexer::new(input)
        .spanned()
        .map(mapping)
        .fold(Ok(Vec::new()), fail_if_stringy_error_token)
}

fn scan_tokens_only(input: &str) -> Result<Vec<Token>, ErrorTokenKind> {
    Lexer::new(input).fold(Ok(Vec::new()), fail_if_error_token)
}

#[cfg(test)]
const fn newline() -> Token {
    Token(elevate(Script::Normal, TokenValue::Newline))
}

#[test]
fn test_lexer_next_newline_rparen() {
    let input = "\n)";
    let mut lex = Lexer::new(input);
    assert_eq!(
        lex.next(),
        Some(Token(elevate(Script::Normal, TokenValue::Newline)))
    );
    assert_eq!(lex.span(), 0..1);
    assert_eq!(
        lex.next(),
        Some(Token(elevate(Script::Normal, TokenValue::RightParen)))
    );
    assert_eq!(lex.span(), 1..2);
    assert_eq!(lex.next(), None);
}

#[test]
fn test_lexer_next_comment() {
    let input = "**X\n";
    let mut lex = Lexer::new(input);
    assert_eq!(
        lex.next(),
        Some(Token(elevate(Script::Normal, TokenValue::Newline)))
    );
    assert_eq!(lex.span(), 3..4);
    assert_eq!(&input[3..4], "\n");
}

#[test]
fn test_lexer_spanned_next_comment() {
    let input = "**X\n";
    let mut lex = Lexer::new(input).spanned();
    assert_eq!(
        lex.next(),
        Some((Token(elevate(Script::Normal, TokenValue::Newline)), 3..4))
    );
    assert_eq!(&input[3..4], "\n");
}

#[test]
fn test_empty_input() {
    assert_eq!(scan_slices(""), Ok(Vec::new()));
}

#[test]
fn test_balanced_braces() {
    assert_eq!(
        scan_slices("{}"),
        Ok(vec![
            (Token(elevate(Script::Normal, TokenValue::LeftBrace)), "{"),
            (Token(elevate(Script::Normal, TokenValue::RightBrace)), "}")
        ])
    );
}

#[test]
fn test_comment_without_content() {
    assert_eq!(scan_slices("**"), Ok(Vec::new()));
}

#[test]
fn test_comment_with_only_newline() {
    assert_eq!(
        scan_slices("**\n"),
        Ok(vec![(
            Token(elevate(Script::Normal, TokenValue::Newline)),
            "\n"
        )])
    );
}

#[test]
fn test_comment_x() {
    assert_eq!(
        scan_slices("**X\n"),
        Ok(vec![(
            Token(elevate(Script::Normal, TokenValue::Newline)),
            "\n"
        )])
    );
}

#[test]
fn test_comment_with_unmatched_rbrace() {
    assert_eq!(
        scan_slices("** THIS } {HELLO} IS A } COMMENT\n"),
        Ok(vec![(newline(), "\n")])
    );
}

#[test]
fn test_unmatched_rbrace() {
    assert_eq!(
        scan_slices("}\n"),
        Ok(vec![
            (Token(elevate(Script::Normal, TokenValue::RightBrace)), "}"),
            (newline(), "\n")
        ])
    );
}

#[test]
fn test_hand_normal() {
    assert_eq!(
        scan_tokens_only("@hand@"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Hand))])
    );
}

#[test]
fn test_hand_superscript() {
    assert_eq!(
        scan_tokens_only("@sup_hand@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Hand))])
    );
}

#[test]
fn test_hand_subscript() {
    assert_eq!(
        scan_tokens_only("@sub_hand@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Hand))])
    );
}

#[test]
fn test_hand_hand_normal() {
    use Script::Normal;
    let input = "@hand@@hand@";
    assert_eq!(&input[1..5], "hand");
    assert_eq!(&input[7..11], "hand");

    assert_eq!(
        scan_slices(input),
        Ok(vec![
            (Token(elevate(Normal, TokenValue::Hand)), "@hand@"),
            (Token(elevate(Normal, TokenValue::Hand)), "@hand@"),
        ])
    );
}

#[test]
fn test_arrow_plain() {
    assert_eq!(
        scan_tokens_only("->"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Arrow))])
    );
    // Since the user has @arr@, @sup_arr@, etc. we don't actually
    // require @sub_minus@@sub_greater@ to be understood as an arrow
    // (though it likely is).
}

#[test]
fn test_double_arrow_plain() {
    use Script::Normal;
    assert_eq!(
        scan_tokens_only("->->"),
        Ok(vec![
            Token(elevate(Normal, TokenValue::Arrow)),
            Token(elevate(Normal, TokenValue::Arrow))
        ])
    );
}

#[test]
fn test_arrow_as_glyph() {
    use Script::*;
    assert_eq!(
        scan_tokens_only("@arr@"),
        Ok(vec![Token(elevate(Normal, TokenValue::Arrow))])
    );

    assert_eq!(
        scan_tokens_only("@sup_arr@"),
        Ok(vec![Token(elevate(Super, TokenValue::Arrow))])
    );
    assert_eq!(
        scan_tokens_only("@sub_arr@"),
        Ok(vec![Token(elevate(Sub, TokenValue::Arrow))])
    );
}

#[test]
fn test_upper_lexer_span() {
    // The purpose of this test is to verify that the lexer
    // returns correct span information for tokens (not starting
    // at position 0) identified by the upper lexer.
    use Script::Normal;
    assert_eq!(
        scan_slices("{->}"),
        Ok(vec![
            (Token(elevate(Normal, TokenValue::LeftBrace)), "{"),
            (Token(elevate(Normal, TokenValue::Arrow)), "->"),
            (Token(elevate(Normal, TokenValue::RightBrace)), "}"),
        ])
    );
}

#[test]
fn test_normal_digits() {
    assert_eq!(
        scan_tokens_only(" 0"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "0".to_string(),
                glyphs: vec![GlyphShape::Digit0],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 1"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "1".to_string(),
                glyphs: vec![GlyphShape::Digit1],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 2"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "2".to_string(),
                glyphs: vec![GlyphShape::Digit2],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 3"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "3".to_string(),
                glyphs: vec![GlyphShape::Digit3],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 4"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "4".to_string(),
                glyphs: vec![GlyphShape::Digit4],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 5"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "5".to_string(),
                glyphs: vec![GlyphShape::Digit5],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 6"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "6".to_string(),
                glyphs: vec![GlyphShape::Digit6],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 7"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "7".to_string(),
                glyphs: vec![GlyphShape::Digit7],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 8"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "8".to_string(),
                glyphs: vec![GlyphShape::Digit8],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only(" 9"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "9".to_string(),
                glyphs: vec![GlyphShape::Digit9],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("10"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "10".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit0],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("11"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "11".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit1],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("12"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "12".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit2],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("13"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "13".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit3],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("14"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "14".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit4],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("15"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "15".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit5],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("16"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "16".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit6],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("17"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "17".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit7],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("18"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "18".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit8],
                has_trailing_dot: false
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("19"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "19".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit9],
                has_trailing_dot: false
            })
        ))])
    );
}

#[test]
fn test_arithemetic_expression_plus() {
    // 1+2 should be lexed as having an infix plus operator, not as
    // two numeric literals with nothing in between.
    assert_eq!(
        scan_tokens_only("1+2"),
        Ok(vec![
            Token(elevate(
                Script::Normal,
                TokenValue::Digits(NumericLiteral {
                    digits: "1".to_string(),
                    glyphs: vec![GlyphShape::Digit1],
                    has_trailing_dot: false
                })
            )),
            Token(elevate(Script::Normal, TokenValue::Plus)),
            Token(elevate(
                Script::Normal,
                TokenValue::Digits(NumericLiteral {
                    digits: "2".to_string(),
                    glyphs: vec![GlyphShape::Digit2],
                    has_trailing_dot: false
                })
            )),
        ])
    );
}

#[test]
fn test_arithemetic_expression_minus() {
    // 2-1 should be lexed as having an infix minus operator, not as
    // two numeric literals with nothing in between.
    assert_eq!(
        scan_tokens_only("2-1"),
        Ok(vec![
            Token(elevate(
                Script::Normal,
                TokenValue::Digits(NumericLiteral {
                    digits: "2".to_string(),
                    glyphs: vec![GlyphShape::Digit2],
                    has_trailing_dot: false
                })
            )),
            Token(elevate(Script::Normal, TokenValue::Minus)),
            Token(elevate(
                Script::Normal,
                TokenValue::Digits(NumericLiteral {
                    digits: "1".to_string(),
                    glyphs: vec![GlyphShape::Digit1],
                    has_trailing_dot: false
                })
            ))
        ])
    );
}

#[test]
fn test_normal_digits_sign() {
    assert_eq!(
        scan_tokens_only("+1"),
        Ok(vec![
            Token(elevate(Script::Normal, TokenValue::Plus)),
            Token(elevate(
                Script::Normal,
                TokenValue::Digits(NumericLiteral {
                    digits: "1".to_string(),
                    glyphs: vec![GlyphShape::Digit1],
                    has_trailing_dot: false
                })
            ))
        ])
    );
    assert_eq!(
        scan_tokens_only("-209"),
        Ok(vec![
            Token(elevate(Script::Normal, TokenValue::Minus)),
            Token(elevate(
                Script::Normal,
                TokenValue::Digits(NumericLiteral {
                    digits: "209".to_string(),
                    glyphs: vec![GlyphShape::Digit2, GlyphShape::Digit0, GlyphShape::Digit9],
                    has_trailing_dot: false
                })
            ))
        ])
    );
}

#[test]
fn test_normal_digits_trailing_dot_ascii() {
    assert_eq!(
        scan_tokens_only(" 20@dot@"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "20".to_string(),
                glyphs: vec![GlyphShape::Digit2, GlyphShape::Digit0],
                has_trailing_dot: true,
            })
        ))])
    );

    assert_eq!(
        scan_tokens_only(" 12."),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "12".to_string(),
                glyphs: vec![GlyphShape::Digit1, GlyphShape::Digit2],
                has_trailing_dot: true,
            })
        ))])
    );
}

#[test]
fn test_normal_digits_trailing_centre_dot() {
    assert_eq!(
        scan_tokens_only("20·"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "20".to_string(),
                glyphs: vec![GlyphShape::Digit2, GlyphShape::Digit0],
                has_trailing_dot: true,
            })
        ))])
    );
    assert_eq!(
        scan_tokens_only("20@dot@"),
        Ok(vec![Token(elevate(
            Script::Normal,
            TokenValue::Digits(NumericLiteral {
                digits: "20".to_string(),
                glyphs: vec![GlyphShape::Digit2, GlyphShape::Digit0],
                has_trailing_dot: true,
            })
        ))])
    );
}

fn number_without_dot(n: &str) -> NumericLiteral {
    let glyphs: Vec<GlyphShape> = n
        .chars()
        .map(|ch| match ch {
            '0' => GlyphShape::Digit0,
            '1' => GlyphShape::Digit1,
            '2' => GlyphShape::Digit2,
            '3' => GlyphShape::Digit3,
            '4' => GlyphShape::Digit4,
            '5' => GlyphShape::Digit5,
            '6' => GlyphShape::Digit6,
            '7' => GlyphShape::Digit7,
            '8' => GlyphShape::Digit8,
            '9' => GlyphShape::Digit9,
            _ => unreachable!("unexpected character {ch}"),
        })
        .collect();

    NumericLiteral {
        digits: n.to_string(),
        glyphs,
        has_trailing_dot: false,
    }
}

fn number_with_dot(n: &str) -> NumericLiteral {
    NumericLiteral {
        has_trailing_dot: true,
        ..number_without_dot(n)
    }
}

#[test]
fn test_subscript_digits_trailing_dot() {
    let input = "@sub_3@@sub_dot@";
    assert_eq!(&input[0..16], input);
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_with_dot("3"))
        ))])
    );
}

fn token_digits(script: Script, literal: NumericLiteral) -> Token {
    Token(elevate(script, TokenValue::Digits(literal)))
}

#[test]
fn test_subscript_digits() {
    let input = "₀₁₂₃₄₅₆₇₈₉";
    assert_eq!(&input[0..30], input);
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("0123456789"))
        ))])
    );
    assert_eq!(
        scan_tokens_only("@sub_0@"),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("0"))
        ))])
    );
    assert_eq!(
        scan_tokens_only("@sub_1@"),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("1"))
        ))])
    );
    assert_eq!(
        scan_tokens_only("@sub_2@"),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("2"))
        ))])
    );
    assert_eq!(
        scan_tokens_only("@sub_3@"),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("3"))
        ))])
    );
    assert_eq!(
        scan_tokens_only("@sub_4@"),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("4"))
        ))])
    );
    assert_eq!(
        scan_tokens_only("@sub_5@"),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("5"))
        ))])
    );
    assert_eq!(
        scan_tokens_only("@sub_6@"),
        Ok(vec![token_digits(Script::Sub, number_without_dot("6"))])
    );
    assert_eq!(
        scan_tokens_only("@sub_7@"),
        Ok(vec![token_digits(Script::Sub, number_without_dot("7"))])
    );
    assert_eq!(
        scan_tokens_only("@sub_8@"),
        Ok(vec![token_digits(Script::Sub, number_without_dot("8"))])
    );
    assert_eq!(
        scan_tokens_only("@sub_9@"),
        Ok(vec![token_digits(Script::Sub, number_without_dot("9"))])
    );

    let input = "@sub_9@@sub_9@";
    assert_eq!(input.len(), 14);
    assert_eq!(&input[0..14], input);
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![token_digits(Script::Sub, number_without_dot("99"))])
    );
}

#[test]
fn test_subscript_numeric_literal_with_minus_sign() {
    assert_eq!(
        scan_tokens_only("₋₄"),
        Ok(vec![
            Token(elevate(Script::Sub, TokenValue::Minus)),
            token_digits(Script::Sub, number_without_dot("4"),)
        ])
    );
}

#[test]
fn test_subscript_numeric_literal_with_plus_sign() {
    assert_eq!(
        scan_tokens_only("₊₄"),
        Ok(vec![
            Token(elevate(Script::Sub, TokenValue::Plus)),
            token_digits(Script::Sub, number_without_dot("4"),)
        ])
    );
}

#[test]
fn test_superscript_digits() {
    let input = "\u{2070}\u{00B9}\u{00B2}\u{00B3}\u{2074}\u{2075}\u{2076}\u{2077}\u{2078}\u{2079}";
    assert_eq!(&input[0..27], input);
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![token_digits(
            Script::Super,
            number_without_dot("0123456789")
        )])
    );
    assert_eq!(
        scan_tokens_only("@sup_0@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("0"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_1@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("1"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_2@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("2"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_3@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("3"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_4@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("4"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_5@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("5"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_6@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("6"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_7@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("7"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_8@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("8"))])
    );
    assert_eq!(
        scan_tokens_only("@sup_9@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("9"))])
    );

    assert_eq!(
        scan_tokens_only("@sup_9@@sup_9@"),
        Ok(vec![token_digits(Script::Super, number_without_dot("99"))])
    );
}

#[test]
fn test_superscript_sign_minus() {
    assert_eq!(
        scan_tokens_only("\u{207B}\u{2074}"),
        Ok(vec![
            Token(elevate(Script::Super, TokenValue::Minus)),
            token_digits(Script::Super, number_without_dot("4"),)
        ])
    );
}

#[test]
fn test_superscript_sign_plus() {
    assert_eq!(
        scan_tokens_only("\u{207A}\u{2074}"),
        Ok(vec![
            Token(elevate(Script::Super, TokenValue::Plus)),
            token_digits(Script::Super, number_without_dot("4"),)
        ])
    );
}

#[cfg(test)]
fn symex_syllable_token(script: Script, name: &str) -> Token {
    let shapes = name
        .chars()
        .map(|ch| {
            char_to_elevated_glyph(ch)
                .expect("should not use this function for uncontrolled Unicode input")
                .get()
                .shape
        })
        .collect();
    Token(elevate(script, TokenValue::SymexSyllable(shapes)))
}

#[cfg(test)]
fn normal_symex_syllable_token(name: &str) -> Token {
    symex_syllable_token(Script::Normal, name)
}

#[cfg(test)]
fn super_symex_syllable_token(name: &str) -> Token {
    symex_syllable_token(Script::Super, name)
}

#[test]
fn test_symex_one_syllable_ae_register_names() {
    assert_eq!(
        scan_tokens_only("A"),
        Ok(vec![normal_symex_syllable_token("A")])
    );
    assert_eq!(
        scan_tokens_only("B"),
        Ok(vec![normal_symex_syllable_token("B")])
    );
    assert_eq!(
        scan_tokens_only("C"),
        Ok(vec![normal_symex_syllable_token("C")])
    );
    assert_eq!(
        scan_tokens_only("D"),
        Ok(vec![normal_symex_syllable_token("D")])
    );
    assert_eq!(
        scan_tokens_only("E"),
        Ok(vec![normal_symex_syllable_token("E")])
    );
}

#[test]
fn test_symex_one_syllable_uppercase_normal() {
    assert_eq!(
        scan_tokens_only("A0"),
        Ok(vec![normal_symex_syllable_token("A0")])
    );
    assert_eq!(
        scan_tokens_only("A02"),
        Ok(vec![normal_symex_syllable_token("A02")])
    );
    assert_eq!(
        scan_tokens_only("BB"),
        Ok(vec![normal_symex_syllable_token("BB")])
    );
    assert_eq!(
        scan_tokens_only("CX"),
        Ok(vec![normal_symex_syllable_token("CX")])
    );
}

#[test]
fn test_symex_one_syllable_lowercase_normal() {
    assert_eq!(
        scan_tokens_only("xyz"),
        Ok(vec![normal_symex_syllable_token("xyz")])
    );
    assert_eq!(
        scan_tokens_only("ijknpqtwxyz"),
        Ok(vec![normal_symex_syllable_token("ijknpqtwxyz")])
    );
}

#[test]
fn test_symex_one_syllable_greek() {
    assert_eq!(
        scan_tokens_only("βαγεΔλ"),
        Ok(vec![normal_symex_syllable_token("βαγεΔλ")])
    );
}

#[test]
fn test_comma() {
    assert_eq!(
        scan_tokens_only(","),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Comma))])
    );
    assert_eq!(
        scan_tokens_only("@sup_comma@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Comma))])
    );
    assert_eq!(
        scan_tokens_only("@sub_comma@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Comma))])
    );
}

#[test]
fn test_equals() {
    let input = "FOO BAR = 1 ** This is an equality\n";
    assert_eq!(&input[10..11], "1");
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![
            normal_symex_syllable_token("FOO"),
            normal_symex_syllable_token("BAR"),
            Token(elevate(Script::Normal, TokenValue::Equals)),
            token_digits(Script::Normal, number_without_dot("1")),
            newline(),
        ])
    );
}

#[test]
fn test_pipe() {
    assert_eq!(
        scan_tokens_only("    START|"),
        Ok(vec![
            normal_symex_syllable_token("START"),
            Token(elevate(Script::Normal, TokenValue::Pipe)),
        ])
    );
}

#[test]
fn test_hold() {
    assert_eq!(scan_tokens_only("h"), Ok(vec![HOLD_NORMAL,]));
    assert_eq!(scan_tokens_only(":"), Ok(vec![HOLD_NORMAL,]));
}

#[test]
fn test_nothold() {
    assert_eq!(scan_tokens_only("\u{0305}h"), Ok(vec![NOTHOLD_NORMAL,]));
    assert_eq!(scan_tokens_only("ℏ"), Ok(vec![NOTHOLD_NORMAL,]));
}

#[test]
fn test_hold_does_not_combine_with_symex() {
    assert_eq!(
        scan_tokens_only("whx"),
        Ok(vec![
            normal_symex_syllable_token("w"),
            HOLD_NORMAL, // the h
            normal_symex_syllable_token("x"),
        ])
    );
}

#[test]
fn test_left_paren() {
    assert_eq!(
        scan_tokens_only("("),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::LeftParen)),])
    );
    assert_eq!(
        scan_tokens_only("@lparen@"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::LeftParen)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_lparen@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::LeftParen)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_lparen@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::LeftParen)),])
    );
}

#[test]
fn test_right_paren() {
    let input = ")";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::RightParen))]),
        "failed to correctly parse '{input}'",
    );

    let input = "@rparen@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::RightParen)),]),
        "failed to correctly parse '{input}'",
    );

    let input = "@sub_rparen@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::RightParen)),]),
        "failed to correctly parse '{input}'",
    );

    let input = "@sup_rparen@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(Script::Super, TokenValue::RightParen)),]),
        "failed to correctly parse '{input}'",
    );
}

#[test]
fn test_proper_superset() {
    use Script::*;
    assert_eq!(
        scan_tokens_only("⊃"),
        Ok(vec![Token(elevate(Normal, TokenValue::ProperSuperset)),])
    );
    // @sup@ is an important corner case, since it is distinct from
    // (say) @sup_sup@
    assert_eq!(
        scan_tokens_only("@sup@"),
        Ok(vec![Token(elevate(Normal, TokenValue::ProperSuperset)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_sup@"),
        Ok(vec![Token(elevate(Super, TokenValue::ProperSuperset)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_sup@"),
        Ok(vec![Token(elevate(Sub, TokenValue::ProperSuperset)),])
    );
}

#[test]
fn test_subset_of() {
    use Script::*;
    assert_eq!(
        scan_tokens_only("⊂"),
        Ok(vec![Token(elevate(Normal, TokenValue::SubsetOf)),])
    );
    // @sup@ is an important corner case, since it is distinct from
    // (say) @sup_sup@
    assert_eq!(
        scan_tokens_only("@subsetof@"),
        Ok(vec![Token(elevate(Normal, TokenValue::SubsetOf)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_subsetof@"),
        Ok(vec![Token(elevate(Super, TokenValue::SubsetOf)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_subsetof@"),
        Ok(vec![Token(elevate(Sub, TokenValue::SubsetOf)),])
    );
}

#[test]
fn test_identical_to() {
    use Script::*;
    assert_eq!(
        scan_tokens_only("≡"),
        Ok(vec![Token(elevate(Normal, TokenValue::IdenticalTo)),])
    );
    assert_eq!(
        scan_tokens_only("@hamb@"),
        Ok(vec![Token(elevate(Normal, TokenValue::IdenticalTo)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_hamb@"),
        Ok(vec![Token(elevate(Super, TokenValue::IdenticalTo)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_hamb@"),
        Ok(vec![Token(elevate(Sub, TokenValue::IdenticalTo)),])
    );
}

#[test]
fn test_tilde() {
    assert_eq!(
        scan_tokens_only("~"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Tilde)),])
    );
    assert_eq!(
        scan_tokens_only("@tilde@"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Tilde)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_tilde@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Tilde)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_tilde@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Tilde)),])
    );
}

#[test]
fn test_less_than() {
    use Script::*;
    assert_eq!(
        scan_tokens_only("<"),
        Ok(vec![Token(elevate(Normal, TokenValue::LessThan)),])
    );
    assert_eq!(
        scan_tokens_only("@lessthan@"),
        Ok(vec![Token(elevate(Normal, TokenValue::LessThan)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_lessthan@"),
        Ok(vec![Token(elevate(Sub, TokenValue::LessThan)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_lessthan@"),
        Ok(vec![Token(elevate(Super, TokenValue::LessThan)),])
    );
}

#[test]
fn test_greater_than() {
    use Script::*;
    assert_eq!(
        scan_tokens_only(">"),
        Ok(vec![Token(elevate(Normal, TokenValue::GreaterThan)),])
    );
    assert_eq!(
        scan_tokens_only("@greaterthan@"),
        Ok(vec![Token(elevate(Normal, TokenValue::GreaterThan)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_greaterthan@"),
        Ok(vec![Token(elevate(Sub, TokenValue::GreaterThan)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_greaterthan@"),
        Ok(vec![Token(elevate(Super, TokenValue::GreaterThan)),])
    );
}

#[test]
fn test_intersection() {
    use Script::*;
    assert_eq!(
        scan_tokens_only("∩"),
        Ok(vec![Token(elevate(Normal, TokenValue::Intersection))])
    );
    assert_eq!(
        scan_tokens_only("@sup_intersection@"),
        Ok(vec![Token(elevate(Super, TokenValue::Intersection))])
    );
    assert_eq!(
        scan_tokens_only("@intersection@"),
        Ok(vec![Token(elevate(Normal, TokenValue::Intersection))])
    );
    assert_eq!(
        scan_tokens_only("@sub_intersection@"),
        Ok(vec![Token(elevate(Sub, TokenValue::Intersection))])
    );
}

#[test]
fn test_union() {
    use Script::*;
    assert_eq!(
        scan_tokens_only("∪"),
        Ok(vec![Token(elevate(Normal, TokenValue::Union))])
    );
    assert_eq!(
        scan_tokens_only("@sup_union@"),
        Ok(vec![Token(elevate(Super, TokenValue::Union))])
    );
    assert_eq!(
        scan_tokens_only("@union@"),
        Ok(vec![Token(elevate(Normal, TokenValue::Union))])
    );
    assert_eq!(
        scan_tokens_only("@sub_union@"),
        Ok(vec![Token(elevate(Sub, TokenValue::Union))])
    );
}

#[test]
fn test_query() {
    assert_eq!(
        scan_tokens_only("?"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Query))])
    );
    assert_eq!(
        scan_tokens_only("@sub_?@"), // not @sub_query@
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Query))])
    );
    assert_eq!(
        scan_tokens_only("@sup_?@"), // not @sup_query@
        Ok(vec![Token(elevate(Script::Super, TokenValue::Query))])
    );
}

#[test]
fn test_solidus() {
    assert_eq!(
        scan_tokens_only("/"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Solidus))])
    );
    assert_eq!(
        scan_tokens_only("@solidus@"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Solidus))])
    );
    assert_eq!(
        scan_tokens_only("@sup_solidus@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Solidus))])
    );
    assert_eq!(
        scan_tokens_only("@sub_solidus@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Solidus))])
    );
}

#[test]
fn test_times() {
    assert_eq!(
        scan_tokens_only("×"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Times)),])
    );
    assert_eq!(
        scan_tokens_only("@times@"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Times)),])
    );
    assert_eq!(
        scan_tokens_only("@sup_times@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Times)),])
    );
    assert_eq!(
        scan_tokens_only("@sub_times@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Times)),])
    );
}

#[test]
fn test_logical_or() {
    assert_eq!(
        scan_tokens_only("∨"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::LogicalOr)),])
    );
}

#[test]
fn test_logical_and() {
    assert_eq!(
        scan_tokens_only("∧"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::LogicalAnd)),])
    );
}

#[test]
fn test_logical_xor() {
    assert_eq!(
        scan_tokens_only("@xor@"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::LogicalXor)),])
    );
    assert_eq!(
        scan_tokens_only("⊻"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::LogicalXor)),])
    );
}

#[test]
fn test_plus() {
    assert_eq!(
        scan_tokens_only("+"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Plus)),])
    );
}

#[test]
fn test_subscript_plus_unicode() {
    assert_eq!(
        scan_tokens_only("\u{208A}"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Plus)),])
    );
}

#[test]
fn test_subscript_plus_named_glyph() {
    assert_eq!(
        scan_tokens_only("@sub_add@"), // @sub_plus@ is not a valid glyph name
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Plus)),])
    );
}

#[test]
fn test_superscript_plus_unicode() {
    assert_eq!(
        scan_tokens_only("\u{207A}"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Plus)),])
    );
}

#[test]
fn test_normal_minus() {
    assert_eq!(
        scan_tokens_only("-"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Minus)),])
    );
}

#[test]
fn test_subscript_minus() {
    assert_eq!(
        scan_tokens_only("@sub_minus@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Minus)),])
    );
}

#[test]
fn test_subscript_named_glyph() {
    assert_eq!(
        scan_tokens_only("\u{208B}"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Minus)),])
    );
}

#[test]
fn test_superscript_minus_named_glyph() {
    assert_eq!(
        scan_tokens_only("@sup_minus@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Minus)),])
    );
}

#[test]
fn test_superscript_minus_unicode() {
    assert_eq!(
        scan_tokens_only("\u{207B}"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Minus)),])
    );
}

#[test]
fn test_annotations_are_ignored() {
    use Script::Normal;
    assert_eq!(
        scan_tokens_only("->[THIS IS AN ANNOTATION]->"),
        Ok(vec![
            Token(elevate(Normal, TokenValue::Arrow)),
            Token(elevate(Normal, TokenValue::Arrow)),
        ])
    );
}

#[test]
fn test_superscript_symex_short() {
    for (input, expected) in [
        ("ᴬ", vec![GlyphShape::A]),
        ("@sup_A@", vec![GlyphShape::A]),
        ("ᴮ", vec![GlyphShape::B]),
        ("@sup_B@", vec![GlyphShape::B]),
        ("ꟲ", vec![GlyphShape::C]), // U+A7F2
        ("@sup_C@", vec![GlyphShape::C]),
        ("ᴰ", vec![GlyphShape::D]),
        ("@sup_D@", vec![GlyphShape::D]),
        ("@sup_E@", vec![GlyphShape::E]),
        ("ᴱ", vec![GlyphShape::E]),
        ("ꟳ", vec![GlyphShape::F]),
        ("@sup_F@", vec![GlyphShape::F]),
        ("@sup_G@", vec![GlyphShape::G]),
        ("ᴳ", vec![GlyphShape::G]),
        ("@sup_G@", vec![GlyphShape::G]),
        ("ᴴ", vec![GlyphShape::H]),
        ("@sup_H@", vec![GlyphShape::H]),
        ("ᴵ", vec![GlyphShape::I]),
        ("@sup_I@", vec![GlyphShape::I]),
        ("ᴶ", vec![GlyphShape::J]),
        ("@sup_J@", vec![GlyphShape::J]),
        ("ᴷ", vec![GlyphShape::K]),
        ("@sup_K@", vec![GlyphShape::K]),
        ("ᴸ", vec![GlyphShape::L]),
        ("@sup_L@", vec![GlyphShape::L]),
        ("ᴹ", vec![GlyphShape::M]),
        ("@sup_M@", vec![GlyphShape::M]),
        ("ᴺ", vec![GlyphShape::N]),
        ("@sup_N@", vec![GlyphShape::N]),
        ("ᴼ", vec![GlyphShape::O]),
        ("@sup_O@", vec![GlyphShape::O]),
        ("ᴾ", vec![GlyphShape::P]),
        ("@sup_P@", vec![GlyphShape::P]),
        ("ꟴ", vec![GlyphShape::Q]),
        ("@sup_Q@", vec![GlyphShape::Q]),
        ("ᴿ", vec![GlyphShape::R]),
        ("@sup_R@", vec![GlyphShape::R]),
        ("@sup_S@", vec![GlyphShape::S]),
        ("ᵀ", vec![GlyphShape::T]),
        ("@sup_T@", vec![GlyphShape::T]),
        ("ᵁ", vec![GlyphShape::U]),
        ("ⱽ", vec![GlyphShape::V]),
        ("@sup_V@", vec![GlyphShape::V]),
        ("ᵂ", vec![GlyphShape::W]),
        ("@sup_W@", vec![GlyphShape::W]),
        // We put a letter before digits so they don't get matched as
        // numeric literals.
        ("@sup_X@\u{2070}", vec![GlyphShape::X, GlyphShape::Digit0]),
        ("@sup_X@@sup_0@", vec![GlyphShape::X, GlyphShape::Digit0]),
        ("@sup_X@\u{00B9}", vec![GlyphShape::X, GlyphShape::Digit1]),
        ("@sup_X@@sup_1@", vec![GlyphShape::X, GlyphShape::Digit1]),
        ("@sup_X@\u{00B2}", vec![GlyphShape::X, GlyphShape::Digit2]),
        ("@sup_X@@sup_2@", vec![GlyphShape::X, GlyphShape::Digit2]),
        ("@sup_X@\u{00B3}", vec![GlyphShape::X, GlyphShape::Digit3]),
        ("@sup_X@@sup_3@", vec![GlyphShape::X, GlyphShape::Digit3]),
        ("@sup_X@\u{2074}", vec![GlyphShape::X, GlyphShape::Digit4]),
        ("@sup_X@@sup_4@", vec![GlyphShape::X, GlyphShape::Digit4]),
        ("@sup_X@\u{2075}", vec![GlyphShape::X, GlyphShape::Digit5]),
        ("@sup_X@@sup_5@", vec![GlyphShape::X, GlyphShape::Digit5]),
        ("@sup_X@\u{2076}", vec![GlyphShape::X, GlyphShape::Digit6]),
        ("@sup_X@@sup_6@", vec![GlyphShape::X, GlyphShape::Digit6]),
        ("@sup_X@\u{2077}", vec![GlyphShape::X, GlyphShape::Digit7]),
        ("@sup_X@@sup_7@", vec![GlyphShape::X, GlyphShape::Digit7]),
        ("@sup_X@\u{2078}", vec![GlyphShape::X, GlyphShape::Digit8]),
        ("@sup_X@@sup_8@", vec![GlyphShape::X, GlyphShape::Digit8]),
        ("@sup_X@\u{2079}", vec![GlyphShape::X, GlyphShape::Digit9]),
        ("@sup_X@@sup_9@", vec![GlyphShape::X, GlyphShape::Digit9]),
        ("@sup_i@", vec![GlyphShape::i]),
        ("@sup_j@", vec![GlyphShape::j]),
        ("@sup_k@", vec![GlyphShape::k]),
        ("@sup_n@", vec![GlyphShape::n]),
        ("@sup_p@", vec![GlyphShape::p]),
        ("@sup_q@", vec![GlyphShape::q]),
        ("@sup_t@", vec![GlyphShape::t]),
        ("@sup_w@", vec![GlyphShape::w]),
        ("@sup_x@", vec![GlyphShape::x]),
        ("@sup_y@", vec![GlyphShape::y]),
        ("@sup_z@", vec![GlyphShape::z]),
        ("@sup_alpha@", vec![GlyphShape::Alpha]),
        ("@sup_beta@", vec![GlyphShape::Beta]),
        ("@sup_gamma@", vec![GlyphShape::Gamma]),
        ("@sup_delta@", vec![GlyphShape::Delta]),
        ("@sup_eps@", vec![GlyphShape::Epsilon]),
        ("@sup_lambda@", vec![GlyphShape::Lambda]),
    ] {
        assert_eq!(
            scan_tokens_only(input),
            Ok(vec![Token(elevate(
                Script::Super,
                TokenValue::SymexSyllable(expected)
            ))]),
            "lexical analysis is incorrect for input '{input}'",
        );
    }
}

#[test]
fn test_xdot() {
    let input = "@sup_X@@sup_dot@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![
            // Dot can actually be part of a symex, so we should get a
            // single token.
            //
            // The Users Handbook, section 6-2.3, "RULES FOR SYMEX
            // FORMATION" and section 6-4.5, "Macro Terminators",
            // includes a blob which could be either a comma or a dot.
            //
            // Sketchpad seems to use comma (in the NCONGENSP macro
            // for example), so we conclude that dot is not a macro
            // terminator and so the dot should be part of the symex.
            super_symex_syllable_token("X."),
        ]),
        "lexical analysis is incorrect for input '{input}'",
    );
}

#[test]
fn test_foo3() {
    let input = "FOO=₃";
    let mut lex = Lexer::new(input);

    dbg!(&input[0..3]);
    assert_eq!(lex.next(), Some(normal_symex_syllable_token("FOO")));
    assert_eq!(lex.span(), 0..3);

    dbg!(&input[3..4]);
    assert_eq!(
        lex.next(),
        Some(Token(elevate(Script::Normal, TokenValue::Equals)))
    );
    assert_eq!(lex.span(), 3..4);

    dbg!(&input[4..7]);
    assert_eq!(
        lex.next(),
        Some(Token(elevate(
            Script::Sub,
            TokenValue::Digits(number_without_dot("3"))
        ),))
    );
    // The key point about the next assertion is that slice indices
    // and spans are both byte positins, not character indexes.
    assert_eq!(lex.span(), 4..7);
    assert_eq!(lex.next(), None);
}

#[test]
fn test_xhash() {
    let input = "@sup_X@@sup_hash@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![
            super_symex_syllable_token("X"),
            Token(elevate(Script::Super, TokenValue::Hash))
        ]),
        "lexical analysis is incorrect for input '{input}'",
    );
}

#[test]
fn test_sup_dot() {
    let input = "@sup_dot@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Dot))]),
        "lexical analysis is incorrect for input '{input}'",
    );

    assert_eq!(
        scan_tokens_only("@sup_dot@"),
        Ok(vec![Token(elevate(Script::Super, TokenValue::Dot)),])
    );
}

#[test]
fn test_sub_dot() {
    let input = "@sub_dot@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Dot))]),
        "lexical analysis is incorrect for input '{input}'",
    );
    assert_eq!(
        scan_tokens_only("@sub_dot@"),
        Ok(vec![Token(elevate(Script::Sub, TokenValue::Dot)),])
    );
}

#[test]
fn test_normal_dot_1() {
    assert_eq!(
        scan_tokens_only("."),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Dot)),])
    );
    assert_eq!(
        scan_tokens_only("·"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Dot))])
    );
    assert_eq!(
        scan_tokens_only("@dot@"),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Dot))])
    );
}

#[test]
fn test_normal_dot_2() {
    let input = "@dot@";
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(Script::Normal, TokenValue::Dot))]),
        "lexical analysis is incorrect for input '{input}'",
    );
}

#[test]
fn test_superscript_symex_long() {
    // We don't include a @sup_dot@ here because that is handled in
    // the parser (we return it as a separate token).
    let input = concat!(
        "ᴬᴮᴰᴱᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾᴿᵀᵁⱽᵂ⁰¹²³⁴⁵⁶⁷⁸⁹",
        "@sup_alpha@",
        "@sup_beta@",
        "@sup_gamma@",
        "@sup_delta@",
        "@sup_eps@",
        "@sup_lambda@",
        "ꟲꟳꟴ",
        "@sup_A@",
        "@sup_B@",
        "@sup_C@",
        "@sup_D@",
        "@sup_E@",
        "@sup_F@",
        "@sup_G@",
        "@sup_H@",
        "@sup_I@",
        "@sup_J@",
        "@sup_K@",
        "@sup_L@",
        "@sup_M@",
        "@sup_N@",
        "@sup_O@",
        "@sup_P@",
        "@sup_Q@",
        "@sup_R@",
        "@sup_S@",
        "@sup_T@",
        "@sup_U@",
        "@sup_V@",
        "@sup_W@",
        "@sup_X@",
        "@sup_Y@",
        "@sup_Z@",
        "@sup_0@",
        "@sup_1@",
        "@sup_2@",
        "@sup_3@",
        "@sup_4@",
        "@sup_5@",
        "@sup_6@",
        "@sup_7@",
        "@sup_8@",
        "@sup_9@",
        "@sup_i@",
        "@sup_j@",
        "@sup_k@",
        "@sup_n@",
        "@sup_p@",
        "@sup_q@",
        "@sup_t@",
        "@sup_w@",
        "@sup_x@",
        "@sup_y@",
        "@sup_z@",
        "ⁱʲᵏⁿᵖᵗʷˣʸᶻ",
        "@sup_apostrophe@",
        // Missing: underbar, overbar, square, circle (watch out
        // for the fact that some of those are part of a compound
        // character).  Space is not missing (this is a syllable,
        // not the whole symex).
    );
    let expected_glyphs: Vec<GlyphShape> = vec![
        GlyphShape::A,
        GlyphShape::B,
        GlyphShape::D,
        GlyphShape::E,
        GlyphShape::G,
        GlyphShape::H,
        GlyphShape::I,
        GlyphShape::J,
        GlyphShape::K,
        GlyphShape::L,
        GlyphShape::M,
        GlyphShape::N,
        GlyphShape::O,
        GlyphShape::P,
        GlyphShape::R,
        GlyphShape::T,
        GlyphShape::U,
        GlyphShape::V,
        GlyphShape::W,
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
        GlyphShape::Alpha,
        GlyphShape::Beta,
        GlyphShape::Gamma,
        GlyphShape::Delta,
        GlyphShape::Epsilon,
        GlyphShape::Lambda,
        GlyphShape::C,
        GlyphShape::F,
        GlyphShape::Q,
        GlyphShape::A,
        GlyphShape::B,
        GlyphShape::C,
        GlyphShape::D,
        GlyphShape::E,
        GlyphShape::F,
        GlyphShape::G,
        GlyphShape::H,
        GlyphShape::I,
        GlyphShape::J,
        GlyphShape::K,
        GlyphShape::L,
        GlyphShape::M,
        GlyphShape::N,
        GlyphShape::O,
        GlyphShape::P,
        GlyphShape::Q,
        GlyphShape::R,
        GlyphShape::S,
        GlyphShape::T,
        GlyphShape::U,
        GlyphShape::V,
        GlyphShape::W,
        GlyphShape::X,
        GlyphShape::Y,
        GlyphShape::Z,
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
        GlyphShape::i,
        GlyphShape::j,
        GlyphShape::k,
        GlyphShape::n,
        GlyphShape::p,
        GlyphShape::t,
        GlyphShape::w,
        GlyphShape::x,
        GlyphShape::y,
        GlyphShape::z,
        GlyphShape::Apostrophe,
    ];
    assert_eq!(
        scan_tokens_only(input),
        Ok(vec![Token(elevate(
            Script::Super,
            TokenValue::SymexSyllable(expected_glyphs)
        ))]),
    );
}

#[test]
fn test_superscript_symex_bad() {
    let result = scan_tokens_only("@sup_sps@");
    dbg!(&result);
    if let Ok(tokens) = result {
        assert!(tokens.iter().any(is_error_token));
    }
}

#[test]
fn test_subscript_symex_short() {
    // @sub_dot@ isn't in here.  We handle it in the parser because it
    // has multiple possible meanings (as a macro terminator, as a
    // component of a symex).
    use GlyphShape::*;
    for (input, expected) in [
        ("@sub_A@", vec![A]),
        ("@sub_A@@sub_A@", vec![A, A]),
        ("@sub_B@", vec![B]),
        ("@sub_C@", vec![C]),
        ("@sub_D@", vec![D]),
        ("@sub_E@", vec![E]),
        ("@sub_F@", vec![F]),
        ("@sub_G@", vec![G]),
        ("@sub_G@", vec![G]),
        ("@sub_H@", vec![H]),
        ("@sub_I@", vec![I]),
        ("@sub_J@", vec![J]),
        ("@sub_K@", vec![K]),
        ("@sub_L@", vec![L]),
        ("@sub_M@", vec![M]),
        ("@sub_N@", vec![N]),
        ("@sub_O@", vec![O]),
        ("@sub_P@", vec![P]),
        ("@sub_Q@", vec![Q]),
        ("@sub_R@", vec![R]),
        ("@sub_S@", vec![S]),
        ("@sub_T@", vec![T]),
        ("@sub_U@", vec![U]),
        ("@sub_V@", vec![V]),
        ("@sub_W@", vec![W]),
        ("@sub_i@", vec![i]),
        ("@sub_j@", vec![j]),
        ("@sub_k@", vec![k]),
        ("@sub_n@", vec![n]),
        ("@sub_p@", vec![p]),
        ("@sub_q@", vec![q]),
        ("@sub_t@", vec![t]),
        ("@sub_w@", vec![w]),
        ("@sub_x@", vec![x]),
        ("@sub_y@", vec![y]),
        ("@sub_z@", vec![z]),
        ("@sub_alpha@", vec![Alpha]),
        ("@sub_beta@", vec![Beta]),
        ("@sub_gamma@", vec![Gamma]),
        ("@sub_delta@", vec![Delta]),
        ("@sub_eps@", vec![Epsilon]),
        ("@sub_lambda@", vec![Lambda]),
        // Prefix digits with something else so that the input doesn't
        // get matches as a literal.
        // Prefix digits with a letter to avoid lexing as
        // SubscriptDigits instead.
        ("@sub_X@@sub_0@", vec![X, Digit0]),
        ("@sub_X@@sub_1@", vec![X, Digit1]),
        ("@sub_X@@sub_2@", vec![X, Digit2]),
        ("@sub_X@@sub_3@", vec![X, Digit3]),
        ("@sub_X@@sub_4@", vec![X, Digit4]),
        ("@sub_X@@sub_5@", vec![X, Digit5]),
        ("@sub_X@@sub_6@", vec![X, Digit6]),
        ("@sub_X@@sub_7@", vec![X, Digit7]),
        ("@sub_X@@sub_8@", vec![X, Digit8]),
        ("@sub_X@@sub_9@", vec![X, Digit9]),
        ("@sub_alpha@₀", vec![Alpha, Digit0]),
        ("@sub_alpha@₁", vec![Alpha, Digit1]),
        ("@sub_alpha@₂", vec![Alpha, Digit2]),
        ("@sub_alpha@₃", vec![Alpha, Digit3]),
        ("@sub_alpha@₄", vec![Alpha, Digit4]),
        ("@sub_alpha@₅", vec![Alpha, Digit5]),
        ("@sub_alpha@₆", vec![Alpha, Digit6]),
        ("@sub_alpha@₇", vec![Alpha, Digit7]),
        ("@sub_alpha@₈", vec![Alpha, Digit8]),
        ("@sub_alpha@₉", vec![Alpha, Digit9]),
        ("@sub_gamma@\u{2080}", vec![Gamma, Digit0]),
        ("@sub_gamma@\u{2081}", vec![Gamma, Digit1]),
        ("@sub_gamma@\u{2082}", vec![Gamma, Digit2]),
        ("@sub_gamma@\u{2083}", vec![Gamma, Digit3]),
        ("@sub_gamma@\u{2084}", vec![Gamma, Digit4]),
        ("@sub_gamma@\u{2085}", vec![Gamma, Digit5]),
        ("@sub_gamma@\u{2086}", vec![Gamma, Digit6]),
        ("@sub_gamma@\u{2087}", vec![Gamma, Digit7]),
        ("@sub_gamma@\u{2088}", vec![Gamma, Digit8]),
        ("@sub_gamma@\u{2089}", vec![Gamma, Digit9]),
    ] {
        assert_eq!(
            scan_tokens_only(input),
            Ok(vec![Token(elevate(
                Script::Sub,
                TokenValue::SymexSyllable(expected)
            ))]),
            "Incorrect tokenization of '{input}'"
        );
    }
}

#[test]
fn test_subscript_symex_long() {
    // We don't include a @sub_dot@ here because that is handled in
    // the parser (we return it as a separate token).
    assert_eq!(
        scan_tokens_only(concat!(
            "@sub_A@",
            "@sub_B@",
            "@sub_C@",
            "@sub_D@",
            "@sub_E@",
            "@sub_F@",
            "@sub_G@",
            "@sub_H@",
            "@sub_I@",
            "@sub_J@",
            "@sub_K@",
            "@sub_L@",
            "@sub_M@",
            "@sub_N@",
            "@sub_O@",
            "@sub_P@",
            "@sub_Q@",
            "@sub_R@",
            "@sub_S@",
            "@sub_T@",
            "@sub_U@",
            "@sub_V@",
            "@sub_W@",
            "@sub_X@",
            "@sub_Y@",
            "@sub_Z@",
            "@sub_0@",
            "@sub_1@",
            "@sub_2@",
            "@sub_3@",
            "@sub_4@",
            "@sub_5@",
            "@sub_6@",
            "@sub_7@",
            "@sub_8@",
            "@sub_9@",
            "@sub_alpha@",
            "@sub_beta@",
            "@sub_gamma@",
            "@sub_delta@",
            "@sub_eps@",
            "@sub_lambda@",
        )),
        Ok(vec![Token(elevate(
            Script::Sub,
            TokenValue::SymexSyllable(vec![
                GlyphShape::A,
                GlyphShape::B,
                GlyphShape::C,
                GlyphShape::D,
                GlyphShape::E,
                GlyphShape::F,
                GlyphShape::G,
                GlyphShape::H,
                GlyphShape::I,
                GlyphShape::J,
                GlyphShape::K,
                GlyphShape::L,
                GlyphShape::M,
                GlyphShape::N,
                GlyphShape::O,
                GlyphShape::P,
                GlyphShape::Q,
                GlyphShape::R,
                GlyphShape::S,
                GlyphShape::T,
                GlyphShape::U,
                GlyphShape::V,
                GlyphShape::W,
                GlyphShape::X,
                GlyphShape::Y,
                GlyphShape::Z,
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
                GlyphShape::Alpha,
                GlyphShape::Beta,
                GlyphShape::Gamma,
                GlyphShape::Delta,
                GlyphShape::Epsilon,
                GlyphShape::Lambda,
            ])
        ))])
    );
}

#[test]
fn test_subscript_symex_bad() {
    // @sps@ is not the name of any glyph, and so nor is @sub_sps@.
    if let Ok(ref tokens) = scan_tokens_only("@sub_sps@") {
        assert!(
            tokens.iter().any(is_error_token),
            "expected lexing failure, but lexing unexpectedly succeeded, yielding {tokens:?}"
        );
    } else {
        // parsing failure is acceptable.
    }
}

#[test]
fn merge_makes_bit_selector() {
    let quarter_with_dot = token_digits(Script::Sub, number_with_dot("4"));
    assert_eq!(
        quarter_with_dot,
        Token(elevate(
            Script::Sub,
            TokenValue::Digits(NumericLiteral {
                digits: "4".to_string(),
                glyphs: vec![GlyphShape::Digit4],
                has_trailing_dot: true
            })
        ))
    );

    let (bitpos, next_tok) = quarter_with_dot.push(elevate(Script::Sub, GlyphShape::Digit1));
    assert_eq!(next_tok, None);
    assert_eq!(
        bitpos,
        Token(elevate(
            Script::Sub,
            TokenValue::BitPosition("4".to_string(), "1".to_string())
        ))
    );
}

#[test]
fn merge_another_dot_onto_bit_selector() {
    let input = "@sub_4@@sub_dot@@sub_1@@sub_dot@";
    assert_eq!(input.len(), 32);

    let bitpos = token_bitposition(Script::Sub, "4".to_string(), "1".to_string());
    assert_eq!(
        bitpos.push(elevate(Script::Sub, GlyphShape::Dot)),
        (
            token_symex(
                Script::Sub,
                vec![
                    GlyphShape::Digit4,
                    GlyphShape::Dot,
                    GlyphShape::Digit1,
                    GlyphShape::Dot,
                ]
            ),
            None
        ),
    );
}

#[test]
fn merge_letter_onto_bit_selector() {
    let left: Token = token_bitposition(Script::Sub, "4".to_string(), "1".to_string());

    // If we attempt to push a letter onto a bit selector, we instead
    // get a symbolc expresson (which in this case would be "4.1C").
    let actual = left.clone().push(elevate(Script::Sub, GlyphShape::C));
    let expected = (
        token_symex(
            Script::Sub,
            vec![
                GlyphShape::Digit4,
                GlyphShape::Dot,
                GlyphShape::Digit1,
                GlyphShape::C,
            ],
        ),
        // The merge should succeed, so there is no second token.
        None,
    );
    assert_eq!(
        actual, expected,
        "appending C to a bit specifier should yield a symbolic expression {expected:?} but we got {actual:?}"
    );
}

#[test]
fn test_glyph_recognizer_next() {
    let mut gr = GlyphRecognizer::new("W");
    match gr.next() {
        Some(Ok(elev)) => {
            assert_eq!(elev.script(), Script::Normal);
            assert_eq!(elev.get().name, "W");
        }
        bad => {
            panic!("glyph should not have been recognised as {bad:?}");
        }
    }
    assert_eq!(gr.next(), None);
}

#[cfg(test)]
fn assert_glyph(
    got: Elevated<&'static Glyph>,
    expected_shape: GlyphShape,
    expected_script: Script,
) {
    assert_eq!(got.script(), expected_script, "wrong script for {got:?}");
    assert_eq!(got.get().shape(), expected_shape, "wrong shape for {got:?}");
}

#[test]
fn test_glyph_scanning() {
    let mut scanner = GlyphRecognizer::new("hs@sub_eps@@hamb@@sup_add@@nosuch@ ");
    // h is in the Lincoln Writer character set.
    assert_glyph(
        scanner.next().expect("input").expect("in character set"),
        GlyphShape::h,
        Script::Normal,
    );
    // s is not in the Lincoln Writer character set.
    assert_eq!(scanner.next(), Some(Err(Unrecognised::InvalidChar('s'))),);
    assert_glyph(
        scanner.next().expect("input").expect("in character set"),
        GlyphShape::Epsilon,
        Script::Sub,
    );
    assert_glyph(
        scanner.next().expect("input").expect("in character set"),
        GlyphShape::IdenticalTo,
        Script::Normal,
    );
    assert_glyph(
        scanner.next().expect("input").expect("in character set"),
        GlyphShape::Add,
        Script::Super,
    );
    assert_eq!(
        scanner.next(),
        Some(Err(Unrecognised::UnrecognisedGlyph("nosuch".to_string())))
    );
    assert_glyph(
        scanner.next().expect("input").expect("in character set"),
        GlyphShape::Space,
        Script::Normal,
    );
    assert_eq!(scanner.next(), None);
    // Verify that detection of end-of-input is sticky.
    assert_eq!(scanner.next(), None);
}

#[test]
fn test_glyph_tokenizer_simple_multi_token() {
    let mut lex = GlyphTokenizer::new("hx");
    assert_eq!(lex.get_next_spanned_token(), Some((HOLD_NORMAL, 0..1)));
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((
            Token(elevate(
                Script::Normal,
                TokenValue::SymexSyllable(vec![GlyphShape::x])
            )),
            1..2
        ))
    );
    assert_eq!(lex.get_next_spanned_token(), None);
}

#[test]
fn test_glyph_tokenizer_glyph_names() {
    let mut lex = GlyphTokenizer::new("@sup_eps@");
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((token_symex(Script::Super, vec![GlyphShape::Epsilon]), 0..9))
    );
    assert_eq!(lex.get_next_spanned_token(), None);
}

#[test]
fn test_glyph_tokenizer_multi_glyph_token() {
    // These glyphs are a single token because they are both valid
    // in a symex and are both in superscript.
    let input = "@sup_eps@ᵂ";
    let mut lex = GlyphTokenizer::new(input);
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((
            token_symex(Script::Super, vec![GlyphShape::Epsilon, GlyphShape::W]),
            0..12
        ))
    );
    assert_eq!(lex.get_next_spanned_token(), None);
}

#[test]
fn test_glyph_tokenizer_script_change_breaks_tokens() {
    // Verify that a change from superscript to normal script
    // causes two immediately adjoining letters to be considereed
    // separate tokens.
    let mut lex = GlyphTokenizer::new("@sup_eps@W");
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((token_symex(Script::Super, vec![GlyphShape::Epsilon]), 0..9))
    );
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((token_symex(Script::Normal, vec![GlyphShape::W]), 9..10))
    );
    assert_eq!(lex.get_next_spanned_token(), None);
}

#[test]
fn test_glyph_tokenizer_space_breaks_tokens() {
    // Verify that a space breaks tokens.  For symexes, the parser
    // will join the syllables together into a single name, but
    // they are scanned as separate tokens.
    let mut lex = GlyphTokenizer::new("W Q");
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((token_symex(Script::Normal, vec![GlyphShape::W]), 0..1))
    );
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((token_symex(Script::Normal, vec![GlyphShape::Q]), 2..3))
    );
    assert_eq!(lex.get_next_spanned_token(), None);
}

#[test]
fn test_glyph_tokenizer_question_mark() {
    let mut lex = GlyphTokenizer::new("?");
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((Token(elevate(Script::Normal, TokenValue::Query)), 0..1))
    );
}

#[test]
fn test_glyph_tokenizer_square_is_permitted() {
    let mut lex = GlyphTokenizer::new("@square@@alpha@");
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((
            token_symex(Script::Normal, vec![GlyphShape::Square, GlyphShape::Alpha]),
            0..15
        ))
    );
}

#[test]
fn test_glyph_tokenizer_circle_is_permitted() {
    let mut lex = GlyphTokenizer::new("@circle@x");
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((
            token_symex(Script::Normal, vec![GlyphShape::Circle, GlyphShape::x]),
            0..9
        ))
    );
}

#[test]
fn test_glyph_tokenizer_three_character_compound_characters_are_permitted() {
    let mut lex = GlyphTokenizer::new("@circle@@square@z");
    assert_eq!(
        lex.get_next_spanned_token(),
        Some((
            token_symex(
                Script::Normal,
                vec![GlyphShape::Circle, GlyphShape::Square, GlyphShape::z]
            ),
            0..17
        ))
    );
}
