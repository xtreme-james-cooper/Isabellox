package com.craftinginterpreters.lox

data class Token(
    val type: TokenType,
    val lexeme: String,
    val line: Int
)

sealed class TokenType {
    // Single-character tokens.
    data object LEFT_PAREN: TokenType()
    data object RIGHT_PAREN: TokenType()
    data object LEFT_BRACE: TokenType()
    data object RIGHT_BRACE: TokenType()
    data object COMMA: TokenType()
    data object DOT: TokenType()
    data object MINUS: TokenType()
    data object PLUS: TokenType()
    data object SEMICOLON: TokenType()
    data object SLASH: TokenType()
    data object STAR: TokenType()

    // One or two character tokens.
    data object BANG: TokenType()
    data object BANG_EQUAL: TokenType()
    data object EQUAL: TokenType()
    data object EQUAL_EQUAL: TokenType()
    data object GREATER: TokenType()
    data object GREATER_EQUAL: TokenType()
    data object LESS: TokenType()
    data object LESS_EQUAL: TokenType()
     
    // Literals.
    data class IDENTIFIER(val name: String): TokenType()
    data class STRING(val literal: String): TokenType()
    data class NUMBER(val literal: Double): TokenType()

    // Keywords.
    data object AND: TokenType()
    data object CLASS: TokenType()
    data object ELSE: TokenType()
    data object FALSE: TokenType()
    data object FUN: TokenType()
    data object FOR: TokenType()
    data object IF: TokenType()
    data object NIL: TokenType()
    data object OR: TokenType()
    data object PRINT: TokenType()
    data object RETURN: TokenType()
    data object SUPER: TokenType()
    data object THIS: TokenType()
    data object TRUE: TokenType()
    data object VAR: TokenType()
    data object WHILE: TokenType()

    data object EOF: TokenType()
}