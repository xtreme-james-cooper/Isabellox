package com.craftinginterpreters.lox

data class Token(
    val type: TokenType,
    val line: Int
)

sealed class TokenType(val printed: String) {
    // Single-character tokens.
    data object LEFT_PAREN: TokenType("(")
    data object RIGHT_PAREN: TokenType(")")
    data object LEFT_BRACE: TokenType("{")
    data object RIGHT_BRACE: TokenType("}")
    data object COMMA: TokenType(",")
    data object DOT: TokenType(".")
    data object MINUS: TokenType("-")
    data object PLUS: TokenType("+")
    data object SEMICOLON: TokenType(";")
    data object SLASH: TokenType("/")
    data object STAR: TokenType("*")

    // One or two character tokens.
    data object BANG: TokenType("!")
    data object BANG_EQUAL: TokenType("!=")
    data object EQUAL: TokenType("=")
    data object EQUAL_EQUAL: TokenType("==")
    data object GREATER: TokenType(">")
    data object GREATER_EQUAL: TokenType(">=")
    data object LESS: TokenType("<")
    data object LESS_EQUAL: TokenType("<=")
     
    // Literals.
    data class IDENTIFIER(val name: String): TokenType(name)
    data class STRING(val literal: String): TokenType(literal)
    data class NUMBER(val value: Double, val literal: String): TokenType(literal)

    // Keywords.
    data object AND: TokenType("and")
    data object CLASS: TokenType("class")
    data object ELSE: TokenType("else")
    data object FALSE: TokenType("false")
    data object FUN: TokenType("fun")
    data object FOR: TokenType("for")
    data object IF: TokenType("if")
    data object NIL: TokenType("nil")
    data object OR: TokenType("or")
    data object PRINT: TokenType("print")
    data object RETURN: TokenType("return")
    data object SUPER: TokenType("super")
    data object THIS: TokenType("this")
    data object TRUE: TokenType("true")
    data object VAR: TokenType("var")
    data object WHILE: TokenType("while")

    data object EOF: TokenType("end")
}