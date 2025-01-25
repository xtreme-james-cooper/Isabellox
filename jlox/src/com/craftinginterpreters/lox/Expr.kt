package com.craftinginterpreters.lox

sealed class Expr {
    data class Assign(val name: String, val line: Int, val value: Expr) : Expr()
    data class Binary (val left: Expr, val operator: Binop, val line: Int, val right: Expr) : Expr()
    data class Call(val callee: Expr, val paren: Token, val arguments: List<Expr>) : Expr()
    data class Get(val obj: Expr, val name: Token) : Expr()
    data class Grouping(val expression: Expr) : Expr()
    data class Literal(val value: Value) : Expr()
    data class Logical(val left: Expr, val operator: Token, val right: Expr) : Expr()
    data class Set(val obj: Expr, val name: Token, val value: Expr) : Expr()
    data class Super(val keyword: Token, val method: Token) : Expr()
    data class This(val keyword: Token) : Expr()
    data class Unary(val operator: Token, val right: Expr) : Expr()
    class Variable(val name: String, val line: Int) : Expr()
}
