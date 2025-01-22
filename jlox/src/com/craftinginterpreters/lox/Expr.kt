package com.craftinginterpreters.lox

sealed class Expr {
    class Assign(val name: Token, val value: Expr) : Expr()
    class Binary (val left: Expr, val operator: Token, val right: Expr) : Expr() {
        override fun toString(): String = "Binary($left, $operator, $right)"
    }
    class Call(val callee: Expr, val paren: Token, val arguments: List<Expr>) : Expr()
    class Get(val obj: Expr, val name: Token) : Expr()
    class Grouping(val expression: Expr) : Expr() {
        override fun toString(): String = "Grouping($expression)"
    }
    class Literal(val value: Value) : Expr() {
        override fun toString(): String = "Literal($value)"
    }
    class Logical(val left: Expr, val operator: Token, val right: Expr) : Expr()
    class Set(val obj: Expr, val name: Token, val value: Expr) : Expr()
    class Super(val keyword: Token, val method: Token) : Expr()
    class This(val keyword: Token) : Expr()
    class Unary(val operator: Token, val right: Expr) : Expr() {
        override fun toString(): String = "Unary($operator, $right)"
    }
    class Variable(val name: Token) : Expr()
}
