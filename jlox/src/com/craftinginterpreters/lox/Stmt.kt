package com.craftinginterpreters.lox

import java.util.*

sealed class Stmt {
    data class Block(val statements: List<Decl>) : Stmt()
    data class Expression(val expression: Expr) : Stmt()
    data class If(val condition: Expr, val thenBranch: Stmt, val elseBranch: Stmt) : Stmt()
    data class Print(val expression: Expr) : Stmt()
    data class Return(val keyword: Token, val value: Optional<Expr>) : Stmt()
    data class While(val condition: Expr, val body: Stmt) : Stmt()
}
