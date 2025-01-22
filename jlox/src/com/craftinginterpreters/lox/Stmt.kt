package com.craftinginterpreters.lox

import java.util.*

sealed class Stmt {
    class Block (val statements: List<Decl>) : Stmt()
    class Expression(val expression: Expr) : Stmt()
    class If(val condition: Expr, val thenBranch: Stmt, val elseBranch: Optional<Stmt>) : Stmt()
    class Print(val expression: Expr) : Stmt()
    class Return(val keyword: Token, val value: Optional<Expr>) : Stmt()
    class While(val condition: Expr, val body: Stmt) : Stmt()
}
