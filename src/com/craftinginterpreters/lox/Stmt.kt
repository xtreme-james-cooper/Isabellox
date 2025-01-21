package com.craftinginterpreters.lox

import java.util.*

sealed class Stmt {
    class Block (val statements: List<Stmt>) : Stmt()
    class Class(val name: Token, val superclass: Optional<Expr.Variable>, val methods: List<Function>) : Stmt()
    class Expression(val expression: Expr) : Stmt()
    class Function(val name: Token, val params: List<Token>, val body: List<Stmt>) : Stmt()
    class If(val condition: Expr, val thenBranch: Stmt, val elseBranch: Optional<Stmt>) : Stmt()
    class Print(val expression: Expr) : Stmt()
    class Return(val keyword: Token, val value: Optional<Expr>) : Stmt()
    class Var(val name: Token, val initializer: Optional<Expr>) : Stmt()
    class While(val condition: Expr, val body: Stmt) : Stmt()
}
