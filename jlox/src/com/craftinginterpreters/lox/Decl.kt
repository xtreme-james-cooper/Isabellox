package com.craftinginterpreters.lox

import java.util.*

sealed class Decl {
    data class Class(
        val name: String,
        val line: Int,
        val superclass: Optional<Expr.Variable>,
        val methods: List<Function>
    ) : Decl()
    data class Function(
        val name: String, 
        val line: Int, 
        val params: List<Token>, 
        val body: List<Decl>
    ) : Decl()
    data class Var(val name: String, val line: Int, val initializer: Expr) : Decl()
    data class Statement(val stmt: Stmt) : Decl()
}