package com.craftinginterpreters.lox

data class Addr(val rawAddr: Int)

class Environment(
    private val enclosing: Environment?,
    private val addresses: Map<String, Addr>
) {
    constructor() : this(null, mapOf())

    fun define(name: String, addr: Addr): Environment =
        Environment(enclosing, addresses + (name to addr))

    fun extend(): Environment = Environment(this, mapOf())

    fun getAt(name: Index.Local): Result<Addr> = 
        ancestor(name.depth).addresses[name.name]?.let { Result.Success(it) } ?:
            Interpreter.error(name.line, "Undefined variable '${name.name}'.")

    private fun ancestor(distance: Int): Environment =
        if (distance == 0) this else enclosing!!.ancestor(distance - 1)

}
