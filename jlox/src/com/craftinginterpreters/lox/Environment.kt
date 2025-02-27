package com.craftinginterpreters.lox

data class Addr(val rawAddr: Int)
data class Index(val name: String, val depth: Int, val line: Int)

class Environment(
    val enclosing: Environment? = null,
    val addresses: Map<String, Addr> = mapOf()
) {
    fun define(name: String, addr: Addr): Environment =
        Environment(enclosing, addresses + (name to addr))

    fun extend(): Environment =
        Environment(this, mapOf())

    fun getAt(name: Index): Result<Addr> = 
        ancestor(name.depth).addresses[name.name]?.let { Result.Success(it) } ?:
            Interpreter.error(name.line, "Undefined variable '${name.name}'.")

    private fun ancestor(distance: Int): Environment =
        if (distance == 0) this else enclosing!!.ancestor(distance - 1)

}
