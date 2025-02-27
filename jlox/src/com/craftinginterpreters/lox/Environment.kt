package com.craftinginterpreters.lox

data class Addr(val rawAddr: Int)
data class Index(val name: String, val depth: Int, val line: Int)

class Environment(
    private val enclosing: Environment? = null,
    private val values: MutableMap<String, Addr> = HashMap()
) {
    fun define(name: String, value: Addr) {
        values[name] = value
    }

    fun extend(name: String, value: Addr): Environment =
        Environment(this, mutableMapOf(Pair(name, value)))

    fun getAt(name: Index): Result<Addr> = 
        ancestor(name.depth).values[name.name]?.let { Result.Success(it) } ?:
            Interpreter.error(name.line, "Undefined variable '${name.name}'.")

    private fun ancestor(distance: Int): Environment =
        if (distance == 0) this else enclosing!!.ancestor(distance - 1)

}
