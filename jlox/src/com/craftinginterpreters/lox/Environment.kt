package com.craftinginterpreters.lox

data class Addr(val rawAddr: Int)

class Environment(
    private val enclosing: Environment? = null,
    private val values: MutableMap<String, Addr> = HashMap()
) {
    fun define(name: String, value: Addr) {
        values[name] = value
    }

    fun extend(name: String, value: Addr): Environment =
        Environment(this, mutableMapOf(Pair(name, value)))

    fun get(name: Index): Result<Addr> =
        values[name.name]?.let { Result.Success(it) } ?:
            enclosing?.let { it.get(name) } ?:
            Interpreter.error(name.line, "Undefined variable '${name.name}'.")

    fun getAt(distance: Int, name: String): Result<Addr> = 
        Result.Success(ancestor(distance).values[name]!!)

    private fun ancestor(distance: Int): Environment =
        if (distance == 0) this else enclosing!!.ancestor(distance - 1)

}
