package com.craftinginterpreters.lox

class Environment(
    private val enclosing: Environment? = null,
    private val values: MutableMap<String, Value> = HashMap()
) {
    fun define(name: String, value: Value) {
        values[name] = value
    }

    fun extend(name: String, value: Value): Environment =
        Environment(this, mutableMapOf(Pair(name, value)))

    fun get(name: Name): Result<Value> =
        values[name.name]?.let { Result.Return(it) } ?:
            enclosing?.let { it.get(name) } ?:
            Result.RuntimeError(name.line, "Undefined variable '${name.name}'.")

    fun getAt(distance: Int, name: String): Result<Value> = 
        Result.Return(ancestor(distance).values[name]!!)

    private fun ancestor(distance: Int): Environment =
        if (distance == 0) this else enclosing!!.ancestor(distance - 1)

    fun assign(name: Name, value: Value): Result<Unit> {
        if (values.containsKey(name.name)) {
            values[name.name] = value
            return Result.Return(Unit)
        } else {
            return enclosing?.let { it.assign(name, value) } ?:
                Result.RuntimeError(name.line, "Undefined variable '${name.name}'.")
        }
    }

    fun assignAt(distance: Int, name: String, value: Value): Result<Unit> {
        ancestor(distance).values[name] = value
        return Result.Return(Unit)
    }

}
