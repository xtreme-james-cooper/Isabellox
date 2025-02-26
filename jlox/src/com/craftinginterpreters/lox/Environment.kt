package com.craftinginterpreters.lox

import java.util.Optional

class Environment(
    private val enclosing: Optional<Environment> = Optional.empty(),
    private val values: MutableMap<String, Value> = HashMap()
) {
    constructor(enclosing: Environment) : this(Optional.of(enclosing))

    fun define(name: String, value: Value) {
        values[name] = value
    }

    fun extend(name: String, value: Value): Environment =
        Environment(Optional.of(this), mutableMapOf(Pair(name, value)))

    fun get(name: Name): Result<Value> =
        values[name.name]?.let { Result.Return(it) } ?:
            enclosing.map { it.get(name) }
                .orElse(Result.RuntimeError(name.line, "Undefined variable '${name.name}'."))

    fun getAt(distance: Int, name: String): Result<Value> = 
        Result.Return(ancestor(distance).values[name]!!)

    private fun ancestor(distance: Int): Environment =
        if (distance == 0) this else enclosing.get().ancestor(distance - 1)

    fun assign(name: Name, value: Value): Result<Unit> {
        if (values.containsKey(name.name)) {
            values[name.name] = value
            return Result.Return(Unit)
        } else {
            return enclosing.map { it.assign(name, value) }
                .orElse(Result.RuntimeError(name.line, "Undefined variable '${name.name}'."))
        }
    }

    fun assignAt(distance: Int, name: String, value: Value): Result<Unit> {
        ancestor(distance).values[name] = value
        return Result.Return(Unit)
    }

}
