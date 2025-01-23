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

    fun get(name: Token): Value =
        values[name.lexeme] ?:
            enclosing.map { it.get(name) }
                .orElseThrow {
                    RuntimeError(name.lexeme, name.line, "Undefined variable '" + name.lexeme + "'.")
                }

    fun getAt(distance: Int, name: String): Value = ancestor(distance).values[name]!!

    private fun ancestor(distance: Int): Environment =
        if (distance == 0) this else enclosing.get().ancestor(distance - 1)

    fun assign(name: String, line: Int, value: Value) {
        if (values.containsKey(name)) {
            values[name] = value
        } else {
            enclosing.map { it.assign(name, line, value) }
                .orElseThrow { throw RuntimeError(name, line, "Undefined variable '$name'.") }
        }
    }

    fun assignAt(distance: Int, name: Token, value: Value) {
        ancestor(distance).values[name.lexeme] = value
    }

}
