package com.craftinginterpreters.lox

data class Addr(val rawAddr: Int)

class Memory(var size: Int, private val mem: MutableMap<Addr, Value>) {

    fun add(value: Value): Pair<Addr, Memory> {
        val addr = Addr(size)
        mem[addr] = value
        size = size + 1
        return Pair(addr, this)
    }

    fun update(addr: Addr, value: Value): Memory {
        mem[addr] = value
        return this
    }

    fun getValue(addr: Addr): Value = rootValue(mem[addr]!!)

    fun rootValue(value: Value): Value =
        when (value) {
            is Value.POINTER -> getValue(value.value)
            else -> value
        }
}
