theory Memory
  imports Main
begin


package com.craftinginterpreters.lox

data class Addr(val rawAddr: Int)

class Memory(private val size: Int, private val mem: Map<Addr, Value>) {

    fun next(): Addr = Addr(size)

    fun alloc(value: Value): Pair<Addr, Memory> =
        Pair(Addr(size), Memory(size + 1, mem + (Addr(size) to value)))

    fun update(addr: Addr, value: Value): Memory =
        Memory(size, mem + (addr to value))

    fun getValue(addr: Addr): Value = rootValue(mem[addr]!!)

    fun rootValue(value: Value): Value =
        when (value) {
            is Value.POINTER -> getValue(value.value)
            else -> value
        }
}


end