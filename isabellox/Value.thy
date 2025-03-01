theory Value
  imports Main
begin

package com.craftinginterpreters.lox

sealed class Value(val printed: String) {
    open fun copy(): Value = this

    data class BOOLEAN(val value: Boolean): Value(value.toString())
    data class NUMBER(val value: Double): Value(value.printed())
    data class STRING(val value: String): Value(value)
    data object NIL: Value("nil")
    data class FUNCTION(
        val name: String, 
        val call: 
            (Int, Environment, Memory, List<Value>, 
            (String, Int, String) -> Unit, (Memory, Value, String) -> Unit) -> Unit
    ): Value(name)
    data class CLASS(
        val name: String,
        val arity: Int,
        val superclass: CLASS?,
        val methods: Map<String, CLASS.METHOD>
    ) : Value(name) {
        data class METHOD(
            val name: String,
            val arity: Int, 
            val call: 
                (Addr, Int, Environment, Memory, List<Value>, 
                (String, Int, String) -> Unit, (Memory, Value, String) -> Unit) -> Unit
        ) {
            fun bind(instance: Addr): FUNCTION = 
                FUNCTION(name) { line, globals, memory, args, econt, cont -> 
                    call(instance, line, globals, memory, args, econt, cont) 
                }
        }

        fun construct(
            instance: Addr, 
            line: Int, 
            globals: Environment, 
            memory: Memory,
            args: List<Value>,
            econt: (String, Int, String) -> Unit,
            cont: (Memory, Value, String) -> Unit
        ): Unit = 
            findMethod("init", instance)
                ?.call(line, globals, memory, args, econt, cont) 
                ?: cont(memory, NIL, "")

        fun findMethod(name2: String, instance: Addr): FUNCTION? = 
            methods[name2]?.bind(instance) ?: superclass?.findMethod(name2, instance)
    }
    data class INSTANCE(
        val klass: CLASS, 
        val thisAddr: Addr, 
        val fields: Map<String, Value>
    ): Value(klass.name + " instance") {

        fun get(name: String, line: Int): Value? =
            fields[name] ?: klass.findMethod(name, thisAddr)

        fun set(name: String, value: Value): Value.INSTANCE = 
            INSTANCE(klass, thisAddr, fields + (name to value))

        override fun copy(): Value = POINTER(thisAddr)
    }
    data class POINTER(val value: Addr): Value("*${value.rawAddr}")

    companion object {
        fun fromLiteral(literal: LiteralValue): Value =
            when (literal) {
                LiteralValue.NIL -> NIL
                is LiteralValue.BOOLEAN -> BOOLEAN(literal.value)
                is LiteralValue.STRING -> STRING(literal.value)
                is LiteralValue.NUMBER -> NUMBER(literal.value)
            }
    }

}

fun Double.printed(): String {
    val text = this.toString()
    return if (text.endsWith(".0")) {
        text.substring(0, text.length - 2)
    } else {
        text
    }
  }

end