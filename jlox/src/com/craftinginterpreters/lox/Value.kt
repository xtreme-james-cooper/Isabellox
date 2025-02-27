package com.craftinginterpreters.lox

sealed class Value(val printed: String) {
    open fun copy(): Value = this

    data class BOOLEAN(val value: Boolean): Value(value.toString())
    data class NUMBER(val value: Double): Value(value.printed())
    data class STRING(val value: String): Value(value)
    data object NIL: Value("nil")
    data class FUNCTION(
        val arity: Int,
        private val name: String,
        private val closure: Environment,
        private val isInitializer: Boolean,
        private val callp: (Environment, List<Value>) -> Result<Value>
    ): Value(name) {
        fun call(args: List<Value>): Result<Value> = callp(closure, args)

        fun bind(instance: Addr): FUNCTION =
            FUNCTION(arity, name, closure.extend("this", instance), isInitializer, callp)
    }
    data class CLASS(
        val name: String,
        val superclass : CLASS?,
        val methods: Map<String, FUNCTION>
    ) : Value(name) {
        val arity: Int = findMethod("init", Addr(0))?.arity ?: 0

        fun construct(instance: Addr, args: List<Value>): Result<Value> = 
            findMethod("init", instance)?.call(args) ?: Result.Success(NIL)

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

        fun set(name: String, value: Value): Result<Value.INSTANCE> =
            Result.Success(INSTANCE(klass, thisAddr, fields + (name to value)))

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

