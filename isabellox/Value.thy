theory Value
  imports Memory
begin

section \<open>Values\<close>

text \<open>Now, we can finally define our semantic domain. The types of values we can have are the same
as the \<open>Value\<close> subclasses in jlox: nil, booleans, doubles, strings, functions, classes, and object 
instances.\<close>

datatype method = Method string nat stmt

datatype "class" = CClass (class_name: string) nat "class option" "string \<rightharpoonup> method"

datatype "value" =
  VNil
  | VBool bool
  | VNum double
  | VStr string
  | VFunc string stmt
  | VClass "class"
  | VInstance "class" addr "string \<rightharpoonup> addr"

primrec print_value :: "value \<Rightarrow> string" where
  "print_value VNil = ''nil''"
| "print_value (VBool b) = (if b then ''true'' else ''false'')"
| "print_value (VNum d) = double_to_string d"
| "print_value (VStr s) = s"
| "print_value (VFunc name _) = name"
| "print_value (VClass c) = class_name c"
| "print_value (VInstance c _ _) = class_name c @ '' instance''"

(*

package com.craftinginterpreters.lox

sealed class Value(val printed: String) {
    open fun copy(): Value = this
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

*)

end