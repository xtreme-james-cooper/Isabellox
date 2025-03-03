theory Values
  imports Memory "HOL-Library.FSet"
begin

section \<open>Semantics\<close>

text \<open>Now, we can define our domain. The types of values we can have are the same as the \<open>Value\<close> 
subclasses in jlox: nil, booleans, doubles, strings, functions, classes, and object instances. This 
makes sense, since the types of values _are_ user-visible and so should be reflected in any 
implementation.\<close> 

text \<open>We would, of course, like to have \<open>FFunc\<close> take a \<open>value list \<Rightarrow> value\<close> argument* to represent 
the meaning of the function, but Isabelle - correctly - doesn't allow such inconsistent recursive 
types. Domain theory was invented to deal with exactly this issue, but it's quite complex and even 
then it's still its own issue to make Isabelle accept it as terminating. Fortunately, there's a 
paper from 2017 by Jeremy G. Siek (https://arxiv.org/pdf/1707.03762; the underlying Isabelle 
theories are at https://www.isa-afp.org/entries/Decl_Sem_Fun_PL.html) on basically exactly this 
problem. His solution is to encode value-level functions as finite maps, which Isabelle is happy 
with, and then use a domain-style partial order over the values to ensure we can always make a 
function "more defined" if we need to.\<close>

text \<open>*Actually, of course, the behaviour of a function value could never be summed up in a mere
\<open>value list \<Rightarrow> value\<close>; we need to take in and pass out a memory to indicate state modifications, we 
need to log any prints or error messages coming out of the function, and it will turn out that 
there's even a special dynamic environment we need. So the actual behavior will be much messier, as
indicated by the actual argument type below.\<close>

datatype "value" =
  VNil
  | VBool bool
  | VNum double
  | VStr string
  | VFunc "function"
  | VClass "class"
  | VInstance "class" (fields: "string \<rightharpoonup> addr")
and "function" = 
  FFunc (func_name: string) (arity: nat) 
        (behaviour: "((env \<times> value memory \<times> value list) \<times> 
            (value memory \<times> value \<times> string \<times> string)) fset")
and "class" = 
  CClass (class_name: string) (class_line: nat) (superclass: "class option") 
         (methods: "string \<rightharpoonup> function")

primrec print_value :: "value \<Rightarrow> string" where
  "print_value VNil = ''nil''"
| "print_value (VBool b) = (if b then ''true'' else ''false'')"
| "print_value (VNum d) = double_to_string d"
| "print_value (VStr s) = s"
| "print_value (VFunc f) = func_name f"
| "print_value (VClass c) = class_name c"
| "print_value (VInstance c _) = class_name c @ '' instance''"

(* 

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

*)

end