theory Semantics
  imports Values
begin

section \<open>Semantics\<close>

text \<open>And now, finally, the meaning of a Lox program. (It is not greatly important, but cute, that 
by using \<open>primrec\<close> everywhere in our denotational definition, Isabelle's termination checker will 
ensure our definition is compositional for us.)\<close>

text \<open>The meaning of a literal is just the obvious associated value.\<close>

primrec denote\<^sub>l :: "literal \<Rightarrow> value" where
  "denote\<^sub>l NIL = VNil"
| "denote\<^sub>l (BOOLEAN b) = VBool b"
| "denote\<^sub>l (NUMBER d) = VNum d"
| "denote\<^sub>l (STRING d) = VStr d"

text \<open>The meaning of a unary operation is just the operation applied to a value, or an error if the 
value is the wrong sort.\<close>

primrec denote\<^sub>u :: "unary_op \<Rightarrow> nat \<Rightarrow> value \<Rightarrow> value + runtime_error \<times> nat" where
  "denote\<^sub>u NEG line v = (case v of
      VNum n \<Rightarrow> Inl (VNum (0\<^sub>d -\<^sub>d n))
    | _ \<Rightarrow> Inr (BadNumberArg, line))"
| "denote\<^sub>u NOT line v = Inl (VBool (\<not> value_to_bool v))"

text \<open>The meaning of a binary operation is longer, with many more cases, but is nearly as 
straightforward. We just must remember to define + for both numbers and strings.\<close>

primrec denote\<^sub>b :: "binop \<Rightarrow> nat \<Rightarrow> value \<Rightarrow> value \<Rightarrow> value + runtime_error \<times> nat" where
  "denote\<^sub>b Plus line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n +\<^sub>d m))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | VStr s \<Rightarrow> (case l of
        VStr t \<Rightarrow> Inl (VStr (s @ t))
      | _ \<Rightarrow> Inr (BadAddArgs, line))
    | _ \<Rightarrow> Inr (BadAddArgs, line))"
| "denote\<^sub>b Minus line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n -\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b Times line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n *\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b Div line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VNum (n div\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b GT line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (n >\<^sub>d m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b GTE line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (n >\<^sub>d m \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b LT line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (m >\<^sub>d n))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b LTE line l r = (case l of
      VNum n \<Rightarrow> (case l of
        VNum m \<Rightarrow> Inl (VBool (m >\<^sub>d n \<or> n = m))
      | _ \<Rightarrow> Inr (BadNumberArgs, line))
    | _ \<Rightarrow> Inr (BadNumberArgs, line))"
| "denote\<^sub>b EQ line l r = Inl (VBool (l =\<^sub>v r))"
| "denote\<^sub>b NEQ line l r = Inl (VBool (\<not>(l =\<^sub>v r)))"

text \<open>The two control flow operators be expected to be more complex, but in fact are the simplest 
yet: we just return a flag indicating whether the left or the right argument should be returned. We 
take advantage of the mathematical nature of our denotation here: jlox or clox, implemented by 
"updating the world in place", must be careful not to evaluate the right side unless necessary for 
fear of triggering unnecessary observable effects. We can immediately evaluate both arguments and 
then throw away the right's side effects if so indicated.\<close>

datatype side = Left | Right

primrec denote\<^sub>f :: "flow_binop \<Rightarrow> value \<Rightarrow> side" where
  "denote\<^sub>f And l = (if value_to_bool l then Right else Left)"
| "denote\<^sub>f Or l = (if value_to_bool l then Left else Right)"

text \<open>Expressions are where the complexity of our semantics suddenly jumps. Because expressions 
include function calls, which can cause arbitrary memory effects, output, and even nontermination, 
we now need to move to the full state domain. The meaning of an expression, in some environment and 
with a memory state, is a tuple: the value the expression evaluates to, an updated memory, and an 
output (possibly empty, possibly failed) showing any output that occurred during the evaluation of 
the expression. Well, actually, it's a _set_ of tuples - our Elementary Denotational Semantics 
approach makes the value domain _expressible_, but at the cost of returning a set whose members 
represent possible outcomes of greater or lesser definedness. Strings and outputs are completely 
flat domains, though, so eventually the program will have a denotation that is either empty 
(nonterminating) or a singleton (_the_ single possible result). So it's not a worry in practice.\<close>

text \<open>We use the output as a proxy for success or failure of the expression (and later, statement, 
declaration, or program) as a whole; since, ultimately, the state and values are discarded and the 
overall meaning of a program is just its output, we can allow the other parts of the dynamic state 
to become anything after the first error, so long as we ignore all further output. In particular, 
and similar to how we evaluated both halves of the short circuit operator before sometimes 
discarding one, we can "continue" evaluating the program, with the output unchanged. This justifies 
our use of the much simpler \<open>value \<times> value memory \<times> output\<close> rather than, say 
\<open>value \<times> value memory \<times> string + output\<close> (more accurate to what is "really" happening in a real 
implementation, but much more tedious to work with in Isabelle). The left-to-right aborting combine 
operation on states implements this behaviour.\<close>

fun combine_state :: "output \<Rightarrow> value \<times> value memory \<times> output \<Rightarrow> value \<times> value memory \<times> output" 
    (infixr "\<Oplus>" 65) where
  "\<omega> \<Oplus> (\<nu>, \<sigma>, \<omega>') = (\<nu>, \<sigma>, \<omega> \<oplus> \<omega>')"

text \<open>We also make a generic failed state. Since, as noted, the other parts of a failed state cannot 
further affect the output, there is no need to give them meaningful values.\<close>

definition fail :: "runtime_error \<times> nat \<Rightarrow> 'v \<times> 'v memory \<times> output" where
  "fail err \<equiv> (undefined, undefined, FailureOut '''' err)"

text \<open>From here, the exact meaning of an expression is complicated but reads mostly as one would 
expect it to. The fact that we're drawing members from a set rather than simply using a 
subexpression is a bit notationally awkward, but not unmanageably so. We make heavy use of \<open>Set.bind\<close> 
to keep our code flowing - using set-builders explicitly quickly becomes unreadable. When the 
denotation looks up variables, it then takes the set of all values no more defined than the one it 
has. We evaluate operator arguments and then apply them, always making sure to thread the state from 
one subexpression to the next and to combine the outputs afterwards (except in the case of the 
short-circuiting operators). We evaluate the callee of a function before the arguments, but the 
arguments before we check that the callee really is a function or class constructor. Class 
constructors allocate an instance; field gets and sets and method calls are treated much like 
variables and function calls.\<close>

text \<open>Amongst all the other things, one of Lox's more unusual semantic features also first shows up 
here: we have _two_ environments being used to define the meaning of an expression. One, \<rho>, is the 
regular lexical environment defined in the usual way, with all its names having statically-locatable 
declarations preceding them in the code; it is indexes into this that the book's resolver finds. The 
other, \<gamma> (for Global), is a _dynamic_ environment. We will not justify it here yet, but notice how 
it is prioritized below the lexical environment in variable lookup and how it is passed into 
function calls along with the other dynamic state (the argument values and the memory). \<open>this\<close> is 
treated exactly like a variable; \<open>super\<close> requires a special class lookup.\<close>

primrec denote\<^sub>e :: "expr \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> (value \<times> value memory \<times> output) set" 
and denote\<^sub>e\<^sub>s :: "expr list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> 
    (value list \<times> value memory \<times> output) set" where
  "denote\<^sub>e (Literal l) \<rho> \<gamma> \<sigma> = 
    { (denote\<^sub>l l, \<sigma>, empty_output) }"
| "denote\<^sub>e (Variable x) \<rho> \<gamma> \<sigma> = 
    (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> { (\<nu>, \<sigma>, empty_output) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma> \<alpha> }
    | None \<Rightarrow> { fail (UndefinedVariable (id_name x), id_line x) })"
| "denote\<^sub>e (Unop line op e) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        case denote\<^sub>u op line \<nu> of
        Inl \<nu>' \<Rightarrow> { (\<nu>', \<sigma>', \<omega>) }
      | Inr \<epsilon> \<Rightarrow> { \<omega> \<Oplus> fail \<epsilon> })"
| "denote\<^sub>e (Binop line e\<^sub>1 op e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). 
      Set.bind (denote\<^sub>e e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2). 
        case denote\<^sub>b op line \<nu>\<^sub>1 \<nu>\<^sub>2 of
          Inl \<nu> \<Rightarrow> { (\<nu>, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }
        | Inr \<epsilon> \<Rightarrow> { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> fail \<epsilon> }))"
| "denote\<^sub>e (FlowBinop line e\<^sub>1 op e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (denote\<^sub>e e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        case denote\<^sub>f op \<nu>\<^sub>1 of
          Left \<Rightarrow> { (\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1) }
        | Right \<Rightarrow> { (\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2) }))"
| "denote\<^sub>e (Assign x e) \<rho> \<gamma> \<sigma> = 
    (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>', \<omega>). 
        { (\<nu>, update \<sigma>' \<alpha> \<nu>, \<omega>) })
    | None \<Rightarrow> { fail (UndefinedVariable (id_name x), id_line x) })"
| "denote\<^sub>e (Call line e es) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1).
      Set.bind (denote\<^sub>e\<^sub>s es \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2).
        case \<nu> of
          VFunc f \<alpha> \<Rightarrow> 
            if arity f = length \<nu>s 
            then Set.bind (apply f (\<gamma>, \<sigma>\<^sub>2, \<nu>s)) (\<lambda>\<Sigma>. 
              { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> \<Sigma> })
            else { fail (ArityMismatch (arity f) (length \<nu>s), line) }
        | VClass c \<alpha> \<Rightarrow> 
            let f = as_function (lookup \<sigma>\<^sub>2 (the (methods c ''init'')))
            in let (\<alpha>', \<sigma>\<^sub>3) = alloc_own_addr \<sigma>\<^sub>2 (VInstance c Map.empty)
            in if arity f = length \<nu>s 
               then Set.bind (apply f (\<gamma>, \<sigma>\<^sub>3, \<nu>s)) (\<lambda>\<Sigma>. 
                  { \<omega>\<^sub>1 \<Oplus> \<omega>\<^sub>2 \<Oplus> \<Sigma> })
               else { fail (ArityMismatch (arity f) (length \<nu>s), line) }
        | _ \<Rightarrow> { fail (CallNotFun, line) }))"
| "denote\<^sub>e (Get line e x) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>, \<sigma>\<^sub>1, \<omega>). case \<nu> of
      VInstance c f \<alpha> \<Rightarrow> (case f (id_name x) of
          Some \<alpha>' \<Rightarrow> { (\<nu>, \<sigma>\<^sub>1, \<omega>) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma>\<^sub>1 \<alpha>' }
        | None \<Rightarrow> (case find_method (id_name x) c of 
            Some \<alpha>' \<Rightarrow> { (\<nu>, \<sigma>\<^sub>1, \<omega>) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma>\<^sub>1 \<alpha>' }
          | None \<Rightarrow> { fail (UndefinedProp (id_name x), line) }))
    | _ \<Rightarrow> { fail (PropNotInstance, line) })"
| "denote\<^sub>e (Set e\<^sub>1 x e\<^sub>2) \<rho> \<gamma> \<sigma> = 
    Set.bind (denote\<^sub>e e\<^sub>1 \<rho> \<gamma> \<sigma>) (\<lambda>(\<nu>\<^sub>1, \<sigma>\<^sub>1, \<omega>\<^sub>1). 
      Set.bind (denote\<^sub>e e\<^sub>2 \<rho> \<gamma> \<sigma>\<^sub>1) (\<lambda>(\<nu>\<^sub>2, \<sigma>\<^sub>2, \<omega>\<^sub>2). case \<nu>\<^sub>1 of
          VInstance c f \<alpha> \<Rightarrow> 
            let (\<alpha>', \<sigma>\<^sub>3) = case value_cc \<nu>\<^sub>2 of
                ByValue \<Rightarrow> alloc \<sigma>\<^sub>2 \<nu>\<^sub>2
              | ByReference \<alpha>' \<Rightarrow> (\<alpha>', \<sigma>\<^sub>2)
            in { (\<nu>\<^sub>2, update \<sigma>\<^sub>2 \<alpha> (VInstance c (f(id_name x \<mapsto> \<alpha>')) \<alpha>), \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }
        | _ \<Rightarrow> { fail (FieldNotInstance, id_line x) }))"
| "denote\<^sub>e (This line) \<rho> \<gamma> \<sigma> = (case (\<gamma> ++ \<rho>) ''this'' of
      Some \<alpha> \<Rightarrow> { (\<nu>, \<sigma>, empty_output) | \<nu>. \<nu> \<sqsubseteq>\<^sub>v lookup \<sigma> \<alpha> }
    | None \<Rightarrow> { fail (UndefinedVariable ''this'', line) })"
| "denote\<^sub>e (Super x) \<rho> \<gamma> \<sigma> = undefined"


(*


    private fun visitSetExpr(
        expr: Expr.Set,  
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        evaluate(expr.obj, globals, environment, memory, econt) { mem2, obj, s1 -> 
            evaluate(
                expr.value, globals, environment, mem2, extendEcont(s1, econt)
            ) { mem3, value, s2 -> 
                when (obj) {
                is Value.INSTANCE -> {
                    val updated = obj.set(expr.name.name, value.copy())
                    val mem4 = mem3.update(updated.thisAddr, updated)
                    cont(mem4, value, s1 + s2)
                }
                }
                
            }
        }

    private fun visitSuperExpr(
        expr: Expr.Super, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        lookUpVariable(expr.name, globals, environment, memory, econt) { sc -> 
            val superclass = (sc as Value.CLASS).superclass!!
            val thisName = Name("this", 0)
            lookUpVariableAddr(thisName, globals, environment, econt) { objAddr ->
                superclass.findMethod(expr.method.name, objAddr)
                    ?.let { cont(memory, it, "") } 
                    ?: econt(
                        "",
                        expr.method.line, 
                        "Undefined property '${expr.method.name}'."
                    )
            }
        }


 *)

| "denote\<^sub>e\<^sub>s [] \<rho> \<gamma> \<sigma> = 
    { \<Sigma>. 
        \<Sigma> = ([], \<sigma>, empty_output) }"
| "denote\<^sub>e\<^sub>s (e # es) \<rho> \<gamma> \<sigma> = 
    { \<Sigma>. \<exists>\<nu> \<sigma>\<^sub>1 \<omega>\<^sub>1 \<nu>s \<sigma>\<^sub>2 \<omega>\<^sub>2. 
      (\<nu>, \<sigma>\<^sub>1, \<omega>\<^sub>1) \<in> denote\<^sub>e e \<rho> \<gamma> \<sigma> \<and> 
      (\<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>2) \<in> denote\<^sub>e\<^sub>s es \<rho> \<gamma> \<sigma>\<^sub>1 \<and>
      \<Sigma> = (\<nu> # \<nu>s, \<sigma>\<^sub>2, \<omega>\<^sub>1 \<oplus> \<omega>\<^sub>2) }"

primrec denote\<^sub>s :: "stmt \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> (value \<times> value memory \<times> output) set" where
  "denote\<^sub>s (Expression e) \<gamma> \<rho> \<sigma> = denote\<^sub>e e \<gamma> \<rho> \<sigma>"

primrec denote\<^sub>d :: "decl \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> (value \<times> value memory \<times> output) set" where
  "denote\<^sub>d (Statement s) \<gamma> \<rho> \<sigma> = denote\<^sub>s s \<gamma> \<rho> \<sigma>"

primrec denote\<^sub>d\<^sub>s :: "decl list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value \<times> value memory \<times> output" 
    where
  "denote\<^sub>d\<^sub>s [] \<gamma> \<rho> \<sigma> = (VNil, \<sigma>, empty_output)"

primrec denote\<^sub>p :: "prog \<Rightarrow> output" where
  "denote\<^sub>p (Program ds) = (case denote\<^sub>d\<^sub>s ds Map.empty Map.empty empty_mem of 
      (\<sigma>, \<nu>, \<omega>) \<Rightarrow> \<omega>)"

definition lox_denotation :: "program \<Rightarrow> string \<times> string" where
  "lox_denotation p \<equiv> (
    let p' = abstract\<^sub>p p
    in let res_err = resolve\<^sub>p p'
    in if res_err \<noteq> '''' then ('''', res_err) else case denote\<^sub>p p' of
        SuccessOut s \<Rightarrow> (s, '''')
      | FailureOut s (err, line) \<Rightarrow> (s, runtime_error err line))"

(*

package com.craftinginterpreters.lox

object Interpreter {
    private val clockFun = Value.FUNCTION("<native fn>") { line, _, memory, args, econt, cont ->
        checkArgs(line, args, listOf(), econt) { _ ->
            cont(memory, Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0), "")
        }
    }

    fun interpret(decls: List<Decl>, econt: (String, Int, String) -> Unit, cont: (String) -> Unit): Unit =
        executeGlobalBlock(
            decls, 
            mapOf("clock" to Addr(0)), 
            mapOf(), 
            Memory(1, mapOf(Addr(0) to clockFun)),
            econt,
            cont
        )

    private fun executeGlobalBlock(
        decls: List<Decl>, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (String) -> Unit
    ): Unit = 
        if (decls.size == 0) 
            cont("")
        else
            executeGlobalDeclaration(
                decls.first(), globals, environment, memory, econt
            ) { glbs, mem2, s1 ->
                executeGlobalBlock(
                    decls.drop(1), glbs, environment, mem2, extendEcont(s1, econt)
                ) { s2 -> 
                    cont(s1 + s2)
                }
            } 

    private fun executeGlobalDeclaration(
        decl: Decl, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, String) -> Unit
    ): Unit =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory, econt) { mem2, value, s ->
                    val (addr, mem3) = mem2.alloc(value.copy())
                    cont(globals + (decl.name.name to addr), mem3, s)
                }
            is Decl.Class -> 
                visitClassDecl(
                    decl, globals, environment, memory, true, econt
                ) { glbs, _, mem2, s -> 
                    cont(glbs, mem2, s) 
                }
            is Decl.Function -> {
                val (addr, mem2) = memory.alloc(makeFunction(decl, environment))
                cont(globals + (decl.name.name to addr), mem2, "")
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment, memory, econt) { _, mem2, _, s -> 
                    cont(globals, mem2, s) 
                }
        }

    private fun executeBlock(
        decls: List<Decl>, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, Value?, String) -> Unit
    ): Unit = 
        if (decls.size == 0) 
            cont(environment, memory, null, "")
        else {
            executeDeclaration(
                decls.first(), globals, environment, memory, econt
            ) { env, mem2, value, s1 ->
                if (value == null) 
                    executeBlock(
                        decls.drop(1), globals, env, mem2, extendEcont(s1, econt)
                    ) { env2, mem3, v2, s2 ->
                        cont(env2, mem3, v2, s1 + s2)
                    }
                else 
                    cont(env, mem2, value, s1)
            } 
        }

    private fun executeDeclaration(
        decl: Decl, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, Value?, String) -> Unit
    ): Unit =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory, econt) { mem2, value, s ->
                    val (addr, mem3) = mem2.alloc(value.copy())
                    cont(environment + (decl.name.name to addr), mem3, null, s)
                }
            is Decl.Class -> 
                visitClassDecl(
                    decl, globals, environment, memory, false, econt
                ) { _, env, mem2, s -> 
                    cont(env, mem2, null, s) 
                } 
            is Decl.Function -> {
                val addr = memory.next()
                val env = environment + (decl.name.name to addr)
                val (_, mem2) = memory.alloc(makeFunction(decl, env))
                cont(env, mem2, null, "")
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment, memory, econt, cont)
        }
            
    private fun visitClassDecl(
        stmt: Decl.Class, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        isGlobal: Boolean,
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Environment, Memory, String) -> Unit
    ): Unit {
        val classAddr = memory.next()
        val environment1 = 
            if (isGlobal) environment else environment + (stmt.name.name to classAddr)
        val globals1 = 
            if (isGlobal) globals + (stmt.name.name to classAddr) else globals

        //"super" is actually this class
        val environment2 = 
            if (stmt.superclass != null) environment1 + ("super" to classAddr) 
            else environment1

        val methods = 
            stmt.methods.associate { method -> 
                (method.name.name to makeMethod(method, environment2)) 
            }
        val arity: Int? = methods["init"]?.arity

        return if (stmt.superclass != null)
            lookUpVariable(stmt.superclass, globals, environment, memory, econt) { superclass ->
                if (superclass is Value.CLASS) {
                    val klass = Value.CLASS(
                        stmt.name.name, 
                        arity ?: superclass?.arity ?: 0, 
                        superclass, 
                        methods
                    )
                    val (_, mem2) = memory.alloc(klass)
                    cont(globals1, environment1, mem2, "")
                } else
                    econt stmt.superclass.line SuperclassNotClass
            }
        else {
            val klass = Value.CLASS(
                stmt.name.name, 
                arity ?: 0, 
                null, 
                methods
            )
            val (_, mem2) = memory.alloc(klass)
            cont(globals1, environment1, mem2, "")
        }
    }

    private fun checkArgs(
        line: Int, 
        args: List<Value>, 
        params: List<Name>,
        econt: (String, Int, String) -> Unit,
        cont: (Unit) -> Unit
    ): Unit = 
        if (args.size != params.size)
      
            econt line, ArityMismatch ${params.size} {args.size}
        else 
            cont(Unit)

    private fun bindArgs(
        environment: Environment, 
        memory: Memory,
        arguments: List<Value>, 
        params: List<Name>
    ): Pair<Environment, Memory> = 
        params.zip(arguments).fold(Pair(environment, memory)) { envMem, pa -> 
            val (addr, mem2) = envMem.second.alloc(pa.second.copy())
            Pair(envMem.first + (pa.first.name to addr), mem2)
        }

    private fun makeFunction(
        declaration: Decl.Function, 
        closure: Environment
    ): Value.FUNCTION =
        Value.FUNCTION(
            "<fn ${declaration.name.name}>"
        ) { line, globals, memory, arguments, econt, cont ->
            checkArgs(line, arguments, declaration.params, econt) { _ ->
                val (environment, mem2) = bindArgs(closure, memory, arguments, declaration.params)
                executeBlock(
                    declaration.body, globals, environment, mem2, econt
                ) { env, mem3, value, s -> 
                    cont(mem3, value ?: Value.NIL, s)
                }
            }
        }

    private fun makeMethod(
        declaration: Decl.Function, 
        closure: Environment
    ): Value.CLASS.METHOD =
        Value.CLASS.METHOD(
            "<fn ${declaration.name.name}>", 
            declaration.params.size
        ) { instance, line, globals, memory, arguments, econt, cont ->
            checkArgs(line, arguments, declaration.params, econt) { _ ->
                val closure2 = closure + ("this" to instance)
                val (environment, mem2) = bindArgs(closure2, memory, arguments, declaration.params)

                executeBlock(
                    declaration.body, globals, environment, mem2, econt
                ) { env, mem3, value, s ->
                    if (declaration.name.name == "init") 
                        lookUpVariable(
                            Name("this", 0), globals, closure2, mem3, extendEcont(s, econt)
                        ) {
                            cont(mem3, it, s)
                        }
                    else 
                        cont(mem3, value ?: Value.NIL, s)
                }
            }
        }

    private fun executeStatement(
        stmt: Stmt, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, Value?, String) -> Unit
    ): Unit {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, globals, environment, memory, econt) { mem2, _, s -> 
                    cont(environment, mem2, null, s)
                }
            is Stmt.Print ->
                evaluate(stmt.expression, globals, environment, memory, econt) { mem2, result, s -> 
                    cont(environment, mem2, null, s + result.printed + "\n")
                }
            is Stmt.Block -> 
                executeBlock(
                    stmt.statements, globals, environment, memory, econt
                ) { _, mem2, value, s ->
                    cont(environment, mem2, value, s)
                }
            is Stmt.If -> visitIfStmt(stmt, globals, environment, memory, econt, cont)
            is Stmt.While -> visitWhileStmt(stmt, globals, environment, memory, econt, cont)
            is Stmt.Return -> 
                stmt.value?.let { 
                    evaluate(it, globals, environment, memory, econt) { mem2, value, s ->
                        cont(environment, mem2, value, s)
                    } 
                } ?: cont(environment, memory, Value.NIL, "")
        }
    }

    private fun visitIfStmt(
        stmt: Stmt.If, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, Value?, String) -> Unit
    ): Unit =
        evaluate(stmt.condition, globals, environment, memory, econt) { mem2, cond, s1 -> 
            if (isTruthy(cond))
                executeStatement(
                    stmt.thenBranch, globals, environment, mem2, extendEcont(s1, econt)
                ) { env, mem3, v, s2 ->
                    cont(env, mem3, v, s1 + s2)
                }
            else
                executeStatement(
                    stmt.elseBranch, globals, environment, mem2, extendEcont(s1, econt)
                ) { env, mem3, v, s2 ->
                    cont(env, mem3, v, s1 + s2)
                }
        }

    private fun visitWhileStmt(
        stmt: Stmt.While, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (String, Int, String) -> Unit,
        cont: (Environment, Memory, Value?, String) -> Unit
    ): Unit =
        evaluate(stmt.condition, globals, environment, memory, econt) { mem2, cond, s1 -> 
            if (isTruthy(cond))
                executeStatement(
                    stmt.body, globals, environment, mem2, extendEcont(s1, econt)
                ) { _, mem3, value, s2 -> 
                    if (value != null) cont(environment, mem3, value, s1 + s2)
                    else visitWhileStmt(
                        stmt, globals, environment, mem3, extendEcont(s1 + s2, econt)
                    ) { env, mem4, v2, s3 ->
                        cont(env, mem4, v2, s1 + s2 + s3)
                    }
                }
            else
                cont(environment, mem2, null, s1)
        }

    private fun evaluate(
        expr: Expr, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        when (expr) {
            is Expr.Get -> visitGetExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Set -> visitSetExpr(expr, globals, environment, memory, econt, cont)
            is Expr.This -> 
                lookUpVariable(expr.name, globals, environment, memory, econt) { 
                    cont(memory, it, "") 
                }
            is Expr.Super -> visitSuperExpr(expr, globals, environment, memory, econt, cont)
        }


        }


    private fun lookUpVariableAddr(
        name: Name, 
        globals: Environment, 
        environment: Environment,
        econt: (String, Int, String) -> Unit,
        cont: (Addr) -> Unit
    ): Unit =
        environment[name.name]?.let { cont(it) } 
            ?: globals[name.name]?.let { cont(it) }
            ?: econt("", name.line, "Undefined variable '${name.name}'.")

    private fun lookUpVariable(
        name: Name, 
        globals: Environment, 
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Value) -> Unit
    ): Unit =
        lookUpVariableAddr(name, globals, environment, econt) { 
            cont(memory.getValue(it))
        }

    private fun extendEcont(
        s: String, 
        econt: (String, Int, String) -> Unit
    ): (String, Int, String) -> Unit =
        { s2, line, message -> econt(s + s2, line, message) }

}

*)

(* 

sealed class Value(val printed: String) {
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

*)

end