theory Semantics
  imports Values
begin

section \<open>Semantics\<close>

text \<open>We then have another batch of errors, this time for runtime failures. We also add a utility 
function to dump an error straight to stderr with the correct message.\<close>

datatype runtime_error = 
  SuperclassNotClass | ArityMismatch nat nat | BadAddArgs | CallNotFun | UndefinedProp string
  | PropNotInstance | FieldNotInstance | UndefinedVariable string

primrec runtime_error_message :: "runtime_error \<Rightarrow> string" where
  "runtime_error_message SuperclassNotClass = ''Superclass must be a class.''"
| "runtime_error_message (ArityMismatch p a) = 
    ''Expected '' @ nat_to_string p @ '' arguments but got '' @ nat_to_string a @ ''.''"
| "runtime_error_message BadAddArgs = ''Operands must be two numbers or two strings.''"
| "runtime_error_message CallNotFun = ''Can only call functions and classes.''"
| "runtime_error_message (UndefinedProp x) = ''Undefined property '' @ x @ ''.''"
| "runtime_error_message PropNotInstance = ''Only instances have properties.''"
| "runtime_error_message FieldNotInstance = ''Only instances have fields.''"
| "runtime_error_message (UndefinedVariable x) = ''Undefined variable '' @ sq @ x @ sq @ ''.''"

definition runtime_error :: "runtime_error \<Rightarrow> nat \<Rightarrow> output" where
  "runtime_error err line \<equiv> 
    Out '''' (runtime_error_message err @ nl @ ''line '' @ nat_to_string line @ '']'')"

text \<open>And now, finally, the meaning of a Lox program.\<close>

text \<open>The meaning of a literal is just the obvious associated value.\<close>

primrec denote\<^sub>l :: "literal \<Rightarrow> value" where
  "denote\<^sub>l NIL = VNil"
| "denote\<^sub>l (BOOLEAN b) = VBool b"
| "denote\<^sub>l (NUMBER d) = VNum d"
| "denote\<^sub>l (STRING d) = VStr d"

text \<open>The meaning of a binary operation is straightforward, but we \<close>

primrec denote\<^sub>e :: "expr \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> value memory \<times> value \<times> output" where
  "denote\<^sub>e (Literal l) \<gamma> \<rho> \<sigma> = (\<sigma>, denote\<^sub>l l, empty_output)"
| "denote\<^sub>e (Variable x) \<gamma> \<rho> \<sigma> = (case (\<gamma> ++ \<rho>) (id_name x) of
      Some \<alpha> \<Rightarrow> (\<sigma>, lookup \<sigma> \<alpha>, empty_output)
    | None \<Rightarrow> (\<sigma>, VNil, runtime_error (UndefinedVariable (id_name x)) (id_line x)))"

primrec denote\<^sub>s :: "stmt \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> env \<times> value memory \<times> value \<times> output" where
  "denote\<^sub>s (Expression e) \<gamma> \<rho> \<sigma> = (\<gamma>, denote\<^sub>e e \<gamma> \<rho> \<sigma>)"

primrec denote\<^sub>d :: "decl \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> env \<times> value memory \<times> value \<times> output" where
  "denote\<^sub>d (Statement s) \<gamma> \<rho> \<sigma> = denote\<^sub>s s \<gamma> \<rho> \<sigma>"

primrec denote\<^sub>d\<^sub>s :: "decl list \<Rightarrow> env \<Rightarrow> env \<Rightarrow> value memory \<Rightarrow> env \<times> value memory \<times> value \<times> output" 
    where
  "denote\<^sub>d\<^sub>s [] \<gamma> \<rho> \<sigma> = (\<gamma>, \<sigma>, VNil, empty_output)"

primrec denote\<^sub>p :: "prog \<Rightarrow> output" where
  "denote\<^sub>p (Program ds) = (case denote\<^sub>d\<^sub>s ds Map.empty Map.empty empty_mem of 
      (\<gamma>, \<sigma>, \<nu>, \<omega>) \<Rightarrow> \<omega>)"

definition lox_denotation :: "program \<Rightarrow> output" where
  "lox_denotation p \<equiv> (
    let p' = abstract\<^sub>p p
    in let re = resolve\<^sub>p p'
    in if re \<noteq> '''' then Out '''' re else denote\<^sub>p p')"

(*

package com.craftinginterpreters.lox

typealias Environment = Map<String, Addr>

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
            is Expr.Binary -> visitBinaryExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Variable -> 
                lookUpVariable(expr.name, globals, environment, memory, econt) { 
                    cont(memory, it, "")
                }
            is Expr.Assign -> visitAssignExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Logical -> visitLogicalExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Call -> visitCallExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Get -> visitGetExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Set -> visitSetExpr(expr, globals, environment, memory, econt, cont)
            is Expr.This -> 
                lookUpVariable(expr.name, globals, environment, memory, econt) { 
                    cont(memory, it, "") 
                }
            is Expr.Super -> visitSuperExpr(expr, globals, environment, memory, econt, cont)
        }

    private fun visitUnaryExpr(
        expr: Expr.Unary, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        evaluate(expr.right, globals, environment, memory, econt) { mem2, right, s -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right, extendEcont(s, econt)) { v ->
                    cont(mem2, Value.NUMBER(-v), s)
                }
            Unop.Not -> cont(mem2, Value.BOOLEAN(!isTruthy(right)), s)
            }
        }

    private fun visitBinaryExpr(
        expr: Expr.Binary, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        evaluate(expr.left, globals, environment, memory, econt) { mem2, left, s1 -> 
            evaluate(
                expr.right, globals, environment, mem2, extendEcont(s1, econt)
            ) { mem3, right, s2 ->
                when (expr.operator) {
                Binop.Plus ->
                    if (left is Value.NUMBER && right is Value.NUMBER)
                        cont(mem3, Value.NUMBER(left.value + right.value), s1 + s2)
                    else if (left is Value.STRING && right is Value.STRING)
                        cont(mem3, Value.STRING(left.value + right.value), s1 + s2)
                    else 
                        econt (s1 + s2) expr.line, BadAddArgs)
                Binop.Minus ->
                    checkNumberOperands(
                        expr.line, left, right, extendEcont(s1 + s2, econt)
                    ) { a, b -> 
                        cont(mem3, Value.NUMBER(a - b), s1 + s2)
                    }
                Binop.Div ->
                    checkNumberOperands(
                        expr.line, left, right, extendEcont(s1 + s2, econt)
                    ) { a, b -> 
                        cont(mem3, Value.NUMBER(a / b), s1 + s2)
                    }
                Binop.Times ->
                    checkNumberOperands(
                        expr.line, left, right, extendEcont(s1 + s2, econt)
                    ) { a, b -> 
                        cont(mem3, Value.NUMBER(a * b), s1 + s2)
                    }
                Binop.GT ->
                    checkNumberOperands(
                        expr.line, left, right, extendEcont(s1 + s2, econt)
                    ) { a, b -> 
                        cont(mem3, Value.BOOLEAN(a > b), s1 + s2)
                    }
                Binop.GTE ->
                    checkNumberOperands(
                        expr.line, left, right, extendEcont(s1 + s2, econt)
                    ) { a, b -> 
                        cont(mem3, Value.BOOLEAN(a >= b), s1 + s2)
                    }
                Binop.LT -> 
                    checkNumberOperands(
                        expr.line, left, right, extendEcont(s1 + s2, econt)
                    ) { a, b -> 
                        cont(mem3, Value.BOOLEAN(a < b), s1 + s2)
                    }
                Binop.LTE -> 
                    checkNumberOperands(
                        expr.line, left, right, extendEcont(s1 + s2, econt)
                    ) { a, b -> 
                        cont(mem3, Value.BOOLEAN(a <= b), s1 + s2)
                    }
                Binop.Neq -> cont(mem3, Value.BOOLEAN(left != right), s1 + s2)
                Binop.Eq -> cont(mem3, Value.BOOLEAN(left == right), s1 + s2)
                }
            }
        }

    private fun visitAssignExpr(
        expr: Expr.Assign, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        evaluate(expr.value, globals, environment, memory, econt) { mem2, value, s -> 
            lookUpVariableAddr(expr.name, globals, environment, extendEcont(s, econt)) { addr ->
                val mem3 = mem2.update(addr, value)
                cont(mem3, value, s)
            }
        }

    private fun visitLogicalExpr(
        expr: Expr.Logical, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        evaluate(expr.left, globals, environment, memory, econt) { mem2, left, s1 -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) cont(mem2, left, s1)
                    else 
                        evaluate(
                            expr.right, globals, environment, mem2, extendEcont(s1, econt)
                        ) { mem3, right, s2 -> 
                            cont(mem3, right, s1 + s2)
                        }
                LogicalOp.Or -> 
                    if (isTruthy(left)) cont(mem2, left, s1) 
                    else 
                        evaluate(
                            expr.right, globals, environment, mem2, extendEcont(s1, econt)
                        ) { mem3, right, s2 -> 
                            cont(mem3, right, s1 + s2)
                        }
            }
        }

    private fun visitCallExpr(
        expr: Expr.Call, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        evaluate(expr.callee, globals, environment, memory, econt) { mem2, callee, s1 -> 
            evaluateArgs(
                expr.arguments, globals, environment, mem2, extendEcont(s1, econt)
            ) { mem3, args, s2 -> 
                when (callee) {
                is Value.FUNCTION -> 
                    callee.call(expr.line, globals, mem3, args, extendEcont(s1 + s2, econt), cont)
                is Value.CLASS -> 
                    if (args.size != callee.arity)
                        econt
                            (s1 + s2)
                            expr.line, 
                            ArityMismnatch ${callee.arity} ${args.size}."
                        )
                    else {
                        val instanceAddr = mem3.next()
                        val instance = Value.INSTANCE(callee, instanceAddr, mapOf())
                        val (_, mem4) = mem3.alloc(instance)
                        callee.construct(
                            instanceAddr, expr.line, globals, mem4, args, extendEcont(s1 + s2, econt)
                        ) { mem5, _, s3 ->
                            cont(mem5, instance, s1 + s2 + s3) 
                        } 
                    }
                else -> econt(s1 + s2, expr.line, "Can only call functions and classes.")
                }
            }
        }

    private fun evaluateArgs(
        args: List<Expr>, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, List<Value>, String) -> Unit
    ): Unit =
        if (args.size == 0) 
            cont(memory, listOf(), "")
        else
            evaluate(args.first(), globals, environment, memory, econt) { mem2, value, s1 ->
                evaluateArgs(
                    args.drop(1), globals, environment, mem2, extendEcont(s1, econt)
                ) { mem3, values, s2 -> 
                    cont(mem3, listOf(value) + values, s1 + s2)
                }
            } 

    private fun visitGetExpr(
        expr: Expr.Get, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (String, Int, String) -> Unit,
        cont: (Memory, Value, String) -> Unit
    ): Unit =
        evaluate(expr.obj, globals, environment, memory, econt) { mem2, obj, s -> 
            when (obj) {
            is Value.INSTANCE ->
                obj.get(expr.name.name, expr.name.line)
                    ?.let { cont(mem2, mem2.rootValue(it), s) }
                    ?: econt(s, expr.name.line, "Undefined property '${expr.name.name}'.")
            else -> econt(s, expr.name.line, "Only instances have properties.")
            }
        }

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
                else -> econt(s1 + s2, expr.name.line, "Only instances have fields.")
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

    private fun isTruthy(obj: Value): Boolean =
        obj != Value.NIL && (obj !is Value.BOOLEAN || obj.value)

    private fun checkNumberOperand(
        line: Int, 
        operand: Value,
        econt: (String, Int, String) -> Unit,
        cont: (Double) -> Unit
    ): Unit =
        if (operand !is Value.NUMBER) econt("", line, "Operand must be a number.")
        else cont(operand.value)

    private fun checkNumberOperands(
        line: Int, 
        left: Value, 
        right: Value, 
        econt: (String, Int, String) -> Unit,
        cont: (Double, Double) -> Unit,
    ): Unit =
        if (left !is Value.NUMBER || right !is Value.NUMBER)
            econt("", line, "Operands must be numbers.")
        else 
            cont(left.value, right.value)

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