package com.craftinginterpreters.lox

typealias Environment = Map<String, Addr>

object Interpreter {
    private val clockFun = Value.FUNCTION("<native fn>") { line, _, memory, args, econt, cont ->
        checkArgs(line, args, listOf(), econt) { _ ->
            cont(memory, Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0))
        }
    }

    fun interpret(decls: List<Decl>, econt: (Int, String) -> Unit): Unit =
        executeGlobalBlock(
            decls, 
            mapOf("clock" to Addr(0)), 
            mapOf(), 
            Memory(1, mapOf(Addr(0) to clockFun)),
            econt
        )

    private fun executeGlobalBlock(
        decls: List<Decl>, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit
    ): Unit = 
        if (decls.size == 0) 
            Unit
        else
            executeGlobalDeclaration(
                decls.first(), globals, environment, memory, econt
            ) { glbs, mem2 ->
                executeGlobalBlock(decls.drop(1), glbs, environment, mem2, econt)
            } 

    private fun executeGlobalDeclaration(
        decl: Decl, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Environment, Memory) -> Unit
    ): Unit =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory, econt) { mem2, value ->
                    val (addr, mem3) = mem2.alloc(value.copy())
                    cont(globals + (decl.name.name to addr), mem3)
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, memory, true, econt) { glbs, _, mem2 -> 
                    cont(glbs, mem2) 
                }
            is Decl.Function -> {
                val (addr, mem2) = memory.alloc(makeFunction(decl, environment))
                cont(globals + (decl.name.name to addr), mem2)
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment, memory, econt) { _, mem2, _ -> 
                    cont(globals, mem2) 
                }
        }

    private fun executeBlock(
        decls: List<Decl>, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (Int, String) -> Unit,
        cont: (Environment, Memory, Value?) -> Unit
    ): Unit = 
        if (decls.size == 0) 
            cont(environment, memory, null)
        else {
            executeDeclaration(
                decls.first(), globals, environment, memory, econt
            ) { env, mem2, value ->
                if (value == null) 
                    executeBlock(decls.drop(1), globals, env, mem2, econt, cont)
                else 
                    cont(env, mem2, value)
            } 
        }

    private fun executeDeclaration(
        decl: Decl, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Environment, Memory, Value?) -> Unit
    ): Unit =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory, econt) { mem2, value ->
                    val (addr, mem3) = mem2.alloc(value.copy())
                    cont(environment + (decl.name.name to addr), mem3, null)
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, memory, false, econt) { _, env, mem2 -> 
                    cont(env, mem2, null) 
                } 
            is Decl.Function -> {
                val addr = memory.next()
                val env = environment + (decl.name.name to addr)
                val (_, mem2) = memory.alloc(makeFunction(decl, env))
                cont(env, mem2, null)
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
        econt: (Int, String) -> Unit,
        cont: (Environment, Environment, Memory) -> Unit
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
                    cont(globals1, environment1, mem2)
                } else
                    econt(stmt.superclass.line, "Superclass must be a class.")
            }
        else {
            val klass = Value.CLASS(
                stmt.name.name, 
                arity ?: 0, 
                null, 
                methods
            )
            val (_, mem2) = memory.alloc(klass)
            cont(globals1, environment1, mem2)
        }
    }

    private fun checkArgs(
        line: Int, 
        args: List<Value>, 
        params: List<Name>,
        econt: (Int, String) -> Unit,
        cont: (Unit) -> Unit
    ): Unit = 
        if (args.size != params.size)
            econt(line, "Expected ${params.size} arguments but got ${args.size}.")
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
                ) { env, mem3, value -> 
                    cont(mem3, value ?: Value.NIL) }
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
                ) { env, mem3, value ->
                    if (declaration.name.name == "init") 
                        lookUpVariable(Name("this", 0), globals, closure2, mem3, econt) {
                            cont(mem3, it)
                        }
                    else 
                        cont(mem3, value ?: Value.NIL)
                }
            }
        }

    private fun executeStatement(
        stmt: Stmt, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (Int, String) -> Unit,
        cont: (Environment, Memory, Value?) -> Unit
    ): Unit {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, globals, environment, memory, econt) { mem2, _ -> 
                    cont(environment, mem2, null)
                }
            is Stmt.Print ->
                evaluate(stmt.expression, globals, environment, memory, econt) { mem2, result -> 
                    println(result.printed)
                    cont(environment, mem2, null)
                }
            is Stmt.Block -> 
                executeBlock(
                    stmt.statements, globals, environment, memory, econt
                ) { _, mem2, value ->
                    cont(environment, mem2, value)
                }
            is Stmt.If -> visitIfStmt(stmt, globals, environment, memory, econt, cont)
            is Stmt.While -> visitWhileStmt(stmt, globals, environment, memory, econt, cont)
            is Stmt.Return -> 
                stmt.value?.let { evaluate(it, globals, environment, memory, econt) { mem2, value ->
                    cont(environment, mem2, value) } }
                    ?: cont(environment, memory, Value.NIL)
        }
    }

    private fun visitIfStmt(
        stmt: Stmt.If, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (Int, String) -> Unit,
        cont: (Environment, Memory, Value?) -> Unit
    ): Unit =
        evaluate(stmt.condition, globals, environment, memory, econt) { mem2, cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.thenBranch, globals, environment, mem2, econt, cont)
            else
                executeStatement(stmt.elseBranch, globals, environment, mem2, econt, cont)
        }

    private fun visitWhileStmt(
        stmt: Stmt.While, 
        globals: Environment,
        environment: Environment,
        memory: Memory, 
        econt: (Int, String) -> Unit,
        cont: (Environment, Memory, Value?) -> Unit
    ): Unit =
        evaluate(stmt.condition, globals, environment, memory, econt) { mem2, cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.body, globals, environment, mem2, econt) { _, mem3, value -> 
                    if (value != null) cont(environment, mem3, value)
                    else visitWhileStmt(stmt, globals, environment, mem3, econt, cont)
                }
            else
                cont(environment, mem2, null)
        }

    private fun evaluate(
        expr: Expr, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        when (expr) {
            is Expr.Literal -> cont(memory, Value.fromLiteral(expr.value))
            is Expr.Grouping -> evaluate(expr.expression, globals, environment, memory, econt, cont)
            is Expr.Unary -> visitUnaryExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Binary -> visitBinaryExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Variable -> 
                lookUpVariable(expr.name, globals, environment, memory, econt) { cont(memory, it) }
            is Expr.Assign -> visitAssignExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Logical -> visitLogicalExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Call -> visitCallExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Get -> visitGetExpr(expr, globals, environment, memory, econt, cont)
            is Expr.Set -> visitSetExpr(expr, globals, environment, memory, econt, cont)
            is Expr.This -> 
                lookUpVariable(expr.name, globals, environment, memory, econt) { cont(memory, it) }
            is Expr.Super -> visitSuperExpr(expr, globals, environment, memory, econt, cont)
        }

    private fun visitUnaryExpr(
        expr: Expr.Unary, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        evaluate(expr.right, globals, environment, memory, econt) { mem2, right -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right, econt) { v ->
                    cont(mem2, Value.NUMBER(-v))
                }
            Unop.Not -> cont(mem2, Value.BOOLEAN(!isTruthy(right)))
            }
        }

    private fun visitBinaryExpr(
        expr: Expr.Binary, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        evaluate(expr.left, globals, environment, memory, econt) { mem2, left -> 
            evaluate(expr.right, globals, environment, mem2, econt) { mem3, right ->
                when (expr.operator) {
                Binop.Plus ->
                    if (left is Value.NUMBER && right is Value.NUMBER)
                        cont(mem3, Value.NUMBER(left.value + right.value))
                    else if (left is Value.STRING && right is Value.STRING)
                        cont(mem3, Value.STRING(left.value + right.value))
                    else 
                        econt(expr.line, "Operands must be two numbers or two strings.")
                Binop.Minus ->
                    checkNumberOperands(expr.line, left, right, econt) { a, b -> 
                        cont(mem3, Value.NUMBER(a - b))
                    }
                Binop.Div ->
                    checkNumberOperands(expr.line, left, right, econt) { a, b -> 
                        cont(mem3, Value.NUMBER(a / b))
                    }
                Binop.Times ->
                    checkNumberOperands(expr.line, left, right, econt) { a, b -> 
                        cont(mem3, Value.NUMBER(a * b))
                    }
                Binop.GT ->
                    checkNumberOperands(expr.line, left, right, econt) { a, b -> 
                        cont(mem3, Value.BOOLEAN(a > b))
                    }
                Binop.GTE ->
                    checkNumberOperands(expr.line, left, right, econt) { a, b -> 
                        cont(mem3, Value.BOOLEAN(a >= b))
                    }
                Binop.LT -> 
                    checkNumberOperands(expr.line, left, right, econt) { a, b ->
                        cont(mem3, Value.BOOLEAN(a < b))
                    }
                Binop.LTE -> 
                    checkNumberOperands(expr.line, left, right, econt) { a, b -> 
                        cont(mem3, Value.BOOLEAN(a <= b))
                    }
                Binop.Neq -> cont(mem3, Value.BOOLEAN(left != right))
                Binop.Eq -> cont(mem3, Value.BOOLEAN(left == right))
                }
            }
        }

    private fun visitAssignExpr(
        expr: Expr.Assign, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        evaluate(expr.value, globals, environment, memory, econt) { mem2, value -> 
            lookUpVariableAddr(expr.name, globals, environment, econt) { addr ->
                val mem3 = mem2.update(addr, value)
                cont(mem3, value)
            }
        }

    private fun visitLogicalExpr(
        expr: Expr.Logical, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        evaluate(expr.left, globals, environment, memory, econt) { mem2, left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) cont(mem2, left) 
                    else evaluate(expr.right, globals, environment, mem2, econt, cont)
                LogicalOp.Or -> 
                    if (isTruthy(left)) cont(mem2, left) 
                    else evaluate(expr.right, globals, environment, mem2, econt, cont)
            }
        }

    private fun visitCallExpr(
        expr: Expr.Call, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        evaluate(expr.callee, globals, environment, memory, econt) { mem2, callee -> 
            evaluateArgs(expr.arguments, globals, environment, mem2, econt) { mem3, args -> 
                when (callee) {
                is Value.FUNCTION -> callee.call(expr.line, globals, mem3, args, econt, cont)
                is Value.CLASS -> 
                    if (args.size != callee.arity)
                        econt(
                            expr.line, 
                            "Expected ${callee.arity} arguments but got ${args.size}."
                        )
                    else {
                        val instanceAddr = mem3.next()
                        val instance = Value.INSTANCE(callee, instanceAddr, mapOf())
                        val (_, mem4) = mem3.alloc(instance)
                        callee.construct(
                            instanceAddr, expr.line, globals, mem4, args, econt
                        ) { mem5, _ ->
                            cont(mem5, instance) 
                        } 
                    }
                else -> econt(expr.line, "Can only call functions and classes.")
                }
            }
        }

    private fun evaluateArgs(
        args: List<Expr>, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, List<Value>) -> Unit
    ): Unit =
        if (args.size == 0) 
            cont(memory, listOf())
        else
            evaluate(args.first(), globals, environment, memory, econt) { mem2, value ->
                evaluateArgs(args.drop(1), globals, environment, mem2, econt) { mem3, values -> 
                    cont(mem3, listOf(value) + values)
                }
            } 

    private fun visitGetExpr(
        expr: Expr.Get, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        evaluate(expr.obj, globals, environment, memory, econt) { mem2, obj -> 
            when (obj) {
            is Value.INSTANCE ->
                obj.get(expr.name.name, expr.name.line)
                    ?.let { cont(mem2, mem2.rootValue(it)) }
                    ?: econt(expr.name.line, "Undefined property '${expr.name.name}'.")
            else -> econt(expr.name.line, "Only instances have properties.")
            }
        }

    private fun visitSetExpr(
        expr: Expr.Set,  
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        evaluate(expr.obj, globals, environment, memory, econt) { mem2, obj -> 
            evaluate(expr.value, globals, environment, mem2, econt) { mem3, value -> 
                when (obj) {
                is Value.INSTANCE -> {
                    val updated = obj.set(expr.name.name, value.copy())
                    val mem4 = mem3.update(updated.thisAddr, updated)
                    cont(mem4, value)
                }
                else -> econt(expr.name.line, "Only instances have fields.")
                }
                
            }
        }

    private fun visitSuperExpr(
        expr: Expr.Super, 
        globals: Environment,
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Memory, Value) -> Unit
    ): Unit =
        lookUpVariable(expr.name, globals, environment, memory, econt) { sc -> 
            val superclass = (sc as Value.CLASS).superclass!!
            val thisName = Name("this", 0)
            lookUpVariableAddr(thisName, globals, environment, econt) { objAddr ->
                superclass.findMethod(expr.method.name, objAddr)
                    ?.let { cont(memory, it) } 
                    ?: econt(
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
        econt: (Int, String) -> Unit,
        cont: (Double) -> Unit
    ): Unit =
        if (operand !is Value.NUMBER) econt(line, "Operand must be a number.")
        else cont(operand.value)

    private fun checkNumberOperands(
        line: Int, 
        left: Value, 
        right: Value, 
        econt: (Int, String) -> Unit,
        cont: (Double, Double) -> Unit,
    ): Unit =
        if (left !is Value.NUMBER || right !is Value.NUMBER)
            econt(line, "Operands must be numbers.")
        else 
            cont(left.value, right.value)

    private fun lookUpVariableAddr(
        name: Name, 
        globals: Environment, 
        environment: Environment,
        econt: (Int, String) -> Unit,
        cont: (Addr) -> Unit
    ): Unit =
        environment[name.name]?.let { cont(it) } 
            ?: globals[name.name]?.let { cont(it) }
            ?: econt(name.line, "Undefined variable '${name.name}'.")

    private fun lookUpVariable(
        name: Name, 
        globals: Environment, 
        environment: Environment,
        memory: Memory,
        econt: (Int, String) -> Unit,
        cont: (Value) -> Unit
    ): Unit =
        lookUpVariableAddr(name, globals, environment, econt) { 
            cont(memory.getValue(it))
        }

}
