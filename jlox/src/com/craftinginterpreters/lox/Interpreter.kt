package com.craftinginterpreters.lox

typealias Globals = Map<String, Addr>

object Interpreter {
    private val clockFun = Value.FUNCTION("<native fn>") { line, _, memory, args, cont ->
        checkArgs(line, args, listOf()).map { _ ->
            cont(memory, Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0))
        }
    }

    fun interpret(decls: List<Decl<Index>>): Result<Unit> =
        executeGlobalBlock(
            decls, 
            mapOf("clock" to Addr(0)), 
            Environment(), 
            Memory(1, mapOf(Addr(0) to clockFun))
        )

    private fun executeGlobalBlock(
        decls: List<Decl<Index>>, 
        globals: Globals,
        environment: Environment,
        memory: Memory
    ): Result<Unit> = 
        if (decls.size == 0) 
            Result.Success(Unit)
        else
            executeGlobalDeclaration(decls.first(), globals, environment, memory) { glbs, mem2 ->
                executeGlobalBlock(decls.drop(1), glbs, environment, mem2)
            } 

    private fun executeGlobalDeclaration(
        decl: Decl<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Globals, Memory) -> Result<Unit>
    ): Result<Unit> =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory) { mem2, value ->
                    val (addr, mem3) = mem2.alloc(value.copy())
                    cont(globals + (decl.name.name to addr), mem3)
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, memory, true) { glbs, _, mem2 -> 
                    cont(glbs, mem2) 
                }
            is Decl.Function -> {
                val (addr, mem2) = memory.alloc(makeFunction(decl, environment))
                cont(globals + (decl.name.name to addr), mem2)
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment, memory) { _, mem2, _ -> 
                    cont(globals, mem2) 
                }
        }

    private fun executeBlock(
        decls: List<Decl<Index>>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Memory, Value?) -> Result<Unit>
    ): Result<Unit> = 
        if (decls.size == 0) 
            cont(environment, memory, null)
        else {
            executeDeclaration(decls.first(), globals, environment, memory) { env, mem2, value ->
                if (value == null) 
                    executeBlock(decls.drop(1), globals, env, mem2, cont)
                else 
                    cont(env, mem2, value)
            } 
        }

    private fun executeDeclaration(
        decl: Decl<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Environment, Memory, Value?) -> Result<Unit>
    ): Result<Unit> =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory) { mem2, value ->
                    val (addr, mem3) = mem2.alloc(value.copy())
                    cont(environment.define(decl.name.name, addr), mem3, null)
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, memory, false) { _, env, mem2 -> 
                    cont(env, mem2, null) 
                } 
            is Decl.Function -> {
                val addr = memory.next()
                val env = environment.define(decl.name.name, addr)
                val (_, mem2) = memory.alloc(makeFunction(decl, env))
                cont(env, mem2, null)
            }
            is Decl.Statement -> executeStatement(decl.stmt, globals, environment, memory, cont)
        }
            
    private fun visitClassDecl(
        stmt: Decl.Class<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        isGlobal: Boolean,
        cont: (Globals, Environment, Memory) -> Result<Unit>
    ): Result<Unit> {
        val classAddr = memory.next()
        val environment1 = 
            if (isGlobal) environment else environment.define(stmt.name.name, classAddr)
        val globals1 = 
            if (isGlobal) globals + (stmt.name.name to classAddr) else globals

        //"super" is actually this class
        val environment2 = 
            if (stmt.superclass != null) environment1.extend().define("super", classAddr) 
            else environment1

        val methods = 
            stmt.methods.associate { method -> 
                (method.name.name to makeMethod(method, environment2)) 
            }
        val arity: Int? = methods["init"]?.arity

        val superclass: Result<Value.CLASS?> = 
            if (stmt.superclass != null)
                lookUpVariable(stmt.superclass, globals, environment, memory) { superclass ->
                    if (superclass is Value.CLASS)
                        Result.Success(superclass)
                    else
                        error(stmt.superclass.line, "Superclass must be a class.")
                }
            else 
                Result.Success(null)

        return superclass.flatMap { superclass ->
            val klass = Value.CLASS(
                stmt.name.name, 
                arity ?: superclass?.arity ?: 0, 
                superclass, 
                methods
            )
            val (x, mem2) = memory.alloc(klass)
            cont(globals1, environment1, mem2)
        }
    }

    private fun checkArgs(line: Int, args: List<Value>, params: List<Name>): Result<Unit> = 
        if (args.size != params.size)
            error(line, "Expected ${params.size} arguments but got ${args.size}.")
        else 
            Result.Success(Unit)

    private fun bindArgs(
        environment: Environment, 
        memory: Memory,
        arguments: List<Value>, 
        params: List<Name>
    ): Pair<Environment, Memory> = 
        params.zip(arguments).fold(Pair(environment.extend(), memory)) { envMem, pa -> 
            val (addr, mem2) = envMem.second.alloc(pa.second.copy())
            Pair(envMem.first.define(pa.first.name, addr), mem2)
        }

    private fun makeFunction(
        declaration: Decl.Function<Index>, 
        closure: Environment
    ): Value.FUNCTION =
        Value.FUNCTION("<fn ${declaration.name.name}>") { line, globals, memory, arguments, cont ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val (environment, mem2) = bindArgs(closure, memory, arguments, declaration.params)
                executeBlock(declaration.body, globals, environment, mem2) { env, mem3, value -> 
                    cont(mem3, value ?: Value.NIL) }
            }
        }

    private fun makeMethod(
        declaration: Decl.Function<Index>, 
        closure: Environment, 
    ): Value.CLASS.METHOD =
        Value.CLASS.METHOD(
            "<fn ${declaration.name.name}>", 
            declaration.params.size
        ) { instance, line, globals, memory, arguments, cont ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val closure2 = closure.extend().define("this", instance)
                val (environment, mem2) = bindArgs(closure2, memory, arguments, declaration.params)

                executeBlock(declaration.body, globals, environment, mem2) { env, mem3, value ->
                    if (declaration.name.name == "init") 
                        lookUpVariable(Index.Local("this", 0, 0), globals, closure2, mem3) {
                            cont(mem3, it)
                        }
                    else 
                        cont(mem3, value ?: Value.NIL)
                }
            }
        }

    private fun executeStatement(
        stmt: Stmt<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Memory, Value?) -> Result<Unit>
    ): Result<Unit> {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, globals, environment, memory) { mem2, _ -> 
                    cont(environment, mem2, null)
                }
            is Stmt.Print ->
                evaluate(stmt.expression, globals, environment, memory) { mem2, result -> 
                    println(result.printed)
                    cont(environment, mem2, null)
                }
            is Stmt.Block -> 
                executeBlock(
                    stmt.statements, globals, environment.extend(), memory
                ) { _, mem2, value ->
                    cont(environment, mem2, value)
                }
            is Stmt.If -> visitIfStmt(stmt, globals, environment, memory, cont)
            is Stmt.While -> visitWhileStmt(stmt, globals, environment, memory, cont)
            is Stmt.Return -> 
                stmt.value?.let { evaluate(it, globals, environment, memory) { mem2, value ->
                    cont(environment, mem2, value) } }
                    ?: cont(environment, memory, Value.NIL)
        }
    }

    private fun visitIfStmt(
        stmt: Stmt.If<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Memory, Value?) -> Result<Unit>
    ): Result<Unit> =
        evaluate(stmt.condition, globals, environment, memory) { mem2, cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.thenBranch, globals, environment, mem2, cont)
            else
                executeStatement(stmt.elseBranch, globals, environment, mem2, cont)
        }

    private fun visitWhileStmt(
        stmt: Stmt.While<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Memory, Value?) -> Result<Unit>
    ): Result<Unit> =
        evaluate(stmt.condition, globals, environment, memory) { mem2, cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.body, globals, environment, mem2) { _, mem3, value -> 
                    if (value != null) cont(environment, mem3, value)
                    else visitWhileStmt(stmt, globals, environment, mem3, cont)
                }
            else
                cont(environment, mem2, null)
        }

    private fun evaluate(
        expr: Expr<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        when (expr) {
            is Expr.Literal -> cont(memory, Value.fromLiteral(expr.value))
            is Expr.Grouping -> evaluate(expr.expression, globals, environment, memory, cont)
            is Expr.Unary -> visitUnaryExpr(expr, globals, environment, memory, cont)
            is Expr.Binary -> visitBinaryExpr(expr, globals, environment, memory, cont)
            is Expr.Variable -> 
                lookUpVariable(expr.name, globals, environment, memory) { cont(memory, it) }
            is Expr.Assign -> visitAssignExpr(expr, globals, environment, memory, cont)
            is Expr.Logical -> visitLogicalExpr(expr, globals, environment, memory, cont)
            is Expr.Call -> visitCallExpr(expr, globals, environment, memory, cont)
            is Expr.Get -> visitGetExpr(expr, globals, environment, memory, cont)
            is Expr.Set -> visitSetExpr(expr, globals, environment, memory, cont)
            is Expr.This -> 
                lookUpVariable(expr.name, globals, environment, memory) { cont(memory, it) }
            is Expr.Super -> visitSuperExpr(expr, globals, environment, memory, cont)
        }

    private fun visitUnaryExpr(
        expr: Expr.Unary<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.right, globals, environment, memory) { mem2, right -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right).flatMap { _ ->
                    cont(mem2, Value.NUMBER(-(right as Value.NUMBER).value))
                }
            Unop.Not -> cont(mem2, Value.BOOLEAN(!isTruthy(right)))
            }
        }

    private fun visitBinaryExpr(
        expr: Expr.Binary<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.left, globals, environment, memory) { mem2, left -> 
            evaluate(expr.right, globals, environment, mem2) { mem3, right ->
                when (expr.operator) {
                Binop.Plus ->
                    if (left is Value.NUMBER && right is Value.NUMBER)
                        cont(mem3, Value.NUMBER(left.value + right.value))
                    else if (left is Value.STRING && right is Value.STRING)
                        cont(mem3, Value.STRING(left.value + right.value))
                    else 
                        error(expr.line, "Operands must be two numbers or two strings.")
                Binop.Minus ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.NUMBER(a - b) })
                        .flatMap { cont(mem3, it) }
                Binop.Div ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.NUMBER(a / b) })
                        .flatMap { cont(mem3, it) }
                Binop.Times ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.NUMBER(a * b) })
                        .flatMap { cont(mem3, it) }
                Binop.GT ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a > b) })
                        .flatMap { cont(mem3, it) }
                Binop.GTE ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a >= b) })
                        .flatMap { cont(mem3, it) }
                Binop.LT -> 
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a < b) })
                        .flatMap { cont(mem3, it) }
                Binop.LTE -> 
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a <= b) })
                        .flatMap { cont(mem3, it) }
                Binop.Neq -> cont(mem3, Value.BOOLEAN(left != right))
                Binop.Eq -> cont(mem3, Value.BOOLEAN(left == right))
                }
            }
        }

    private fun visitAssignExpr(
        expr: Expr.Assign<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.value, globals, environment, memory) { mem2, value -> 
            lookUpVariableAddr(expr.name, globals, environment) { addr ->
                val mem3 = mem2.update(addr, value)
                cont(mem3, value)
            }
        }

    private fun visitLogicalExpr(
        expr: Expr.Logical<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.left, globals, environment, memory) { mem2, left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) cont(mem2, left) 
                    else evaluate(expr.right, globals, environment, mem2, cont)
                LogicalOp.Or -> 
                    if (isTruthy(left)) cont(mem2, left) 
                    else evaluate(expr.right, globals, environment, mem2, cont)
            }
        }

    private fun visitCallExpr(
        expr: Expr.Call<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.callee, globals, environment, memory) { mem2, callee -> 
            evaluateArgs(expr.arguments, globals, environment, mem2) { mem3, args -> 
                when (callee) {
                is Value.FUNCTION -> callee.call(expr.line, globals, mem3, args, cont)
                is Value.CLASS -> 
                    if (args.size != callee.arity)
                        error(
                            expr.line,
                            "Expected ${callee.arity} arguments but got ${args.size}."
                        )
                    else {
                        val instanceAddr = mem3.next()
                        val instance = Value.INSTANCE(callee, instanceAddr, mapOf())
                        val (_, mem4) = mem3.alloc(instance)
                        callee.construct(instanceAddr, expr.line, globals, mem4, args) { mem5, _ ->
                            cont(mem5, instance) 
                        } 
                    }
                else -> error(expr.line, "Can only call functions and classes.")
                }
            }
        }

    private fun evaluateArgs(
        args: List<Expr<Index>>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, List<Value>) -> Result<Unit>
    ): Result<Unit> =
        if (args.size == 0) 
            cont(memory, listOf())
        else
            evaluate(args.first(), globals, environment, memory) { mem2, value ->
                evaluateArgs(args.drop(1), globals, environment, mem2) { mem3, values -> 
                    cont(mem3, listOf(value) + values)
                }
            } 


    private fun visitGetExpr(
        expr: Expr.Get<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.obj, globals, environment, memory) { mem2, obj -> 
            when (obj) {
            is Value.INSTANCE ->
                obj.get(expr.name.name, expr.name.line)
                    ?.let { cont(mem2, mem2.rootValue(it)) }
                    ?: error(expr.name.line, "Undefined property '${expr.name.name}'.")
            else -> error(expr.name.line, "Only instances have properties.")
            }
        }

    private fun visitSetExpr(
        expr: Expr.Set<Index>,  
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.obj, globals, environment, memory) { mem2, obj -> 
            evaluate(expr.value, globals, environment, mem2) { mem3, value -> 
                when (obj) {
                is Value.INSTANCE -> {
                    val updated = obj.set(expr.name.name, value.copy())
                    val mem4 = mem3.update(updated.thisAddr, updated)
                    cont(mem4, value)
                }
                else -> error(expr.name.line, "Only instances have fields.")
                }
                
            }
        }

    private fun visitSuperExpr(
        expr: Expr.Super<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Memory, Value) -> Result<Unit>
    ): Result<Unit> =
        lookUpVariable(expr.name, globals, environment, memory) { sc -> 
            val superclass = (sc as Value.CLASS).superclass!!
            val thisIndex = Index.Local("this", expr.name.depth - 1, 0)
            lookUpVariableAddr(thisIndex, globals, environment) { objAddr ->
                superclass.findMethod(expr.method.name, objAddr)
                    ?.let { cont(memory, it) } 
                    ?: error(
                        expr.method.line, 
                        "Undefined property '${expr.method.name}'."
                    )
            }
        }

    private fun isTruthy(obj: Value): Boolean =
        obj != Value.NIL && (obj !is Value.BOOLEAN || obj.value)

    private fun checkNumberOperand(line: Int, operand: Value): Result<Unit> =
        if (operand !is Value.NUMBER) error(line, "Operand must be a number.")
        else Result.Success(Unit)

    private fun checkNumberOperands(
        line: Int, 
        left: Value, 
        right: Value, 
        op: (Double, Double) -> Value
    ): Result<Value> =
        if (left !is Value.NUMBER || right !is Value.NUMBER)
            error(line, "Operands must be numbers.")
        else 
            Result.Success(op(left.value, right.value))

    private fun <T> lookUpVariableAddr(
        name: Index, 
        globals: Globals, 
        environment: Environment,
        cont: (Addr) -> Result<T>
    ): Result<T> =
        when (name) {
        is Index.Local -> 
            environment.getAt(name)?.let { cont(it) } 
                ?: error(name.line, "Undefined variable '${name.name}'.")
        is Index.Global -> 
            globals[name.name]?.let { cont(it) } 
                ?: error(name.line, "Undefined variable '${name.name}'.")
        }

    private fun <T> lookUpVariable(
        name: Index, 
        globals: Globals, 
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<T>
    ): Result<T> =
        lookUpVariableAddr(name, globals, environment) { 
            cont(memory.getValue(it))
        }

    private fun error(line: Int, message: String): Result<Nothing> = 
        Result.Error("$message\n[line $line]")
}
