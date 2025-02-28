package com.craftinginterpreters.lox

typealias Globals = Map<String, Addr>

class Interpreter {
    private val clockFun = Value.FUNCTION("<native fn>") { line, _, args ->
        checkArgs(line, args, listOf()).map { _ ->
            Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0)
        }
    }
    private val memory: MutableList<Value> = mutableListOf(clockFun)

    fun interpret(decls: List<Decl<Index>>): Result<Unit> =
        executeGlobalBlock(decls, mutableMapOf("clock" to Addr(0)), Environment())

    private fun executeGlobalBlock(
        decls: List<Decl<Index>>, 
        globals: Globals,
        environment: Environment
    ): Result<Unit> = 
        if (decls.size == 0) 
            Result.Success(Unit)
        else
            executeGlobalDeclaration(decls.first(), globals, environment) { glbs ->
                executeGlobalBlock(decls.drop(1), glbs, environment)
            } 

    private fun <T> executeGlobalDeclaration(
        decl: Decl<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Globals) -> Result<T>
    ): Result<T> =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment) { value ->
                    cont(globals + (decl.name.name to alloc(value.copy())))
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, true) { glbs, _ -> cont(glbs) }
            is Decl.Function -> {
                val addr = alloc(Value.NIL)
                assign(addr, makeFunction(decl, environment))
                cont(globals + (decl.name.name to addr))
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment) { _, _ -> cont(globals) }
        }

    private fun <T> executeBlock(
        decls: List<Decl<Index>>, 
        globals: Globals,
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> = 
        if (decls.size == 0) 
            cont(environment, null)
        else {
            executeDeclaration(decls.first(), globals, environment) { env, value ->
                if (value == null) 
                    executeBlock(decls.drop(1), globals, env, cont)
                else 
                    cont(env, value)
            } 
        }

    private fun <T> executeDeclaration(
        decl: Decl<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment) { value ->
                    cont(environment.define(decl.name.name, alloc(value.copy())), null)
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, false) { _, env -> cont(env, null) } 
            is Decl.Function -> {
                val addr = alloc(Value.NIL)
                val env = environment.define(decl.name.name, addr)
                assign(addr, makeFunction(decl, env))
                cont(env, null)
            }
            is Decl.Statement -> executeStatement(decl.stmt, globals, environment, cont)
        }
            
    private fun <T> visitClassDecl(
        stmt: Decl.Class<Index>, 
        globals: Globals,
        environment: Environment,
        isGlobal: Boolean,
        cont: (Globals, Environment) -> Result<T>
    ): Result<T> {
        val scAddr = 
            stmt.superclass 
                ?.let { lookUpVariableAddr(it, globals, environment) { Result.Success(it) } }
                ?: Result.Success(null)
        return scAddr.flatMap { scAddr ->
            val classAddr = alloc(Value.NIL)
            val environment1 = 
                if (isGlobal) environment else environment.define(stmt.name.name, classAddr)
            val globals1 = 
                if (isGlobal) globals + (stmt.name.name to classAddr) else globals

            val environment2 = 
                scAddr?.let { _ ->
                    environment1.extend().define("super", classAddr) //Actually this class
                } ?: environment1

            var arity: Int? = null
            val methods: Map<String, Value.CLASS.METHOD> = stmt.methods.associate { method ->
                if (method.name.name == "init") arity = method.params.size
                Pair(
                    method.name.name, 
                    makeMethod(method, environment2)
                )
            }

            val superclass: Result<Value.CLASS?> = 
                scAddr?.let { addr ->
                    val classv = getValue(addr)
                    if (classv is Value.CLASS)
                        Result.Success(classv)
                    else
                        error(stmt.superclass!!.line, "Superclass must be a class.")
                } ?: Result.Success(null)

            superclass.flatMap { superclass ->
                arity = arity ?: superclass?.arity ?: 0
                val klass = Value.CLASS(stmt.name.name, arity, superclass, methods)
                assign(classAddr, klass)
                cont(globals1, environment1)
            }
        }
    }

    private fun checkArgs(line: Int, args: List<Value>, params: List<Name>): Result<Unit> = 
        if (args.size != params.size)
            error(line, "Expected ${params.size} arguments but got ${args.size}.")
        else 
            Result.Success(Unit)

    private fun bindArgs(
        environment: Environment, 
        arguments: List<Value>, 
        params: List<Name>
    ): Environment = 
        params.zip(arguments).fold(environment.extend()) { env, pa -> 
            env.define(pa.first.name, alloc(pa.second.copy()))
        }

    private fun makeFunction(
        declaration: Decl.Function<Index>, 
        closure: Environment
    ): Value.FUNCTION =
        Value.FUNCTION("<fn ${declaration.name.name}>") { line, globals, arguments ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val environment = bindArgs(closure, arguments, declaration.params)
                executeBlock(declaration.body, globals, environment) { env, value -> 
                    Result.Success(value ?: Value.NIL) }
            }
        }

    private fun makeMethod(
        declaration: Decl.Function<Index>, 
        closure: Environment, 
    ): Value.CLASS.METHOD =
        Value.CLASS.METHOD("<fn ${declaration.name.name}>") { instance, line, globals, arguments ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val closure2 = closure.extend().define("this", instance)
                val environment = bindArgs(closure2, arguments, declaration.params)

                executeBlock(declaration.body, globals, environment) { env, value ->
                    if (declaration.name.name == "init") 
                        lookUpVariable(Index.Local("this", 0, 0), globals, closure2) { 
                            Result.Success(it) 
                        }
                    else 
                        Result.Success(value ?: Value.NIL)
                }
            }
        }

    private fun <T> executeStatement(
        stmt: Stmt<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, globals, environment) { _ -> cont(environment, null) }
            is Stmt.Print ->
                evaluate(stmt.expression, globals, environment) { result -> 
                    println(result.printed)
                    cont(environment, null)
                }
            is Stmt.Block -> 
                executeBlock(stmt.statements, globals, environment.extend()) { _, value ->
                    cont(environment, value)
                }
            is Stmt.If -> visitIfStmt(stmt, globals, environment, cont)
            is Stmt.While -> visitWhileStmt(stmt, globals, environment, cont)
            is Stmt.Return -> 
                stmt.value?.let { evaluate(it, globals, environment) { 
                    cont(environment, it) } }
                    ?: cont(environment, Value.NIL)
        }
    }

    private fun <T> visitIfStmt(
        stmt: Stmt.If<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> =
        evaluate(stmt.condition, globals, environment) { cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.thenBranch, globals, environment, cont)
            else
                executeStatement(stmt.elseBranch, globals, environment, cont)
        }

    private fun <T> visitWhileStmt(
        stmt: Stmt.While<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> =
        evaluate(stmt.condition, globals, environment) { cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.body, globals, environment) { _, value -> 
                    if (value != null) cont(environment, value)
                    else visitWhileStmt(stmt, globals, environment, cont)
                }
            else
                cont(environment, null)
        }

    private fun <T> evaluate(
        expr: Expr<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        when (expr) {
            is Expr.Literal -> cont(Value.fromLiteral(expr.value))
            is Expr.Grouping -> evaluate(expr.expression, globals, environment, cont)
            is Expr.Unary -> visitUnaryExpr(expr, globals, environment, cont)
            is Expr.Binary -> visitBinaryExpr(expr, globals, environment, cont)
            is Expr.Variable -> lookUpVariable(expr.name, globals, environment, cont)
            is Expr.Assign -> visitAssignExpr(expr, globals, environment, cont)
            is Expr.Logical -> visitLogicalExpr(expr, globals, environment, cont)
            is Expr.Call -> visitCallExpr(expr, globals, environment, cont)
            is Expr.Get -> visitGetExpr(expr, globals, environment, cont)
            is Expr.Set -> visitSetExpr(expr, globals, environment, cont)
            is Expr.This -> lookUpVariable(expr.name, globals, environment, cont)
            is Expr.Super -> visitSuperExpr(expr, globals, environment, cont)
        }

    private fun <T> visitUnaryExpr(
        expr: Expr.Unary<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.right, globals, environment) { right -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right).flatMap { _ ->
                    cont(Value.NUMBER(-(right as Value.NUMBER).value))
                }
            Unop.Not -> cont(Value.BOOLEAN(!isTruthy(right)))
            }
        }

    private fun <T> visitBinaryExpr(
        expr: Expr.Binary<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.left, globals, environment) { left -> 
            evaluate(expr.right, globals, environment) { right ->
                when (expr.operator) {
                Binop.Plus ->
                    if (left is Value.NUMBER && right is Value.NUMBER)
                        cont(Value.NUMBER(left.value + right.value))
                    else if (left is Value.STRING && right is Value.STRING)
                        cont(Value.STRING(left.value + right.value))
                    else 
                        error(expr.line, "Operands must be two numbers or two strings.")
                Binop.Minus ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.NUMBER(a - b) })
                        .flatMap(cont)
                Binop.Div ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.NUMBER(a / b) })
                        .flatMap(cont)
                Binop.Times ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.NUMBER(a * b) })
                        .flatMap(cont)
                Binop.GT ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a > b) })
                        .flatMap(cont)
                Binop.GTE ->
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a >= b) })
                        .flatMap(cont)
                Binop.LT -> 
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a < b) })
                        .flatMap(cont)
                Binop.LTE -> 
                    (checkNumberOperands(expr.line, left, right) { a, b -> Value.BOOLEAN(a <= b) })
                        .flatMap(cont)
                Binop.Neq -> cont(Value.BOOLEAN(left != right))
                Binop.Eq -> cont(Value.BOOLEAN(left == right))
                }
            }
        }

    private fun <T> visitAssignExpr(
        expr: Expr.Assign<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.value, globals, environment) { value -> 
            lookUpVariableAddr(expr.name, globals, environment) { addr ->
                assign(addr, value)
                cont(value)
            }
        }

    private fun <T> visitLogicalExpr(
        expr: Expr.Logical<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.left, globals, environment) { left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) cont(left) 
                    else evaluate(expr.right, globals, environment, cont)
                LogicalOp.Or -> 
                    if (isTruthy(left)) cont(left) 
                    else evaluate(expr.right, globals, environment, cont)
            }
        }

    private fun <T> visitCallExpr(
        expr: Expr.Call<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.callee, globals, environment) { callee -> 
            expr.arguments
                .map { evaluate(it, globals, environment) { Result.Success(it) } }
                .these()
                .flatMap { args ->
                    when (callee) {
                    is Value.FUNCTION -> callee.call(expr.line, globals, args).flatMap(cont)
                    is Value.CLASS -> 
                        if (args.size != callee.arity)
                            error(
                                expr.line,
                                "Expected ${callee.arity} arguments but got ${args.size}."
                            )
                        else {
                            val instanceAddr = alloc(Value.NIL)
                            val instance = Value.INSTANCE(callee, instanceAddr, mapOf())
                            assign(instanceAddr, instance)
                            callee.construct(instanceAddr, expr.line, globals, args)
                                .map { _ -> instance }
                                .flatMap(cont)
                        }
                    else -> error(expr.line, "Can only call functions and classes.")
                    }
                    
                }
        }

    private fun <T> visitGetExpr(
        expr: Expr.Get<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.obj, globals, environment) { obj -> 
            when (obj) {
            is Value.INSTANCE ->
                obj.get(expr.name.name, expr.name.line)
                    ?.let { cont(rootValue(it)) }
                    ?: error(expr.name.line, "Undefined property '${expr.name.name}'.")
            else -> error(expr.name.line, "Only instances have properties.")
            }
        }

    private fun <T> visitSetExpr(
        expr: Expr.Set<Index>,  
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.obj, globals, environment) { obj -> 
            evaluate(expr.value, globals, environment) { value -> 
                when (obj) {
                is Value.INSTANCE -> {
                    val updated = obj.set(expr.name.name, value.copy())
                    assign(updated.thisAddr, updated)
                    cont(value)
                }
                else -> error(expr.name.line, "Only instances have fields.")
                }
                
            }
        }

    private fun <T> visitSuperExpr(
        expr: Expr.Super<Index>, 
        globals: Globals,
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        lookUpVariable(expr.name, globals, environment) { sc -> 
            val superclass = (sc as Value.CLASS).superclass!!
            val thisIndex = Index.Local("this", expr.name.depth - 1, 0)
            lookUpVariableAddr(thisIndex, globals, environment) { objAddr ->
                superclass.findMethod(expr.method.name, objAddr)
                    ?.let { cont(it) } 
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
        cont: (Value) -> Result<T>
    ): Result<T> =
        lookUpVariableAddr(name, globals, environment) { cont(getValue(it)) }

    private fun alloc(value: Value): Addr {
        memory.add(value)
        return Addr(memory.size - 1)
    }

    private fun getValue(addr: Addr): Value = rootValue(memory[addr.rawAddr]!!)

    private fun rootValue(value: Value): Value =
        when (value) {
            is Value.POINTER -> getValue(value.value)
            else -> value
        }

    private fun assign(addr: Addr, value: Value) {
        memory[addr.rawAddr] = value
    }

    private fun error(line: Int, message: String): Result<Nothing> = 
        Result.Error("$message\n[line $line]")
}
