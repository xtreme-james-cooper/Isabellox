package com.craftinginterpreters.lox

class Interpreter {
    private val clockFun = Value.FUNCTION("<native fn>") { line, args ->
        checkArgs(line, args, listOf()).map { _ ->
            Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0)
        }
    }
    private val memory: MutableList<Value> = mutableListOf(clockFun)
    private val globals: MutableMap<String, Addr> = mutableMapOf("clock" to Addr(0))

    fun interpret(decls: List<Decl<Index>>): Result<Unit> =
        executeGlobalBlock(decls, Environment()) { Result.Success(Unit) }

    private fun <T> executeGlobalBlock(
        decls: List<Decl<Index>>, 
        environment: Environment,
        cont: () -> Result<T>
    ): Result<T> = 
        if (decls.size == 0) 
            cont()
        else {
            executeGlobalDeclaration(decls.first(), environment) { env ->
                executeGlobalBlock(decls.drop(1), env, cont)
            } 
        }

    private fun <T> executeGlobalDeclaration(
        decl: Decl<Index>, 
        environment: Environment,
        cont: (Environment) -> Result<T>
    ): Result<T> {
        return when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, environment) { value ->
                    globals[decl.name.name] = alloc(value.copy())
                    cont(environment)
                }
            is Decl.Class -> visitClassDecl(decl, environment, true, cont)
            is Decl.Function -> {
                val addr = alloc(Value.NIL)
                globals[decl.name.name] = addr
                assign(addr, makeFunction(decl, environment))
                cont(environment)
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, environment) { env, _ -> cont(env) }
        }
    }

    private fun <T> executeBlock(
        decls: List<Decl<Index>>, 
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> = 
        if (decls.size == 0) 
            cont(environment, null)
        else {
            executeDeclaration(decls.first(), environment) { env, value ->
                if (value == null) 
                    executeBlock(decls.drop(1), env, cont)
                else 
                    cont(env, value)
            } 
        }

    private fun <T> executeDeclaration(
        decl: Decl<Index>, 
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> {
        return when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, environment) { value ->
                    cont(environment.define(decl.name.name, alloc(value.copy())), null)
                }
            is Decl.Class -> visitClassDecl(decl, environment, false) { env -> cont(env, null) } 
            is Decl.Function -> {
                val addr = alloc(Value.NIL)
                val env = environment.define(decl.name.name, addr)
                assign(addr, makeFunction(decl, env))
                cont(env, null)
            }
            is Decl.Statement -> executeStatement(decl.stmt, environment, cont)
        }
    }
            
    private fun <T> visitClassDecl(
        stmt: Decl.Class<Index>, 
        environment: Environment,
        isGlobal: Boolean,
        cont: (Environment) -> Result<T>
    ): Result<T> {
        val scAddr = 
            stmt.superclass 
                ?.let { lookUpVariableAddr(it, environment) }
                ?: Result.Success(null)
        return scAddr.flatMap { scAddr ->
            val classAddr = alloc(Value.NIL)
            val environment1 = 
                if (isGlobal) {
                    globals[stmt.name.name] = classAddr
                    environment
                } else
                    environment.define(stmt.name.name, classAddr)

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
                cont(environment1)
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
        Value.FUNCTION("<fn ${declaration.name.name}>") { line, arguments ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val environment = bindArgs(closure, arguments, declaration.params)
                executeBlock(declaration.body, environment) { env, value -> 
                    Result.Success(value ?: Value.NIL) }
            }
        }

    private fun makeMethod(
        declaration: Decl.Function<Index>, 
        closure: Environment, 
    ): Value.CLASS.METHOD =
        Value.CLASS.METHOD("<fn ${declaration.name.name}>") { instance, line, arguments ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val closure2 = closure.extend().define("this", instance)
                val environment = bindArgs(closure2, arguments, declaration.params)

                executeBlock(declaration.body, environment) { env, value ->
                    if (declaration.name.name == "init") 
                        closure2.getAt(Index.Local("this", 0, 0)).map { getValue(it) }
                    else 
                        Result.Success(value ?: Value.NIL)
                }
            }
        }

    private fun <T> executeStatement(
        stmt: Stmt<Index>, 
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, environment) { _ -> cont(environment, null) }
            is Stmt.Print ->
                evaluate(stmt.expression, environment) { result -> 
                    println(result.printed)
                    cont(environment, null)
                }
            is Stmt.Block -> 
                executeBlock(stmt.statements, environment.extend()) { _, value ->
                    cont(environment, value)
                }
            is Stmt.If -> visitIfStmt(stmt, environment, cont)
            is Stmt.While -> visitWhileStmt(stmt, environment, cont)
            is Stmt.Return -> 
                stmt.value?.let { evaluate(it, environment) { 
                    cont(environment, it) } }
                    ?: cont(environment, Value.NIL)
        }
    }

    private fun <T> visitIfStmt(
        stmt: Stmt.If<Index>, 
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> =
        evaluate(stmt.condition, environment) { cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.thenBranch, environment, cont)
            else
                executeStatement(stmt.elseBranch, environment, cont)
        }

    private fun <T> visitWhileStmt(
        stmt: Stmt.While<Index>, 
        environment: Environment,
        cont: (Environment, Value?) -> Result<T>
    ): Result<T> =
        evaluate(stmt.condition, environment) { cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.body, environment) { _, value -> 
                    if (value != null) cont(environment, value)
                    else visitWhileStmt(stmt, environment, cont)
                }
            else
                cont(environment, null)
        }

    private fun <T> evaluate(
        expr: Expr<Index>, 
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        when (expr) {
            is Expr.Literal -> cont(Value.fromLiteral(expr.value))
            is Expr.Grouping -> evaluate(expr.expression, environment, cont)
            is Expr.Unary -> visitUnaryExpr(expr, environment, cont)
            is Expr.Binary -> visitBinaryExpr(expr, environment, cont)
            is Expr.Variable -> lookUpVariable(expr.name, environment, cont)
            is Expr.Assign -> visitAssignExpr(expr, environment, cont)
            is Expr.Logical -> visitLogicalExpr(expr, environment, cont)
            is Expr.Call -> visitCallExpr(expr, environment, cont)
            is Expr.Get -> visitGetExpr(expr, environment, cont)
            is Expr.Set -> visitSetExpr(expr, environment, cont)
            is Expr.This -> lookUpVariable(expr.name, environment, cont)
            is Expr.Super -> visitSuperExpr(expr, environment, cont)
        }

    private fun <T> visitUnaryExpr(
        expr: Expr.Unary<Index>, 
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.right, environment) { right -> 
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
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.left, environment) { left -> 
            evaluate(expr.right, environment) { right ->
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
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.value, environment) { value -> 
            lookUpVariableAddr(expr.name, environment).flatMap { addr ->
                assign(addr, value)
                cont(value)
            }
        }

    private fun <T> visitLogicalExpr(
        expr: Expr.Logical<Index>, 
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.left, environment) { left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) cont(left) 
                    else evaluate(expr.right, environment, cont)
                LogicalOp.Or -> 
                    if (isTruthy(left)) cont(left) 
                    else evaluate(expr.right, environment, cont)
            }
        }

    private fun <T> visitCallExpr(
        expr: Expr.Call<Index>, 
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.callee, environment) { callee -> 
            expr.arguments
                .map { evaluate(it, environment) { Result.Success(it) } }
                .these()
                .flatMap { args ->
                    when (callee) {
                    is Value.FUNCTION -> callee.call(expr.line, args).flatMap(cont)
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
                            callee.construct(instanceAddr, expr.line, args)
                                .map { _ -> instance }
                                .flatMap(cont)
                        }
                    else -> error(expr.line, "Can only call functions and classes.")
                    }
                    
                }
        }

    private fun <T> visitGetExpr(
        expr: Expr.Get<Index>, 
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.obj, environment) { obj -> 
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
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        evaluate(expr.obj, environment) { obj -> 
            evaluate(expr.value, environment) { value -> 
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
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        lookUpVariable(expr.name, environment) { sc -> 
            val superclass = (sc as Value.CLASS).superclass!!
            environment.getAt(Index.Local("this", expr.name.depth - 1, 0)).flatMap { objAddr ->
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

    private fun lookUpVariableAddr(name: Index, environment: Environment): Result<Addr> =
        when (name) {
        is Index.Local -> environment.getAt(name)
        is Index.Global -> 
            globals[name.name]?.let { Result.Success(it) } 
                ?: error(name.line, "Undefined variable '${name.name}'.")
        }

    private fun <T> lookUpVariable(
        name: Index, 
        environment: Environment,
        cont: (Value) -> Result<T>
    ): Result<T> =
        lookUpVariableAddr(name, environment).flatMap { cont(getValue(it)) }

    fun alloc(value: Value): Addr {
        memory.add(value)
        return Addr(memory.size - 1)
    }

    fun getValue(addr: Addr): Value = rootValue(memory[addr.rawAddr]!!)

    fun rootValue(value: Value): Value =
        when (value) {
            is Value.POINTER -> getValue(value.value)
            else -> value
        }

    fun assign(addr: Addr, value: Value) {
        memory[addr.rawAddr] = value
    }

    companion object {
        fun error(line: Int, message: String): Result<Nothing> = 
            Result.Error("$message\n[line $line]")
    }
}
