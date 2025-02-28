package com.craftinginterpreters.lox

typealias Globals = Map<String, Addr>
typealias Memory = MutableList<Value>

class Interpreter {
    private val clockFun = Value.FUNCTION("<native fn>") { line, _, _, args, cont ->
        checkArgs(line, args, listOf()).map { _ ->
            cont(Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0))
        }
    }

    fun interpret(decls: List<Decl<Index>>): Result<Unit> =
        executeGlobalBlock(decls, mapOf("clock" to Addr(0)), Environment(), mutableListOf(clockFun))

    private fun executeGlobalBlock(
        decls: List<Decl<Index>>, 
        globals: Globals,
        environment: Environment,
        memory: Memory
    ): Result<Unit> = 
        if (decls.size == 0) 
            Result.Success(Unit)
        else
            executeGlobalDeclaration(decls.first(), globals, environment, memory) { glbs ->
                executeGlobalBlock(decls.drop(1), glbs, environment, memory)
            } 

    private fun executeGlobalDeclaration(
        decl: Decl<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Globals) -> Result<Unit>
    ): Result<Unit> =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory) { value ->
                    cont(globals + (decl.name.name to alloc(memory, value.copy())))
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, memory, true) { glbs, _ -> cont(glbs) }
            is Decl.Function -> {
                val addr = alloc(memory, Value.NIL)
                assign(memory, addr, makeFunction(decl, environment))
                cont(globals + (decl.name.name to addr))
            }
            is Decl.Statement -> 
                executeStatement(decl.stmt, globals, environment, memory) { _, _ -> cont(globals) }
        }

    private fun executeBlock(
        decls: List<Decl<Index>>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Value?) -> Result<Unit>
    ): Result<Unit> = 
        if (decls.size == 0) 
            cont(environment, null)
        else {
            executeDeclaration(decls.first(), globals, environment, memory) { env, value ->
                if (value == null) 
                    executeBlock(decls.drop(1), globals, env, memory, cont)
                else 
                    cont(env, value)
            } 
        }

    private fun executeDeclaration(
        decl: Decl<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Environment, Value?) -> Result<Unit>
    ): Result<Unit> =
        when (decl) {
            is Decl.Var ->         
                evaluate(decl.initializer, globals, environment, memory) { value ->
                    cont(environment.define(decl.name.name, alloc(memory, value.copy())), null)
                }
            is Decl.Class -> 
                visitClassDecl(decl, globals, environment, memory, false) { _, env -> 
                    cont(env, null) 
                } 
            is Decl.Function -> {
                val addr = alloc(memory, Value.NIL)
                val env = environment.define(decl.name.name, addr)
                assign(memory, addr, makeFunction(decl, env))
                cont(env, null)
            }
            is Decl.Statement -> executeStatement(decl.stmt, globals, environment, memory, cont)
        }
            
    private fun visitClassDecl(
        stmt: Decl.Class<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        isGlobal: Boolean,
        cont: (Globals, Environment) -> Result<Unit>
    ): Result<Unit> {
        val classAddr = alloc(memory, Value.NIL)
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
        var arity: Int? = methods["init"]?.arity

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
            assign(memory, classAddr, klass)
            cont(globals1, environment1)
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
    ): Environment = 
        params.zip(arguments).fold(environment.extend()) { env, pa -> 
            env.define(pa.first.name, alloc(memory, pa.second.copy()))
        }

    private fun makeFunction(
        declaration: Decl.Function<Index>, 
        closure: Environment
    ): Value.FUNCTION =
        Value.FUNCTION("<fn ${declaration.name.name}>") { line, globals, memory, arguments, cont ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val environment = bindArgs(closure, memory, arguments, declaration.params)
                executeBlock(declaration.body, globals, environment, memory) { env, value -> 
                    cont(value ?: Value.NIL) }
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
                val environment = bindArgs(closure2, memory, arguments, declaration.params)

                executeBlock(declaration.body, globals, environment, memory) { env, value ->
                    if (declaration.name.name == "init") 
                        lookUpVariable(Index.Local("this", 0, 0), globals, closure2, memory, cont)
                    else 
                        cont(value ?: Value.NIL)
                }
            }
        }

    private fun executeStatement(
        stmt: Stmt<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Value?) -> Result<Unit>
    ): Result<Unit> {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, globals, environment, memory) { _ -> 
                    cont(environment, null)
                }
            is Stmt.Print ->
                evaluate(stmt.expression, globals, environment, memory) { result -> 
                    println(result.printed)
                    cont(environment, null)
                }
            is Stmt.Block -> 
                executeBlock(stmt.statements, globals, environment.extend(), memory) { _, value ->
                    cont(environment, value)
                }
            is Stmt.If -> visitIfStmt(stmt, globals, environment, memory, cont)
            is Stmt.While -> visitWhileStmt(stmt, globals, environment, memory, cont)
            is Stmt.Return -> 
                stmt.value?.let { evaluate(it, globals, environment, memory) { 
                    cont(environment, it) } }
                    ?: cont(environment, Value.NIL)
        }
    }

    private fun visitIfStmt(
        stmt: Stmt.If<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Value?) -> Result<Unit>
    ): Result<Unit> =
        evaluate(stmt.condition, globals, environment, memory) { cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.thenBranch, globals, environment, memory, cont)
            else
                executeStatement(stmt.elseBranch, globals, environment, memory, cont)
        }

    private fun visitWhileStmt(
        stmt: Stmt.While<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory, 
        cont: (Environment, Value?) -> Result<Unit>
    ): Result<Unit> =
        evaluate(stmt.condition, globals, environment, memory) { cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.body, globals, environment, memory) { _, value -> 
                    if (value != null) cont(environment, value)
                    else visitWhileStmt(stmt, globals, environment, memory, cont)
                }
            else
                cont(environment, null)
        }

    private fun evaluate(
        expr: Expr<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        when (expr) {
            is Expr.Literal -> cont(Value.fromLiteral(expr.value))
            is Expr.Grouping -> evaluate(expr.expression, globals, environment, memory, cont)
            is Expr.Unary -> visitUnaryExpr(expr, globals, environment, memory, cont)
            is Expr.Binary -> visitBinaryExpr(expr, globals, environment, memory, cont)
            is Expr.Variable -> lookUpVariable(expr.name, globals, environment, memory, cont)
            is Expr.Assign -> visitAssignExpr(expr, globals, environment, memory, cont)
            is Expr.Logical -> visitLogicalExpr(expr, globals, environment, memory, cont)
            is Expr.Call -> visitCallExpr(expr, globals, environment, memory, cont)
            is Expr.Get -> visitGetExpr(expr, globals, environment, memory, cont)
            is Expr.Set -> visitSetExpr(expr, globals, environment, memory, cont)
            is Expr.This -> lookUpVariable(expr.name, globals, environment, memory, cont)
            is Expr.Super -> visitSuperExpr(expr, globals, environment, memory, cont)
        }

    private fun visitUnaryExpr(
        expr: Expr.Unary<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.right, globals, environment, memory) { right -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right).flatMap { _ ->
                    cont(Value.NUMBER(-(right as Value.NUMBER).value))
                }
            Unop.Not -> cont(Value.BOOLEAN(!isTruthy(right)))
            }
        }

    private fun visitBinaryExpr(
        expr: Expr.Binary<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.left, globals, environment, memory) { left -> 
            evaluate(expr.right, globals, environment, memory) { right ->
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

    private fun visitAssignExpr(
        expr: Expr.Assign<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.value, globals, environment, memory) { value -> 
            lookUpVariableAddr(expr.name, globals, environment) { addr ->
                assign(memory, addr, value)
                cont(value)
            }
        }

    private fun visitLogicalExpr(
        expr: Expr.Logical<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.left, globals, environment, memory) { left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) cont(left) 
                    else evaluate(expr.right, globals, environment, memory, cont)
                LogicalOp.Or -> 
                    if (isTruthy(left)) cont(left) 
                    else evaluate(expr.right, globals, environment, memory, cont)
            }
        }

    private fun visitCallExpr(
        expr: Expr.Call<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.callee, globals, environment, memory) { callee -> 
            evaluateArgs(expr.arguments, globals, environment, memory) { args -> 
                when (callee) {
                is Value.FUNCTION -> callee.call(expr.line, globals, memory, args, cont)
                is Value.CLASS -> 
                    if (args.size != callee.arity)
                        error(
                            expr.line,
                            "Expected ${callee.arity} arguments but got ${args.size}."
                        )
                    else {
                        val instanceAddr = alloc(memory, Value.NIL)
                        val instance = Value.INSTANCE(callee, instanceAddr, mapOf())
                        assign(memory, instanceAddr, instance)
                        callee.construct(instanceAddr, expr.line, globals, memory, args) { _ ->
                            cont(instance) 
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
        cont: (List<Value>) -> Result<Unit>
    ): Result<Unit> =
        if (args.size == 0) 
            cont(listOf())
        else
            evaluate(args.first(), globals, environment, memory) { value ->
                evaluateArgs(args.drop(1), globals, environment, memory) { values -> 
                    cont(listOf(value) + values)
                }
            } 


    private fun visitGetExpr(
        expr: Expr.Get<Index>, 
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.obj, globals, environment, memory) { obj -> 
            when (obj) {
            is Value.INSTANCE ->
                obj.get(expr.name.name, expr.name.line)
                    ?.let { cont(rootValue(memory, it)) }
                    ?: error(expr.name.line, "Undefined property '${expr.name.name}'.")
            else -> error(expr.name.line, "Only instances have properties.")
            }
        }

    private fun visitSetExpr(
        expr: Expr.Set<Index>,  
        globals: Globals,
        environment: Environment,
        memory: Memory,
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        evaluate(expr.obj, globals, environment, memory) { obj -> 
            evaluate(expr.value, globals, environment, memory) { value -> 
                when (obj) {
                is Value.INSTANCE -> {
                    val updated = obj.set(expr.name.name, value.copy())
                    assign(memory, updated.thisAddr, updated)
                    cont(value)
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
        cont: (Value) -> Result<Unit>
    ): Result<Unit> =
        lookUpVariable(expr.name, globals, environment, memory) { sc -> 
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
        memory: Memory,
        cont: (Value) -> Result<T>
    ): Result<T> =
        lookUpVariableAddr(name, globals, environment) { cont(getValue(memory, it)) }

    private fun alloc(memory: Memory, value: Value): Addr {
        memory.add(value)
        return Addr(memory.size - 1)
    }

    private fun getValue(memory: Memory, addr: Addr): Value = 
        rootValue(memory, memory[addr.rawAddr]!!)

    private fun rootValue(memory: Memory, value: Value): Value =
        when (value) {
            is Value.POINTER -> getValue(memory, value.value)
            else -> value
        }

    private fun assign(memory: Memory, addr: Addr, value: Value) {
        memory[addr.rawAddr] = value
    }

    private fun error(line: Int, message: String): Result<Nothing> = 
        Result.Error("$message\n[line $line]")
}
