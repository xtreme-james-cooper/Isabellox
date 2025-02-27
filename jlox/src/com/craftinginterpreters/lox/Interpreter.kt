package com.craftinginterpreters.lox

import kotlin.collections.ArrayList
import kotlin.collections.HashMap
import kotlin.jvm.optionals.getOrDefault

class Interpreter {
    private val memory: MutableList<Value> = ArrayList()
    private val clockFun = Value.FUNCTION("<native fn>") { line, args ->
        checkArgs(line, args, listOf()).map { _ ->
            Value.NUMBER(System.currentTimeMillis().toDouble() / 1000.0)
        }
    }

    fun interpret(decls: List<Decl<Index>>): Result<Unit> {
        val globals = Environment()
        globals.define("clock", alloc(clockFun))
        return decls.map { executeDeclaration(it, globals) }
            .these()
            .map { _ -> Unit }
    }

    private fun executeStatement(stmt: Stmt<Index>, environment: Environment): Result<Value?> {
        return when (stmt) {
            is Stmt.Expression -> 
                evaluate(stmt.expression, environment).map { _ -> null }
            is Stmt.Print ->
                evaluate(stmt.expression, environment).map { result -> 
                    println(result.printed)
                    null
                }
            is Stmt.Block -> executeBlock(stmt.statements, Environment(environment))
            is Stmt.If -> visitIfStmt(stmt, environment)
            is Stmt.While -> visitWhileStmt(stmt, environment)
            is Stmt.Return -> 
                stmt.value?.let { evaluate(it, environment) }
                    ?: Result.Success(Value.NIL)
        }
    }

    private fun executeBlock(decls: List<Decl<Index>>, environment: Environment): Result<Value?> = 
        decls.fold(Result.Success(null)) { acc: Result<Value?>, t -> 
            if (acc == Result.Success(null)) executeDeclaration(t, environment) 
            else acc
        }

    private fun visitIfStmt(stmt: Stmt.If<Index>, environment: Environment): Result<Value?> =
        evaluate(stmt.condition, environment).flatMap { cond -> 
            if (isTruthy(cond))
                executeStatement(stmt.thenBranch, environment)
            else
                executeStatement(stmt.elseBranch, environment)
        }

    private fun visitWhileStmt(stmt: Stmt.While<Index>, environment: Environment): Result<Value?> =
        evaluate(stmt.condition, environment).flatMap { cond -> 
            if (isTruthy(cond)) {
                executeStatement(stmt.body, environment).flatMap { value -> 
                    value?.let { Result.Success(it) } ?: visitWhileStmt(stmt, environment)
                }
            } else
                Result.Success(null)
        }

    private fun checkArgs(line: Int, args: List<Any>, params: List<Any>): Result<Unit> = 
        if (args.size != params.size)
            error(line, "Expected ${params.size} arguments but got ${args.size}.")
        else 
            Result.Success(Unit)


    private fun makeFunction(
        declaration: Decl.Function<Index>, 
        closure: Environment
    ): Value.FUNCTION =
        Value.FUNCTION("<fn ${declaration.name.name}>") { line, arguments ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val environment = Environment(closure)
                for (i in 0..<declaration.params.size) {
                    environment.define(declaration.params[i].name, alloc(arguments[i].copy()))
                }

                this.executeBlock(declaration.body, environment)
                    .flatMap { result -> Result.Success(result ?: Value.NIL) }
            }
        }

    private fun makeMethod(
        declaration: Decl.Function<Index>, 
        closure: Environment, 
    ): Value.CLASS.METHOD =
        Value.CLASS.METHOD("<fn ${declaration.name.name}>") { instance, line, arguments ->
            checkArgs(line, arguments, declaration.params).flatMap { _ ->
                val closure2 = closure.extend("this", instance)
                val environment = Environment(closure2)
                for (i in 0..<declaration.params.size) {
                    environment.define(declaration.params[i].name, alloc(arguments[i].copy()))
                }

                this.executeBlock(declaration.body, environment).flatMap { result ->
                    if (declaration.name.name == "init") 
                        closure2.getAt(Index("this", 0, 0)).map { getValue(it) }
                    else Result.Success(result ?: Value.NIL)
                }
            }
        }

    private fun executeDeclaration(decl: Decl<Index>, environment: Environment): Result<Value?> {
        return when (decl) {
            is Decl.Var -> visitVarStmt(decl, environment).map { _ -> null }
            is Decl.Class -> visitClassStmt(decl, environment).map { _ -> null }
            is Decl.Function -> {
                environment.define(decl.name.name, alloc(makeFunction(decl, environment)))
                Result.Success(null)
            }
            is Decl.Statement -> executeStatement(decl.stmt, environment)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var<Index>, environment: Environment): Result<Unit> =
        evaluate(stmt.initializer, environment).map { value ->
            environment.define(stmt.name.name, alloc(value.copy()))
        }

    private fun visitClassStmt(stmt: Decl.Class<Index>, environment: Environment): Result<Unit> {
        val scAddr = 
            stmt.superclass 
                ?.let { lookUpVariableAddr(it, environment) }
                ?: Result.Success(null)
        return scAddr.flatMap { scAddr ->
            val classAddr = alloc(Value.NIL)
            environment.define(stmt.name.name, classAddr)

            val environment2 = 
                scAddr?.let { _ ->
                    environment.extend("super", classAddr) //Actually this class
                } ?: environment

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

            superclass.map { superclass ->
                arity = arity ?: superclass?.arity ?: 0
                val klass = Value.CLASS(stmt.name.name, arity, superclass, methods)
                assign(classAddr, klass)
            }
        }
    }

    private fun evaluate(expr: Expr<Index>, environment: Environment): Result<Value> =
        when (expr) {
            is Expr.Literal -> Result.Success(Value.fromLiteral(expr.value))
            is Expr.Grouping -> evaluate(expr.expression, environment)
            is Expr.Unary -> visitUnaryExpr(expr, environment)
            is Expr.Binary -> visitBinaryExpr(expr, environment)
            is Expr.Variable -> lookUpVariable(expr.name, environment)
            is Expr.Assign -> visitAssignExpr(expr, environment)
            is Expr.Logical -> visitLogicalExpr(expr, environment)
            is Expr.Call -> visitCallExpr(expr, environment)
            is Expr.Get -> visitGetExpr(expr, environment)
            is Expr.Set -> visitSetExpr(expr, environment)
            is Expr.This -> lookUpVariable(expr.name, environment)
            is Expr.Super -> visitSuperExpr(expr, environment)
        }

    private fun visitUnaryExpr(expr: Expr.Unary<Index>, environment: Environment): Result<Value> =
        evaluate(expr.right, environment).flatMap { right -> 
            when (expr.operator) {
            Unop.Neg ->
                checkNumberOperand(expr.line, right).map { _ ->
                    Value.NUMBER(-(right as Value.NUMBER).value)
                }
            Unop.Not -> Result.Success(Value.BOOLEAN(!isTruthy(right)))
            }
        }

    private fun visitBinaryExpr(expr: Expr.Binary<Index>, environment: Environment): Result<Value> =
        evaluate(expr.left, environment).flatMap { left -> 
            evaluate(expr.right, environment).flatMap { right ->
                when (expr.operator) {
                Binop.Plus ->
                    if (left is Value.NUMBER && right is Value.NUMBER)
                        Result.Success(Value.NUMBER(left.value + right.value))
                    else if (left is Value.STRING && right is Value.STRING)
                        Result.Success(Value.STRING(left.value + right.value))
                    else 
                        error(expr.line, "Operands must be two numbers or two strings.")
                Binop.Minus ->
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.NUMBER((left as Value.NUMBER).value - (right as Value.NUMBER).value)
                    }
                Binop.Div ->
                    checkNumberOperands(expr.line, left, right).map { _ ->
                        Value.NUMBER((left as Value.NUMBER).value / (right as Value.NUMBER).value)
                    }
                Binop.Times ->
                    checkNumberOperands(expr.line, left, right).map { _ ->
                        Value.NUMBER((left as Value.NUMBER).value * (right as Value.NUMBER).value)
                    }
                Binop.GT ->
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.BOOLEAN((left as Value.NUMBER).value > (right as Value.NUMBER).value)
                    }
                Binop.GTE ->
                    checkNumberOperands(expr.line, left, right).map { _ ->
                        Value.BOOLEAN((left as Value.NUMBER).value >= (right as Value.NUMBER).value)
                    }
                Binop.LT -> 
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.BOOLEAN((right as Value.NUMBER).value > (left as Value.NUMBER).value)
                    }
                Binop.LTE -> 
                    checkNumberOperands(expr.line, left, right).map { _ -> 
                        Value.BOOLEAN((left as Value.NUMBER).value <= (right as Value.NUMBER).value)
                    }
                Binop.Neq -> Result.Success(Value.BOOLEAN(left != right))
                Binop.Eq -> Result.Success(Value.BOOLEAN(left == right))
                }
            }
        }

    private fun visitAssignExpr(expr: Expr.Assign<Index>, environment: Environment): Result<Value> =
        evaluate(expr.value, environment).flatMap { value -> 
            lookUpVariableAddr(expr.name, environment).map { addr ->
                assign(addr, value)
                value
            }
        }

    private fun visitLogicalExpr(
        expr: Expr.Logical<Index>, 
        environment: Environment
    ): Result<Value> =
        evaluate(expr.left, environment).flatMap { left -> 
            when (expr.operator) {
                LogicalOp.And -> 
                    if (!isTruthy(left)) Result.Success(left) else evaluate(expr.right, environment)
                LogicalOp.Or -> 
                    if (isTruthy(left)) Result.Success(left) else evaluate(expr.right, environment)
            }
        }

    private fun visitCallExpr(expr: Expr.Call<Index>, environment: Environment): Result<Value> =
        evaluate(expr.callee, environment).flatMap { callee -> 
            expr.arguments
                .map { evaluate(it, environment) }
                .these()
                .flatMap { args ->
                    when (callee) {
                    is Value.FUNCTION -> callee.call(expr.line, args)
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
                            callee.construct(instanceAddr, expr.line, args).map { _ -> instance }
                        }
                    else -> error(expr.line, "Can only call functions and classes.")
                    }
                    
                }
        }

    private fun visitGetExpr(expr: Expr.Get<Index>, environment: Environment): Result<Value> =
        evaluate(expr.obj, environment).flatMap { obj -> 
            when (obj) {
            is Value.INSTANCE ->
                obj.get(expr.name.name, expr.name.line)
                    ?.let { Result.Success(rootValue(it)) }
                    ?: error(expr.name.line, "Undefined property '${expr.name.name}'.")
            else -> error(expr.name.line, "Only instances have properties.")
            }
        }

    private fun visitSetExpr(expr: Expr.Set<Index>, environment: Environment): Result<Value> =
        evaluate(expr.obj, environment).flatMap { obj -> 
            evaluate(expr.value, environment).flatMap { value -> 
                when (obj) {
                is Value.INSTANCE -> {
                    val updated = obj.set(expr.name.name, value.copy())
                    assign(updated.thisAddr, updated)
                    Result.Success(value)
                }
                else -> error(expr.name.line, "Only instances have fields.")
                }
                
            }
        }

    private fun visitSuperExpr(expr: Expr.Super<Index>, environment: Environment): Result<Value> =
        environment.getAt(expr.name).flatMap { scAddr -> 
            val superclass = (getValue(scAddr) as Value.CLASS).superclass!!
            environment.getAt(Index("this", expr.name.depth - 1, 0)).flatMap { objAddr ->
                superclass.findMethod(expr.method.name, objAddr)
                    ?.let { Result.Success(it) } 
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

    private fun checkNumberOperands(line: Int, left: Value, right: Value): Result<Unit> =
        if (left !is Value.NUMBER || right !is Value.NUMBER)
            error(line, "Operands must be numbers.")
        else Result.Success(Unit)

    private fun lookUpVariableAddr(name: Index, environment: Environment): Result<Addr> =
        environment.getAt(name)

    private fun lookUpVariable(name: Index, environment: Environment): Result<Value> =
        lookUpVariableAddr(name, environment).map { getValue(it) }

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
