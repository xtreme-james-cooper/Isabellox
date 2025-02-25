package com.craftinginterpreters.lox

import com.craftinginterpreters.lox.Lox.error
import java.util.*

class Resolver(private val interpreter: Interpreter) {

    public enum class FunctionType {
        FUNCTION,
        INITIALIZER,
        METHOD
    }

    public enum class ClassType {
        CLASS,
        SUBCLASS
    }

    public data class Context(
        val currentClass: Optional<ClassType>,
        val currentFunction: Optional<FunctionType>
    ) {
        fun withClass(cls: ClassType): Context = Context(Optional.of(cls), currentFunction)
        fun withFunction(func: FunctionType): Context = Context(currentClass, Optional.of(func))
    }

    private val scopes = Stack<MutableMap<String, Boolean>>()

    private fun resolve(stmt: Stmt, context: Context) {
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt, context)
            is Stmt.While -> visitWhileStmt(stmt, context)
            is Stmt.Block -> withNewScope { resolve(stmt.statements, context) }
            is Stmt.Expression -> resolve(stmt.expression, context)
            is Stmt.Print -> resolve(stmt.expression, context)
            is Stmt.Return -> visitReturnStmt(stmt, context)
        }
    }

    private fun visitIfStmt(stmt: Stmt.If, context: Context) {
        resolve(stmt.condition, context)
        resolve(stmt.thenBranch, context)
        resolve(stmt.elseBranch, context)
    }

    private fun visitReturnStmt(stmt: Stmt.Return, context: Context) {
        if (context.currentFunction.isPresent()) {
            if (context.currentFunction.get() == FunctionType.INITIALIZER && stmt.value.isPresent) {
                error("'return'", stmt.line, "Can't return a value from an initializer.")
            } else {
                stmt.value.map { resolve(it, context) }
            }
        } else {
            error("'return'", stmt.line, "Can't return from top-level code.")
        }
    }

    private fun visitWhileStmt(stmt: Stmt.While, context: Context) {
        resolve(stmt.condition, context)
        resolve(stmt.body, context)
    }

    private fun visitClassStmt(stmt: Decl.Class, context: Context) {
        declare(stmt.name, stmt.line)
        define(stmt.name)

        if (stmt.superclass.isPresent && stmt.name == stmt.superclass.get().name) {
            error(
                "'${stmt.superclass.get().name}'",
                stmt.superclass.get().line,
                "A class can't inherit from itself."
            )
        }

        val enclosedContext = context.withClass(
            if (stmt.superclass.isPresent) ClassType.SUBCLASS else ClassType.CLASS
        )

        if (stmt.superclass.isPresent) {
            resolve(stmt.superclass.get(), enclosedContext)
        }

        (if (stmt.superclass.isPresent) withNewScope else withoutScope) {
            if (stmt.superclass.isPresent) {
                scopes.peek()["super"] = true
            }
            withNewScope {
                scopes.peek()["this"] = true

                stmt.methods.forEach {
                    val declaration = 
                        if (it.name == "init") FunctionType.INITIALIZER else FunctionType.METHOD
                    resolveFunction(it, enclosedContext.withFunction(declaration))
                }
            }
        }
    }

    private fun resolveFunction(
        function: Decl.Function, 
        context: Context
    ) {
        withNewScope {
            for (param in function.params) {
                declare(param.name, param.line)
                define(param.name)
            }
            resolve(function.body, context)
        }
    }

    fun resolve(statements: List<Decl>, context: Context) = 
        statements.forEach { resolve(it, context) }

    private fun resolve(decl: Decl, context: Context) {
        when (decl) {
            is Decl.Class -> visitClassStmt(decl, context)
            is Decl.Var -> visitVarStmt(decl, context)
            is Decl.Function -> visitFunctionStmt(decl, context)
            is Decl.Statement -> resolve(decl.stmt, context)
        }
    }

    private fun visitVarStmt(stmt: Decl.Var, context: Context) {
        declare(stmt.name, stmt.line)
        resolve(stmt.initializer, context)
        define(stmt.name)
    }

    private fun visitFunctionStmt(stmt: Decl.Function, context: Context) {
        declare(stmt.name, stmt.line)
        define(stmt.name)

        resolveFunction(stmt, context.withFunction(FunctionType.FUNCTION))
    }

    private fun resolve(expr: Expr, context: Context) {
        when (expr) {
            is Expr.Variable -> visitVariableExpr(expr)
            is Expr.Get -> resolve(expr.obj, context)
            is Expr.Set -> visitSetExpr(expr, context)
            is Expr.This -> visitThisExpr(expr, context)
            is Expr.Super -> visitSuperExpr(expr, context)
            is Expr.Assign -> visitAssignExpr(expr, context)
            is Expr.Binary -> visitBinaryExpr(expr, context)
            is Expr.Call -> visitCallExpr(expr, context)
            is Expr.Grouping -> resolve(expr.expression, context)
            is Expr.Literal -> {}
            is Expr.Logical -> visitLogicalExpr(expr, context)
            is Expr.Unary -> resolve(expr.right, context)
        }
    }

    private fun visitVariableExpr(expr: Expr.Variable) {
        if (!scopes.isEmpty() && scopes.peek()[expr.name] == false) {
            error("'${expr.name}'", expr.line, "Can't read local variable in its own initializer.")
        }

        resolveLocal(expr, expr.name)
    }

    private fun visitAssignExpr(expr: Expr.Assign, context: Context) {
        resolve(expr.value, context)
        resolveLocal(expr, expr.name)
    }

    private fun visitBinaryExpr(expr: Expr.Binary, context: Context) {
        resolve(expr.left, context)
        resolve(expr.right, context)
    }

    private fun visitCallExpr(expr: Expr.Call, context: Context) {
        resolve(expr.callee, context)
        expr.arguments.map { resolve(it, context) }
    }

    private fun visitLogicalExpr(expr: Expr.Logical, context: Context) {
        resolve(expr.left, context)
        resolve(expr.right, context)
    }

    private fun visitSetExpr(expr: Expr.Set, context: Context) {
        resolve(expr.value, context)
        resolve(expr.obj, context)
    }

    private fun visitThisExpr(expr: Expr.This, context: Context) {
        if (context.currentClass.isPresent()) {
            resolveLocal(expr, "this")
        } else {
            error("'this'", expr.line, "Can't use 'this' outside of a class.")
        }
    }

    private fun visitSuperExpr(expr: Expr.Super, context: Context) {
        if (context.currentClass.isPresent()) {
            if (context.currentClass.get() == ClassType.SUBCLASS) {
                resolveLocal(expr, "super")
            } else {
                error("'super'", expr.line, "Can't use 'super' in a class with no superclass.")
            }
        } else {
            error("'super'", expr.line, "Can't use 'super' outside of a class.")
        } 
    }

    private val withNewScope : (() -> Unit) -> Unit = { action ->
        scopes.push(HashMap<String, Boolean>())
        action()
        scopes.pop()
    }

    private val withoutScope : (() -> Unit) -> Unit = { action ->
        action()
    }

    private fun declare(name: Token) = declare(name.lexeme, name.line)

    private fun declare(name: String, line: Int) {
        if (scopes.isEmpty()) return

        val scope: MutableMap<String, Boolean> = scopes.peek()
        if (scope.containsKey(name)) {
            error("'${name}'", line, "Already a variable with this name in this scope.")
        }
        scope[name] = false
    }

    private fun define(name: Token) = define(name.lexeme)

    private fun define(name: String) = if (!scopes.isEmpty()) scopes.peek()[name] = true else Unit

    private fun resolveLocal(expr: Expr, name: String) {
        for (i in scopes.indices.reversed()) {
            if (scopes[i].containsKey(name)) {
                interpreter.resolve(expr, scopes.size - 1 - i)
                return
            }
        }
    }

}
