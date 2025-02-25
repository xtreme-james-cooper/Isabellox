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
        val scopes: Stack<MutableMap<String, Boolean>>,
        val currentClass: Optional<ClassType>,
        val currentFunction: Optional<FunctionType>
    ) {
        fun withClass(cls: ClassType): Context = 
            Context(scopes, Optional.of(cls), currentFunction)
        fun withFunction(func: FunctionType): Context = 
            Context(scopes, currentClass, Optional.of(func))
    }

    private fun resolve(stmt: Stmt, context: Context) {
        when (stmt) {
            is Stmt.If -> visitIfStmt(stmt, context)
            is Stmt.While -> visitWhileStmt(stmt, context)
            is Stmt.Block -> withNewScope(context) ({ resolve(stmt.statements, context) })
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
        declare(stmt.name, context)
        define(stmt.name.name, context)

        if (stmt.superclass.isPresent && stmt.name.name == stmt.superclass.get().name) {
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

        (if (stmt.superclass.isPresent) withNewScope(enclosedContext) else withoutScope) ({
            if (stmt.superclass.isPresent) {
                enclosedContext.scopes.peek()["super"] = true
            }
            withNewScope(enclosedContext) ({
                enclosedContext.scopes.peek()["this"] = true

                stmt.methods.forEach {
                    val declaration = 
                        if (it.name.name == "init") FunctionType.INITIALIZER else FunctionType.METHOD
                    resolveFunction(it, enclosedContext.withFunction(declaration))
                }
            })
        })
    }

    private fun resolveFunction(
        function: Decl.Function, 
        context: Context
    ) {
        withNewScope(context) ({
            for (param in function.params) {
                declare(param.name, param.line, context)
                define(param.name, context)
            }
            resolve(function.body, context)
        })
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
        declare(stmt.name, context)
        resolve(stmt.initializer, context)
        define(stmt.name.name, context)
    }

    private fun visitFunctionStmt(stmt: Decl.Function, context: Context) {
        declare(stmt.name, context)
        define(stmt.name.name, context)

        resolveFunction(stmt, context.withFunction(FunctionType.FUNCTION))
    }

    private fun resolve(expr: Expr, context: Context) {
        when (expr) {
            is Expr.Variable -> visitVariableExpr(expr, context)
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

    private fun visitVariableExpr(expr: Expr.Variable, context: Context) {
        if (!context.scopes.isEmpty() && context.scopes.peek()[expr.name] == false) {
            error("'${expr.name}'", expr.line, "Can't read local variable in its own initializer.")
        } else {
            resolveLocal(expr, expr.name, context)
        }
    }

    private fun visitAssignExpr(expr: Expr.Assign, context: Context) {
        resolve(expr.value, context)
        resolveLocal(expr, expr.name.name, context)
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
            resolveLocal(expr, "this", context)
        } else {
            error("'this'", expr.line, "Can't use 'this' outside of a class.")
        }
    }

    private fun visitSuperExpr(expr: Expr.Super, context: Context) {
        if (context.currentClass.isPresent()) {
            if (context.currentClass.get() == ClassType.SUBCLASS) {
                resolveLocal(expr, "super", context)
            } else {
                error("'super'", expr.line, "Can't use 'super' in a class with no superclass.")
            }
        } else {
            error("'super'", expr.line, "Can't use 'super' outside of a class.")
        } 
    }

    private val withNewScope: (Context) -> (() -> Unit) -> Unit = { context -> { action ->
        context.scopes.push(HashMap<String, Boolean>())
        action()
        context.scopes.pop()
    }}

    private val withoutScope : (() -> Unit) -> Unit = { action ->
        action()
    }

    private fun declare(name: String, line: Int, context: Context) {
        if (context.scopes.isEmpty()) return

        val scope: MutableMap<String, Boolean> = context.scopes.peek()
        if (scope.containsKey(name)) {
            error("'${name}'", line, "Already a variable with this name in this scope.")
        }
        scope[name] = false
    }

    private fun declare(name: Name, context: Context) = declare(name.name, name.line, context)

    private fun define(name: String, context: Context) = 
        if (!context.scopes.isEmpty()) context.scopes.peek()[name] = true else Unit

    private fun resolveLocal(expr: Expr, name: String, context: Context) {
        for (i in context.scopes.indices.reversed()) {
            if (context.scopes[i].containsKey(name)) {
                interpreter.resolve(expr, context.scopes.size - 1 - i)
                return
            }
        }
    }

}
