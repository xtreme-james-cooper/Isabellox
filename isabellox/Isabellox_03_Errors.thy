theory Isabellox_03_Errors
  imports Isabellox_02_AbstractSyntax
begin      

section \<open>Error Reporting\<close>

text \<open>We also need error reporting. Lox has three different sources of errors: parsing errors, 
compile-time errors, and runtime errors (although, for reasons explained later, we call the second 
"resolver errors"). We define a datatype for each of these, and functions to turn them into the
appropriate strings. The denotational semantics proper will require only the runtime errors, but we
define all three sorts ahead of time for simplicity.\<close>

datatype parse_error = 
  UnterminatedString | UnexpectedCharacter | InvalidAssignment | ExpectParenAfterArgs 
  | ExpectParenAfterExpr | TooManyArgs | ExpectKindName string | ExpectSemicolonAfterVar 
  | ExpectPropertyName | ExpectDotAfterSuper | ExpectSuperclassMethodName | ExpectExpression
  | ExpectSemicolonAfterVal | ExpectSemicolonAfterExpr | ExpectSemicolonAfterReturn 
  | ExpectParamName | TooManyParams | ExpectLParenAfterIf | ExpectRParenAfterIf 
  | ExpectLParenAfterWhile | ExpectRParenAfterWhile | ExpectLParenAfterFor | ExpectSemicolonAfterFor
  | ExpectRParenAfterFor | ExpectRBraceAfterBlock  | ExpectRParenAfterParams | ExpectClassName
  | ExpectLParenAfterKind string | ExpectRBraceBeforeKind string | ExpectSuperclassName
  | ExpectLBraceBeforeClass | ExpectRBraceAfterClass | ParserOutOfGas | ParserUncaughtFail

primrec parse_error_message :: "parse_error \<Rightarrow> string" where
  "parse_error_message UnterminatedString = ''Unterminated string.''"
| "parse_error_message UnexpectedCharacter = ''Unexpected character.''"
| "parse_error_message InvalidAssignment = ''Invalid assignment target.''"
| "parse_error_message ExpectParenAfterArgs = ''Expect ')' after arguments.''"
| "parse_error_message ExpectParenAfterExpr = ''Expect ')' after expression.''"
| "parse_error_message TooManyArgs = ''Can't have more than 255 arguments.''"
| "parse_error_message (ExpectKindName s) = ''Expect '' @ s @ '' name.''"
| "parse_error_message ExpectSemicolonAfterVar = ''Expect ';' after variable declaration.''"
| "parse_error_message ExpectPropertyName = ''Expect property name after '.'.''"
| "parse_error_message ExpectDotAfterSuper = ''Expect '.' after 'super'.''"
| "parse_error_message ExpectSuperclassMethodName = ''Expect superclass method name.''"
| "parse_error_message ExpectExpression = ''Expect expression.''"
| "parse_error_message ExpectSemicolonAfterVal = ''Expect ';' after value.''"
| "parse_error_message ExpectSemicolonAfterExpr = ''Expect ';' after expression.''"
| "parse_error_message ExpectSemicolonAfterReturn = ''Expect ';' after return value.''"
| "parse_error_message ExpectParamName = ''Expect parameter name.''"
| "parse_error_message ParserOutOfGas = ''Parser out of gas.''"
| "parse_error_message TooManyParams = ''Can't have more than 255 parameters.''"
| "parse_error_message ParserUncaughtFail = ''Parser choice failed.''"
| "parse_error_message ExpectLParenAfterIf = ''Expect '(' after 'if'.''"
| "parse_error_message ExpectRParenAfterIf = ''Expect ')' after if condition.''"
| "parse_error_message ExpectLParenAfterWhile = ''Expect '(' after 'while'.''"
| "parse_error_message ExpectRParenAfterWhile = ''Expect ')' after condition.''"
| "parse_error_message ExpectLParenAfterFor = ''Expect '(' after 'for'.''"
| "parse_error_message ExpectRBraceAfterBlock = ''Expect '}' after block.''"
| "parse_error_message ExpectSemicolonAfterFor = ''Expect ';' after loop condition.''"
| "parse_error_message ExpectRParenAfterFor = ''Expect ')' after for clauses.''"
| "parse_error_message ExpectRParenAfterParams = ''Expect ')' after parameters.''"
| "parse_error_message (ExpectLParenAfterKind kind) = ''Expect '(' after '' @ kind @ '' name.''"
| "parse_error_message (ExpectRBraceBeforeKind kind) = ''Expect '{' before '' @ kind @ '' body.''"
| "parse_error_message ExpectClassName = ''Expect class name.''"
| "parse_error_message ExpectSuperclassName = ''Expect superclass name.''"
| "parse_error_message ExpectLBraceBeforeClass = ''Expect '{' before class body.''"
| "parse_error_message ExpectRBraceAfterClass = ''Expect '}' after class body.''"

definition parse_error :: "nat \<Rightarrow> parse_error \<Rightarrow> string" where
  "parse_error line err = ''[line '' @ nat_to_string line @ ''] Error: '' @ parse_error_message err"

datatype resolver_error = 
  VarInOwnInit | ThisOutOfClass | SuperOutOfClass | SuperNotSubclass | TopLevelReturn 
  | ReturnFromCtor | RedeclareVar | SubclassOfSelf

primrec resolver_error_message :: "resolver_error \<Rightarrow> string" where
  "resolver_error_message VarInOwnInit = ''Can't read local variable in its own initializer.''"
| "resolver_error_message ThisOutOfClass = ''Can't use 'this' outside of a class.''"
| "resolver_error_message SuperOutOfClass = ''Can't use 'super' outside of a class.''"
| "resolver_error_message SuperNotSubclass = ''Can't use 'super' in a class with no superclass.''"
| "resolver_error_message TopLevelReturn = ''Can't return from top-level code.''"
| "resolver_error_message ReturnFromCtor = ''Can't return a value from an initializer.''"
| "resolver_error_message RedeclareVar = ''Already a variable with this name in this scope.''"
| "resolver_error_message SubclassOfSelf = ''A class can't inherit from itself.''"

definition resolver_error :: "resolver_error \<Rightarrow> nat \<Rightarrow> string \<Rightarrow> string" where
  "resolver_error e line x \<equiv> 
    ''[line '' @ nat_to_string line @ ''] Error at '' @ [CHR 39] @ x @ [CHR 39] @ '': '' @ 
      resolver_error_message e @ ''\<newline>''"

datatype runtime_error = 
  SuperclassNotClass | ArityMismatch nat nat | BadAddArgs | BadNumberArgs | BadNumberArg 
  | CallNotFun | UndefinedProp string | PropNotInstance | FieldNotInstance 
  | UndefinedVariable string

primrec runtime_error_message :: "runtime_error \<Rightarrow> string" where
  "runtime_error_message SuperclassNotClass = ''Superclass must be a class.''"
| "runtime_error_message (ArityMismatch p a) = 
    ''Expected '' @ nat_to_string p @ '' arguments but got '' @ nat_to_string a @ ''.''"
| "runtime_error_message BadAddArgs = ''Operands must be two numbers or two strings.''"
| "runtime_error_message BadNumberArgs = ''Operands must be numbers.''"
| "runtime_error_message BadNumberArg = ''Operand must be a number.'' "
| "runtime_error_message CallNotFun = ''Can only call functions and classes.''"
| "runtime_error_message (UndefinedProp x) = ''Undefined property '' @ x @ ''.''"
| "runtime_error_message PropNotInstance = ''Only instances have properties.''"
| "runtime_error_message FieldNotInstance = ''Only instances have fields.''"
| "runtime_error_message (UndefinedVariable x) = 
    ''Undefined variable '' @ [CHR 39] @ x @ [CHR 39] @ ''.''"

definition runtime_error :: "runtime_error \<Rightarrow> nat \<Rightarrow> string" where
  "runtime_error err line \<equiv> 
    runtime_error_message err @ ''\<newline>[line '' @ nat_to_string line @ '']''"

subsection \<open>Output\<close>

text \<open>While we're talking about I/O, we will introduce the more generalized program output type. 
Since a program can print regular output before it errors, we choose our output to be either a 
successful output string or a pair of an output string and a runtime error.\<close>

datatype "output" = 
  SuccessOut (stdout: string) 
  | FailureOut (stdout: string) (stderr: "runtime_error \<times> nat")

definition empty_output :: "output" where 
  "empty_output \<equiv> SuccessOut ''''"

text \<open>We also have a function to combine outputs, aborting on the leftmost failure.\<close>

fun combine_output :: "output \<Rightarrow> output \<Rightarrow> output" (infixr "\<oplus>" 65) where 
  "SuccessOut s \<oplus> SuccessOut s' = SuccessOut (s @ s')"
| "SuccessOut s \<oplus> FailureOut s' err = FailureOut (s @ s') err"
| "FailureOut s err \<oplus> out = FailureOut s err"

lemma empty_id_left [simp]: "empty_output \<oplus> out = out"
  by (induction out) (simp_all add: empty_output_def)

lemma empty_id_right [simp]: "out \<oplus> empty_output = out"
  by (induction out) (simp_all add: empty_output_def)

end