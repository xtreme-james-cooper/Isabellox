theory Isabellox_07_Parser
  imports "HOL-Library.Monad_Syntax" Isabellox_06_Semantics
begin

section \<open>Parsing\<close>

text \<open>At this point we have fully-defined the semantics of Lox. And if we had just invented Lox, 
that would be well and good; but of course, Lox already exists, with an informal specification and 
reference implementation available online for anyone to peruse. It might be well here to recall 
Knuth's wise words: "Beware of bugs in the above code; I have only proved it correct, not tried it." 
(Knuth 1977, https://staff.fnwi.uva.nl/p.vanemdeboas/knuthnote.pdf) So how _can_ we match our 
semantics to reality? Formalizing the jlox interpreter (let alone the clox compiler) would be a 
heavy task; but formalizing _an_ interpreter is well within reach. Once we have an interpreter 
correct with respect to the semantics, we can extract the code and run it against the test suites 
provided with the Crafting Interpreters source. If that passes, then we have a proof that our 
semantics is, if not provably a perfect match against the jlox/clox behavioural spec*, at least 
close enough to count by the standards of the implementation list on github. So we will proceed this 
way.\<close>

text \<open>*The test suite does not nail down, for instance, whether \<open>nil(nil.x);\<close> should error on the 
inappropriate callee or the inappropriate field access in the arguments. In fact both our semantics 
and jlox/clox evaluate the callee, then the arguments, and only then check that the callee is a 
function; but in principle our semantics could swapped the last two and the test-suite-based 
approach would have left us none the wiser.\<close>

text \<open>We start our interpreter back at the beginning, with the parser. It isn't the main point of 
interest of this paper, so we move through it quickly and without much commentary, based on the 
scanner and parser from the jlox interpreter in the book.\<close>

text \<open>First, the tokenizer.\<close>

datatype token_type = 
  LEFT_PAREN | RIGHT_PAREN | LEFT_BRACE | RIGHT_BRACE | COMMA | DOT | MINUS | PLUS | SEMICOLON 
  | SLASH | STAR | BANG | BANG_EQUAL | EQUAL | EQUAL_EQUAL | GREATER | GREATER_EQUAL | LESS 
  | LESS_EQUAL | AND | CLASS | ELSE | FALSE | FUN | FOR | IF | NIL | OR | PRINT | RETURN | SUPER 
  | THIS | TRUE | VAR | WHILE 
  | IDENTIFIER string
  | STRING string
  | NUMBER double
  | EOF

datatype token = Tok (tok_type: token_type) (tok_line: nat)

primrec print_token :: "token_type \<Rightarrow> string" where
  "print_token LEFT_PAREN = ''(''"
| "print_token RIGHT_PAREN = '')''"
| "print_token LEFT_BRACE = ''{''"
| "print_token RIGHT_BRACE = ''}''"
| "print_token COMMA = '',''"
| "print_token DOT = ''.''"
| "print_token MINUS = ''-''"
| "print_token PLUS = ''+''"
| "print_token SEMICOLON = '';''"
| "print_token SLASH = ''/''"
| "print_token STAR = ''*''"
| "print_token BANG = ''!''"
| "print_token BANG_EQUAL = ''!=''"
| "print_token EQUAL = ''=''"
| "print_token EQUAL_EQUAL = ''==''"
| "print_token GREATER = ''>''"
| "print_token GREATER_EQUAL = ''>=''"
| "print_token LESS = ''<''"
| "print_token LESS_EQUAL = ''<=''"
| "print_token AND = ''and''"
| "print_token CLASS = ''class''"
| "print_token ELSE = ''else''"
| "print_token FALSE = ''false''"
| "print_token FUN = ''fun''"
| "print_token FOR = ''for''"
| "print_token IF = ''if''"
| "print_token NIL = ''nil''"
| "print_token OR = ''or''"
| "print_token PRINT = ''print''"
| "print_token RETURN = ''return''"
| "print_token SUPER = ''super''"
| "print_token THIS = ''this''"
| "print_token TRUE = ''true''"
| "print_token VAR = ''var''"
| "print_token WHILE = ''while''"
| "print_token (IDENTIFIER x) = x"
| "print_token (STRING s) = s"
| "print_token (NUMBER d) = double_to_string d"
| "print_token EOF = ''end''"

lemma tokenize_dropWhile_length_lemma [simp]: "s \<noteq> [] \<Longrightarrow> 
    length (dropWhile p (tl s)) < Suc (length s)"
  by (induction s) (simp_all add: le_imp_less_Suc length_dropWhile_le less_SucI)

lemma tokenize_dropWhile_cons_lemma [simp]: "dropWhile p s = a # s' \<Longrightarrow> length s' < Suc (length s)"
  by (induction s) (simp_all split: if_splits)

lemma tokenize_dropWhile_member_lemma [simp]: "a \<in> set s \<Longrightarrow> 
    length (dropWhile ((\<noteq>) a) s) - Suc 0 < Suc (length s)"
  by (induction s) auto

text \<open>To save ourselves a little bit of trouble with the Isabelle termination checker, we scan the 
input string twice - first to find any tokenization errors, and then to get the tokens. This is 
inefficient but only linearly so.\<close>

function scan_for_errors :: "string \<Rightarrow> nat \<Rightarrow> (parse_error \<times> nat) list" where
  "scan_for_errors [] line = []"
| "scan_for_errors (ch # s) line = (case ch of 
      CHR ''('' \<Rightarrow> scan_for_errors s line
    | CHR '')'' \<Rightarrow> scan_for_errors s line
    | CHR ''{'' \<Rightarrow> scan_for_errors s line
    | CHR ''}'' \<Rightarrow> scan_for_errors s line
    | CHR '','' \<Rightarrow> scan_for_errors s line
    | CHR ''.'' \<Rightarrow> scan_for_errors s line
    | CHR ''-'' \<Rightarrow> scan_for_errors s line
    | CHR ''+'' \<Rightarrow> scan_for_errors s line
    | CHR '';'' \<Rightarrow> scan_for_errors s line
    | CHR ''*'' \<Rightarrow> scan_for_errors s line
    | CHR ''!'' \<Rightarrow> scan_for_errors s line
    | CHR ''='' \<Rightarrow> scan_for_errors s line
    | CHR ''<'' \<Rightarrow> scan_for_errors s line
    | CHR ''>'' \<Rightarrow> scan_for_errors s line
    | CHR ''/'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''/'' 
        then scan_for_errors (dropWhile ((\<noteq>) CHR 10) (tl s)) line 
        else scan_for_errors s line
    | CHR '' '' \<Rightarrow> scan_for_errors s line
    | CHR 9 \<Rightarrow> scan_for_errors s line
    | CHR 10 \<Rightarrow> scan_for_errors s (Suc line)
    | CHR 13 \<Rightarrow> scan_for_errors s line
    | CHR ''\"'' \<Rightarrow> (case dropWhile ((\<noteq>) CHR ''\"'') s of
        [] \<Rightarrow> [(UnterminatedString, line)]
      | _ # s' \<Rightarrow> scan_for_errors s' line)
    | _ \<Rightarrow> 
        if char_is_digit ch 
        then scan_for_errors (dropWhile char_is_digit s) line
        else if char_is_alphanumeric ch
        then scan_for_errors (dropWhile char_is_alphanumeric s) line
        else (UnexpectedCharacter, line) # scan_for_errors s line)"
  by pat_completeness auto
termination
  by (relation "measure (length \<circ> fst)") (simp_all add: le_imp_less_Suc length_dropWhile_le)

definition keyword_map :: "string \<Rightarrow> token_type" where
  "keyword_map \<equiv> (\<lambda>s. IDENTIFIER s)(''and'' := AND, ''class'' := CLASS, ''else'' := ELSE, 
    ''false'' := FALSE, ''for'' := FOR, ''fun'' := FUN, ''if'' := IF, ''nil'' := NIL, ''or'' := OR, 
      ''print'' := PRINT, ''return'' := RETURN, ''super'' := SUPER, ''this'' := THIS, 
        ''true'' := TRUE, ''var'' := VAR, ''while'' := WHILE)"

function tokenize' :: "string \<Rightarrow> nat \<Rightarrow> token list" where
  "tokenize' [] line = [Tok EOF line]"
| "tokenize' (ch # s) line = (case ch of 
      CHR ''('' \<Rightarrow> Tok LEFT_PAREN line # tokenize' s line
    | CHR '')'' \<Rightarrow> Tok RIGHT_PAREN line # tokenize' s line
    | CHR ''{'' \<Rightarrow> Tok LEFT_BRACE line # tokenize' s line
    | CHR ''}'' \<Rightarrow> Tok RIGHT_BRACE line # tokenize' s line
    | CHR '','' \<Rightarrow> Tok COMMA line # tokenize' s line
    | CHR ''.'' \<Rightarrow> Tok DOT line # tokenize' s line
    | CHR ''-'' \<Rightarrow> Tok MINUS line # tokenize' s line
    | CHR ''+'' \<Rightarrow> Tok PLUS line # tokenize' s line
    | CHR '';'' \<Rightarrow> Tok SEMICOLON line # tokenize' s line
    | CHR ''*'' \<Rightarrow> Tok STAR line # tokenize' s line
    | CHR ''!'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok BANG_EQUAL line # tokenize' (tl s) line 
        else Tok BANG line # tokenize' s line
    | CHR ''='' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok EQUAL_EQUAL line # tokenize' (tl s) line 
        else Tok EQUAL line # tokenize' s line
    | CHR ''<'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok LESS_EQUAL line # tokenize' (tl s) line 
        else Tok LESS line # tokenize' s line
    | CHR ''>'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''='' 
        then Tok GREATER_EQUAL line # tokenize' (tl s) line 
        else Tok GREATER line # tokenize' s line
    | CHR ''/'' \<Rightarrow> 
        if s \<noteq> [] \<and> hd s = CHR ''/'' 
        then tokenize' (dropWhile ((\<noteq>) CHR 10) (tl s)) line 
        else Tok SLASH line # tokenize' s line
    | CHR '' '' \<Rightarrow> tokenize' s line
    | CHR 9 \<Rightarrow> tokenize' s line
    | CHR 10 \<Rightarrow> tokenize' s (Suc line)
    | CHR 13 \<Rightarrow> tokenize' s line
    | CHR ''\"'' \<Rightarrow> 
        let s' = dropWhile ((\<noteq>) CHR ''\"'') s
        in if s' = [] then undefined
           else Tok (STRING (takeWhile ((\<noteq>) CHR ''\"'') s)) line # tokenize' (tl s') line
    | _ \<Rightarrow> 
        if char_is_digit ch 
        then Tok (NUMBER (string_to_double (takeWhile char_is_digit s))) line # 
          tokenize' (dropWhile char_is_digit s) line
        else if char_is_alphanumeric ch
        then Tok (keyword_map (takeWhile char_is_alphanumeric s)) line # 
          tokenize' (dropWhile char_is_alphanumeric s) line
        else undefined)"
  by pat_completeness blast+
termination
  by (relation "measure (length \<circ> fst)") (simp_all add: le_imp_less_Suc length_dropWhile_le)

definition tokenize :: "string \<Rightarrow> token list + (parse_error \<times> nat)" where
  "tokenize s \<equiv> (case scan_for_errors s 0 of 
      [] \<Rightarrow> Inl (tokenize' s 0)
    | e # es \<Rightarrow> Inr e)"

text \<open>Second, the structure of the parser. We build a small monadic parser-combinator setup to do 
the parsing, but specialized for our needs. In particular, we have two types of failure: 
\<open>ParseFail\<close>, to indicate a choice has failed to parse and another needs to be tried, and 
\<open>ParseError\<close>, for when parsing has encountered something that genuinely cannot be parsed as Lox and 
we need to abort. (Every choice in our parser is guarded by a specific token, so we never have to 
worry about an error aborting a choice when another option might have succeeded.) We also import the 
Isabelle/HOL library's monadic syntax utility, to make our parser a little easier to read.\<close>

datatype 'a parse = 
  Parsed 'a "token list" 
  | ParseError nat parse_error
  | ParseFail

type_synonym 'a parser = "token list \<Rightarrow> 'a parse"

definition pure\<^sub>p :: "'a \<Rightarrow> 'a parser" where 
  "pure\<^sub>p a ts \<equiv> Parsed a ts"

definition err\<^sub>p :: "nat \<Rightarrow> parse_error \<Rightarrow> 'a parser" where
  "err\<^sub>p a b ts \<equiv> ParseError a b"

definition bind\<^sub>p :: "'a parser \<Rightarrow> ('a \<Rightarrow> 'b parser) \<Rightarrow> 'b parser" where
  "bind\<^sub>p a f ts \<equiv> case a ts of
      Parsed a ts' \<Rightarrow> f a ts'
    | ParseError t e \<Rightarrow> ParseError t e
    | ParseFail \<Rightarrow> ParseFail"

adhoc_overloading Monad_Syntax.bind bind\<^sub>p

definition or\<^sub>p :: "'a parser \<Rightarrow> 'a parser \<Rightarrow> 'a parser" (infixr "\<bbar>" 60) where 
  "(a \<bbar> b) ts \<equiv> case a ts of
      Parsed a ts' \<Rightarrow> Parsed a ts'
    | ParseError t e \<Rightarrow> ParseError t e
    | ParseFail => b ts"

definition guarded\<^sub>p :: "'a parser \<Rightarrow> bool" where
  "guarded\<^sub>p p \<equiv> (\<forall>ts a ts'. p ts = Parsed a ts' \<longrightarrow> length ts' < length ts)"

function many\<^sub>p :: "'a parser \<Rightarrow> 'a list parser" ("\<star>") where 
  "guarded\<^sub>p p \<Longrightarrow> \<star> p ts = (case p ts of  
      Parsed a ts' \<Rightarrow> (case \<star> p ts' of
        Parsed as ts'' \<Rightarrow> Parsed (a # as) ts''
      | ParseError t e \<Rightarrow> ParseError t e
      | ParseFail \<Rightarrow> Parsed [a] ts)
    | ParseError t e \<Rightarrow> ParseError t e
    | ParseFail \<Rightarrow> Parsed [] ts)" 
| "\<not>guarded\<^sub>p p \<Longrightarrow> \<star> p ts = undefined"
  by auto
termination
  by (relation "measure (length \<circ> snd)") (simp_all add: guarded\<^sub>p_def)

definition opt\<^sub>p :: "'a parser \<Rightarrow> 'a option parser" where
  "opt\<^sub>p p \<equiv> do { a \<leftarrow> p ; pure\<^sub>p (Some a) } \<bbar> pure\<^sub>p None"

primrec check\<^sub>p :: "token_type \<Rightarrow> nat parser" where
  "check\<^sub>p ty [] = ParseFail"
| "check\<^sub>p ty (t # ts) = (if tok_type t = ty then Parsed (tok_line t) ts else ParseFail)"

primrec check_num\<^sub>p :: "double parser" where
  "check_num\<^sub>p [] = ParseFail"
| "check_num\<^sub>p (t # ts) = (case tok_type t of
      NUMBER d \<Rightarrow> Parsed d ts 
    | _ \<Rightarrow> ParseFail)"

primrec check_str\<^sub>p :: "string parser" where
  "check_str\<^sub>p [] = ParseFail"
| "check_str\<^sub>p (t # ts) = (case tok_type t of
      STRING s \<Rightarrow> Parsed s ts 
    | _ \<Rightarrow> ParseFail)"

primrec eat\<^sub>p :: "token_type \<Rightarrow> parse_error \<Rightarrow> nat parser" where
  "eat\<^sub>p ty s [] = ParseError 0 s"
| "eat\<^sub>p ty s (t # ts) = 
    (if tok_type t = ty then Parsed (tok_line t) ts else ParseError (tok_line t) s)"

primrec eat_id\<^sub>p :: "parse_error \<Rightarrow> identifier parser" where
  "eat_id\<^sub>p s [] = ParseError 0 s"
| "eat_id\<^sub>p s (t # ts) = (case tok_type t of
      IDENTIFIER n \<Rightarrow> Parsed (Name n (tok_line t)) ts 
    | _ \<Rightarrow> ParseError (tok_line t) s)"

text \<open>Third, the parser itself. In keeping with our intention to get through it quickly, we do no 
error recovery, allowing any error to stop the parse at once. Isabelle has trouble with our nice 
monadic parser combinators - specifically, even though \<open>parse_x = do { check\<^sub>p TOK ; parse_x }\<close> 
terminates, because the \<open>check\<^sub>p\<close> always removes a token from the input if it succeeds, the token 
stream isn't visible and Isabelle can't recurse on it. Rather than unfold all our combinators, we 
take a simpler - not to say cruder - approach: we give our parser a gas counter and decrement it on 
every recursive call. Since the length of the token list bounds the depth of the parser, we can be 
sure this approach works.\<close>

definition parse_eq_op :: "(nat \<times> binop) parser" where
  "parse_eq_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p BANG_EQUAL ; pure\<^sub>p (tok, NEQ) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p EQUAL_EQUAL ; pure\<^sub>p (tok, EQ) }"

definition parse_cmp_op :: "(nat \<times> binop) parser" where 
  "parse_cmp_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p GREATER ; pure\<^sub>p (tok, GT) } \<bbar>
    do { tok \<leftarrow> check\<^sub>p GREATER_EQUAL ; pure\<^sub>p (tok, GTE) } \<bbar>
    do { tok \<leftarrow> check\<^sub>p LESS ; pure\<^sub>p (tok, LT) } \<bbar>
    do { tok \<leftarrow> check\<^sub>p LESS_EQUAL ; pure\<^sub>p (tok, LTE) }"

definition parse_term_op :: "(nat \<times> binop) parser" where 
  "parse_term_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p PLUS ; pure\<^sub>p (tok, Plus) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p MINUS ; pure\<^sub>p (tok, Minus) }"

definition parse_factor_op :: "(nat \<times> binop) parser" where 
  "parse_factor_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p SLASH ; pure\<^sub>p (tok, Div) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p STAR ; pure\<^sub>p (tok, Times) }"

definition parse_unary_op :: "(nat \<times> unop) parser" where 
  "parse_unary_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p MINUS ; pure\<^sub>p (tok, NEG) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p BANG ; pure\<^sub>p (tok, NOT) }"

fun shuffle_call_args :: "nat \<Rightarrow> call_arg list \<Rightarrow> (call_arg list * identifier) parser" where
  "shuffle_call_args t [] = err\<^sub>p t InvalidAssignment"
| "shuffle_call_args t (CACall l k # args) = 
    do { (args, x) \<leftarrow> shuffle_call_args t args ; pure\<^sub>p (CACall l k # args, x) }"
| "shuffle_call_args t (CAField x # []) = pure\<^sub>p ([], x)"
| "shuffle_call_args t (CAField x # args) = 
    do { (args, y) \<leftarrow> shuffle_call_args t args ; pure\<^sub>p (CAField x # args, y) }"

fun assignment_lvalue' :: "nat \<Rightarrow> call \<Rightarrow> (call option * identifier) parser" where
  "assignment_lvalue' t (CCall (PThis line) []) = pure\<^sub>p (None, Name ''this'' line)"
| "assignment_lvalue' t (CCall (PVar x) []) = pure\<^sub>p (None, x)"
| "assignment_lvalue' t (CCall p []) = err\<^sub>p t InvalidAssignment"
| "assignment_lvalue' t (CCall p args) = 
    do { (args, x) \<leftarrow> shuffle_call_args t args ; pure\<^sub>p (Some (CCall p args), x) }"

fun assignment_lvalue :: "nat \<Rightarrow> logic_or \<Rightarrow> (call option \<times> identifier) parser" where
  "assignment_lvalue t 
    (LOAnd (LAEq (EQCompare (CTerm (TFactor (FUnary (UCall c) []) []) []) []) []) []) =
      assignment_lvalue' t c"
| "assignment_lvalue t _ = err\<^sub>p t InvalidAssignment"

fun parse_expression :: "nat \<Rightarrow> expression parser" 
and parse_or :: "nat => logic_or parser"
and parse_and :: "nat => logic_and parser" 
and parse_equality :: "nat \<Rightarrow> equality parser" 
and parse_comparison :: "nat => comparison parser"
and parse_term :: "nat \<Rightarrow> term parser" 
and parse_factor :: "nat => factor parser" 
and parse_unary :: "nat \<Rightarrow> unary parser"
and parse_call :: "nat \<Rightarrow> call parser" 
and parse_call_args :: "nat \<Rightarrow> call_arg parser"
and parse_primary :: "nat \<Rightarrow> primary parser" where
  "parse_expression (Suc k) = do { 
    expr \<leftarrow> parse_or k ;
    do {
      equals \<leftarrow> check\<^sub>p EQUAL ;
      value \<leftarrow> parse_expression k ;
      (c, x) \<leftarrow> assignment_lvalue equals expr ;
      pure\<^sub>p (EAssign c x value)
    } \<bbar> pure\<^sub>p (EOr expr)
  }"

| "parse_or k = do {
    expr \<leftarrow> parse_and k ;
    e2 \<leftarrow> \<star> (do {
      line \<leftarrow> check\<^sub>p OR ;
      right \<leftarrow> parse_and k ;
      pure\<^sub>p (line, right)
    }) ;
    pure\<^sub>p (LOAnd expr e2)
  }"

| "parse_and k = do {
    expr \<leftarrow> parse_equality k ;
    e2 \<leftarrow> \<star> (do {
      line \<leftarrow> check\<^sub>p AND ;
      right \<leftarrow> parse_equality k ;
      pure\<^sub>p (line, right)
    }) ;
    pure\<^sub>p (LAEq expr e2)
  }"

| "parse_equality k = do {
    expr \<leftarrow> parse_comparison k ;
    e2 \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_eq_op ;
      right \<leftarrow> parse_comparison k ;
      pure\<^sub>p (line, op, right)
    }) ;
    pure\<^sub>p (EQCompare expr e2)
  }"

| "parse_comparison k = do {
    expr \<leftarrow> parse_term k ;
    e2 \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_cmp_op ;
      right \<leftarrow> parse_term k ;
      pure\<^sub>p (line, op, right)
    }) ;
    pure\<^sub>p (CTerm expr e2)
  }"

| "parse_term k = do {
    expr \<leftarrow> parse_factor k ;
    es \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_term_op ;
      right \<leftarrow> parse_factor k ;
      pure\<^sub>p (line, op, right)
    }) ;
    pure\<^sub>p (TFactor expr es)
  }"

| "parse_factor k = do {
    expr \<leftarrow> parse_unary k ;
    e2 \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_factor_op ;
      right \<leftarrow> parse_unary k ;
      pure\<^sub>p (line, op, right)
    }) ;
    pure\<^sub>p (FUnary expr e2)
  }"

| "parse_unary (Suc k) = 
    do {
      (line, op) \<leftarrow> parse_unary_op ;
      e2 \<leftarrow> parse_unary k ;
      pure\<^sub>p (UUnary line op e2)
    } \<bbar> do { 
      c \<leftarrow> parse_call k ;
      pure\<^sub>p (UCall c)
    }"

| "parse_call k = do {
    expr \<leftarrow> parse_primary k ;
    e2 \<leftarrow> \<star> (parse_call_args k) ;
    pure\<^sub>p (CCall expr e2)
  }"

| "parse_call_args k = 
    do { 
      check\<^sub>p LEFT_PAREN ;
      tok \<leftarrow> check\<^sub>p RIGHT_PAREN ;
      pure\<^sub>p (CACall tok None)
    } \<bbar> do {
      tok1 \<leftarrow> check\<^sub>p LEFT_PAREN ;
      expr \<leftarrow> parse_expression k ;
      args \<leftarrow> \<star> (do {
        check\<^sub>p COMMA ;
        parse_expression k
      }) ;
      if length args < 254
      then do {
        tok \<leftarrow> eat\<^sub>p RIGHT_PAREN ExpectParenAfterArgs ;
        pure\<^sub>p (CACall tok (Some (Arguments expr args)))
      } else err\<^sub>p tok1 TooManyArgs
    } \<bbar> do { 
      name \<leftarrow> eat_id\<^sub>p ExpectPropertyName ;
      pure\<^sub>p (CAField name)
    }"

| "parse_primary k = 
    do { check\<^sub>p FALSE ; pure\<^sub>p (PBool False) } \<bbar>
    do { check\<^sub>p TRUE ; pure\<^sub>p (PBool True) } \<bbar>
    do { check\<^sub>p NIL ; pure\<^sub>p PNil } \<bbar>
    do { tok \<leftarrow> check\<^sub>p THIS ; pure\<^sub>p (PThis tok) } \<bbar>
    do { 
      check\<^sub>p LEFT_PAREN ; 
      expr \<leftarrow> parse_expression k ;
      eat\<^sub>p RIGHT_PAREN ExpectParenAfterExpr ;
      pure\<^sub>p (PParens expr) 
    } \<bbar> 
    do {
      check\<^sub>p SUPER ; 
      eat\<^sub>p DOT ExpectDotAfterSuper ;
      name \<leftarrow> eat_id\<^sub>p ExpectSuperclassMethodName ;  
      pure\<^sub>p (PSuper name)
    } \<bbar> 
    do { num \<leftarrow> check_num\<^sub>p ; pure\<^sub>p (PNumber num) } \<bbar> 
    do { str \<leftarrow> check_str\<^sub>p ; pure\<^sub>p (PString str) } \<bbar>
    do { name \<leftarrow> eat_id\<^sub>p ExpectExpression ; pure\<^sub>p (PVar name) }"

| "parse_expression 0 = err\<^sub>p 0 ParserOutOfGas" 
| "parse_unary 0 = err\<^sub>p 0 ParserOutOfGas" 

definition parse_print_statement :: "nat \<Rightarrow> statement parser" where
  "parse_print_statement k \<equiv> do {
    value \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterVal ;
    pure\<^sub>p (SPrint value)
  }"

definition parse_expression_statement :: "nat \<Rightarrow> statement parser" where
  "parse_expression_statement k \<equiv> do {
    expr \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterExpr ;
    pure\<^sub>p (SExpr expr)
  }"

definition parse_return_statement :: "nat \<Rightarrow> nat \<Rightarrow> statement parser" where
  "parse_return_statement k line \<equiv> do { 
    check\<^sub>p SEMICOLON ; 
    pure\<^sub>p (SReturn line None)
  } \<bbar> do {
    e \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterReturn ;
    pure\<^sub>p (SReturn line (Some e))
  }"

definition parse_parameters :: "parameters parser" where
  "parse_parameters \<equiv> do {
    name \<leftarrow> eat_id\<^sub>p ExpectParamName ;
    params \<leftarrow> \<star> (do {
      tok \<leftarrow> check\<^sub>p COMMA ;
      name \<leftarrow> eat_id\<^sub>p ExpectParamName ;
      pure\<^sub>p (tok, name)
    }) ;
    if length params < 254
    then pure\<^sub>p (Parameters name (map snd params))
    else err\<^sub>p (fst (hd params)) TooManyParams
  }"

definition parse_var_declaration :: "nat \<Rightarrow> var_decl parser" where
  "parse_var_declaration k \<equiv> do {
    name \<leftarrow> eat_id\<^sub>p (ExpectKindName ''variable'') ;
    init \<leftarrow> opt\<^sub>p (do { check\<^sub>p EQUAL ; parse_expression k });
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterVar ;
    pure\<^sub>p (VDecl name init)
  }"

definition parse_for_initializer :: "nat \<Rightarrow> for_initializer parser" where
  "parse_for_initializer k \<equiv>
    do {
      check\<^sub>p VAR ;
      vd \<leftarrow> parse_var_declaration k ;
      pure\<^sub>p (FIVar vd)
    } \<bbar> do {
      check\<^sub>p SEMICOLON ;
      pure\<^sub>p FIEmpty
    } \<bbar> do {
      e \<leftarrow> parse_expression k ;
      eat\<^sub>p SEMICOLON ExpectSemicolonAfterExpr ;
      pure\<^sub>p (FIExpr e)
    }"

fun parse_statement :: "nat \<Rightarrow> statement parser"  
and parse_if_statement :: "nat \<Rightarrow> statement parser" 
and parse_while_statement :: "nat \<Rightarrow> statement parser" 
and parse_for_statement :: "nat \<Rightarrow> statement parser" 
and parse_block :: "nat \<Rightarrow> declaration list parser"
and parse_block_decls :: "nat \<Rightarrow> declaration list parser" 
and parse_declaration :: "nat \<Rightarrow> declaration parser" 
and parse_function :: "nat \<Rightarrow> string \<Rightarrow> function parser" 
and parse_class_declaration :: "nat \<Rightarrow> declaration parser"
and parse_methods :: "nat \<Rightarrow> function list parser" where
  "parse_statement (Suc k) = do {
    do { check\<^sub>p PRINT ; parse_print_statement k } \<bbar>
    do { check\<^sub>p IF ; parse_if_statement k } \<bbar>
    do { check\<^sub>p WHILE ; parse_while_statement k } \<bbar>
    do { check\<^sub>p FOR ; parse_for_statement k } \<bbar>
    do { tok \<leftarrow> check\<^sub>p RETURN ; parse_return_statement k tok } \<bbar>
    do { check\<^sub>p LEFT_BRACE ; ds \<leftarrow> parse_block k ; pure\<^sub>p (SBlock ds) } 
  }"

| "parse_if_statement k = do {
    eat\<^sub>p LEFT_PAREN ExpectLParenAfterIf ;
    cond \<leftarrow> parse_expression k ;
    eat\<^sub>p RIGHT_PAREN ExpectRParenAfterIf ;
    thenb \<leftarrow> parse_statement k ;
    elseb \<leftarrow> opt\<^sub>p (do { check\<^sub>p ELSE ; parse_statement k }) ;
    pure\<^sub>p (SIf cond thenb elseb)
  }"

| "parse_while_statement k = do {
    eat\<^sub>p LEFT_PAREN ExpectLParenAfterWhile ;
    cond \<leftarrow> parse_expression k ;
    eat\<^sub>p RIGHT_PAREN ExpectRParenAfterWhile ;
    body \<leftarrow> parse_statement k ;
    pure\<^sub>p (SWhile cond body)
  }"

| "parse_for_statement k = do {
    eat\<^sub>p LEFT_PAREN ExpectLParenAfterFor ;
    init \<leftarrow> parse_for_initializer k ;
    cond \<leftarrow> do { check\<^sub>p SEMICOLON ; pure\<^sub>p None } \<bbar> do {
      e \<leftarrow> parse_expression k ;
      eat\<^sub>p SEMICOLON ExpectSemicolonAfterFor ;
      pure\<^sub>p (Some e)
    } ;
    incr \<leftarrow> do { check\<^sub>p RIGHT_PAREN ; pure\<^sub>p None } \<bbar> do {
      e \<leftarrow> parse_expression k ;
      eat\<^sub>p RIGHT_PAREN ExpectRParenAfterFor ;
      pure\<^sub>p (Some e)
    } ;
    body \<leftarrow> parse_statement k ;
    pure\<^sub>p (SFor init cond incr body)
  }"

| "parse_block k = do {
    ss \<leftarrow> parse_block_decls k ;
    eat\<^sub>p RIGHT_BRACE ExpectRBraceAfterBlock ;
    pure\<^sub>p ss
  }"

| "parse_block_decls (Suc k) =
    do { check\<^sub>p RIGHT_BRACE ; pure\<^sub>p [] } \<bbar>
    do {
      decl \<leftarrow> parse_declaration k ;
      ds \<leftarrow> parse_block_decls k ;
      pure\<^sub>p (decl # ds)
  }"

| "parse_declaration k = 
    do { check\<^sub>p VAR ; vd \<leftarrow> parse_var_declaration k ; pure\<^sub>p (DVar vd) } \<bbar>
    do { check\<^sub>p FUN ; f \<leftarrow> parse_function k ''function'' ; pure\<^sub>p (DFun f) } \<bbar>
    do { check\<^sub>p CLASS ; parse_class_declaration k } \<bbar>
    do { s \<leftarrow> parse_statement k ; pure\<^sub>p (DStat s) }"

| "parse_function k kind = do {
    name \<leftarrow> eat_id\<^sub>p (ExpectKindName kind) ;
    eat\<^sub>p LEFT_PAREN (ExpectLParenAfterKind kind) ;
    params \<leftarrow> do { check\<^sub>p RIGHT_PAREN ; pure\<^sub>p None } \<bbar> do {
      e \<leftarrow> parse_parameters ;
      eat\<^sub>p RIGHT_PAREN ExpectRParenAfterParams ;
      pure\<^sub>p (Some e)
    } ;
    eat\<^sub>p LEFT_BRACE (ExpectRBraceBeforeKind kind) ;
    body \<leftarrow> parse_block k ;
    pure\<^sub>p (Function name params body)
  }"

| "parse_class_declaration k = do {
    name \<leftarrow> eat_id\<^sub>p ExpectClassName ;
    sc \<leftarrow> opt\<^sub>p (do { check\<^sub>p LESS ; eat_id\<^sub>p ExpectSuperclassName }) ;
    eat\<^sub>p LEFT_BRACE ExpectLBraceBeforeClass ;
    meths \<leftarrow> parse_methods k ;
    eat\<^sub>p RIGHT_BRACE ExpectRBraceAfterClass ;
    pure\<^sub>p (DClass name sc meths)
  }"

| "parse_methods (Suc k) =
    do { check\<^sub>p RIGHT_BRACE ; pure\<^sub>p [] } \<bbar>
    do {
      m \<leftarrow> parse_function k ''method'' ;
      ms \<leftarrow> parse_methods k ;
      pure\<^sub>p (m # ms)
  }"

| "parse_statement 0 = err\<^sub>p 0 ParserOutOfGas" 
| "parse_block_decls 0 = err\<^sub>p 0 ParserOutOfGas" 
| "parse_methods 0 = err\<^sub>p 0 ParserOutOfGas" 

fun parse_program :: "nat \<Rightarrow> declaration list parser" where
  "parse_program (Suc k) =
    do { check\<^sub>p EOF ; pure\<^sub>p [] } \<bbar>
    do {
      decl \<leftarrow> parse_declaration k ;
      ds \<leftarrow> parse_program k ;
      pure\<^sub>p (decl # ds)
  }"
| "parse_program 0 = err\<^sub>p 0 ParserOutOfGas"

definition parse :: "string \<Rightarrow> program + string" where
  "parse s \<equiv> (case tokenize s of
      Inl toks \<Rightarrow> (case parse_program (length toks) toks of
        Parsed a ts' \<Rightarrow> Inl (Prog a)
      | ParseError l e \<Rightarrow> Inr (parse_error l e)
      | ParseFail \<Rightarrow> Inr (parse_error 0 ParserUncaughtFail))
    | Inr (e, l) \<Rightarrow> Inr (parse_error l e))"

end