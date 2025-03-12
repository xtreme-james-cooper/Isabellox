theory Isabellox_04_Parser
  imports "HOL-Library.Monad_Syntax" Isabellox_02_Errors Isabellox_03_Syntax
begin

section \<open>Parsing\<close>

text \<open>A parser is not strictly necessary for our semantics, which operates at the level of programs
rather than textual representations of programs, but it will be useful for testing later and, 
besides, allows us to validate the claim in the last section about the accuracy of the syntax. 
Still, the parser isn't the main point of interest of this paper, so we move through it quickly and 
without much commentary, based on the scanner and parser from the jlox interpreter in the book.\<close>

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

definition tokenize :: "string \<Rightarrow> token list + (parse_error \<times> nat) list" where
  "tokenize s \<equiv> (case scan_for_errors s 0 of 
      [] \<Rightarrow> Inl (tokenize' s 0)
    | e # es \<Rightarrow> Inr (e # es))"

text \<open>Second, the structure of the parser. We build a small monadic parser-combinator setup to do 
the parsing, but specialized for our needs. In particular, we have two types of failure: 
\<open>ParseFail\<close>, to indicate a choice has failed to parse and another needs to be tried, and 
\<open>ParseError\<close>, for when parsing has encountered something that genuinely cannot be parsed as Lox and 
we need to abort. (Every choice in our parser is guarded by a specific token, so we never have to 
worry about an error aborting a choice when another option might have succeeded.) We also import the 
Isabelle/HOL library's monadic syntax utility, to make our parser a little easier to read.\<close>

datatype 'a parse = 
  Parsed 'a "token list" 
  | ParseError token string
  | ParseFail

type_synonym 'a parser = "token list \<Rightarrow> 'a parse"

definition pure\<^sub>p :: "'a \<Rightarrow> 'a parser" where 
  "pure\<^sub>p a ts \<equiv> Parsed a ts"

definition err\<^sub>p :: "token \<Rightarrow> string \<Rightarrow> 'a parser" where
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

primrec check\<^sub>p :: "token_type \<Rightarrow> token parser" where
  "check\<^sub>p ty [] = ParseFail"
| "check\<^sub>p ty (t # ts) = (if tok_type t = ty then Parsed t ts else ParseFail)"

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

primrec eat\<^sub>p :: "token_type \<Rightarrow> string \<Rightarrow> token parser" where
  "eat\<^sub>p ty s [] = ParseError (Tok EOF 0) s"
| "eat\<^sub>p ty s (t # ts) = (if tok_type t = ty then Parsed t ts else ParseError t s)"

primrec eat_id\<^sub>p :: "string \<Rightarrow> identifier parser" where
  "eat_id\<^sub>p s [] = ParseError (Tok EOF 0) s"
| "eat_id\<^sub>p s (t # ts) = (case tok_type t of
      IDENTIFIER n \<Rightarrow> Parsed (Name n (tok_line t)) ts 
    | _ \<Rightarrow> ParseError t s)"

text \<open>Third, the parser itself. In keeping with our intention to get through it quickly, we do no 
error recovery, allowing any error to stop the parse at once. Isabelle has trouble with our nice 
monadic parser combinators - specifically, even though \<open>parse_x = do { check\<^sub>p TOK ; parse_x }\<close> 
terminates, because the \<open>check\<^sub>p\<close> always removes a token from the input if it succeeds, the token 
stream isn't visible and Isabelle can't recurse on it. Rather than unfold all our combinators, we 
take a simpler - not to say cruder - approach: we give our parser a gas counter and decrement it on 
every recursive call. Since the length of the token list bounds the depth of the parser, we can be 
sure this approach works.\<close>

definition parse_eq_op :: "(nat \<times> equality_op) parser" where
  "parse_eq_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p BANG_EQUAL ; pure\<^sub>p (tok_line tok, NEQ) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p EQUAL_EQUAL ; pure\<^sub>p (tok_line tok, EQ) }"

definition parse_cmp_op :: "(nat \<times> comparison_op) parser" where 
  "parse_cmp_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p GREATER ; pure\<^sub>p (tok_line tok, GT) } \<bbar>
    do { tok \<leftarrow> check\<^sub>p GREATER_EQUAL ; pure\<^sub>p (tok_line tok, GTE) } \<bbar>
    do { tok \<leftarrow> check\<^sub>p LESS ; pure\<^sub>p (tok_line tok, LT) } \<bbar>
    do { tok \<leftarrow> check\<^sub>p LESS_EQUAL ; pure\<^sub>p (tok_line tok, LTE) }"

definition parse_term_op :: "(nat \<times> term_op) parser" where 
  "parse_term_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p PLUS ; pure\<^sub>p (tok_line tok, term_op.PLUS) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p MINUS ; pure\<^sub>p (tok_line tok, term_op.MINUS) }"

definition parse_factor_op :: "(nat \<times> factor_op) parser" where 
  "parse_factor_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p SLASH ; pure\<^sub>p (tok_line tok, DIV) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p STAR ; pure\<^sub>p (tok_line tok, TIMES) }"

definition parse_unary_op :: "(nat \<times> unary_op) parser" where 
  "parse_unary_op \<equiv> 
    do { tok \<leftarrow> check\<^sub>p MINUS ; pure\<^sub>p (tok_line tok, NEG) } \<bbar> 
    do { tok \<leftarrow> check\<^sub>p BANG ; pure\<^sub>p (tok_line tok, NOT) }"

fun shuffle_call_args :: "token \<Rightarrow> call_arg list \<Rightarrow> (call_arg list * identifier) parser" where
  "shuffle_call_args t [] = err\<^sub>p t ''Invalid assignment target.''"
| "shuffle_call_args t (CACall l k # args) = 
    do { (args, x) \<leftarrow> shuffle_call_args t args ; pure\<^sub>p (CACall l k # args, x) }"
| "shuffle_call_args t (CAField x # []) = pure\<^sub>p ([], x)"
| "shuffle_call_args t (CAField x # args) = 
    do { (args, y) \<leftarrow> shuffle_call_args t args ; pure\<^sub>p (CAField x # args, y) }"

fun assignment_lvalue' :: "token \<Rightarrow> call \<Rightarrow> (call option * identifier) parser" where
  "assignment_lvalue' t (CCall (PThis line) []) = pure\<^sub>p (None, Name ''this'' line)"
| "assignment_lvalue' t (CCall (PVar x) []) = pure\<^sub>p (None, x)"
| "assignment_lvalue' t (CCall p []) = err\<^sub>p t ''Invalid assignment target.''"
| "assignment_lvalue' t (CCall p args) = 
    do { (args, x) \<leftarrow> shuffle_call_args t args ; pure\<^sub>p (Some (CCall p args), x) }"

fun assignment_lvalue :: "token \<Rightarrow> logic_or \<Rightarrow> (call option \<times> identifier) parser" where
  "assignment_lvalue t 
    (LOAnd (LAEq (EQCompare (CTerm (TFactor (FUnary (UCall c) []) []) []) []) []) []) =
      assignment_lvalue' t c"
| "assignment_lvalue t _ = err\<^sub>p t ''Invalid assignment target.''"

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

| "parse_or (Suc k) = do {
    expr \<leftarrow> parse_and k ;
    e2 \<leftarrow> \<star> (do {
      ortok \<leftarrow> check\<^sub>p OR ;
      right \<leftarrow> parse_and k ;
      pure\<^sub>p (tok_line ortok, right)
    }) ;
    pure\<^sub>p (LOAnd expr e2)
  }"

| "parse_and (Suc k) = do {
    expr \<leftarrow> parse_equality k ;
    e2 \<leftarrow> \<star> (do {
      andtok \<leftarrow> check\<^sub>p AND ;
      right \<leftarrow> parse_equality k ;
      pure\<^sub>p (tok_line andtok, right)
    }) ;
    pure\<^sub>p (LAEq expr e2)
  }"

| "parse_equality (Suc k) = do {
    expr \<leftarrow> parse_comparison k ;
    e2 \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_eq_op ;
      right \<leftarrow> parse_comparison k ;
      pure\<^sub>p (line, op, right)
    }) ;
    pure\<^sub>p (EQCompare expr e2)
  }"

| "parse_comparison (Suc k) = do {
    expr \<leftarrow> parse_term k ;
    e2 \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_cmp_op ;
      right \<leftarrow> parse_term k ;
      pure\<^sub>p (line, op, right)
    }) ;
    pure\<^sub>p (CTerm expr e2)
  }"

| "parse_term (Suc k) = do {
    expr \<leftarrow> parse_factor k ;
    es \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_term_op ;
      right \<leftarrow> parse_factor k ;
      pure\<^sub>p (line, op, right)
    }) ;
    pure\<^sub>p (TFactor expr es)
  }"

| "parse_factor (Suc k) = do {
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

| "parse_call (Suc k) = do {
    expr \<leftarrow> parse_primary k ;
    e2 \<leftarrow> \<star> (parse_call_args k) ;
    pure\<^sub>p (CCall expr e2)
  }"

| "parse_call_args (Suc k) = 
    do { 
      check\<^sub>p LEFT_PAREN ;
      tok \<leftarrow> check\<^sub>p RIGHT_PAREN ;
      pure\<^sub>p (CACall (tok_line tok) None)
    } \<bbar> do {
      tok1 \<leftarrow> check\<^sub>p LEFT_PAREN ;
      expr \<leftarrow> parse_expression k ;
      args \<leftarrow> \<star> (do {
        check\<^sub>p COMMA ;
        parse_expression k
      }) ;
      if length args < 254
      then do {
        tok \<leftarrow> eat\<^sub>p RIGHT_PAREN ''Expect ')' after arguments.'' ;
        pure\<^sub>p (CACall (tok_line tok) (Some (Arguments expr args)))
      } else err\<^sub>p tok1 ''Can't have more than 255 arguments.''
    } \<bbar> do { 
      name \<leftarrow> eat_id\<^sub>p ''Expect property name after '.'.'' ;
      pure\<^sub>p (CAField name)
    }"

| "parse_primary (Suc k) = 
    do { check\<^sub>p FALSE ; pure\<^sub>p (PBool False) } \<bbar>
    do { check\<^sub>p TRUE ; pure\<^sub>p (PBool True) } \<bbar>
    do { check\<^sub>p NIL ; pure\<^sub>p PNil } \<bbar>
    do { tok \<leftarrow> check\<^sub>p THIS ; pure\<^sub>p (PThis (tok_line tok)) } \<bbar>
    do { 
      check\<^sub>p LEFT_PAREN ; 
      expr \<leftarrow> parse_expression k ;
      eat\<^sub>p RIGHT_PAREN ''Expect ')' after expression.'' ;
      pure\<^sub>p (PParens expr) 
    } \<bbar> 
    do {
      check\<^sub>p SUPER ; 
      eat\<^sub>p DOT ''Expect '.' after 'super'.'' ;
      name \<leftarrow> eat_id\<^sub>p ''Expect superclass method name.'' ;  
      pure\<^sub>p (PSuper name)
    } \<bbar> 
    do { num \<leftarrow> check_num\<^sub>p ; pure\<^sub>p (PNumber num) } \<bbar> 
    do { str \<leftarrow> check_str\<^sub>p ; pure\<^sub>p (PString str) } \<bbar>
    do { name \<leftarrow> eat_id\<^sub>p ''Expect expression.'' ; pure\<^sub>p (PVar name) }"

| "parse_expression 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_or 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_and 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_equality 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_comparison 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_term 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_factor 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_unary 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_call 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_call_args 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 
| "parse_primary 0 = err\<^sub>p (Tok EOF 0) ''Parser out of gas.''" 

definition parse_print_statement :: "nat \<Rightarrow> statement parser" where
  "parse_print_statement k \<equiv> do {
    value \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ''Expect ';' after value.'' ;
    pure\<^sub>p (SPrint value)
  }"

definition parse_expression_statement :: "nat \<Rightarrow> statement parser" where
  "parse_expression_statement k \<equiv> do {
    expr \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ''Expect ';' after expression.'' ;
    pure\<^sub>p (SExpr expr)
  }"

definition parse_return_statement :: "nat \<Rightarrow> nat \<Rightarrow> statement parser" where
  "parse_return_statement k line \<equiv> do { 
    check\<^sub>p SEMICOLON ; 
    pure\<^sub>p (SReturn line None)
  } \<bbar> do {
    e \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ''Expect ';' return value.'' ;
    pure\<^sub>p (SReturn line (Some e))
  }"

definition parse_parameters :: "parameters parser" where
  "parse_parameters \<equiv> do {
    name \<leftarrow> eat_id\<^sub>p ''Expect parameter name.'' ;
    params \<leftarrow> \<star> (do {
      tok \<leftarrow> check\<^sub>p COMMA ;
      name \<leftarrow> eat_id\<^sub>p ''Expect parameter name.'' ;
      pure\<^sub>p (tok, name)
    }) ;
    if length params < 254
    then pure\<^sub>p (Parameters name (map snd params))
    else err\<^sub>p (fst (hd params)) ''Can't have more than 255 parameters.''
  }"

definition parse_var_declaration :: "nat \<Rightarrow> declaration parser" where
  "parse_var_declaration k \<equiv> do {
    name \<leftarrow> eat_id\<^sub>p ''Expect variable name.'' ;
    init \<leftarrow> do { 
      check\<^sub>p EQUAL ;
      e \<leftarrow> parse_expression k ;
      pure\<^sub>p (Some e)
    } \<bbar> pure\<^sub>p None ;
    eat\<^sub>p SEMICOLON ''Expect ';' after variable declaration.'' ;
    pure\<^sub>p (DVar (VDecl name init))
  }"

definition parse_for_initializer :: "nat \<Rightarrow> declaration option parser" where
  "parse_for_initializer k \<equiv>
    do {
      check\<^sub>p VAR ;
      vd \<leftarrow> parse_var_declaration k ;
      pure\<^sub>p (Some vd)
    } \<bbar> do {
      check\<^sub>p SEMICOLON ;
      pure\<^sub>p None
    } \<bbar> do {
      e \<leftarrow> parse_expression_statement k ;
      pure\<^sub>p (Some (DStat e))
    }"

(* 

fun ifStatement(): statement parse =
  pbind (check\<^sub>p_force (LEFT_PAREN, "Expect '(' after 'if'.")) (fn _ => 
  pbind (expression()) (fn condition =>
  pbind (check\<^sub>p_force (RIGHT_PAREN, "Expect ')' after if condition.")) (fn _ => 
  pbind (statement()) (fn thenBranch =>
  pbind (por (pbind (check\<^sub>p ELSE) (fn _ => 
             pbind (statement()) (fn s => 
               pure\<^sub>p (SOME s)))) 
             (pure\<^sub>p NONE)) (fn elseBranch =>
    pure\<^sub>p (SIf(condition, thenBranch, elseBranch)))))))

and whileStatement(): statement parse =
  pbind (check\<^sub>p_force(LEFT_PAREN, "Expect '(' after 'while'.")) (fn _ =>
  pbind (expression()) (fn condition =>
  pbind (check\<^sub>p_force(RIGHT_PAREN, "Expect ')' after condition.")) (fn _ =>
  pbind (statement()) (fn body =>
    pure\<^sub>p (SWhile(condition, body))))))

and forStatement(): statement parse =
  pbind (check\<^sub>p_force(LEFT_PAREN, "Expect '(' after 'for'.")) (fn _ =>
  pbind (forInitializer()) (fn initializer => 
  pbind (por (pbind (check\<^sub>p SEMICOLON) (fn _ => 
                pure\<^sub>p true_expr)) 
             (pbind (expression()) (fn e => 
             pbind (check\<^sub>p_force(SEMICOLON, "Expect ';' after loop condition.")) (fn _ => 
               pure\<^sub>p e)))) (fn condition =>
  pbind (por (pbind (check\<^sub>p RIGHT_PAREN) (fn _ => 
                pure\<^sub>p NONE)) 
             (pbind (expression()) (fn e => 
             pbind (check\<^sub>p_force(RIGHT_PAREN, "Expect ')' after for clauses.")) (fn _ => 
               pure\<^sub>p (SOME e))))) (fn increment =>
  pbind (statement()) (fn body =>
    let val body2 = case increment of
            SOME inc => SBlock([DStat(body), DStat(SExpr(inc))])
          | NONE => body
      val body3 = SWhile(condition, body2)
    in case initializer of
        SOME init => pure\<^sub>p (SBlock([init, DStat(body3)]))
      | NONE => pure\<^sub>p body3
    end)))))

and statement(): statement parse =
  por (pbind (check\<^sub>p PRINT) (fn _ => printStatement()))
  (por (pbind (check\<^sub>p LEFT_BRACE) (fn _ => pbind (block()) (fn ds => pure\<^sub>p (SBlock ds))))
  (por (pbind (check\<^sub>p IF) (fn _ => ifStatement()))
  (por (pbind (check\<^sub>p WHILE) (fn _ => whileStatement()))
  (por (pbind (check\<^sub>p FOR) (fn _ => forStatement()))
  (por (pbind (check\<^sub>p RETURN) (fn tok => returnStatement(#tok_line tok)))
       (expressionStatement()))))))

and blockDecls(): declaration list parse =
  pbind (pcheck RIGHT_BRACE) (fn isRB =>
  pbind (pcheck EOF) (fn isEOF => 
    if isRB orelse isEOF then pure\<^sub>p []
    else pbind (declaration()) (fn decl =>
         pbind (blockDecls()) (fn ds =>
           pure\<^sub>p (decl :: ds)))))

and block(): declaration list parse = 
  pbind (blockDecls()) (fn statements =>
  pbind (check\<^sub>p_force(RIGHT_BRACE, "Expect '}' after block.")) (fn _ =>
    pure\<^sub>p statements))

and function(kind: string): function parse =
  pbind (check\<^sub>p_id ("Expect " ^ kind ^ " name.")) (fn name =>
  pbind (check\<^sub>p_force (LEFT_PAREN, "Expect '(' after " ^ kind ^ " name.")) (fn tok =>
  pbind (por (pbind (check\<^sub>p RIGHT_PAREN) (fn _ => 
                pure\<^sub>p NONE)) 
             (pbind (parameters(0, tok)) (fn e => 
             pbind (check\<^sub>p_force(RIGHT_PAREN, "Expect ')' after parameters.")) (fn _ => 
               pure\<^sub>p (SOME e))))) (fn params =>
  pbind (check\<^sub>p_force (LEFT_BRACE, "Expect '{' before " ^ kind ^ " body.")) (fn _ =>
  pbind (block()) (fn body => 
    pure\<^sub>p (Function(name, params, body)))))))

and methods(): function list parse =
  pbind (pcheck RIGHT_BRACE) (fn isRB =>
  pbind (pcheck EOF) (fn isEOF => 
    if isRB orelse isEOF then pure\<^sub>p []
    else pbind (function("method")) (fn m =>
         pbind (methods()) (fn ms =>
           pure\<^sub>p (m :: ms)))))

and classDeclaration(): declaration parse =
  pbind (check\<^sub>p_id("Expect class name.")) (fn name => 
  pbind (por (pbind (check\<^sub>p LESS) (fn _ => 
             pbind (check\<^sub>p_id "Expect superclass name.") (fn name => 
               pure\<^sub>p (SOME name))))
             (pure\<^sub>p NONE)) (fn superclass =>
  pbind (check\<^sub>p_force (LEFT_BRACE, "Expect '{' before class body.")) (fn _ =>
  pbind (methods()) (fn meths => 
  pbind (check\<^sub>p_force (RIGHT_BRACE, "Expect '}' after class body.")) (fn _ =>
    pure\<^sub>p (DClass(name, superclass, meths)))))))

and declaration(): declaration parse = 
  por (pbind (check\<^sub>p VAR) (fn _ => varDeclaration()))
  (por (pbind (check\<^sub>p FUN) (fn _ => pbind (function("function")) (fn fnn => pure\<^sub>p (DFun fnn))))
  (por (pbind (check\<^sub>p CLASS) (fn _ => classDeclaration()))
       (pbind (statement()) (fn s => pure\<^sub>p (DStat s)))))

fun parse(): declaration list parse = 
  pbind (pcheck RIGHT_BRACE) (fn isRB => 
    if isRB then pure\<^sub>p []
    else pbind (declaration()) (fn d =>
         pbind (parse()) (fn ds => 
           pure\<^sub>p (d :: ds))))



*)







definition parse :: "string \<Rightarrow> program + (parse_error \<times> nat)" where
  "parse s \<equiv> (case tokenize s of
      Inl toks \<Rightarrow> (case parse_decls toks of
        (toks', Inl decls) \<Rightarrow> Inl (Prog decls)
      | (toks', Inr err) \<Rightarrow> Inr err)
    | Inr err \<Rightarrow> Inr err)"

text \<open>Now, our parser complete, we can prove that the printed version of a parsed program is, modulo
whitespace, the same as the original string.\<close>

theorem parsing_preserves_information [simp]: "parse s = Inl p \<Longrightarrow> 
    filter (Not \<circ> char_is_whitespace) (print\<^sub>p p) = filter (Not \<circ> char_is_whitespace) s"
  by simp

end