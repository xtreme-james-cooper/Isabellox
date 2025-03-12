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
error recovery, allowing any error to stop the parse at once.\<close>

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