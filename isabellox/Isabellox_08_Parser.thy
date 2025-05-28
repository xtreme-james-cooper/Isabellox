theory Isabellox_08_Parser
  imports Isabellox_07_Semantics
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
function; but in principle our semantics could have swapped the last two and the test-suite-based 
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
the parsing, but specialized for our needs. In particular, we have three types of failure: 
\<open>ParseFail\<close>, to indicate a choice has failed to parse and another needs to be tried, 
\<open>ParseError\<close>, for when parsing has encountered something that genuinely cannot be parsed as Lox and 
we need to abort, and \<open>ParserOutOfGas\<close>, for bounding the effort used on some of our recursive 
parsers. (Lox has an unambiguous grammar - in particular, every choice is guarded by a specific 
token - so we never have to worry about an error aborting a choice when another option might have 
succeeded.) We also import the Isabelle/HOL library's monadic syntax utility again, to make our 
parser a little easier to read.\<close>

text \<open>We prove a few basic properties of our combinators: in particular, we need to be sure that 
every parser only ever consumes its token input, and never adds or rearranges it. We also define
predicates for when they might equal \<open>ParseFail\<close>, whether they're "guarded" (that is, whether they 
always consume at least one token of their input), and that none of them ever add a \<open>ParserOutOfGas\<close>
error.\<close>

datatype 'a parse = 
  Parsed 'a "token list" 
  | ParseError nat parse_error
  | ParseFail
  | ParserOutOfGas

type_synonym 'a parser = "token list \<Rightarrow> 'a parse"

definition valid\<^sub>p :: "'a parser \<Rightarrow> bool" where
  "valid\<^sub>p p \<equiv> (\<forall>ts a ts'. p ts = Parsed a ts' \<longrightarrow> (\<exists>ts''. ts = ts'' @ ts'))"

definition guarded\<^sub>p :: "'a parser \<Rightarrow> bool" where
  "guarded\<^sub>p p \<equiv> (\<forall>ts a ts'. p ts = Parsed a ts' \<longrightarrow> length ts' < length ts)"

definition never_fails\<^sub>p :: "'a parser \<Rightarrow> bool" where
  "never_fails\<^sub>p p \<equiv> (\<forall>ts. p ts \<noteq> ParseFail)"

definition completes\<^sub>p :: "nat \<Rightarrow> 'a parser \<Rightarrow> bool" where
  "completes\<^sub>p k p \<equiv> (\<forall>ts. length ts < k \<longrightarrow> p ts \<noteq> ParserOutOfGas)"

lemma completes\<^sub>p_0 [simp]: "completes\<^sub>p 0 p"
  by (simp add: completes\<^sub>p_def)

definition pure\<^sub>p :: "'a \<Rightarrow> 'a parser" where 
  "pure\<^sub>p a ts \<equiv> Parsed a ts"

lemma valid_pure\<^sub>p [simp]: "valid\<^sub>p (pure\<^sub>p a)"
  by (simp add: valid\<^sub>p_def pure\<^sub>p_def)

lemma never_fails_pure\<^sub>p' [simp]: "pure\<^sub>p a toks \<noteq> ParseFail"
  by (simp add: pure\<^sub>p_def)

lemma never_fails_pure\<^sub>p [simp]: "never_fails\<^sub>p (pure\<^sub>p a)"
  by (simp add: never_fails\<^sub>p_def)

lemma completes_pure\<^sub>p [simp]: "completes\<^sub>p k (pure\<^sub>p a)"
  by (simp add: pure\<^sub>p_def completes\<^sub>p_def)

definition err\<^sub>p :: "nat \<Rightarrow> parse_error \<Rightarrow> 'a parser" where
  "err\<^sub>p a b ts \<equiv> ParseError a b"

lemma valid_err\<^sub>p [simp]: "valid\<^sub>p (err\<^sub>p a b)"
  by (simp add: valid\<^sub>p_def err\<^sub>p_def)

lemma guarded_err\<^sub>p [simp]: "guarded\<^sub>p (err\<^sub>p a b)"
  by (simp add: guarded\<^sub>p_def err\<^sub>p_def)

lemma never_fails_err\<^sub>p [simp]: "never_fails\<^sub>p (err\<^sub>p a b)"
  by (simp add: never_fails\<^sub>p_def err\<^sub>p_def)

lemma completes_err\<^sub>p [simp]: "completes\<^sub>p k (err\<^sub>p a b)"
  by (simp add: completes\<^sub>p_def err\<^sub>p_def)

definition gas_err\<^sub>p :: "'a parser" where
  "gas_err\<^sub>p ts \<equiv> ParserOutOfGas"

lemma valid_gas_err\<^sub>p [simp]: "valid\<^sub>p gas_err\<^sub>p"
  by (simp add: valid\<^sub>p_def gas_err\<^sub>p_def)

lemma guarded_gas_err\<^sub>p [simp]: "guarded\<^sub>p gas_err\<^sub>p"
  by (simp add: guarded\<^sub>p_def gas_err\<^sub>p_def)

lemma never_fails_gas_err\<^sub>p [simp]: "never_fails\<^sub>p gas_err\<^sub>p"
  by (simp add: never_fails\<^sub>p_def gas_err\<^sub>p_def)

definition bind\<^sub>p :: "'a parser \<Rightarrow> ('a \<Rightarrow> 'b parser) \<Rightarrow> 'b parser" where
  "bind\<^sub>p a f ts \<equiv> case a ts of
      Parsed a ts' \<Rightarrow> f a ts'
    | ParseError t e \<Rightarrow> ParseError t e
    | ParseFail \<Rightarrow> ParseFail
    | ParserOutOfGas \<Rightarrow> ParserOutOfGas"

adhoc_overloading Monad_Syntax.bind bind\<^sub>p

lemma valid_bind\<^sub>p [simp]: "valid\<^sub>p p \<Longrightarrow> (\<And>a. valid\<^sub>p (q a)) \<Longrightarrow> valid\<^sub>p (p \<bind> q)"
  by (simp add: valid\<^sub>p_def bind\<^sub>p_def split: parse.splits) fastforce

lemma valid_bind\<^sub>p2 [simp]: "valid\<^sub>p p \<Longrightarrow> (\<And>a b. valid\<^sub>p (q a b)) \<Longrightarrow> valid\<^sub>p (p \<bind> (\<lambda>(a, b). q a b))"
  by (simp add: valid\<^sub>p_def bind\<^sub>p_def split: parse.splits) fastforce

lemma guarded_bind\<^sub>p [simp]: "guarded\<^sub>p p \<Longrightarrow> (\<And>a. valid\<^sub>p (q a)) \<Longrightarrow> guarded\<^sub>p (p \<bind> q)"
  by (simp add: guarded\<^sub>p_def valid\<^sub>p_def bind\<^sub>p_def split: parse.splits) fastforce

lemma guarded_bind\<^sub>p2 [simp]: "guarded\<^sub>p p \<Longrightarrow> (\<And>a b. valid\<^sub>p (q a b)) \<Longrightarrow> 
    guarded\<^sub>p (p \<bind> (\<lambda>(a, b). q a b))"
  by (simp add: guarded\<^sub>p_def valid\<^sub>p_def bind\<^sub>p_def split: parse.splits) fastforce

lemma never_fails_bind\<^sub>p' [simp]: "((p \<bind> q) toks) = ParseFail = 
    (p toks = ParseFail \<or> (\<exists>a toks'. p toks = Parsed a toks' \<and> q a toks' = ParseFail))"
  by (simp add: bind\<^sub>p_def split: parse.splits)

lemma never_fails_bind\<^sub>p [simp]: "never_fails\<^sub>p p \<Longrightarrow> (\<And>a. never_fails\<^sub>p (q a)) \<Longrightarrow> 
    never_fails\<^sub>p (p \<bind> q)"
  by (simp add: never_fails\<^sub>p_def)

lemma never_fails_bind\<^sub>p2 [simp]: "never_fails\<^sub>p p \<Longrightarrow> (\<And>a b. never_fails\<^sub>p (q a b)) \<Longrightarrow> 
    never_fails\<^sub>p (p \<bind> (\<lambda>(a, b). q a b))"
  by (simp add: never_fails\<^sub>p_def)

lemma completes_bind\<^sub>p [simp]: "valid\<^sub>p p \<Longrightarrow> completes\<^sub>p k p \<Longrightarrow> (\<And>a. completes\<^sub>p k (q a)) \<Longrightarrow> 
    completes\<^sub>p k (p \<bind> q)"
  by (auto simp add: completes\<^sub>p_def bind\<^sub>p_def valid\<^sub>p_def split: parse.splits) fastforce

lemma completes_bind\<^sub>p2 [simp]: "valid\<^sub>p p \<Longrightarrow> completes\<^sub>p k p \<Longrightarrow> (\<And>a b. completes\<^sub>p k (q a b)) \<Longrightarrow> 
    completes\<^sub>p k (p \<bind> (\<lambda>(a, b). q a b))"
  by (auto simp add: completes\<^sub>p_def bind\<^sub>p_def valid\<^sub>p_def split: parse.splits) fastforce

lemma completes_bind\<^sub>p_down [simp]: "guarded\<^sub>p p \<Longrightarrow> completes\<^sub>p (Suc k) p \<Longrightarrow> 
    (\<And>a. completes\<^sub>p k (q a)) \<Longrightarrow> completes\<^sub>p (Suc k) (p \<bind> q)"
  by (auto simp add: completes\<^sub>p_def bind\<^sub>p_def guarded\<^sub>p_def split: parse.splits) fastforce

lemma completes_bind\<^sub>p_down2 [simp]: "guarded\<^sub>p p \<Longrightarrow> completes\<^sub>p (Suc k) p \<Longrightarrow> 
    (\<And>a b. completes\<^sub>p k (q a b)) \<Longrightarrow> completes\<^sub>p (Suc k) (p \<bind> (\<lambda>(a, b). q a b))"
  by (auto simp add: completes\<^sub>p_def bind\<^sub>p_def guarded\<^sub>p_def split: parse.splits) fastforce

definition or\<^sub>p :: "'a parser \<Rightarrow> 'a parser \<Rightarrow> 'a parser" (infixr "\<bbar>" 60) where 
  "(a \<bbar> b) ts \<equiv> case a ts of
      Parsed a ts' \<Rightarrow> Parsed a ts'
    | ParseError t e \<Rightarrow> ParseError t e
    | ParseFail \<Rightarrow> b ts
    | ParserOutOfGas \<Rightarrow> ParserOutOfGas"

lemma valid_or\<^sub>p [simp]: "valid\<^sub>p p \<Longrightarrow> valid\<^sub>p q \<Longrightarrow> valid\<^sub>p (p \<bbar> q)"
  by (simp add: valid\<^sub>p_def or\<^sub>p_def split: parse.splits)

lemma guarded_or\<^sub>p [simp]: "guarded\<^sub>p p \<Longrightarrow> guarded\<^sub>p q \<Longrightarrow> guarded\<^sub>p (p \<bbar> q)"
  by (simp add: guarded\<^sub>p_def or\<^sub>p_def split: parse.splits)

lemma never_fails_or\<^sub>p [simp]: "never_fails\<^sub>p q \<Longrightarrow> never_fails\<^sub>p (p \<bbar> q)"
  by (simp add: never_fails\<^sub>p_def or\<^sub>p_def split: parse.splits)

lemma completes_or\<^sub>p [simp]: "completes\<^sub>p k p \<Longrightarrow> completes\<^sub>p k q \<Longrightarrow> completes\<^sub>p k (p \<bbar> q)"
  by (auto simp add: or\<^sub>p_def completes\<^sub>p_def split: parse.splits)

function many\<^sub>p :: "'a parser \<Rightarrow> 'a list parser" ("\<star>") where 
  "\<star> p ts = (case p ts of  
      Parsed a ts' \<Rightarrow> (if length ts' < length ts then case \<star> p ts' of
        Parsed as ts'' \<Rightarrow> Parsed (a # as) ts''
      | ParseError t e \<Rightarrow> ParseError t e
      | ParseFail \<Rightarrow> undefined
      | ParserOutOfGas \<Rightarrow> ParserOutOfGas else undefined)
    | ParseError t e \<Rightarrow> ParseError t e
    | ParseFail \<Rightarrow> Parsed [] ts
    | ParserOutOfGas \<Rightarrow> ParserOutOfGas)" 
  by auto
termination
  by (relation "measure (length \<circ> snd)") (simp_all add: guarded\<^sub>p_def)

declare many\<^sub>p.simps [simp del]

lemma never_fails_many\<^sub>p' [simp]: "guarded\<^sub>p p \<Longrightarrow> \<star> p ts \<noteq> ParseFail"
proof (induction p ts rule: many\<^sub>p.induct)
  case (1 p ts)

  hence "(case p ts of  
      Parsed a ts' \<Rightarrow> (if length ts' < length ts then case \<star> p ts' of
        Parsed as ts'' \<Rightarrow> Parsed (a # as) ts''
      | ParseError t e \<Rightarrow> ParseError t e
      | ParseFail \<Rightarrow> undefined
      | ParserOutOfGas \<Rightarrow> ParserOutOfGas else undefined)
    | ParseError t e \<Rightarrow> ParseError t e
    | ParseFail \<Rightarrow> Parsed [] ts
    | ParserOutOfGas \<Rightarrow> ParserOutOfGas) \<noteq> ParseFail" 
      by (auto simp add: guarded\<^sub>p_def split: parse.splits)
  with 1 show ?case by (simp add: many\<^sub>p.simps)
qed
 
lemma never_fails_many\<^sub>p [simp]: "guarded\<^sub>p p \<Longrightarrow> never_fails\<^sub>p (\<star> p)"
  by (simp add: never_fails\<^sub>p_def)

lemma valid_many\<^sub>p [simp]: "guarded\<^sub>p p \<Longrightarrow> valid\<^sub>p p \<Longrightarrow> valid\<^sub>p (\<star> p)"
proof (unfold valid\<^sub>p_def, rule, rule, rule, rule)
  fix ts as ts'
  assume "guarded\<^sub>p p" and "\<star> p ts = Parsed as ts'" 
    and "\<forall>ts a ts'. p ts = Parsed a ts' \<longrightarrow> (\<exists>ts''. ts = ts'' @ ts')"
  thus "\<exists>ts''. ts = ts'' @ ts'" 
  proof (induction p ts arbitrary: as rule: many\<^sub>p.induct)
    case (1 p ts)
    hence X: "(case p ts of  
        Parsed a ts' \<Rightarrow> (if length ts' < length ts then case \<star> p ts' of
          Parsed as ts'' \<Rightarrow> Parsed (a # as) ts''
        | ParseError t e \<Rightarrow> ParseError t e
        | ParseFail \<Rightarrow> undefined
        | ParserOutOfGas \<Rightarrow> ParserOutOfGas else undefined)
      | ParseError t e \<Rightarrow> ParseError t e
      | ParseFail \<Rightarrow> Parsed [] ts
      | ParserOutOfGas \<Rightarrow> ParserOutOfGas) = Parsed as ts'" by (simp add: many\<^sub>p.simps)
    thus ?case
    proof (cases "p ts")
      case (Parsed a ts'')
      with 1 X obtain as' where "\<star> p ts'' = Parsed as' ts' \<and> as = a # as'" 
        by (auto simp add: guarded\<^sub>p_def split: parse.splits)
      with 1 Parsed show ?thesis by fastforce
    qed simp_all
  qed
qed

lemma completes_many\<^sub>p [simp]: "guarded\<^sub>p p \<Longrightarrow> completes\<^sub>p k p \<Longrightarrow> completes\<^sub>p k (\<star> p)"
proof (unfold completes\<^sub>p_def, rule, rule)
  fix ts :: "token list"
  assume "guarded\<^sub>p p" and "\<forall>ts. length ts < k \<longrightarrow> p ts \<noteq> ParserOutOfGas" and "length ts < k"
  thus "\<star> p ts \<noteq> ParserOutOfGas"
  proof (induction p ts rule: many\<^sub>p.induct)
    case (1 p ts)
    hence "(case p ts of  
        Parsed a ts' \<Rightarrow> (if length ts' < length ts then case \<star> p ts' of
          Parsed as ts'' \<Rightarrow> Parsed (a # as) ts''
        | ParseError t e \<Rightarrow> ParseError t e
        | ParseFail \<Rightarrow> undefined
        | ParserOutOfGas \<Rightarrow> ParserOutOfGas else undefined)
      | ParseError t e \<Rightarrow> ParseError t e
      | ParseFail \<Rightarrow> Parsed [] ts
      | ParserOutOfGas \<Rightarrow> ParserOutOfGas) \<noteq> ParserOutOfGas" 
        by (auto simp add: guarded\<^sub>p_def split: parse.splits)
    with 1 show ?case by (simp add: many\<^sub>p.simps)
  qed
qed

definition opt\<^sub>p :: "'a parser \<Rightarrow> 'a option parser" where
  "opt\<^sub>p p \<equiv> do { a \<leftarrow> p ; pure\<^sub>p (Some a) } \<bbar> pure\<^sub>p None"

lemma valid_opt\<^sub>p [simp]: "valid\<^sub>p p \<Longrightarrow> valid\<^sub>p (opt\<^sub>p p)"
  by (simp add: opt\<^sub>p_def)

lemma never_fails_opt\<^sub>p [simp]: "never_fails\<^sub>p (opt\<^sub>p p)"
  by (simp add: opt\<^sub>p_def)

lemma completes_opt\<^sub>p [simp]: "valid\<^sub>p p \<Longrightarrow> completes\<^sub>p k p \<Longrightarrow> completes\<^sub>p k (opt\<^sub>p p)"
  by (simp add: opt\<^sub>p_def)

primrec check\<^sub>p :: "token_type \<Rightarrow> nat parser" where
  "check\<^sub>p ty [] = ParseFail"
| "check\<^sub>p ty (t # ts) = (if tok_type t = ty then Parsed (tok_line t) ts else ParseFail)"

lemma valid'_check\<^sub>p [simp]: "check\<^sub>p t ts = Parsed a ts' \<Longrightarrow> (\<exists>ts''. ts = ts'' @ ts')"
  by (induction ts) (simp_all split: if_splits)

lemma valid_check\<^sub>p [simp]: "valid\<^sub>p (check\<^sub>p t)"
  by (simp add: valid\<^sub>p_def)

lemma guarded'_check\<^sub>p [simp]: "(check\<^sub>p t ts = Parsed a ts') = (ts = Tok t a # ts')"
proof (induction ts)
  case (Cons tok ts)
  thus ?case by (cases tok) simp_all
qed simp_all

lemma guarded_check\<^sub>p [simp]: "guarded\<^sub>p (check\<^sub>p t)"
  by (simp add: guarded\<^sub>p_def)

lemma completes_check\<^sub>p' [simp]: "check\<^sub>p t ts \<noteq> ParserOutOfGas"
  by (induction ts) simp_all

lemma completes_check\<^sub>p [simp]: "completes\<^sub>p k (check\<^sub>p t)"
  by (simp add: completes\<^sub>p_def)

primrec check_num\<^sub>p :: "double parser" where
  "check_num\<^sub>p [] = ParseFail"
| "check_num\<^sub>p (t # ts) = (case tok_type t of
      NUMBER d \<Rightarrow> Parsed d ts 
    | _ \<Rightarrow> ParseFail)"

lemma valid'_check_num\<^sub>p [simp]: "check_num\<^sub>p ts = Parsed a ts' \<Longrightarrow> (\<exists>ts''. ts = ts'' @ ts')"
  by (induction ts) (simp_all split: token_type.splits)

lemma valid_check_num\<^sub>p [simp]: "valid\<^sub>p check_num\<^sub>p"
  by (simp add: valid\<^sub>p_def)

lemma guarded'_check_num\<^sub>p [simp]: "check_num\<^sub>p ts = Parsed a ts' \<Longrightarrow> length ts' < length ts"
  by (induction ts) (simp_all split: token_type.splits)

lemma guarded_check_num\<^sub>p [simp]: "guarded\<^sub>p check_num\<^sub>p"
  by (simp add: guarded\<^sub>p_def)

lemma completes_check_num\<^sub>p' [simp]: "check_num\<^sub>p ts \<noteq> ParserOutOfGas"
  by (induction ts) (simp_all split: token_type.splits)

lemma completes_check_num\<^sub>p [simp]: "completes\<^sub>p k (check_num\<^sub>p)"
  by (simp add: completes\<^sub>p_def)

primrec check_str\<^sub>p :: "string parser" where
  "check_str\<^sub>p [] = ParseFail"
| "check_str\<^sub>p (t # ts) = (case tok_type t of
      STRING s \<Rightarrow> Parsed s ts 
    | _ \<Rightarrow> ParseFail)"

lemma valid'_check_str\<^sub>p [simp]: "check_str\<^sub>p ts = Parsed a ts' \<Longrightarrow> (\<exists>ts''. ts = ts'' @ ts')"
  by (induction ts) (simp_all split: token_type.splits)

lemma valid_check_str\<^sub>p [simp]: "valid\<^sub>p check_str\<^sub>p"
  by (simp add: valid\<^sub>p_def)

lemma guarded'_check_str\<^sub>p [simp]: "check_str\<^sub>p ts = Parsed a ts' \<Longrightarrow> length ts' < length ts"
  by (induction ts) (simp_all split: token_type.splits)

lemma guarded_check_str\<^sub>p [simp]: "guarded\<^sub>p check_str\<^sub>p"
  by (simp add: guarded\<^sub>p_def)

lemma completes_check_str\<^sub>p' [simp]: "check_str\<^sub>p ts \<noteq> ParserOutOfGas"
  by (induction ts) (simp_all split: token_type.splits)

lemma completes_check_str\<^sub>p [simp]: "completes\<^sub>p k (check_str\<^sub>p)"
  by (simp add: completes\<^sub>p_def)

primrec eat\<^sub>p :: "token_type \<Rightarrow> parse_error \<Rightarrow> nat parser" where
  "eat\<^sub>p ty s [] = ParseError 0 s"
| "eat\<^sub>p ty s (t # ts) = 
    (if tok_type t = ty then Parsed (tok_line t) ts else ParseError (tok_line t) s)"

lemma valid'_eat\<^sub>p [simp]: "eat\<^sub>p t e ts = Parsed a ts' \<Longrightarrow> (\<exists>ts''. ts = ts'' @ ts')"
  by (induction ts) (simp_all split: if_splits)

lemma valid_eat\<^sub>p [simp]: "valid\<^sub>p (eat\<^sub>p t e)"
  by (simp add: valid\<^sub>p_def)

lemma guarded'_eat\<^sub>p [simp]: "eat\<^sub>p t e ts = Parsed a ts' \<Longrightarrow> length ts' < length ts"
  by (induction ts) (simp_all split: if_splits)

lemma guarded_eat\<^sub>p [simp]: "guarded\<^sub>p (eat\<^sub>p t e)"
  by (simp add: guarded\<^sub>p_def)

lemma never_fails'_eat\<^sub>p [simp]: "eat\<^sub>p t e ts \<noteq> ParseFail"
  by (induction ts) simp_all

lemma never_fails_eat\<^sub>p [simp]: "never_fails\<^sub>p (eat\<^sub>p t e)"
  by (simp add: never_fails\<^sub>p_def)

lemma completes_eat\<^sub>p' [simp]: "eat\<^sub>p t e ts \<noteq> ParserOutOfGas"
  by (induction ts) (simp_all split: token_type.splits)

lemma completes_eat\<^sub>p [simp]: "completes\<^sub>p k (eat\<^sub>p t e)"
  by (simp add: completes\<^sub>p_def)

primrec eat_id\<^sub>p :: "parse_error \<Rightarrow> identifier parser" where
  "eat_id\<^sub>p s [] = ParseError 0 s"
| "eat_id\<^sub>p s (t # ts) = (case tok_type t of
      IDENTIFIER n \<Rightarrow> Parsed (Name n (tok_line t)) ts 
    | _ \<Rightarrow> ParseError (tok_line t) s)"

lemma valid'_eat_id\<^sub>p [simp]: "eat_id\<^sub>p e ts = Parsed a ts' \<Longrightarrow> (\<exists>ts''. ts = ts'' @ ts')"
  by (induction ts) (simp_all split: token_type.splits)

lemma valid_eat_id\<^sub>p [simp]: "valid\<^sub>p (eat_id\<^sub>p e)"
  by (simp add: valid\<^sub>p_def)

lemma guarded'_eat_id\<^sub>p [simp]: "eat_id\<^sub>p e ts = Parsed a ts' \<Longrightarrow> length ts' < length ts"
  by (induction ts) (simp_all split: token_type.splits)

lemma guarded_eat_id\<^sub>p [simp]: "guarded\<^sub>p (eat_id\<^sub>p e)"
  by (simp add: guarded\<^sub>p_def)

lemma never_fails'_eat_id\<^sub>p [simp]: "eat_id\<^sub>p e ts \<noteq> ParseFail"
  by (induction ts) (simp_all split: token_type.splits)

lemma never_fails_eat_id\<^sub>p [simp]: "never_fails\<^sub>p (eat_id\<^sub>p e)"
  by (simp add: never_fails\<^sub>p_def)

lemma completes_eat_id\<^sub>p' [simp]: "eat_id\<^sub>p e ts \<noteq> ParserOutOfGas"
  by (induction ts) (simp_all split: token_type.splits)

lemma completes_eat_id\<^sub>p [simp]: "completes\<^sub>p k (eat_id\<^sub>p e)"
  by (simp add: completes\<^sub>p_def)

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

fun assignment_lvalue :: "nat \<Rightarrow> expr \<Rightarrow> (expr \<Rightarrow> expr) parser" where
  "assignment_lvalue t (This line) = pure\<^sub>p (Assign (Name ''this'' line))"
| "assignment_lvalue t (Variable x) = pure\<^sub>p (Assign x)"
| "assignment_lvalue t (Get e x) = pure\<^sub>p (Set e x)"
| "assignment_lvalue t _ = err\<^sub>p t InvalidAssignment"

fun parse_expression :: "nat \<Rightarrow> expr parser" 
and parse_or :: "nat => expr parser"
and parse_and :: "nat => expr parser" 
and parse_equality :: "nat \<Rightarrow> expr parser" 
and parse_comparison :: "nat => expr parser"
and parse_term :: "nat \<Rightarrow> expr parser" 
and parse_factor :: "nat => expr parser" 
and parse_unary :: "nat \<Rightarrow> expr parser"
and parse_call :: "nat \<Rightarrow> expr parser" 
and parse_call_args :: "nat \<Rightarrow> (expr \<Rightarrow> expr) parser"
and parse_primary :: "nat \<Rightarrow> expr parser" where
  "parse_expression (Suc k) = do { 
    e\<^sub>1 \<leftarrow> parse_or (Suc k) ;
    do {
      line \<leftarrow> check\<^sub>p EQUAL ;
      e\<^sub>2 \<leftarrow> parse_expression k ;
      f \<leftarrow> assignment_lvalue line e\<^sub>1 ;
      pure\<^sub>p (f e\<^sub>2)
    } \<bbar> pure\<^sub>p e\<^sub>1
  }"

| "parse_or (Suc k) = do {
    e\<^sub>1 \<leftarrow> parse_and (Suc k) ;
    es \<leftarrow> \<star> (do {
      line \<leftarrow> check\<^sub>p OR ;
      e\<^sub>2 \<leftarrow> parse_and k ;
      pure\<^sub>p (line, e\<^sub>2)
    }) ;
    pure\<^sub>p (foldl (\<lambda>e\<^sub>1 (line, e\<^sub>2). FlowBinop line e\<^sub>1 Or e\<^sub>2) e\<^sub>1 es)
  }"

| "parse_and (Suc k) = do {
    e\<^sub>1 \<leftarrow> parse_equality (Suc k) ;
    es \<leftarrow> \<star> (do {
      line \<leftarrow> check\<^sub>p AND ;
      e\<^sub>2 \<leftarrow> parse_equality k ;
      pure\<^sub>p (line, e\<^sub>2)
    }) ;
    pure\<^sub>p (foldl (\<lambda>e\<^sub>1 (line, e\<^sub>2). FlowBinop line e\<^sub>1 And e\<^sub>2) e\<^sub>1 es)
  }"

| "parse_equality (Suc k) = do {
    e\<^sub>1 \<leftarrow> parse_comparison (Suc k) ;
    es \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_eq_op ;
      e\<^sub>2 \<leftarrow> parse_comparison k ;
      pure\<^sub>p (line, op, e\<^sub>2)
    }) ;
    pure\<^sub>p (foldl (\<lambda>e\<^sub>1 (line, op, e\<^sub>2). Binop line e\<^sub>1 op e\<^sub>2) e\<^sub>1 es)
  }"

| "parse_comparison (Suc k) = do {
    e\<^sub>1 \<leftarrow> parse_term (Suc k) ;
    es \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_cmp_op ;
      e\<^sub>2 \<leftarrow> parse_term k ;
      pure\<^sub>p (line, op, e\<^sub>2)
    }) ;
    pure\<^sub>p (foldl (\<lambda>e\<^sub>1 (line, op, e\<^sub>2). Binop line e\<^sub>1 op e\<^sub>2) e\<^sub>1 es)
  }"

| "parse_term (Suc k) = do {
    e\<^sub>1 \<leftarrow> parse_factor (Suc k) ;
    es \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_term_op ;
      e\<^sub>2 \<leftarrow> parse_factor k ;
      pure\<^sub>p (line, op, e\<^sub>2)
    }) ;
    pure\<^sub>p (foldl (\<lambda>e\<^sub>1 (line, op, e\<^sub>2). Binop line e\<^sub>1 op e\<^sub>2) e\<^sub>1 es)
  }"

| "parse_factor (Suc k) = do {
    e\<^sub>1 \<leftarrow> parse_unary (Suc k) ;
    es \<leftarrow> \<star> (do {
      (line, op) \<leftarrow> parse_factor_op ;
      e\<^sub>2 \<leftarrow> parse_unary k ;
      pure\<^sub>p (line, op, e\<^sub>2)
    }) ;
    pure\<^sub>p (foldl (\<lambda>e\<^sub>1 (line, op, e\<^sub>2). Binop line e\<^sub>1 op e\<^sub>2) e\<^sub>1 es)
  }"

| "parse_unary (Suc k) = 
    do {
      (line, op) \<leftarrow> parse_unary_op ;
      e \<leftarrow> parse_unary k ;
      pure\<^sub>p (Unop line op e)
    } \<bbar> parse_call (Suc k)"

| "parse_call (Suc k) = do {
    e \<leftarrow> parse_primary (Suc k) ;
    fs \<leftarrow> \<star> (parse_call_args k) ;
    pure\<^sub>p (foldl (\<lambda>e f. f e) e fs)
  }"

| "parse_call_args (Suc k) = 
    do { 
      check\<^sub>p LEFT_PAREN ;
      tok \<leftarrow> check\<^sub>p RIGHT_PAREN ;
      pure\<^sub>p (\<lambda>e. Call tok e [])
    } \<bbar> do {
      tok \<leftarrow> check\<^sub>p LEFT_PAREN ;
      e \<leftarrow> parse_expression k ;
      es \<leftarrow> \<star> (do {
        check\<^sub>p COMMA ;
        parse_expression k
      }) ;
      if length es < 254
      then do {
        tok \<leftarrow> eat\<^sub>p RIGHT_PAREN ExpectParenAfterArgs ;
        pure\<^sub>p (\<lambda>e'. Call tok e' (e # es))
      } else err\<^sub>p tok TooManyArgs
    } \<bbar> do { 
      x \<leftarrow> eat_id\<^sub>p ExpectPropertyName ;
      pure\<^sub>p (\<lambda>e. Get e x)
    }"

| "parse_primary (Suc k) = 
    do { check\<^sub>p FALSE ; pure\<^sub>p (Literal (LBOOL False)) } \<bbar>
    do { check\<^sub>p TRUE ; pure\<^sub>p (Literal (LBOOL True)) } \<bbar>
    do { check\<^sub>p NIL ; pure\<^sub>p (Literal LNIL) } \<bbar>
    do { tok \<leftarrow> check\<^sub>p THIS ; pure\<^sub>p (This tok) } \<bbar>
    do { 
      check\<^sub>p LEFT_PAREN ; 
      e \<leftarrow> parse_expression k ;
      eat\<^sub>p RIGHT_PAREN ExpectParenAfterExpr ;
      pure\<^sub>p e
    } \<bbar> 
    do {
      check\<^sub>p SUPER ; 
      eat\<^sub>p DOT ExpectDotAfterSuper ;
      x \<leftarrow> eat_id\<^sub>p ExpectSuperclassMethodName ;  
      pure\<^sub>p (Super x)
    } \<bbar> 
    do { d \<leftarrow> check_num\<^sub>p ; pure\<^sub>p (Literal (LNUM d)) } \<bbar> 
    do { s \<leftarrow> check_str\<^sub>p ; pure\<^sub>p (Literal (LSTR s)) } \<bbar>
    do { x \<leftarrow> eat_id\<^sub>p ExpectExpression ; pure\<^sub>p (Variable x) }"

| "parse_expression 0 = gas_err\<^sub>p" 
| "parse_or 0 = gas_err\<^sub>p" 
| "parse_and 0 = gas_err\<^sub>p" 
| "parse_equality 0 = gas_err\<^sub>p" 
| "parse_comparison 0 = gas_err\<^sub>p" 
| "parse_term 0 = gas_err\<^sub>p" 
| "parse_factor 0 = gas_err\<^sub>p" 
| "parse_unary 0 = gas_err\<^sub>p" 
| "parse_call 0 = gas_err\<^sub>p" 
| "parse_call_args 0 = gas_err\<^sub>p" 
| "parse_primary 0 = gas_err\<^sub>p" 

definition parse_print_statement :: "nat \<Rightarrow> stmt parser" where
  "parse_print_statement k \<equiv> do {
    e \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterVal ;
    pure\<^sub>p (Print e)
  }"

definition parse_expression_statement :: "nat \<Rightarrow> stmt parser" where
  "parse_expression_statement k \<equiv> do {
    e \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterExpr ;
    pure\<^sub>p (Expression e)
  }"

definition parse_return_statement :: "nat \<Rightarrow> nat \<Rightarrow> stmt parser" where
  "parse_return_statement k line \<equiv> do { 
    check\<^sub>p SEMICOLON ; 
    pure\<^sub>p (Return line False (Literal LNIL))
  } \<bbar> do {
    e \<leftarrow> parse_expression k ;
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterReturn ;
    pure\<^sub>p (Return line True e)
  }"

definition parse_parameters :: "identifier list parser" where
  "parse_parameters \<equiv> do { check\<^sub>p RIGHT_PAREN ; pure\<^sub>p [] } \<bbar> do {
    x \<leftarrow> eat_id\<^sub>p ExpectParamName ;
    xs \<leftarrow> \<star> (do {
      check\<^sub>p COMMA ;
      eat_id\<^sub>p ExpectParamName
    }) ;
    eat\<^sub>p RIGHT_PAREN ExpectRParenAfterParams ;
    if length xs < 254
    then pure\<^sub>p (x # xs)
    else err\<^sub>p (id_line x) TooManyParams
  }"

definition parse_var_declaration :: "nat \<Rightarrow> decl parser" where
  "parse_var_declaration k \<equiv> do {
    x \<leftarrow> eat_id\<^sub>p (ExpectKindName ''variable'') ;
    e \<leftarrow> do { check\<^sub>p EQUAL ; parse_expression k } \<bbar> pure\<^sub>p (Literal LNIL);
    eat\<^sub>p SEMICOLON ExpectSemicolonAfterVar ;
    pure\<^sub>p (VarDecl x e)
  }"

definition parse_for_initializer :: "nat \<Rightarrow> decl parser" where
  "parse_for_initializer k \<equiv>
    do {
      check\<^sub>p VAR ;
      parse_var_declaration k
    } \<bbar> do {
      check\<^sub>p SEMICOLON ;
      pure\<^sub>p (Statement (Block []))
    } \<bbar> do {
      e \<leftarrow> parse_expression_statement k ;
      pure\<^sub>p (Statement e)
    }"

fun parse_statement :: "nat \<Rightarrow> stmt parser"  
and parse_if_statement :: "nat \<Rightarrow> stmt parser" 
and parse_while_statement :: "nat \<Rightarrow> stmt parser" 
and parse_for_statement :: "nat \<Rightarrow> stmt parser" 
and parse_block :: "nat \<Rightarrow> decl list parser"
and parse_block_decls :: "nat \<Rightarrow> decl list parser" 
and parse_declaration :: "nat \<Rightarrow> decl parser" 
and parse_function :: "nat \<Rightarrow> string \<Rightarrow> (identifier \<times> func) parser" 
and parse_class_declaration :: "nat \<Rightarrow> decl parser"
and parse_methods :: "nat \<Rightarrow> (identifier \<times> func) list parser" where
  "parse_statement (Suc k) =
    do { check\<^sub>p PRINT ; parse_print_statement k } \<bbar>
    do { check\<^sub>p IF ; parse_if_statement k } \<bbar>
    do { check\<^sub>p WHILE ; parse_while_statement k } \<bbar>
    do { check\<^sub>p FOR ; parse_for_statement k } \<bbar>
    do { tok \<leftarrow> check\<^sub>p RETURN ; parse_return_statement k tok } \<bbar>
    do { check\<^sub>p LEFT_BRACE ; ds \<leftarrow> parse_block k ; pure\<^sub>p (Block ds) } \<bbar>
    parse_expression_statement (Suc k)"

| "parse_if_statement (Suc k) = do {
    eat\<^sub>p LEFT_PAREN ExpectLParenAfterIf ;
    cond \<leftarrow> parse_expression k ;
    eat\<^sub>p RIGHT_PAREN ExpectRParenAfterIf ;
    thenb \<leftarrow> parse_statement k ;
    elseb \<leftarrow> (do { check\<^sub>p ELSE ; parse_statement k }) \<bbar> pure\<^sub>p (Block []) ;
    pure\<^sub>p (If cond thenb elseb)
  }"

| "parse_while_statement (Suc k) = do {
    eat\<^sub>p LEFT_PAREN ExpectLParenAfterWhile ;
    cond \<leftarrow> parse_expression k ;
    eat\<^sub>p RIGHT_PAREN ExpectRParenAfterWhile ;
    body \<leftarrow> parse_statement k ;
    pure\<^sub>p (While cond body)
  }"

| "parse_for_statement (Suc k) = do {
    eat\<^sub>p LEFT_PAREN ExpectLParenAfterFor ;
    init \<leftarrow> parse_for_initializer k ;
    cond \<leftarrow> do { check\<^sub>p SEMICOLON ; pure\<^sub>p (Literal (LBOOL True)) } \<bbar> do {
      e \<leftarrow> parse_expression k ;
      eat\<^sub>p SEMICOLON ExpectSemicolonAfterFor ;
      pure\<^sub>p e
    } ;
    incr \<leftarrow> do { check\<^sub>p RIGHT_PAREN ; pure\<^sub>p (Literal LNIL) } \<bbar> do {
      e \<leftarrow> parse_expression k ;
      eat\<^sub>p RIGHT_PAREN ExpectRParenAfterFor ;
      pure\<^sub>p e
    } ;
    body \<leftarrow> parse_statement k ;
    pure\<^sub>p (Block [init, Statement 
      (While cond (Block [Statement body, Statement (Expression incr)]))])
  }"

| "parse_block k = do {
    ss \<leftarrow> parse_block_decls k ;
    eat\<^sub>p RIGHT_BRACE ExpectRBraceAfterBlock ;
    pure\<^sub>p ss
  }"

| "parse_block_decls (Suc k) =
    do { check\<^sub>p RIGHT_BRACE ; pure\<^sub>p [] } \<bbar>
    do {
      decl \<leftarrow> parse_declaration (Suc k) ;
      ds \<leftarrow> parse_block_decls k ;
      pure\<^sub>p (decl # ds)
  }"

| "parse_declaration (Suc k) = 
    do { check\<^sub>p VAR ; parse_var_declaration k } \<bbar>
    do { check\<^sub>p FUN ; (x, f) \<leftarrow> parse_function k ''function'' ; pure\<^sub>p (FunDecl x f) } \<bbar>
    do { check\<^sub>p CLASS ; parse_class_declaration k } \<bbar>
    do { s \<leftarrow> parse_statement (Suc k) ; pure\<^sub>p (Statement s) }"

| "parse_function (Suc k) kind = do {
    name \<leftarrow> eat_id\<^sub>p (ExpectKindName kind) ;
    eat\<^sub>p LEFT_PAREN (ExpectLParenAfterKind kind) ;
    params \<leftarrow> parse_parameters ;
    eat\<^sub>p LEFT_BRACE (ExpectRBraceBeforeKind kind) ;
    body \<leftarrow> parse_block k ;
    pure\<^sub>p (name, Function params body)
  }"

| "parse_class_declaration (Suc k) = do {
    name \<leftarrow> eat_id\<^sub>p ExpectClassName ;
    sc \<leftarrow> opt\<^sub>p (do { check\<^sub>p LESS ; eat_id\<^sub>p ExpectSuperclassName }) ;
    eat\<^sub>p LEFT_BRACE ExpectLBraceBeforeClass ;
    meths \<leftarrow> parse_methods k ;
    eat\<^sub>p RIGHT_BRACE ExpectRBraceAfterClass ;
    pure\<^sub>p (ClassDecl name sc meths)
  }"

| "parse_methods (Suc k) =
    do { check\<^sub>p RIGHT_BRACE ; pure\<^sub>p [] } \<bbar>
    do {
      m \<leftarrow> parse_function (Suc k) ''method'' ;
      ms \<leftarrow> parse_methods k ;
      pure\<^sub>p (m # ms)
  }"

| "parse_statement 0 = gas_err\<^sub>p" 
| "parse_if_statement 0 = gas_err\<^sub>p" 
| "parse_while_statement 0 = gas_err\<^sub>p" 
| "parse_for_statement 0 = gas_err\<^sub>p" 
| "parse_declaration 0 = gas_err\<^sub>p" 
| "parse_block_decls 0 = gas_err\<^sub>p" 
| "parse_function 0 s = gas_err\<^sub>p" 
| "parse_methods 0 = gas_err\<^sub>p" 
| "parse_class_declaration 0 = gas_err\<^sub>p" 

primrec parse_program :: "nat \<Rightarrow> decl list parser" where
  "parse_program (Suc k) =
    do { check\<^sub>p EOF ; pure\<^sub>p [] } \<bbar>
    do {
      decl \<leftarrow> parse_declaration (Suc k) ;
      ds \<leftarrow> parse_program k ;
      pure\<^sub>p (decl # ds)
  }"
| "parse_program 0 = gas_err\<^sub>p"

text \<open>We won't prove much about our parser, but we do need the three simple facts mentioned above: 
that all our parsers are valid ones, that no custom parser we've built ever lets a ParseFail escape, 
and that the gas required by each parser is always bounded by the length of the input token list.\<close>

lemma valid\<^sub>p_parse_eq_op [simp]: "valid\<^sub>p parse_eq_op"
  by (simp add: parse_eq_op_def)

lemma guarded\<^sub>p_parse_eq_op [simp]: "guarded\<^sub>p parse_eq_op"
  by (simp add: parse_eq_op_def)

lemma completes\<^sub>p_parse_eq_op [simp]: "completes\<^sub>p k parse_eq_op"
  by (simp add: parse_eq_op_def)

lemma valid\<^sub>p_parse_cmp_op [simp]: "valid\<^sub>p parse_cmp_op"
  by (simp add: parse_cmp_op_def)

lemma guarded\<^sub>p_parse_cmp_op [simp]: "guarded\<^sub>p parse_cmp_op"
  by (simp add: parse_cmp_op_def)

lemma completes\<^sub>p_parse_cmp_op [simp]: "completes\<^sub>p k parse_cmp_op"
  by (simp add: parse_cmp_op_def add:)

lemma valid\<^sub>p_parse_term_op [simp]: "valid\<^sub>p parse_term_op"
  by (simp add: parse_term_op_def)

lemma guarded\<^sub>p_parse_term_op [simp]: "guarded\<^sub>p parse_term_op"
  by (simp add: parse_term_op_def)

lemma completes\<^sub>p_parse_term_op [simp]: "completes\<^sub>p k parse_term_op"
  by (simp add: parse_term_op_def)

lemma valid\<^sub>p_parse_factor_op [simp]: "valid\<^sub>p parse_factor_op"
  by (simp add: parse_factor_op_def)

lemma guarded\<^sub>p_parse_factor_op [simp]: "guarded\<^sub>p parse_factor_op"
  by (simp add: parse_factor_op_def)

lemma completes\<^sub>p_parse_factor_op [simp]: "completes\<^sub>p k parse_factor_op"
  by (simp add: parse_factor_op_def)

lemma valid\<^sub>p_parse_unary_op [simp]: "valid\<^sub>p parse_unary_op"
  by (simp add: parse_unary_op_def)

lemma guarded\<^sub>p_parse_unary_op [simp]: "guarded\<^sub>p parse_unary_op"
  by (simp add: parse_unary_op_def)

lemma completes_parse_unary_op [simp]: "completes\<^sub>p k parse_unary_op"
  by (simp add: parse_unary_op_def)

lemma valid\<^sub>p_assignment_lvalue [simp]: "valid\<^sub>p (assignment_lvalue line e)"
  by (induction e) simp_all

lemma completes_assignment_lvalue [simp]: "completes\<^sub>p k (assignment_lvalue line e)"
  by (induction e) simp_all

lemma valid_parse_expression [simp]: "valid\<^sub>p (parse_expression k) \<and> guarded\<^sub>p (parse_expression k)"
and valid_parse_or [simp]: "valid\<^sub>p (parse_or k) \<and> guarded\<^sub>p (parse_or k)"
and valid_parse_and [simp]: "valid\<^sub>p (parse_and k) \<and> guarded\<^sub>p (parse_and k)"
and valid_parse_equality [simp]: "valid\<^sub>p (parse_equality k) \<and> guarded\<^sub>p (parse_equality k)"
and valid_parse_comparison [simp]: "valid\<^sub>p (parse_comparison k) \<and> guarded\<^sub>p (parse_comparison k)"
and valid_parse_term [simp]: "valid\<^sub>p (parse_term k) \<and> guarded\<^sub>p (parse_term k)"
and valid_parse_factor [simp]: "valid\<^sub>p (parse_factor k) \<and> guarded\<^sub>p (parse_factor k)"
and valid_parse_unary [simp]: "valid\<^sub>p (parse_unary k) \<and> guarded\<^sub>p (parse_unary k)"
and valid_parse_call [simp]: "valid\<^sub>p (parse_call k) \<and> guarded\<^sub>p (parse_call k)"
and valid_parse_call_args [simp]: "valid\<^sub>p (parse_call_args k) \<and> guarded\<^sub>p (parse_call_args k)"
and valid_parse_primary [simp]: "valid\<^sub>p (parse_primary k) \<and> guarded\<^sub>p (parse_primary k)"
  by (induction k and k and k and k and k and k and k and k and k and k and k 
      rule: parse_expression_parse_or_parse_and_parse_equality_parse_comparison_parse_term_parse_factor_parse_unary_parse_call_parse_call_args_parse_primary.induct)
     simp_all

lemma never_fails_parse_expression [simp]: "never_fails\<^sub>p (parse_expression k)"
and never_fails_parse_or [simp]: "never_fails\<^sub>p (parse_or k)"
and never_fails_parse_and [simp]: "never_fails\<^sub>p (parse_and k)"
and never_fails_parse_equality [simp]: "never_fails\<^sub>p (parse_equality k)"
and never_fails_parse_comparison [simp]: "never_fails\<^sub>p (parse_comparison k)"
and never_fails_parse_term [simp]: "never_fails\<^sub>p (parse_term k)"
and never_fails_parse_factor [simp]: "never_fails\<^sub>p (parse_factor k)"
and never_fails_parse_unary [simp]: "never_fails\<^sub>p (parse_unary k)"
and never_fails_parse_call [simp]: "never_fails\<^sub>p (parse_call k)"
and never_fails_parse_call_args [simp]: "never_fails\<^sub>p (parse_call_args k)"
and never_fails_parse_primary [simp]: "never_fails\<^sub>p (parse_primary k)"
  by (induction k and k and k and k and k and k and k and k and k and k and k 
       rule: parse_expression_parse_or_parse_and_parse_equality_parse_comparison_parse_term_parse_factor_parse_unary_parse_call_parse_call_args_parse_primary.induct)
      simp_all

lemma completes_parse_expression [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_expression k)"
and completes_parse_or [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_or k)"
and completes_parse_and [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_and k)"
and completes_parse_equality [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_equality k)"
and completes_parse_comparison [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_comparison k)"
and completes_parse_term [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_term k)"
and completes_parse_factor [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_factor k)"
and completes_parse_unary [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_unary k)"
and completes_parse_call [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_call k)"
and completes_parse_call_args [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_call_args k)"
and completes_parse_primary [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_primary k)"
proof (induction k and k and k and k and k and k and k and k and k and k and k 
       arbitrary: m and m and m and m and m and m and m and m and m and m and m 
       rule: parse_expression_parse_or_parse_and_parse_equality_parse_comparison_parse_term_parse_factor_parse_unary_parse_call_parse_call_args_parse_primary.induct)
  case (1 k)
  thus ?case by (cases m) simp_all
next
  case (2 k)
  thus ?case by (cases m) simp_all
next
  case (3 k)
  thus ?case by (cases m) simp_all
next
  case (4 k)
  thus ?case by (cases m) simp_all
next
  case (5 k)
  thus ?case by (cases m) simp_all
next
  case (6 k)
  thus ?case by (cases m) simp_all
next
  case (7 k)
  thus ?case by (cases m) simp_all
next
  case (8 k)
  thus ?case by (cases m) simp_all
next
  case (9 k)
  thus ?case by (cases m) simp_all
next
  case (10 k)
  thus ?case by (cases m) simp_all
next
  case (11 k)
  thus ?case by (cases m) simp_all
qed simp_all

lemma valid_parse_print_statement [simp]: "valid\<^sub>p (parse_print_statement k)"
  by (simp add: parse_print_statement_def)

lemma guarded_parse_print_statement [simp]: "guarded\<^sub>p (parse_print_statement k)"
  by (simp add: parse_print_statement_def)

lemma completes_parse_print_statement [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_print_statement k)"
  by (simp add: parse_print_statement_def)

lemma valid_parse_return_statement [simp]: "valid\<^sub>p (parse_return_statement k e)"
  by (simp add: parse_return_statement_def)

lemma guarded_parse_return_statement [simp]: "guarded\<^sub>p (parse_return_statement k e)"
  by (simp add: parse_return_statement_def)

lemma completes_parse_return_statement [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_return_statement k e)"
  by (simp add: parse_return_statement_def)

lemma valid_parse_var_declaration [simp]: "valid\<^sub>p (parse_var_declaration k)"
  by (auto simp add: parse_var_declaration_def)

lemma guarded_parse_var_declaration [simp]: "guarded\<^sub>p (parse_var_declaration k)"
  by (auto simp add: parse_var_declaration_def)

lemma completes_parse_var_declaration [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_var_declaration k)"
  by (auto simp add: parse_var_declaration_def)

lemma valid_parse_parameters [simp]: "valid\<^sub>p parse_parameters"
  by (auto simp add: parse_parameters_def)

lemma guarded_parse_parameters [simp]: "guarded\<^sub>p parse_parameters"
  by (auto simp add: parse_parameters_def)

lemma never_fails_parse_parameters [simp]: "never_fails\<^sub>p parse_parameters"
  by (auto simp add: parse_parameters_def)

lemma completes_parse_parameters [simp]: "completes\<^sub>p k parse_parameters"
  by (auto simp add: parse_parameters_def)

lemma valid_parse_expression_statement [simp]: "valid\<^sub>p (parse_expression_statement k)"
  by (auto simp add: parse_expression_statement_def)

lemma guarded_parse_expression_statement [simp]: "guarded\<^sub>p (parse_expression_statement k)"
  by (auto simp add: parse_expression_statement_def)

lemma never_fails_parse_expression_statement [simp]: "never_fails\<^sub>p (parse_expression_statement k)"
  by (auto simp add: parse_expression_statement_def)

lemma completes_parse_expression_statement [simp]: "m \<le> k \<Longrightarrow> 
    completes\<^sub>p m (parse_expression_statement k)"
  by (auto simp add: parse_expression_statement_def)

lemma valid_parse_for_initializer [simp]: "valid\<^sub>p (parse_for_initializer k)"
  by (auto simp add: parse_for_initializer_def)

lemma guarded_parse_for_initializer [simp]: "guarded\<^sub>p (parse_for_initializer k)"
  by (auto simp add: parse_for_initializer_def)

lemma never_fails_parse_for_initializer [simp]: "never_fails\<^sub>p (parse_for_initializer k)"
  by (auto simp add: parse_for_initializer_def)

lemma completes_parse_for_initializer [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_for_initializer k)"
  by (auto simp add: parse_for_initializer_def)

lemma valid_parse_statement [simp]: "valid\<^sub>p (parse_statement k) \<and> guarded\<^sub>p (parse_statement k)"
and valid_parse_if_statement [simp]: 
  "valid\<^sub>p (parse_if_statement k) \<and> guarded\<^sub>p (parse_if_statement k)"
and valid_parse_while_statement [simp]: 
  "valid\<^sub>p (parse_while_statement k) \<and> guarded\<^sub>p (parse_while_statement k)"
and valid_parse_for_statement [simp]: 
  "valid\<^sub>p (parse_for_statement k) \<and> guarded\<^sub>p (parse_for_statement k)"
and valid_parse_block [simp]: "valid\<^sub>p (parse_block k) \<and> guarded\<^sub>p (parse_block k)"
and valid_parse_block_decls [simp]: "valid\<^sub>p (parse_block_decls k) \<and> guarded\<^sub>p (parse_block_decls k)"
and valid_parse_declaration [simp]: "valid\<^sub>p (parse_declaration k) \<and> guarded\<^sub>p (parse_declaration k)"
and valid_parse_function [simp]: "valid\<^sub>p (parse_function k s) \<and> guarded\<^sub>p (parse_function k s)"
and valid_parse_class_declaration [simp]: 
  "valid\<^sub>p (parse_class_declaration k) \<and> guarded\<^sub>p (parse_class_declaration k)"
and valid_parse_methods [simp]: "valid\<^sub>p (parse_methods k) \<and> guarded\<^sub>p (parse_methods k)"
  by (induction k and k and k and k and k and k and k and k s and k and k
      rule: parse_statement_parse_if_statement_parse_while_statement_parse_for_statement_parse_block_parse_block_decls_parse_declaration_parse_function_parse_class_declaration_parse_methods.induct)
     simp_all

lemma never_fails_parse_statement [simp]: "never_fails\<^sub>p (parse_statement k)"
and never_fails_parse_if_statement [simp]: "never_fails\<^sub>p (parse_if_statement k)"
and never_fails_parse_while_statement [simp]: "never_fails\<^sub>p (parse_while_statement k)"
and never_fails_parse_for_statement [simp]: "never_fails\<^sub>p (parse_for_statement k)"
and never_fails_parse_block [simp]: "never_fails\<^sub>p (parse_block k)"
and never_fails_parse_block_decls [simp]: "never_fails\<^sub>p (parse_block_decls k)"
and never_fails_parse_declaration [simp]: "never_fails\<^sub>p (parse_declaration k)"
and never_fails_parse_function [simp]: "never_fails\<^sub>p (parse_function k s)"
and never_fails_parse_class_declaration [simp]: "never_fails\<^sub>p (parse_class_declaration k)"
and never_fails_parse_methods [simp]: "never_fails\<^sub>p (parse_methods k)"
proof (induction k and k and k and k and k and k and k and k s and k and k
      rule: parse_statement_parse_if_statement_parse_while_statement_parse_for_statement_parse_block_parse_block_decls_parse_declaration_parse_function_parse_class_declaration_parse_methods.induct)
  case (8 k kind)
  hence "\<And>name. never_fails\<^sub>p (eat\<^sub>p LEFT_PAREN (ExpectLParenAfterKind kind) \<bind>
    (\<lambda>_. parse_parameters \<bind> (\<lambda>params. eat\<^sub>p LEFT_BRACE (ExpectRBraceBeforeKind kind) \<bind>
      (\<lambda>_. parse_block k \<bind> (\<lambda>body. pure\<^sub>p (name, Function params body))))))" by simp
  moreover have "never_fails\<^sub>p (eat_id\<^sub>p (ExpectKindName kind))" by simp
  ultimately have "never_fails\<^sub>p (eat_id\<^sub>p (ExpectKindName kind) \<bind> 
    (\<lambda>name. eat\<^sub>p LEFT_PAREN (ExpectLParenAfterKind kind) \<bind> (\<lambda>_. parse_parameters \<bind> 
      (\<lambda>params. eat\<^sub>p LEFT_BRACE (ExpectRBraceBeforeKind kind) \<bind> (\<lambda>_. parse_block k \<bind> 
        (\<lambda>body. pure\<^sub>p (name, Function params body)))))))" 
    using never_fails_bind\<^sub>p by fastforce
  then show ?case by simp
qed simp_all

lemma completes_parse_statement [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_statement k)"
and completes_parse_if_statement [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_if_statement k)"
and completes_parse_while_statement [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_while_statement k)"
and completes_parse_for_statement [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_for_statement k)"
and completes_parse_block [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_block k)"
and completes_parse_block_decls [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_block_decls k)"
and completes_parse_declaration [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_declaration k)"
and completes_parse_function [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_function k s)"
and completes_parse_class_declaration [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_class_declaration k)"
and completes_parse_methods [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_methods k)"
proof (induction k and k and k and k and k and k and k and k s and k and k
       arbitrary: m and m and m and m and m and m and m and m and m and m 
      rule: parse_statement_parse_if_statement_parse_while_statement_parse_for_statement_parse_block_parse_block_decls_parse_declaration_parse_function_parse_class_declaration_parse_methods.induct)
  case (1 k)
  thus ?case by (cases m) simp_all
next
  case (2 k)
  thus ?case by (cases m) simp_all
next
  case (3 k)
  thus ?case by (cases m) simp_all
next
  case (4 k)
  thus ?case by (cases m) simp_all
next
  case (5 k)
  thus ?case by (cases m) simp_all
next
  case (6 k)
  thus ?case by (cases m) simp_all
next
  case (7 k)
  thus ?case by (cases m) simp_all
next
  case (8 k kind)
  thus ?case by (cases m) simp_all
next
  case (9 k)
  thus ?case by (cases m) simp_all
next
  case (10 k)
  thus ?case by (cases m) simp_all
qed simp_all

lemma valid_parse_program [simp]: "valid\<^sub>p (parse_program k) \<and> guarded\<^sub>p (parse_program k)"
  by (induction k) simp_all

lemma never_fails_parse_program [simp]: "never_fails\<^sub>p (parse_program k)"
  by (induction k) simp_all

lemma completes_parse_program [simp]: "m \<le> k \<Longrightarrow> completes\<^sub>p m (parse_program k)"
proof (induction k arbitrary: m)
  case (Suc k)
  thus ?case by (cases m) (simp_all del: parse_declaration.simps)
qed simp_all

text \<open>Thanks to these properties, we can define our full parser, without any extra error cases that 
the reference implementation doesn't have.\<close>

definition parse :: "string \<Rightarrow> prog + string" where
  "parse s \<equiv> (case tokenize s of
      Inl toks \<Rightarrow> (case parse_program (length toks) toks of
        Parsed a ts' \<Rightarrow> Inl (Program a)
      | ParseError l e \<Rightarrow> Inr (parse_error l e)
      | ParseFail \<Rightarrow> undefined
      | ParserOutOfGas \<Rightarrow> undefined)
    | Inr (e, l) \<Rightarrow> Inr (parse_error l e))"

end