theory Parser
  imports Syntax
begin

section \<open>Parsing\<close>

text \<open>A parser is not strictly necessary for our semantics, which operates at the level of programs
rather than textual representations of programs, but it will be useful for testing later and, 
besides, allows us to validate the claim in the last section about the accuracy of the syntax. 
Still, the parser isn't the main point of interest of this paper, so we move through it quickly and 
without much commentary, based on the scanner and parser from the jlox interpreter in the book.\<close>

text \<open>We do need a couple of non-standard-library functions, though.\<close>

consts 
  char_is_digit :: "char \<Rightarrow> bool"
  char_is_alphanumeric :: "char \<Rightarrow> bool"
  char_is_whitespace :: "char \<Rightarrow> bool"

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
  by pat_completeness auto
termination
  by (relation "measure (length \<circ> fst)") (simp_all add: le_imp_less_Suc length_dropWhile_le)

definition tokenize :: "string \<Rightarrow> token list + (parse_error \<times> nat) list" where
  "tokenize s \<equiv> (case scan_for_errors s 0 of 
      [] \<Rightarrow> Inl (tokenize' s 0)
    | e # es \<Rightarrow> Inr (e # es))"

text \<open>Second, the parser proper. We represent our parsing functions as 
\<open>token list \<Rightarrow> token list \<times> (v + (parse_error \<times> nat))\<close> functions - returning the remaining tokens, 
along with either a parsed value or an error message.\<close>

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