theory Memory
  imports Resolver
begin

section \<open>Memory\<close>

text \<open>We need one significant abstraction before we can define the Lox semantics proper. Lox is an 
imperative language, with variables that can change their value over the course of execution, and 
objects passed and assigned with by-reference semantics. Thus, when we finally build our semantics 
for Lox, we will need not just an environment mapping names to values, like a purely-functional 
language might have, but two separate parts: an environment mapping names to addresses, and a 
memory, a map from addresses to values with some fairly sophisticated behaviours attached. The 
environment can (and will) be represented just by a simple function; the memory needs a proper 
definition, which we now provide.\<close>

text \<open>Addresses are just \<open>nat\<close>s. A memory consists of a heap marker, showing the point above which 
new addresses can be allocated, and a map from addresses to data values or pointers. Similar to the 
implementation-level use of pointers in Java or Python - or Lox - the user of the memory does not 
need to be aware of the existence of the latter. Our memory lookup operation will automatically 
follow the pointers down to the root value. But they _will_ be necessary for implementing the 
behaviour of Lox object instances, which have a persistent, by-reference, identity.\<close>

text \<open>Incidentally, we'll introduce our notation here: following the traditional notation 
for denotational semantics, memories are represented by \<sigma>, addresses by \<alpha>, environments by \<rho>, and 
errors by \<epsilon>. Outputs, values, and evaluation states have not been defined yet, but they will be 
represented by \<omega>, \<nu>, and \<Sigma> respectively.\<close>

datatype addr = Addr nat

type_synonym env = "string \<rightharpoonup> addr"

datatype 'v memory = Mem nat "addr \<Rightarrow> 'v + addr"

definition empty_mem :: "'v memory" where
  "empty_mem \<equiv> Mem 0 (\<lambda>x. undefined)"

text \<open>We provide the three basic memory operations: allocate a new value into the memory, returning 
the allocated address and an updated memory; update the value associated with a particular address 
and again return the altered memory; and lookup the value at an address. The first two are quite 
simple.\<close>

primrec alloc :: "'v memory \<Rightarrow> 'v \<Rightarrow> addr \<times> 'v memory" where
  "alloc (Mem hm mem) \<nu> = (Addr hm, Mem (Suc hm) (mem(Addr hm := Inl \<nu>)))"

primrec update :: "'v memory \<Rightarrow> addr \<Rightarrow> 'v \<Rightarrow> 'v memory" where
  "update (Mem hm mem) \<alpha> \<nu> = Mem hm (mem(\<alpha> := Inl \<nu>))"

text \<open>The existence of pointers makes \<open>lookup\<close> nontrivial. We must chase the pointers down to the 
root value; but in general this process may not ever ever end. (Consider the memory 
\<open>Mem 2 [0 \<mapsto> Inr (Addr 1), 1 \<mapsto> Inr (Addr 0)]\<close>, for instance.) Rather, we must make sure that we 
have constructed our memories so that the process terminates automatically. Fortunately, since the 
Lox language provides no way for a program to manipulate the underlying pointers directly, we can 
arrange so that no pointer _ever_ points to another pointer, giving us a fairly trivial proof of 
termination.\<close>

primrec lookup :: "'v memory \<Rightarrow> addr \<Rightarrow> 'v" where
  "lookup (Mem hm mem) \<alpha> = (case mem \<alpha> of
      Inl \<nu> \<Rightarrow> \<nu>
    | Inr \<alpha>' \<Rightarrow> projl (mem \<alpha>'))"

text \<open>This does impose a new obligation on us, though: we must now ensure that memory-validity is 
preserved by all operations. (We also take the opportunity to ensure that no pointer ever points 
out of allocated memory.)\<close>

primrec valid_pointer' :: "nat \<Rightarrow> addr \<Rightarrow> bool" where
  "valid_pointer' hm (Addr a) = (a < hm)"

primrec valid_pointer :: "'v memory \<Rightarrow> addr \<Rightarrow> bool" where
  "valid_pointer (Mem hm mem) \<alpha> = valid_pointer' hm \<alpha>"

primrec valid_memory :: "'v memory \<Rightarrow> bool" where
  "valid_memory (Mem hm mem) = (\<forall>\<alpha>. valid_pointer' hm \<alpha> \<longrightarrow> (case mem \<alpha> of
      Inl \<nu> \<Rightarrow> True
    | Inr \<alpha>' \<Rightarrow> valid_pointer' hm \<alpha>' \<and> isl (mem \<alpha>')))"

lemma valid_pointer'_empty [simp]: "valid_pointer' 0 \<alpha> = False"
  by (induction \<alpha>) simp_all

lemma valid_pointer'_alloc [simp]: "valid_pointer' (Suc hm) \<alpha> = (\<alpha> = Addr hm \<or> valid_pointer' hm \<alpha>)"
  by (induction \<alpha>) auto

lemma empty_mem_valid [simp]: "valid_memory empty_mem"
  by (simp add: empty_mem_def)

lemma pointer_to_extended_memory [simp]: "valid_pointer' hm \<alpha> \<Longrightarrow> valid_pointer' (Suc hm) \<alpha>"
  by (induction \<alpha>) simp_all

lemma alloc_valid [simp]: "alloc \<sigma> \<nu> = (\<alpha>, \<sigma>') \<Longrightarrow> valid_memory \<sigma> \<Longrightarrow> valid_memory \<sigma>'"
  by (induction \<sigma>) (auto split: sum.splits)

lemma alloc_valid_pointer [simp]: "alloc \<sigma> \<nu> = (\<alpha>, \<sigma>') \<Longrightarrow> valid_pointer \<sigma>' \<alpha>"
  by (induction \<sigma>) (auto split: sum.splits)

lemma update_valid [simp]: "valid_memory \<sigma> \<Longrightarrow> valid_memory (update \<sigma> \<alpha> \<nu>)"
  by (induction \<sigma>) (simp_all split: sum.splits addr.splits)

text \<open>We're not quite done: we need a variant of \<open>alloc\<close> that allows you to store its own location 
in a value. This will enable us to define pointer-equality later.\<close>

primrec alloc_own_addr :: "'v memory \<Rightarrow> (addr \<Rightarrow> 'v) \<Rightarrow> addr \<times> 'v memory" where
  "alloc_own_addr (Mem hm mem) f = (Addr hm, Mem (Suc hm) (mem(Addr hm := Inl (f (Addr hm)))))"

lemma alloc_own_addr_valid [simp]: "alloc_own_addr \<sigma> f = (\<alpha>, \<sigma>') \<Longrightarrow> valid_memory \<sigma> \<Longrightarrow> 
    valid_memory \<sigma>'"
  by (induction \<sigma>) (auto split: sum.splits)

lemma alloc_own_addr_valid_pointer [simp]: "alloc_own_addr \<sigma> f = (\<alpha>, \<sigma>') \<Longrightarrow> valid_pointer \<sigma>' \<alpha>"
  by (induction \<sigma>) (auto split: sum.splits)

text \<open>The memory is also the reasonable place to define our calling conventions. We can make another 
simplification here: since the only things we pass by value are immutable (even classes can't be 
changed once declared), we can just pass _everything_ by reference without changing the behaviour of
the program. So we just need a \<open>copy\<close> method that, given an address, returns a new pointer to the 
underlying value.\<close>

primrec copy :: "'v memory \<Rightarrow> addr \<Rightarrow> addr \<times> 'v memory" where
  "copy (Mem hm mem) \<alpha> = (Addr hm, Mem (Suc hm) (mem(Addr hm := Inr (case mem \<alpha> of
      Inl \<nu> \<Rightarrow> \<alpha>
    | Inr \<alpha>' \<Rightarrow> \<alpha>'))))"

text \<open>And now we prove the validity-preservation properties for copy.\<close>

lemma copy_valid [simp]: "copy \<sigma> \<alpha> = (\<alpha>', \<sigma>') \<Longrightarrow> valid_memory \<sigma> \<Longrightarrow> valid_pointer \<sigma> \<alpha> \<Longrightarrow> 
  valid_memory \<sigma>'"
proof (induction \<sigma>)
  case (Mem hm mem)
  moreover hence "\<sigma>' = Mem (Suc hm) (mem(Addr hm := Inr (case mem \<alpha> of Inl \<nu> \<Rightarrow> \<alpha> | Inr \<alpha>' \<Rightarrow> \<alpha>')))" 
    by (simp split: sum.splits)
  ultimately show ?case by (auto split: sum.splits)
qed

lemma copy_valid_pointer [simp]: "copy \<sigma> \<alpha> = (\<alpha>', \<sigma>') \<Longrightarrow> valid_memory \<sigma> \<Longrightarrow> valid_pointer \<sigma>' \<alpha>'"
  by (induction \<sigma>) (auto split: sum.splits)

end