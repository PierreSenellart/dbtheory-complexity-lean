import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.RecursivelyEnumerable
import DescriptiveComplexity.Syntax

/-!
# Corollary 5 as a statement about finite structures

An instance (two Boolean CQ≠, `Problem.Instance`) is encoded by its textbook
serialization, a word over the eight-letter alphabet `Tok`, viewed as a finite
structure: the universe is the set of positions of the word, the binary
relation `lt` orders the positions, and one unary predicate per letter marks
the positions carrying that letter.

The serialization (`serialize`) writes the two queries one after the other,
each preceded by `query`; a query is its atoms, each preceded by `atom`, then
its inequalities, each preceded by `ineq`; an atom is the binary name of its
relation symbol followed by its arguments, each preceded by `term`; an
inequality is its two terms separated by `term`; a term is its tag `var` or
`const` followed by its binary name; a name is written with the letters `zero`
and `one`, least significant digit first. Its length lies between
`Problem.size` and three times it.

* `wfSentence` says that the structure is a word: `lt` is a strict linear
  order and every position carries exactly one letter.
* `problem` holds of a word whose letters, read in the order `lt`, parse
  (`parse`) as an instance that is a yes-instance of `Problem.IsYes`.
* `encoding` is the word `serialize I`, on the positions `Fin (serialize I).length`.
* `decoding` reads the letters of a presented word in the order `lt` and
  parses them; a word that does not parse decodes to a fixed no-instance.
-/

namespace Spec

/-- The letters of the serialization of an instance: the separators `query`,
`ineq`, `atom`, `term`, the term tags `var`, `const`, and the binary digits
`zero`, `one`. -/
inductive Tok
  | query | ineq | atom | term | var | const | zero | one
  deriving DecidableEq, Repr

/-- All letters, as an explicit list. -/
def Tok.all : List Tok := [.query, .ineq, .atom, .term, .var, .const, .zero, .one]

theorem Tok.mem_all (t : Tok) : t ∈ Tok.all := by cases t <;> simp [Tok.all]

instance : Fintype Tok := ⟨Tok.all.toFinset, fun t => List.mem_toFinset.mpr (Tok.mem_all t)⟩

/-- The nesting level of a letter. -/
def Tok.level : Tok → ℕ
  | .query => 0
  | .ineq => 1
  | .atom => 2
  | .term => 3
  | _ => 4

/-- Binary digits, least significant first; `0` is written with one digit. -/
def digits (n : ℕ) : List Bool := if n = 0 then [false] else n.bits

/-- The number written by a list of binary digits, least significant first. -/
def ofDigits : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * ofDigits l

/-- The letter of a binary digit. -/
def bitTok (b : Bool) : Tok := if b then .one else .zero

/-- The binary digit of a letter, if it is one. -/
def tokBit : Tok → Option Bool
  | .zero => some false
  | .one => some true
  | _ => none

/-- A name, in binary. -/
def serName (n : ℕ) : List Tok := (digits n).map bitTok

/-- A term: its tag followed by its name. -/
def serTerm : Problem.Term → List Tok
  | .var x => .var :: serName x
  | .const c => .const :: serName c

/-- An atom: the name of its relation, then each argument preceded by `term`. -/
def serAtom (a : Problem.Atom) : List Tok :=
  serName a.rel ++ a.args.flatMap (fun t => .term :: serTerm t)

/-- An inequality: its two terms, separated by `term`. -/
def serIneq (p : Problem.Term × Problem.Term) : List Tok :=
  serTerm p.1 ++ .term :: serTerm p.2

/-- A query: each atom preceded by `atom`, then each inequality preceded by `ineq`. -/
def serCQ (q : Problem.CQ) : List Tok :=
  q.atoms.flatMap (fun a => .atom :: serAtom a) ++ q.ineqs.flatMap (fun p => .ineq :: serIneq p)

/-- An instance: each of the two queries preceded by `query`. -/
def serialize (I : Problem.Instance) : List Tok :=
  [I.small, I.big].flatMap (fun q => .query :: serCQ q)

/-- Reads a name. -/
def parseName (l : List Tok) : Option ℕ :=
  match l with
  | [] => none
  | _ => (l.mapM tokBit).map ofDigits

/-- Reads a term. -/
def parseTerm : List Tok → Option Problem.Term
  | .var :: l => (parseName l).map .var
  | .const :: l => (parseName l).map .const
  | _ => none

/-- Reads an atom. -/
def parseAtom (l : List Tok) : Option Problem.Atom :=
  match l.splitOn .term with
  | r :: as => do
    let rel ← parseName r
    let args ← as.mapM parseTerm
    pure ⟨rel, args⟩
  | [] => none

/-- Reads an inequality. -/
def parseIneq (l : List Tok) : Option (Problem.Term × Problem.Term) :=
  match l.splitOn .term with
  | [a, b] => do
    let s ← parseTerm a
    let t ← parseTerm b
    pure (s, t)
  | _ => none

/-- Reads a query. -/
def parseCQ (l : List Tok) : Option Problem.CQ :=
  match l.splitOn .ineq with
  | x :: ins =>
    match x.splitOn .atom with
    | [] :: ats => do
      let atoms ← ats.mapM parseAtom
      let ineqs ← ins.mapM parseIneq
      pure ⟨atoms, ineqs⟩
    | _ => none
  | [] => none

/-- Reads an instance: `none` on a word that is not a serialization. -/
def parse (l : List Tok) : Option Problem.Instance :=
  match l.splitOn .query with
  | [[], s, b] => do
    let qs ← parseCQ s
    let qb ← parseCQ b
    pure ⟨qs, qb⟩
  | _ => none

/-! ### Reading back a serialization -/

theorem ofDigits_bits (n : ℕ) : ofDigits n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [ofDigits]
    · have hn : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have hne : n / 2 ≠ 0 := by omega
        rw [hn, h, Nat.add_zero, Nat.bit0_bits _ hne, ofDigits, ih _ (by omega)]
        simp
      · rw [hn, h, Nat.bit1_bits, ofDigits, ih _ (by omega)]
        simp
        omega

theorem ofDigits_digits (n : ℕ) : ofDigits (digits n) = n := by
  unfold digits
  split
  · subst_vars; simp [ofDigits]
  · exact ofDigits_bits n

theorem digits_ne_nil (n : ℕ) : digits n ≠ [] := by
  unfold digits
  split
  · simp
  · rw [Ne, ← List.length_eq_zero_iff, Nat.size_eq_bits_len]
    exact (Nat.size_pos.mpr (by omega)).ne'

theorem length_digits (n : ℕ) : (digits n).length = Problem.bits n := by
  unfold digits Problem.bits
  split
  · subst_vars; simp
  · rw [Nat.size_eq_bits_len]
    have := Nat.size_pos.mpr (show 0 < n by omega)
    omega

theorem mapM_map_some {α β : Type} (f : α → β) (g : β → Option α) (l : List α)
    (h : ∀ a ∈ l, g (f a) = some a) : (l.map f).mapM g = some l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.mapM_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    rw [h.1, ih h.2]
    rfl

theorem parseName_serName (n : ℕ) : parseName (serName n) = some n := by
  unfold parseName serName
  have hne : (digits n).map bitTok ≠ [] := by simpa using digits_ne_nil n
  split
  · exact absurd ‹_› hne
  · rw [mapM_map_some bitTok tokBit (digits n) (fun b _ => by cases b <;> rfl)]
    simp [ofDigits_digits]

theorem parseTerm_serTerm (s : Problem.Term) : parseTerm (serTerm s) = some s := by
  cases s <;> simp [serTerm, parseTerm, parseName_serName]

theorem splitOn_append_flatMap (d : Tok) {β : Type} (f : β → List Tok) (x : List Tok)
    (ys : List β) (hx : d ∉ x) (hy : ∀ y ∈ ys, d ∉ f y) :
    (x ++ ys.flatMap (fun y => d :: f y)).splitOn d = x :: ys.map f := by
  induction ys generalizing x with
  | nil => simpa using List.splitOn_eq_singleton hx
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.mem_cons, forall_eq_or_imp] at hy ⊢
    rw [List.cons_append, List.splitOn_append_cons_self_of_not_mem hx, ih (f y) hy.1 hy.2]
    rfl

theorem not_mem_of_level {d : Tok} {k : ℕ} {l : List Tok} (h : ∀ t ∈ l, k ≤ t.level)
    (hd : d.level < k) : d ∉ l := fun hm => absurd (h d hm) (by omega)

theorem level_serName (n : ℕ) : ∀ t ∈ serName n, 4 ≤ t.level := by
  intro t ht
  simp only [serName, List.mem_map] at ht
  obtain ⟨b, -, rfl⟩ := ht
  cases b <;> simp [bitTok, Tok.level]

theorem level_serTerm (s : Problem.Term) : ∀ t ∈ serTerm s, 4 ≤ t.level := by
  cases s <;>
  · intro t ht
    simp only [serTerm, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp [Tok.level]
    · exact level_serName _ t ht

theorem level_serAtom (a : Problem.Atom) : ∀ t ∈ serAtom a, 3 ≤ t.level := by
  intro t ht
  simp only [serAtom, List.mem_append, List.mem_flatMap, List.mem_cons] at ht
  rcases ht with ht | ⟨s, -, rfl | ht⟩
  · have := level_serName _ t ht; omega
  · simp [Tok.level]
  · have := level_serTerm s t ht; omega

theorem level_serIneq (p : Problem.Term × Problem.Term) : ∀ t ∈ serIneq p, 3 ≤ t.level := by
  intro t ht
  simp only [serIneq, List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | ht
  · have := level_serTerm _ t ht; omega
  · simp [Tok.level]
  · have := level_serTerm _ t ht; omega

theorem level_atoms (as : List Problem.Atom) :
    ∀ t ∈ as.flatMap (fun a => .atom :: serAtom a), 2 ≤ t.level := by
  intro t ht
  simp only [List.mem_flatMap, List.mem_cons] at ht
  obtain ⟨a, -, rfl | ht⟩ := ht
  · simp [Tok.level]
  · have := level_serAtom a t ht; omega

theorem level_serCQ (q : Problem.CQ) : ∀ t ∈ serCQ q, 1 ≤ t.level := by
  intro t ht
  simp only [serCQ, List.mem_append] at ht
  rcases ht with ht | ht
  · have := level_atoms _ t ht; omega
  · simp only [List.mem_flatMap, List.mem_cons] at ht
    obtain ⟨p, -, rfl | ht⟩ := ht
    · simp [Tok.level]
    · have := level_serIneq p t ht; omega

theorem parseAtom_serAtom (a : Problem.Atom) : parseAtom (serAtom a) = some a := by
  unfold parseAtom serAtom
  rw [splitOn_append_flatMap .term serTerm _ _
    (not_mem_of_level (level_serName _) (by simp [Tok.level]))
    (fun s _ => not_mem_of_level (level_serTerm s) (by simp [Tok.level]))]
  simp only [parseName_serName, Option.bind_eq_bind, Option.bind_some]
  rw [mapM_map_some serTerm parseTerm a.args (fun s _ => parseTerm_serTerm s)]
  rfl

theorem parseIneq_serIneq (p : Problem.Term × Problem.Term) :
    parseIneq (serIneq p) = some p := by
  have h := splitOn_append_flatMap .term serTerm (serTerm p.1) [p.2]
    (not_mem_of_level (level_serTerm _) (by simp [Tok.level]))
    (fun s _ => not_mem_of_level (level_serTerm s) (by simp [Tok.level]))
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil] at h
  unfold parseIneq serIneq
  rw [h]
  simp [parseTerm_serTerm]

theorem parseCQ_serCQ (q : Problem.CQ) : parseCQ (serCQ q) = some q := by
  unfold parseCQ serCQ
  rw [splitOn_append_flatMap .ineq serIneq _ _
    (not_mem_of_level (level_atoms _) (by simp [Tok.level]))
    (fun p _ => not_mem_of_level (level_serIneq p) (by simp [Tok.level]))]
  have h := splitOn_append_flatMap .atom serAtom [] q.atoms (by simp)
    (fun a _ => not_mem_of_level (level_serAtom a) (by simp [Tok.level]))
  rw [List.nil_append] at h
  simp only [h]
  rw [mapM_map_some serAtom parseAtom q.atoms (fun a _ => parseAtom_serAtom a),
    mapM_map_some serIneq parseIneq q.ineqs (fun p _ => parseIneq_serIneq p)]
  rfl

/-- Parsing is a left inverse of serialization. -/
theorem parse_serialize (I : Problem.Instance) : parse (serialize I) = some I := by
  have h := splitOn_append_flatMap .query serCQ [] [I.small, I.big] (by simp)
    (fun q _ => not_mem_of_level (level_serCQ q) (by simp [Tok.level]))
  rw [List.nil_append] at h
  unfold parse serialize
  rw [h]
  simp [parseCQ_serCQ]

/-! ### Sizes -/

theorem length_serName (n : ℕ) : (serName n).length = Problem.bits n := by
  simp [serName, length_digits]

theorem length_serTerm (s : Problem.Term) : (serTerm s).length = s.size := by
  cases s <;> simp [serTerm, length_serName, Problem.Term.size] <;> omega

theorem bits_pos (n : ℕ) : 1 ≤ Problem.bits n := le_max_left _ _

theorem two_le_size (s : Problem.Term) : 2 ≤ s.size := by
  cases s <;> simp [Problem.Term.size] <;> have := bits_pos ‹ℕ› <;> omega

theorem length_args (l : List Problem.Term) :
    (l.flatMap (fun t => .term :: serTerm t)).length = l.length + (l.map Problem.Term.size).sum
    ∧ 2 * l.length ≤ (l.map Problem.Term.size).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, length_serTerm,
      List.map_cons, List.sum_cons]
    have := two_le_size s
    omega

theorem length_serAtom (a : Problem.Atom) :
    a.size ≤ (serAtom a).length ∧ 1 + (serAtom a).length ≤ 3 * a.size := by
  have h := length_args a.args
  have := bits_pos a.rel
  simp only [serAtom, List.length_append, length_serName, Problem.Atom.size]
  omega

theorem length_serIneq (p : Problem.Term × Problem.Term) :
    (serIneq p).length = 1 + p.1.size + p.2.size := by
  simp [serIneq, length_serTerm]
  omega

theorem length_atoms (as : List Problem.Atom) :
    (as.map Problem.Atom.size).sum ≤ (as.flatMap (fun a => .atom :: serAtom a)).length ∧
    (as.flatMap (fun a => .atom :: serAtom a)).length ≤ 3 * (as.map Problem.Atom.size).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons]
    have := length_serAtom a
    omega

theorem length_ineqs (ps : List (Problem.Term × Problem.Term)) :
    (ps.map (fun p => 1 + p.1.size + p.2.size)).sum ≤
      (ps.flatMap (fun p => .ineq :: serIneq p)).length ∧
    (ps.flatMap (fun p => .ineq :: serIneq p)).length ≤
      2 * (ps.map (fun p => 1 + p.1.size + p.2.size)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons, length_serIneq]
    omega

theorem length_serCQ (q : Problem.CQ) :
    q.size ≤ (serCQ q).length + 1 ∧ (serCQ q).length + 1 ≤ 3 * q.size := by
  have h1 := length_atoms q.atoms
  have h2 := length_ineqs q.ineqs
  simp only [serCQ, List.length_append, Problem.CQ.size]
  omega

theorem length_serialize (I : Problem.Instance) :
    Problem.size I ≤ (serialize I).length ∧ (serialize I).length ≤ 3 * Problem.size I := by
  have h1 := length_serCQ I.small
  have h2 := length_serCQ I.big
  simp only [serialize, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_cons, List.length_nil, Problem.size]
  omega

/-! ### The vocabulary of words -/

/-- The relation symbols: a binary order `lt` on the positions, and one unary
predicate per letter. -/
inductive Rel : ℕ → Type
  | lt : Rel 2
  | letter : Tok → Rel 1
  deriving DecidableEq

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of words over `Tok`: the universe is the set of positions. -/
def L : Language := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol. -/
abbrev ltSym : L.Relations 2 := Rel.lt

/-- The symbol of a letter. -/
abbrev letterSym (t : Tok) : L.Relations 1 := Rel.letter t

section Predicates

variable {A : Type} [L.Structure A]

/-- Position `x` comes before position `y`. -/
def Before (x y : A) : Prop := RelMap ltSym ![x, y]

/-- Position `x` carries the letter `t`. -/
def Carries (x : A) (t : Tok) : Prop := RelMap (letterSym t) ![x]

end Predicates

/-- A structure is a word: `lt` is a strict linear order, and every position
carries exactly one letter. -/
def IsWord (A : Type) [L.Structure A] : Prop :=
  (∀ x : A, ¬Before x x) ∧ (∀ x y z : A, Before x y → Before y z → Before x z) ∧
    (∀ x y : A, x = y ∨ Before x y ∨ Before y x) ∧ (∀ x : A, ∃ t, Carries x t) ∧
    ∀ (x : A) (t t' : Tok), Carries x t → Carries x t' → t = t'

/-- The well-formedness sentence: the structure is a word. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, ¬ ltSym(x, x)) ∧ (∀ x y z, ltSym(x, y) ∧ ltSym(y, z) → ltSym(x, z)) ∧
    (∀ x y, x ≐ y ∨ ltSym(x, y) ∨ ltSym(y, x)) ∧ (∀ x, ⋁ t : Tok, (letterSym t)(x)) ∧
    (∀ x, ⋀ p : {p : Tok × Tok // p.1 ≠ p.2},
      ¬ ((letterSym p.1.1)(x) ∧ (letterSym p.1.2)(x)))

/-- Well-formed structures: the words. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ IsWord A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Formula.realize_iSup, Formula.realize_iInf,
    Term.realize_var, Sum.elim_inr, IsWord, Before, Carries]
  refine and_congr ⟨fun h x => h ![x], fun h i => h (i 0)⟩ (and_congr
    ⟨fun h x y z hxy hyz => h ![x, y, z] ⟨hxy, hyz⟩, fun h i hi => h _ _ _ hi.1 hi.2⟩
    (and_congr ⟨fun h x y => h ![x, y], fun h i => h _ _⟩
    (and_congr ⟨fun h x => h ![x], fun h i => h _⟩
    ⟨fun h x t t' ht ht' => by_contra fun hne => h ![x] ⟨(t, t'), hne⟩ ⟨ht, ht'⟩,
      fun h i b hb => b.2 (h _ _ _ hb.1 hb.2)⟩)))

/-! ### The problem on words -/

/-- `o` numbers the positions of `A` in the order `lt`, and `w` gives the
letter at each number: the word `A` is `w`, read along `o`. -/
def Spells {A : Type} [L.Structure A] {n : ℕ} (o : A ≃ Fin n) (w : Fin n → Tok) : Prop :=
  (∀ x y : A, Before x y ↔ o x < o y) ∧ ∀ (x : A) (t : Tok), Carries x t ↔ w (o x) = t

/-- The yes-instances: words that read as a yes-instance of the concrete problem. -/
def Accepts (A : Type) [L.Structure A] : Prop :=
  ∃ (n : ℕ) (o : A ≃ Fin n) (w : Fin n → Tok), Spells o w ∧
    ∃ I, parse (List.ofFn w) = some I ∧ Problem.IsYes I

theorem accepts_of_equiv {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    Accepts A → Accepts B := by
  rintro ⟨n, o, w, ⟨hlt, htok⟩, I, hI⟩
  refine ⟨n, e.toEquiv.symm.trans o, w, ⟨fun x y => ?_, fun x t => ?_⟩, I, hI⟩
  · obtain ⟨a, rfl⟩ := e.toEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toEquiv.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [← hlt]
    exact (relMap_equiv₂ e ltSym a b).symm
  · obtain ⟨a, rfl⟩ := e.toEquiv.surjective x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [← htok]
    exact (relMap_equiv₁ e (letterSym t) a).symm

/-- The problem: the structure is a word that reads, through `parse`, as a
yes-instance of the concrete problem. -/
def problem : DecisionProblem L where
  Holds A _ := Accepts A
  iso_invariant e := ⟨accepts_of_equiv e, accepts_of_equiv e.symm⟩

/-! ### Decoding -/

section Decoder

variable (S : FinPresentation L)

/-- The number of positions before position `x`. -/
def rank (x : Fin S.card) : ℕ :=
  (Finset.univ.filter fun y => S.relBool ltSym ![y, x] = true).card

/-- The position with `j` positions before it. -/
def posOf (j : Fin S.card) : Option (Fin S.card) :=
  (List.finRange S.card).find? fun x => rank S x == j.val

/-- The first letter carried by position `x`. -/
def tokOf (x : Fin S.card) : Option Tok :=
  Tok.all.find? fun t => S.relBool (letterSym t) ![x]

/-- The `j`-th letter of the word (`query` if there is none). -/
def wordOf (j : Fin S.card) : Tok :=
  ((posOf S j).bind (tokOf S)).getD .query

/-- The presented structure is a word, stated on the relation table. -/
def IsWordPres : Prop :=
  (∀ x : Fin S.card, ¬S.relBool ltSym ![x, x] = true) ∧
    (∀ x y z : Fin S.card, S.relBool ltSym ![x, y] = true → S.relBool ltSym ![y, z] = true →
      S.relBool ltSym ![x, z] = true) ∧
    (∀ x y : Fin S.card, x = y ∨ S.relBool ltSym ![x, y] = true ∨
      S.relBool ltSym ![y, x] = true) ∧
    (∀ x : Fin S.card, ∃ t, S.relBool (letterSym t) ![x] = true) ∧
    ∀ (x : Fin S.card) (t t' : Tok), S.relBool (letterSym t) ![x] = true →
      S.relBool (letterSym t') ![x] = true → t = t'

instance : Decidable (IsWordPres S) := by unfold IsWordPres; infer_instance

theorem isWordPres_iff : IsWordPres S ↔ IsWord (Fin S.card) := Iff.rfl

/-- A fixed no-instance: its small query has two inequalities. -/
def noInstance : Problem.Instance :=
  ⟨⟨[], [(.var 0, .var 0), (.var 0, .var 0)]⟩, ⟨[], []⟩⟩

theorem not_isYes_noInstance : ¬Problem.IsYes noInstance := by
  simp [Problem.IsYes, noInstance]

/-- The decoder: on a word, read the word and parse it (a word that does not
parse decodes to `noInstance`); `none` on a structure that is not a word. -/
def decode : Option Problem.Instance :=
  if IsWordPres S then some ((parse (List.ofFn (wordOf S))).getD noInstance) else none

theorem find?_eq_some_of_unique {α : Type} (l : List α) (p : α → Bool) (x : α) (hx : x ∈ l)
    (hp : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) : l.find? p = some x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases ha : p a = true
    · rw [List.find?_cons_of_pos ha, hu a (by simp) ha]
    · rw [List.find?_cons_of_neg ha]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hp ha
      · exact ih hx fun y hy => hu y (by simp [hy])

theorem rank_eq_of_spells {n : ℕ} (o : Fin S.card ≃ Fin n) (w : Fin n → Tok) (h : Spells o w)
    (x : Fin S.card) : rank S x = o x := by
  unfold rank
  rw [Finset.card_equiv o (t := Finset.Iio (o x)) (fun y => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact h.1 y x)]
  exact Fin.card_Iio _

theorem wordOf_eq_of_spells (o : Fin S.card ≃ Fin S.card) (w : Fin S.card → Tok)
    (h : Spells o w) : wordOf S = w := by
  funext j
  have hpos : posOf S j = some (o.symm j) := by
    refine find?_eq_some_of_unique _ _ _ (List.mem_finRange _) ?_ ?_
    · simp [rank_eq_of_spells S o w h]
    · intro y _ hy
      rw [beq_iff_eq, rank_eq_of_spells S o w h, Fin.val_inj] at hy
      rw [← hy, Equiv.symm_apply_apply]
  have htok : tokOf S (o.symm j) = some (w j) := by
    refine find?_eq_some_of_unique _ _ _ (Tok.mem_all _) ?_ ?_
    · have := (h.2 (o.symm j) (w j)).mpr (by rw [Equiv.apply_symm_apply])
      exact this
    · intro t _ ht
      have := (h.2 (o.symm j) t).mp ht
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
  simp [wordOf, hpos, htok]

section Word

variable {S} (hw : IsWord (Fin S.card))
include hw

theorem rank_lt_rank {x y : Fin S.card} (hxy : Before x y) : rank S x < rank S y := by
  unfold rank
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hw.2.1 z x y hz hxy
  · have : x ∈ Finset.univ.filter fun z => S.relBool ltSym ![z, y] = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxy
    rw [← he] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hw.1 x this

theorem rank_lt_card (x : Fin S.card) : rank S x < S.card := by
  unfold rank
  calc _ < (Finset.univ : Finset (Fin S.card)).card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun he => ?_⟩
        have : x ∈ Finset.univ.filter fun z => S.relBool ltSym ![z, x] = true := by
          rw [he]; exact Finset.mem_univ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact hw.1 x this
    _ = S.card := by simp

theorem before_iff_rank (x y : Fin S.card) : Before x y ↔ rank S x < rank S y := by
  refine ⟨rank_lt_rank hw, fun h => ?_⟩
  rcases hw.2.2.1 x y with rfl | hxy | hyx
  · omega
  · exact hxy
  · have := rank_lt_rank hw hyx; omega

theorem rank_injective : Function.Injective (fun x : Fin S.card => rank S x) := by
  intro x y h
  simp only at h
  rcases hw.2.2.1 x y with rfl | hxy | hyx
  · rfl
  · have := rank_lt_rank hw hxy; omega
  · have := rank_lt_rank hw hyx; omega

/-- The numbering of the positions of a word in the order `lt`. -/
noncomputable def order : Fin S.card ≃ Fin S.card :=
  Equiv.ofBijective (fun x => ⟨rank S x, rank_lt_card hw x⟩)
    (Finite.injective_iff_bijective.mp fun x y h =>
      rank_injective hw (by simpa using congrArg Fin.val h))

theorem spells_order : Spells (order hw) (wordOf S) := by
  refine ⟨fun x y => ?_, fun x t => ?_⟩
  · rw [before_iff_rank hw]
    simp [order, Fin.lt_def]
  · have hpos : posOf S (order hw x) = some x := by
      refine find?_eq_some_of_unique _ _ _ (List.mem_finRange _) (by simp [order]) ?_
      intro y _ hy
      simp only [order, Equiv.ofBijective_apply, beq_iff_eq] at hy
      exact rank_injective hw hy
    obtain ⟨t₀, ht₀⟩ := hw.2.2.2.1 x
    have htok : tokOf S x = some t₀ :=
      find?_eq_some_of_unique _ _ _ (Tok.mem_all _) ht₀
        fun t _ ht => hw.2.2.2.2 x t t₀ ht ht₀
    simp only [wordOf, hpos, Option.bind_some, htok, Option.getD_some]
    exact ⟨fun ht => hw.2.2.2.2 x t₀ t ht₀ ht, fun h => h ▸ ht₀⟩

theorem accepts_iff :
    Accepts (Fin S.card) ↔ ∃ I, parse (List.ofFn (wordOf S)) = some I ∧ Problem.IsYes I := by
  constructor
  · rintro ⟨n, o, w, hs, hI⟩
    obtain rfl : S.card = n := by simpa using Fintype.card_congr o
    rwa [wordOf_eq_of_spells S o w hs]
  · intro hI
    exact ⟨S.card, order hw, wordOf S, spells_order hw, hI⟩

end Word

theorem decode_sound (I : Problem.Instance) (hI : I ∈ decode S) :
    Problem.IsYes I ↔ problem (Fin S.card) := by
  unfold decode at hI
  split at hI
  · next hw =>
    change Problem.IsYes I ↔ Accepts (Fin S.card)
    rw [accepts_iff hw]
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    cases hp : parse (List.ofFn (wordOf S)) with
    | none =>
      simp only [Option.getD_none]
      exact iff_of_false not_isYes_noInstance (by simp)
    | some J => simp
  · simp at hI

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have hw : IsWordPres S := (realize_wfSentence (Fin S.card)).mp hW
  simp [decode, hw]

end Decoder

/-- The decoding of words into concrete instances. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

/-! ### The encoding -/

/-- The relations of the serialization of an instance, on its positions. -/
def encRel (I : Problem.Instance) {n : ℕ} (R : L.Relations n) :
    (Fin n → Fin (serialize I).length) → Bool :=
  match n, R with
  | _, .lt => fun x => decide (x 0 < x 1)
  | _, .letter t => fun x => (serialize I)[x 0] == t

/-- The encoding of an instance: the word `serialize I`, its positions ordered
by `lt` and labelled by their letters. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ I := Fin (serialize I).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I := encRel I
  card_le := Encoding.linear_bound (c := 3) fun I => by
    have := (length_serialize I).2
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    have := (length_serialize I).1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-- The presentation of the serialization of an instance. -/
def encPres (I : Problem.Instance) : FinPresentation L :=
  ⟨(serialize I).length, encRel I⟩

theorem before_encPres (I : Problem.Instance) (x y : Fin (encPres I).card) :
    Before x y ↔ (x : ℕ) < y := by
  change decide (x < y) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

theorem carries_encPres (I : Problem.Instance) (x : Fin (encPres I).card) (t : Tok) :
    Carries x t ↔ (serialize I)[(x : ℕ)]'x.isLt = t := by
  change ((serialize I)[(x : ℕ)]'x.isLt == t) = true ↔ _
  rw [beq_iff_eq]

theorem isWord_encPres (I : Problem.Instance) : IsWord (Fin (encPres I).card) := by
  refine ⟨fun x => ?_, fun x y z => ?_, fun x y => ?_, fun x => ?_, fun x t t' => ?_⟩
  all_goals simp only [before_encPres, carries_encPres]
  · exact lt_irrefl _
  · exact lt_trans
  · rcases lt_trichotomy (x : ℕ) y with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inr h)
  · exact ⟨_, rfl⟩
  · rintro rfl rfl; rfl

theorem spells_encPres (I : Problem.Instance) :
    Spells (Equiv.refl (Fin (encPres I).card)) (fun j => (serialize I)[(j : ℕ)]'j.isLt) := by
  refine ⟨fun x y => ?_, fun x t => ?_⟩
  · rw [before_encPres]; rfl
  · rw [carries_encPres]; rfl

theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro I
  have hw := isWord_encPres I
  have hword := wordOf_eq_of_spells _ _ _ (spells_encPres I)
  have hofFn : List.ofFn (wordOf (encPres I)) = serialize I := by
    rw [hword]
    exact List.ofFn_getElem
  change Problem.IsYes I ↔
    (Fin (encPres I).card ⊨ wfSentence) ∧ Accepts (Fin (encPres I).card)
  rw [realize_wfSentence, accepts_iff hw, hofFn, parse_serialize]
  simp [hw]

end Spec

/-- Corollary 5: bag containment of Boolean CQ≠ with at most one inequality
each is co-RE-hard (on well-formed encodings). -/
def MainStatement : Prop := DescriptiveComplexity.coRE.Hard (Spec.wellFormed ⊓ Spec.problem)
