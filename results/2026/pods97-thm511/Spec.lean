import Problem
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Class
import DescriptiveComplexity.Syntax

/-!
# #ADORNMENTS on finite structures

An instance `(Π, q)` of #ADORNMENTS is written as a word over a six-letter alphabet, and the
word is presented as a finite structure: the universe is the set of positions, `lt` is the
order of the positions, and one unary relation per letter marks the positions carrying it.

Writing `bin(n)` for the binary representation of `n` (most significant digit first, no
leading zeros, letters `zero` and `one`):
* the word of `(Π, q)` is `bin(q)` followed by the words of the rules of `Π`, in order;
* the word of a rule `h ← b₁, …, bₘ` is `rule` followed by the words of `h, b₁, …, bₘ`;
* the word of an atom `p(t₁, …, tₐ)` is `atom bin(p)` followed by the words of `t₁, …, tₐ`;
* the word of a term is `var bin(v)` or `const bin(c)`.

The word has exactly `Problem.size (Π, q)` letters (`length_word`).

* `wfSentence` is the first-order condition on such structures: `lt` is a strict linear
  order, every position carries one letter, and the word satisfies local conditions of the
  grammar above (`WF`).
* `problem` reads the word off a structure (`wordAbs`, through the ranks of its elements in
  `lt`), reads an instance off the word (`parse`), and returns its count.
* `encoding` is the encoding by words, and `decoding` reads the word off a presented
  structure (`wordOf`) after checking `WF`.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## The alphabet and the vocabulary -/

/-- The letters of the words encoding instances: four markers (`rule`, `atom`, `var`,
`const`) and two binary digits (`zero`, `one`). -/
inductive Letter where
  | rule
  | atom
  | var
  | const
  | zero
  | one
  deriving DecidableEq, Repr

instance : Fintype Letter :=
  ⟨{.rule, .atom, .var, .const, .zero, .one}, fun x => by cases x <;> decide⟩

/-- The relation symbols: the order `lt` of the positions, and one unary symbol per letter. -/
inductive Rel : ℕ → Type where
  | lt : Rel 2
  | letter (ℓ : Letter) : Rel 1

/-- The relational vocabulary of encoded instances. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : L.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The order symbol. -/
abbrev ltSym : L.Relations 2 := Rel.lt

/-- The symbol of a letter. -/
abbrev letterSym (ℓ : Letter) : L.Relations 1 := Rel.letter ℓ

/-! ## Words of instances -/

/-- The binary representation of a number, most significant digit first, without leading
zeros (`0` is written `[false]`); its length is `Problem.bitLength n`. -/
def toBits (n : ℕ) : List Bool :=
  if n < 2 then [n == 1] else toBits (n / 2) ++ [n % 2 == 1]
termination_by n
decreasing_by omega

/-- The number written by a list of binary digits, most significant digit first. -/
def ofBits (l : List Bool) : ℕ :=
  l.foldl (fun acc b => 2 * acc + b.toNat) 0

/-- The letter of a binary digit. -/
def bitLetter (b : Bool) : Letter :=
  if b then .one else .zero

/-- A number written in binary with the letters `zero` and `one`. -/
def numWord (n : ℕ) : List Letter :=
  (toBits n).map bitLetter

/-- The word of a term: the marker `var` or `const`, then its index in binary. -/
def termWord : Problem.Term → List Letter
  | .var v => .var :: numWord v
  | .const c => .const :: numWord c

/-- The word of an atom: the marker `atom`, its predicate symbol in binary, then the words
of its terms. -/
def atomWord (a : Problem.Atom) : List Letter :=
  .atom :: (numWord a.pred ++ a.args.flatMap termWord)

/-- The word of a rule: the marker `rule`, then the words of its head and of its body
atoms. -/
def ruleWord (R : Problem.Rule) : List Letter :=
  .rule :: (atomWord R.head ++ R.body.flatMap atomWord)

/-- The word of an instance: the predicate `q` in binary, then the words of the rules of the
program, in order. -/
def word (I : Problem.Instance) : List Letter :=
  numWord I.query ++ I.program.flatMap ruleWord

/-! ## Reading a word back -/

/-- The state of the right-to-left reading of a word: the digits read since the last
marker, then the terms, atoms and rules completed so far. -/
structure PState where
  /-- Binary digits not yet attached to a marker. -/
  bits : List Bool
  /-- Terms not yet attached to an atom. -/
  terms : List Problem.Term
  /-- Atoms not yet attached to a rule. -/
  atoms : List Problem.Atom
  /-- Completed rules. -/
  rules : List Problem.Rule

/-- The rule whose head is the first atom of the list and whose body is the rest (the
empty list, which no well-formed word produces, gives the rule `0() ←`). -/
def mkRule : List Problem.Atom → Problem.Rule
  | [] => ⟨⟨0, []⟩, []⟩
  | h :: b => ⟨h, b⟩

/-- Reading one letter, from right to left. -/
def step : Letter → PState → PState
  | .zero, s => { s with bits := false :: s.bits }
  | .one, s => { s with bits := true :: s.bits }
  | .var, s => { s with bits := [], terms := .var (ofBits s.bits) :: s.terms }
  | .const, s => { s with bits := [], terms := .const (ofBits s.bits) :: s.terms }
  | .atom, s => { s with bits := [], terms := [], atoms := ⟨ofBits s.bits, s.terms⟩ :: s.atoms }
  | .rule, s => ⟨[], [], [], mkRule s.atoms :: s.rules⟩

/-- The instance read from a word: the rules, and the number written by the leading
digits. Every word is read as some instance; on the words of instances, this inverts
`word`. -/
def parse (w : List Letter) : Problem.Instance :=
  let s := w.foldr step ⟨[], [], [], []⟩
  ⟨s.rules, ofBits s.bits⟩

/-! ## Binary digits -/

theorem ofBits_append_single (l : List Bool) (b : Bool) :
    ofBits (l ++ [b]) = 2 * ofBits l + b.toNat := by
  simp [ofBits, List.foldl_append]

theorem ofBits_toBits (n : ℕ) : ofBits (toBits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [toBits]
    split
    · interval_cases n <;> rfl
    · rw [ofBits_append_single, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

theorem length_toBits (n : ℕ) : (toBits n).length = Problem.bitLength n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [toBits, Problem.bitLength, Nat.log2_def]
    by_cases h : n < 2
    · simp only [h, ↓reduceIte, show ¬ 2 ≤ n by omega]
      rfl
    · simp only [h, ↓reduceIte, show 2 ≤ n by omega, List.length_append,
        ih (n / 2) (by omega), Problem.bitLength]
      rfl

theorem toBits_pos (n : ℕ) (hn : 0 < n) : ∃ l, toBits n = true :: l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [toBits]
    split
    · exact ⟨[], by interval_cases n; rfl⟩
    · obtain ⟨l, hl⟩ := ih (n / 2) (by omega) (by omega)
      exact ⟨l ++ [n % 2 == 1], by rw [hl]; rfl⟩

theorem toBits_zero : toBits 0 = [false] := by
  rw [toBits]
  rfl

/-! ## Length of the word of an instance -/

theorem length_numWord (n : ℕ) : (numWord n).length = Problem.bitLength n := by
  rw [numWord, List.length_map, length_toBits]

theorem length_termWord (t : Problem.Term) : (termWord t).length = t.size := by
  cases t <;> simp [termWord, Problem.Term.size, length_numWord] <;> omega

theorem length_atomWord (a : Problem.Atom) : (atomWord a).length = a.size := by
  simp only [atomWord, List.length_cons, List.length_append, length_numWord,
    List.length_flatMap, Problem.Atom.size]
  rw [List.map_congr_left (fun t _ => length_termWord t)]
  omega

theorem length_ruleWord (R : Problem.Rule) : (ruleWord R).length = R.size := by
  simp only [ruleWord, List.length_cons, List.length_append, length_atomWord,
    List.length_flatMap, Problem.Rule.size]
  change _ = 1 + R.head.size + (List.map (fun a => a.size) R.body).sum
  omega

theorem length_word (I : Problem.Instance) : (word I).length = Problem.size I := by
  simp only [word, List.length_append, length_numWord, List.length_flatMap, Problem.size]
  rw [List.map_congr_left (fun t _ => length_ruleWord t)]
  omega

/-! ## Reading back the word of an instance -/

theorem foldr_bits (l : List Bool) (s : PState) :
    (l.map bitLetter).foldr step s = { s with bits := l ++ s.bits } := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    cases b <;> rfl

theorem foldr_termWord (t : Problem.Term) (ts as rs) :
    (termWord t).foldr step ⟨[], ts, as, rs⟩ = ⟨[], t :: ts, as, rs⟩ := by
  cases t <;>
    simp [termWord, numWord, foldr_bits, step, ofBits_toBits]

theorem foldr_terms (l : List Problem.Term) (ts as rs) :
    (l.flatMap termWord).foldr step ⟨[], ts, as, rs⟩ = ⟨[], l ++ ts, as, rs⟩ := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.flatMap_cons, List.foldr_append, ih, foldr_termWord]; rfl

theorem foldr_atomWord (a : Problem.Atom) (as rs) :
    (atomWord a).foldr step ⟨[], [], as, rs⟩ = ⟨[], [], a :: as, rs⟩ := by
  simp only [atomWord, List.foldr_cons, List.foldr_append, foldr_terms, numWord, foldr_bits,
    List.append_nil, step, ofBits_toBits]

theorem foldr_atoms (l : List Problem.Atom) (as rs) :
    (l.flatMap atomWord).foldr step ⟨[], [], as, rs⟩ = ⟨[], [], l ++ as, rs⟩ := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.flatMap_cons, List.foldr_append, ih, foldr_atomWord]; rfl

theorem foldr_ruleWord (R : Problem.Rule) (rs) :
    (ruleWord R).foldr step ⟨[], [], [], rs⟩ = ⟨[], [], [], R :: rs⟩ := by
  simp only [ruleWord, List.foldr_cons, List.foldr_append, foldr_atoms, foldr_atomWord,
    List.append_nil, step, mkRule]

theorem foldr_rules (l : List Problem.Rule) (rs) :
    (l.flatMap ruleWord).foldr step ⟨[], [], [], rs⟩ = ⟨[], [], [], l ++ rs⟩ := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.flatMap_cons, List.foldr_append, ih, foldr_ruleWord]; rfl

theorem parse_word (I : Problem.Instance) : parse (word I) = I := by
  simp only [parse, word, List.foldr_append, foldr_rules, List.append_nil, numWord, foldr_bits,
    ofBits_toBits]

/-! ## Well-formedness -/

section Conditions

variable {A : Type} (lt : A → A → Prop) (lett : Letter → A → Prop)

/-- `b` is the successor of `a` for `lt`. -/
abbrev IsSucc (a b : A) : Prop := lt a b ∧ ∀ c, ¬ (lt a c ∧ lt c b)

/-- `a` is the first position for `lt`. -/
abbrev IsFirst (a : A) : Prop := ∀ c, ¬ lt c a

/-- `a` carries a binary digit. -/
abbrev IsBit (a : A) : Prop := lett .zero a ∨ lett .one a

/-- `a` carries a marker. -/
abbrev IsMarker (a : A) : Prop := lett .rule a ∨ lett .atom a ∨ lett .var a ∨ lett .const a

/-- The well-formedness condition, for an order `lt` and the letter predicates `lett`:
* there is a position, and `lt` is a strict linear order;
* every position carries exactly one letter;
* the first position carries a digit (the leading digits write `q`);
* a `rule` is immediately followed by an `atom` (the head of the rule);
* an `atom`, `var` or `const` is immediately followed by a digit (its number is nonempty);
* a `zero` that starts a number (it is first, or right after a marker) is not followed by
  a digit (no leading zeros);
* the first marker, if any, is a `rule`. -/
def WF : Prop :=
  (∃ _ : A, True) ∧
  (∀ a, ¬ lt a a) ∧
  (∀ a b c, lt a b → lt b c → lt a c) ∧
  (∀ a b, lt a b ∨ a = b ∨ lt b a) ∧
  (∀ a, ∃ ℓ, lett ℓ a ∧ ∀ ℓ' : {ℓ' // ℓ' ≠ ℓ}, ¬ lett ℓ'.1 a) ∧
  (∀ a, IsFirst lt a → IsBit lett a) ∧
  (∀ a, lett .rule a → ∃ b, IsSucc lt a b ∧ lett .atom b) ∧
  (∀ a, (lett .atom a ∨ lett .var a ∨ lett .const a) → ∃ b, IsSucc lt a b ∧ IsBit lett b) ∧
  (∀ a b, lett .zero a → (IsFirst lt a ∨ ∃ c, IsSucc lt c a ∧ IsMarker lett c) →
    IsSucc lt a b → IsMarker lett b) ∧
  (∀ a, IsMarker lett a → (∀ c, lt c a → ¬ IsMarker lett c) → lett .rule a)

set_option synthInstance.maxSize 1024 in
instance [Fintype A] [DecidableEq A] [DecidableRel lt] [∀ ℓ, DecidablePred (lett ℓ)] :
    Decidable (WF lt lett) := by
  unfold WF
  exact inferInstance

end Conditions

/-- The successor formula: `y` immediately follows `x`. -/
noncomputable def succF {α : Type} (x y : α) : L.Formula α :=
  fo%[x, y] ltSym(x, y) ∧ ¬ ∃ z, ltSym(x, z) ∧ ltSym(z, y)

/-- `x` is the first position. -/
noncomputable def firstF {α : Type} (x : α) : L.Formula α :=
  fo%[x] ¬ ∃ z, ltSym(z, x)

/-- `x` carries a digit. -/
noncomputable def bitF {α : Type} (x : α) : L.Formula α :=
  fo%[x] (letterSym .zero)(x) ∨ (letterSym .one)(x)

/-- `x` carries a marker. -/
noncomputable def markerF {α : Type} (x : α) : L.Formula α :=
  fo%[x] (letterSym .rule)(x) ∨ (letterSym .atom)(x) ∨ (letterSym .var)(x) ∨
    (letterSym .const)(x)

/-- The well-formedness sentence; its meaning is `WF` (`realize_wfSentence`). -/
noncomputable def wfSentence : L.Sentence :=
  (fo% ∃ x, x ≐ x) ⊓
  (fo% ∀ x, ¬ ltSym(x, x)) ⊓
  (fo% ∀ x y z, ltSym(x, y) ∧ ltSym(y, z) → ltSym(x, z)) ⊓
  (fo% ∀ x y, ltSym(x, y) ∨ x ≐ y ∨ ltSym(y, x)) ⊓
  (fo% ∀ x, ⋁ ℓ : Letter, (letterSym ℓ)(x) ∧ ⋀ ℓ' : {ℓ' // ℓ' ≠ ℓ}, ¬ (letterSym ℓ'.1)(x)) ⊓
  (fo% ∀ x, firstF⟨x⟩ → bitF⟨x⟩) ⊓
  (fo% ∀ x, (letterSym .rule)(x) → ∃ y, succF⟨x, y⟩ ∧ (letterSym .atom)(y)) ⊓
  (fo% ∀ x, ((letterSym .atom)(x) ∨ (letterSym .var)(x) ∨ (letterSym .const)(x)) →
    ∃ y, succF⟨x, y⟩ ∧ bitF⟨y⟩) ⊓
  (fo% ∀ x y, (letterSym .zero)(x) ∧ (firstF⟨x⟩ ∨ ∃ z, succF⟨z, x⟩ ∧ markerF⟨z⟩) ∧
    succF⟨x, y⟩ → markerF⟨y⟩) ⊓
  (fo% ∀ x, markerF⟨x⟩ ∧ ¬ (∃ z, ltSym(z, x) ∧ markerF⟨z⟩) → (letterSym .rule)(x))

/-- Well-formed structures, as a decision problem. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

private theorem cons3_two {A : Type} (a b c : A) (f : Fin 0 → A) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → A) 2 = c := rfl

section Realize

variable {A : Type} [L.Structure A]

/-- The order of a structure. -/
abbrev SLt (a b : A) : Prop := RelMap ltSym ![a, b]

/-- The letter predicates of a structure. -/
abbrev SLet (ℓ : Letter) (a : A) : Prop := RelMap (letterSym ℓ) ![a]

theorem realize_succF {α : Type} (x y : α) (v : α → A) :
    (succF x y).Realize v ↔ IsSucc SLt (v x) (v y) := by
  simp only [succF, Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc => h2 ⟨fun _ => c, hc⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨f, hf⟩ => h2 (f 0) hf⟩

theorem realize_firstF {α : Type} (x : α) (v : α → A) :
    (firstF x).Realize v ↔ IsFirst SLt (v x) := by
  simp only [firstF, Formula.realize_not, Formula.realize_iExs,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h c hc
    exact h ⟨fun _ => c, hc⟩
  · rintro h ⟨f, hf⟩
    exact h (f 0) hf

theorem realize_bitF {α : Type} (x : α) (v : α → A) :
    (bitF x).Realize v ↔ IsBit SLet (v x) := by
  simp only [bitF, Formula.realize_sup, Formula.realize_rel₁, Term.realize_var]

theorem realize_markerF {α : Type} (x : α) (v : α → A) :
    (markerF x).Realize v ↔ IsMarker SLet (v x) := by
  simp only [markerF, Formula.realize_sup, Formula.realize_rel₁, Term.realize_var]

theorem realize_wfSentence : A ⊨ wfSentence ↔ WF (SLt (A := A)) SLet := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_not, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal, Formula.realize_iSup,
    Formula.realize_iInf, Term.realize_var, Sum.elim_inl, Sum.elim_inr, realize_succF,
    realize_firstF, realize_bitF, realize_markerF,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, cons3_two]
  unfold WF
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
    exact ⟨h1, h2, fun a b c hab hbc => h3 a b c ⟨hab, hbc⟩, h4, h5, h6, h7, h8,
      fun a b ha hb hab => h9 a b ⟨ha, hb, hab⟩,
      fun a ha hc => h10 a ⟨ha, fun ⟨c, hc1, hc2⟩ => hc c hc1 hc2⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, fun a b c h => h3 a b c h.1 h.2⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
      fun a b h => h9 a b h.1 h.2.1 h.2.2⟩, fun a h => h10 a h.1 (fun c hc hm => h.2 ⟨c, hc, hm⟩)⟩

end Realize

/-! ## The words of instances are well-formed -/

/-- The states of an automaton for the grammar of the words of instances (the grammar of
the module docstring, with numbers written without leading zeros): before the first digit
(`s0`), inside the digits of `q` after a leading `0` (`qz`) or `1` (`qb`), right after a
`rule` (`r`), right after an `atom`, `var` or `const` (`m`), inside another number after a
leading `0` (`z`) or `1` (`b`). -/
inductive St where
  | s0 | qz | qb | r | m | z | b
  deriving DecidableEq

/-- The transitions of the automaton (`none` rejects). -/
def delta : St → Letter → Option St
  | .s0, .zero => some .qz
  | .s0, .one => some .qb
  | .qz, .rule => some .r
  | .qb, .zero => some .qb
  | .qb, .one => some .qb
  | .qb, .rule => some .r
  | .r, .atom => some .m
  | .m, .zero => some .z
  | .m, .one => some .b
  | .z, .rule => some .r
  | .z, .atom => some .m
  | .z, .var => some .m
  | .z, .const => some .m
  | .b, .zero => some .b
  | .b, .one => some .b
  | .b, .rule => some .r
  | .b, .atom => some .m
  | .b, .var => some .m
  | .b, .const => some .m
  | _, _ => none

/-- The accepting states. -/
def acc : St → Bool
  | .qz | .qb | .z | .b => true
  | _ => false

/-- The run of the automaton on a word. -/
def run : St → List Letter → Option St
  | s, [] => some s
  | s, x :: w => (delta s x).bind (run · w)

theorem run_append (s : St) (u v : List Letter) :
    run s (u ++ v) = (run s u).bind (run · v) := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, run]
    cases delta s x <;> simp [ih]

theorem run_bits_b (l : List Bool) : run .b (l.map bitLetter) = some .b := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simpa [run, bitLetter, delta] using ih

theorem run_bits_qb (l : List Bool) : run .qb (l.map bitLetter) = some .qb := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simpa [run, bitLetter, delta] using ih

/-- End states of a number of the program. -/
abbrev EndSt (s : St) : Prop := s = .z ∨ s = .b

theorem run_num_m (n : ℕ) : ∃ s, run .m (numWord n) = some s ∧ EndSt s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨.z, by simp [numWord, toBits_zero, run, bitLetter, delta], Or.inl rfl⟩
  · obtain ⟨l, hl⟩ := toBits_pos n hn
    exact ⟨.b, by simp [numWord, hl, run, bitLetter, delta, run_bits_b], Or.inr rfl⟩

theorem run_num_s0 (n : ℕ) : ∃ s, run .s0 (numWord n) = some s ∧ acc s = true := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨.qz, by simp [numWord, toBits_zero, run, bitLetter, delta], rfl⟩
  · obtain ⟨l, hl⟩ := toBits_pos n hn
    exact ⟨.qb, by simp [numWord, hl, run, bitLetter, delta, run_bits_qb], rfl⟩

theorem run_termWord (t : Problem.Term) (s : St) (hs : EndSt s) :
    ∃ s', run s (termWord t) = some s' ∧ EndSt s' := by
  obtain ⟨s', h1, h2⟩ := run_num_m (match t with | .var v => v | .const c => c)
  refine ⟨s', ?_, h2⟩
  rcases hs with rfl | rfl <;> cases t <;> simpa [termWord, run, delta] using h1

theorem run_terms (l : List Problem.Term) (s : St) (hs : EndSt s) :
    ∃ s', run s (l.flatMap termWord) = some s' ∧ EndSt s' := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons t l ih =>
    obtain ⟨s₁, h1, h2⟩ := run_termWord t s hs
    obtain ⟨s₂, h3, h4⟩ := ih s₁ h2
    exact ⟨s₂, by rw [List.flatMap_cons, run_append, h1]; exact h3, h4⟩

theorem run_atomWord (a : Problem.Atom) (s : St) (hs : s = .r ∨ EndSt s) :
    ∃ s', run s (atomWord a) = some s' ∧ EndSt s' := by
  have hd : delta s .atom = some .m := by rcases hs with rfl | rfl | rfl <;> rfl
  obtain ⟨s₁, h1, h2⟩ := run_num_m a.pred
  obtain ⟨s₂, h3, h4⟩ := run_terms a.args s₁ h2
  exact ⟨s₂, by simp only [atomWord, run, hd, Option.bind_some, run_append, h1]; exact h3, h4⟩

theorem run_atoms (l : List Problem.Atom) (s : St) (hs : EndSt s) :
    ∃ s', run s (l.flatMap atomWord) = some s' ∧ EndSt s' := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons t l ih =>
    obtain ⟨s₁, h1, h2⟩ := run_atomWord t s (Or.inr hs)
    obtain ⟨s₂, h3, h4⟩ := ih s₁ h2
    exact ⟨s₂, by rw [List.flatMap_cons, run_append, h1]; exact h3, h4⟩

theorem run_ruleWord (R : Problem.Rule) (s : St) (hs : acc s = true) :
    ∃ s', run s (ruleWord R) = some s' ∧ EndSt s' := by
  have hd : delta s .rule = some .r := by cases s <;> first | rfl | exact absurd hs (by decide)
  obtain ⟨s₁, h1, h2⟩ := run_atomWord R.head .r (Or.inl rfl)
  obtain ⟨s₂, h3, h4⟩ := run_atoms R.body s₁ h2
  exact ⟨s₂, by simp only [ruleWord, run, hd, Option.bind_some, run_append, h1]; exact h3, h4⟩

theorem run_rules (l : List Problem.Rule) (s : St) (hs : acc s = true) :
    ∃ s', run s (l.flatMap ruleWord) = some s' ∧ acc s' = true := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons t l ih =>
    obtain ⟨s₁, h1, h2⟩ := run_ruleWord t s hs
    obtain ⟨s₂, h3, h4⟩ := ih s₁ (by rcases h2 with rfl | rfl <;> rfl)
    exact ⟨s₂, by rw [List.flatMap_cons, run_append, h1]; exact h3, h4⟩

theorem run_word (I : Problem.Instance) : ∃ s, run .s0 (word I) = some s ∧ acc s = true := by
  obtain ⟨s₁, h1, h2⟩ := run_num_s0 I.query
  obtain ⟨s₂, h3, h4⟩ := run_rules I.program s₁ h2
  exact ⟨s₂, by rw [word, run_append, h1]; exact h3, h4⟩

section Positions

variable {n : ℕ}

theorem fin_isFirst_iff (a : Fin n) : IsFirst (fun x y : Fin n => x < y) a ↔ a.1 = 0 := by
  constructor
  · intro h
    by_contra h0
    exact h ⟨0, by omega⟩ (Fin.lt_def.mpr (by simp; omega))
  · intro h c hc
    rw [Fin.lt_def] at hc
    omega

theorem fin_isSucc_iff (a b : Fin n) :
    IsSucc (fun x y : Fin n => x < y) a b ↔ b.1 = a.1 + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [Fin.lt_def] at h1
    by_contra h
    exact h2 ⟨a.1 + 1, by omega⟩ ⟨Fin.lt_def.mpr (by simp), Fin.lt_def.mpr (by simp; omega)⟩
  · intro h
    refine ⟨Fin.lt_def.mpr (by omega), fun c ⟨hc1, hc2⟩ => ?_⟩
    have h1 : a.1 < c.1 := hc1
    have h2 : c.1 < b.1 := hc2
    omega

end Positions

/-- A letter is a marker. -/
abbrev IsMarkerL (x : Letter) : Prop := x = .rule ∨ x = .atom ∨ x = .var ∨ x = .const

/-- The states before any marker. -/
abbrev QSt (s : St) : Prop := s = .s0 ∨ s = .qz ∨ s = .qb

theorem delta_rule {s s' : St} (h : delta s .rule = some s') : s' = .r := by
  cases s <;> simp [delta] at h ⊢ <;> exact h.symm

theorem delta_m {s s' : St} {x : Letter} (h : delta s x = some s')
    (hx : x = .atom ∨ x = .var ∨ x = .const) : s' = .m := by
  rcases hx with rfl | rfl | rfl <;> cases s <;> simp [delta] at h ⊢ <;> exact h.symm

theorem delta_r {s' : St} {x : Letter} (h : delta .r x = some s') : x = .atom := by
  cases x <;> simp [delta] at h ⊢

theorem delta_m_bit {s' : St} {x : Letter} (h : delta .m x = some s') :
    x = .zero ∨ x = .one := by
  cases x <;> simp [delta] at h ⊢

theorem delta_s0 {s' : St} {x : Letter} (h : delta .s0 x = some s') : x = .zero ∨ x = .one := by
  cases x <;> simp [delta] at h ⊢

theorem delta_z {s' : St} {x : Letter} (h : delta .z x = some s') : IsMarkerL x := by
  cases x <;> simp [delta, IsMarkerL] at h ⊢

theorem delta_qz {s' : St} {x : Letter} (h : delta .qz x = some s') : x = .rule := by
  cases x <;> simp [delta] at h ⊢

theorem delta_marker {s s' : St} {x : Letter} (h : delta s x = some s') (hx : IsMarkerL x) :
    s' = .r ∨ s' = .m := by
  rcases hx with rfl | rfl | rfl | rfl <;> cases s <;> simp [delta] at h ⊢ <;> simp [h]

theorem delta_zero {s s' : St} (h : delta s .zero = some s') (hs : s = .r ∨ s = .m) :
    s' = .z := by
  rcases hs with rfl | rfl
  · simp [delta] at h
  · simp only [delta, Option.some.injEq] at h
    exact h.symm

theorem delta_s0_zero {s' : St} (h : delta .s0 .zero = some s') : s' = .qz := by
  simp [delta] at h
  exact h.symm

theorem delta_q_marker {s s' : St} {x : Letter} (h : delta s x = some s') (hs : QSt s)
    (hx : IsMarkerL x) : x = .rule := by
  rcases hs with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl <;> simp [delta] at h ⊢

theorem delta_q_bit {s s' : St} {x : Letter} (h : delta s x = some s') (hs : QSt s)
    (hx : ¬ IsMarkerL x) : QSt s' := by
  rcases hs with rfl | rfl | rfl <;> cases x <;> simp [delta, IsMarkerL] at h hx ⊢ <;>
    subst h <;> decide

section Accepted

variable {w : List Letter} {sf : St} (hrun : run .s0 w = some sf) (hacc : acc sf = true)
include hrun

theorem run_take_isSome (i : ℕ) : ∃ s, run .s0 (w.take i) = some s := by
  have h := hrun
  rw [← List.take_append_drop i w, run_append] at h
  cases h' : run .s0 (w.take i) with
  | none => rw [h'] at h; cases h
  | some s => exact ⟨s, rfl⟩

omit hrun in
theorem run_take_succ (i : ℕ) (hi : i < w.length) :
    run .s0 (w.take (i + 1)) = (run .s0 (w.take i)).bind (delta · w[i]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, run_append]
  cases run .s0 (w.take i) with
  | none => rfl
  | some s =>
    simp only [Option.bind_some, run]
    cases delta s w[i] <;> rfl

/-- The step of the run at position `i`. -/
theorem run_step (i : ℕ) (hi : i < w.length) :
    ∃ s s', run .s0 (w.take i) = some s ∧ delta s w[i] = some s' ∧
      run .s0 (w.take (i + 1)) = some s' := by
  obtain ⟨s, hs⟩ := run_take_isSome hrun i
  obtain ⟨s', hs'⟩ := run_take_isSome hrun (i + 1)
  refine ⟨s, s', hs, ?_, hs'⟩
  rw [run_take_succ i hi, hs] at hs'
  exact hs'

include hacc in
theorem lt_of_not_acc (i : ℕ) (s : St) (hs : run .s0 (w.take i) = some s) (hna : acc s = false) :
    i < w.length := by
  by_contra h
  rw [List.take_of_length_le (by omega), hrun] at hs
  cases hs
  rw [hacc] at hna
  cases hna

theorem run_before_marker (i : ℕ) (hi : i ≤ w.length)
    (hm : ∀ j (hj : j < i), ¬ IsMarkerL (w[j]'(by omega))) :
    ∃ s, run .s0 (w.take i) = some s ∧ QSt s := by
  induction i with
  | zero => exact ⟨.s0, rfl, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨s, hs, hq⟩ := ih (by omega) (fun j hj => hm j (by omega))
    obtain ⟨s₁, s', h1, h2, h3⟩ := run_step hrun i (by omega)
    rw [hs] at h1
    cases h1
    exact ⟨s', h3, delta_q_bit h2 hq (hm i (by omega))⟩

include hacc in
/-- An accepted word, read as a structure on its positions, is well-formed. -/
theorem wf_of_run :
    WF (fun a b : Fin w.length => a < b) (fun ℓ a => w.get a = ℓ) := by
  refine ⟨?_, fun a => lt_irrefl a, fun a b c => lt_trans, fun a b => lt_trichotomy a b,
    fun a => ⟨w.get a, rfl, fun ℓ' h => ℓ'.2 h.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rcases w with _ | ⟨x, w⟩
    · simp [run] at hrun
      subst hrun
      simp [acc] at hacc
    · exact ⟨⟨0, by simp⟩, trivial⟩
  · rintro ⟨i, hi⟩ ha
    rw [fin_isFirst_iff] at ha
    simp only at ha
    subst ha
    obtain ⟨s, s', h1, h2, -⟩ := run_step hrun 0 hi
    simp only [List.take_zero, run, Option.some.injEq] at h1
    subst h1
    simpa [List.get_eq_getElem] using delta_s0 h2
  · rintro ⟨i, hi⟩ ha
    obtain ⟨s, s', -, h2, h3⟩ := run_step hrun i hi
    simp only [List.get_eq_getElem] at ha
    rw [ha] at h2
    have := delta_rule h2
    subst this
    have hlt := lt_of_not_acc hrun hacc _ _ h3 rfl
    obtain ⟨t, t', h4, h5, -⟩ := run_step hrun (i + 1) hlt
    rw [h3] at h4
    cases h4
    exact ⟨⟨i + 1, hlt⟩, (fin_isSucc_iff _ _).mpr rfl, by simpa using delta_r h5⟩
  · rintro ⟨i, hi⟩ ha
    obtain ⟨s, s', -, h2, h3⟩ := run_step hrun i hi
    have := delta_m h2 (by simpa [List.get_eq_getElem] using ha)
    subst this
    have hlt := lt_of_not_acc hrun hacc _ _ h3 rfl
    obtain ⟨t, t', h4, h5, -⟩ := run_step hrun (i + 1) hlt
    rw [h3] at h4
    cases h4
    exact ⟨⟨i + 1, hlt⟩, (fin_isSucc_iff _ _).mpr rfl, by simpa using delta_m_bit h5⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ ha hstart hab
    rw [fin_isSucc_iff] at hab
    simp only at hab
    subst hab
    simp only [List.get_eq_getElem] at ha ⊢
    obtain ⟨t, t', h4, h5, -⟩ := run_step hrun (i + 1) hj
    rcases hstart with hf | ⟨⟨c, hc⟩, hcs, hmc⟩
    · rw [fin_isFirst_iff] at hf
      simp only at hf
      subst hf
      obtain ⟨s, s', h1, h2, h3⟩ := run_step hrun 0 hi
      simp only [List.take_zero, run, Option.some.injEq] at h1
      subst h1
      rw [ha] at h2
      have := delta_s0_zero h2
      subst this
      rw [h3] at h4
      cases h4
      exact Or.inl (delta_qz h5)
    · rw [fin_isSucc_iff] at hcs
      simp only at hcs
      subst hcs
      obtain ⟨s, s', -, h2, h3⟩ := run_step hrun c hc
      have hr := delta_marker h2 (by simpa [List.get_eq_getElem] using hmc)
      obtain ⟨u, u', h6, h7, h8⟩ := run_step hrun (c + 1) hi
      rw [h3] at h6
      cases h6
      rw [ha] at h7
      have := delta_zero h7 hr
      subst this
      rw [h8] at h4
      cases h4
      exact delta_z h5
  · rintro ⟨i, hi⟩ ha hbefore
    obtain ⟨s, hs, hq⟩ := run_before_marker hrun i hi.le (fun j hj hmj =>
      hbefore ⟨j, by omega⟩ (Fin.lt_def.mpr hj) (by simpa [List.get_eq_getElem] using hmj))
    obtain ⟨s₁, s', h1, h2, -⟩ := run_step hrun i hi
    rw [hs] at h1
    cases h1
    simpa [List.get_eq_getElem] using
      delta_q_marker h2 hq (by simpa [List.get_eq_getElem] using ha)

end Accepted

theorem wf_congr {A : Type} {lt lt' : A → A → Prop} {lett lett' : Letter → A → Prop}
    (hlt : ∀ a b, lt a b ↔ lt' a b) (hlet : ∀ ℓ a, lett ℓ a ↔ lett' ℓ a) :
    WF lt lett ↔ WF lt' lett' := by
  have h1 : lt = lt' := funext fun a => funext fun b => propext (hlt a b)
  have h2 : lett = lett' := funext fun ℓ => funext fun a => propext (hlet ℓ a)
  subst h1 h2
  rfl

/-! ## The encoding -/

/-- The encoding of an instance: the positions of its word, in their order, each marked by
its letter. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ I := Fin (word I).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool I {n} (R : Rel n) :=
    match n, R with
    | _, .lt => fun x => decide (x 0 < x 1)
    | _, .letter ℓ => fun x => decide ((word I).get (x 0) = ℓ)
  card_le := Encoding.linear_bound (c := 1) fun I => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, length_word]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, length_word]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-- A position of the word of `I`, as an element of the encoded universe. -/
def pt (I : Problem.Instance) (a : Fin (word I).length) : encoding.Univ I := a

/-- The position of the word of `I` that an element of the encoded universe is. -/
def ix (I : Problem.Instance) (a : encoding.Univ I) : Fin (word I).length := a

theorem enc_lt (I : Problem.Instance) (a b : encoding.Univ I) :
    SLt a b ↔ ix I a < ix I b := by
  change decide _ = true ↔ _
  simp [ix]

theorem enc_let (I : Problem.Instance) (ℓ : Letter) (a : encoding.Univ I) :
    SLet ℓ a ↔ (word I).get (ix I a) = ℓ := by
  change decide _ = true ↔ _
  simp [ix]

theorem enc_wf (I : Problem.Instance) : encoding.Univ I ⊨ wfSentence := by
  rw [realize_wfSentence]
  obtain ⟨s, h1, h2⟩ := run_word I
  exact (wf_congr (enc_lt I) (enc_let I)).mpr (wf_of_run h1 h2)

/-! ## The counting problem -/

/-- The first letter, in the order `rule, atom, var, const, zero`, satisfying `p`, and `one`
if there is none. -/
def pickB (p : Letter → Bool) : Letter :=
  if p .rule then .rule else if p .atom then .atom else if p .var then .var
  else if p .const then .const else if p .zero then .zero else .one

theorem pickB_eq (x : Letter) (p : Letter → Bool) (hp : ∀ ℓ, p ℓ = true ↔ ℓ = x) :
    pickB p = x := by
  have h : ∀ ℓ, p ℓ = decide (ℓ = x) := fun ℓ => by
    rw [Bool.eq_iff_iff, hp, decide_eq_true_iff]
  cases x <;> simp [pickB, h]

open Classical in
/-- The word read off a structure: for each `k < |A|`, the letter of the element with
exactly `k` elements below it. -/
noncomputable def wordAbs (A : Type) [L.Structure A] : List Letter :=
  (List.range (Nat.card A)).map fun k =>
    pickB fun ℓ => decide (∃ a : A, Nat.card {b // SLt b a} = k ∧ SLet ℓ a)

theorem wordAbs_iso {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    wordAbs A = wordAbs B := by
  unfold wordAbs
  rw [Nat.card_congr e.toEquiv]
  congr 1
  funext k
  congr 1
  funext ℓ
  rw [decide_eq_decide]
  have hrank : ∀ a : A, Nat.card {b // SLt b (e a)} = Nat.card {b // SLt b a} := fun a =>
    (Nat.card_congr (e.toEquiv.subtypeEquiv fun b => relMap_equiv₂ e ltSym b a)).symm
  constructor
  · rintro ⟨a, hk, hl⟩
    exact ⟨e a, (hrank a).trans hk, (relMap_equiv₁ e (letterSym ℓ) a).mp hl⟩
  · rintro ⟨b, hk, hl⟩
    refine ⟨e.symm b, ?_, ?_⟩
    · rw [← hrank, e.apply_symm_apply]
      exact hk
    · refine (relMap_equiv₁ e (letterSym ℓ) (e.symm b)).mpr ?_
      rw [e.apply_symm_apply]
      exact hl

/-- #ADORNMENTS on structures: the count of the instance read off the word of the
structure. -/
noncomputable def problem : CountingProblem L where
  Count A _ := Problem.count (parse (wordAbs A))
  iso_invariant e := by rw [wordAbs_iso e]

theorem card_fin_lt {n : ℕ} (a : Fin n) : Nat.card {b : Fin n // b < a} = a.1 := by
  rw [← Nat.card_fin a.1]
  exact Nat.card_congr
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun c => ⟨⟨c.1, by omega⟩, Fin.lt_def.mpr c.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem enc_rank (I : Problem.Instance) (a : encoding.Univ I) :
    Nat.card {b : encoding.Univ I // SLt b a} = (ix I a).1 := by
  rw [← card_fin_lt (ix I a)]
  exact Nat.card_congr ((Equiv.refl (Fin (word I).length)).subtypeEquiv fun b => enc_lt I b a)

theorem wordAbs_enc (I : Problem.Instance) : wordAbs (encoding.Univ I) = word I := by
  have hcard : Nat.card (encoding.Univ I) = (word I).length := by
    change Nat.card (Fin (word I).length) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  apply List.ext_getElem
  · rw [wordAbs, List.length_map, List.length_range, hcard]
  · intro k h1 h2
    simp only [wordAbs, List.getElem_map, List.getElem_range]
    apply pickB_eq
    intro ℓ
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨a, hk, hl⟩
      rw [enc_let] at hl
      rw [enc_rank] at hk
      subst hk
      rw [← hl]
      rfl
    · intro hl
      refine ⟨pt I ⟨k, h2⟩, ?_, ?_⟩
      · rw [enc_rank]
        rfl
      · rw [enc_let, hl]
        rfl

theorem faithful : encoding.CountFaithful Problem.count (problem.restrict wfSentence) := by
  intro I
  rw [CountingProblem.restrict_of_realize _ _ _ (enc_wf I)]
  change Problem.count I = Problem.count (parse (wordAbs (encoding.Univ I)))
  rw [wordAbs_enc, parse_word]

/-! ## The decoding -/

section Decoding

variable (S : FinPresentation L)

/-- The number of elements below `a` in a presented structure. -/
def rankP (a : Fin S.card) : ℕ :=
  (Finset.univ.filter fun b => S.relBool ltSym ![b, a] = true).card

/-- The word read off a presented structure, as `wordAbs` reads it. -/
def wordOf : List Letter :=
  (List.range S.card).map fun k =>
    pickB fun ℓ => decide (∃ a : Fin S.card, rankP S a = k ∧ S.relBool (letterSym ℓ) ![a] = true)

/-- Is the presented structure well-formed? -/
def wfB : Bool :=
  decide (WF (fun a b : Fin S.card => S.relBool ltSym ![a, b] = true)
    (fun ℓ a => S.relBool (letterSym ℓ) ![a] = true))

/-- The decoder: on a well-formed presentation, the instance read off its word; `none`
otherwise. -/
def decode : Option Problem.Instance :=
  if wfB S then some (parse (wordOf S)) else none

theorem wordOf_eq : wordOf S = wordAbs (Fin S.card) := by
  unfold wordOf wordAbs
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  congr 1
  funext k
  congr 1
  funext ℓ
  rw [decide_eq_decide]
  have hr : ∀ a : Fin S.card, rankP S a = Nat.card {b // SLt b a} := fun a => by
    classical
    rw [rankP, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  simp only [hr]
  rfl

theorem decode_sound (i : Problem.Instance) (h : i ∈ decode S) :
    Problem.count i = problem (Fin S.card) := by
  unfold decode at h
  split at h
  · cases h
    change _ = Problem.count (parse (wordAbs (Fin S.card)))
    rw [wordOf_eq]
  · cases h

theorem decode_total (_ : 0 < S.card) (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  have h : wfB S = true := by
    rw [wfB, decide_eq_true_iff]
    exact (realize_wfSentence (A := Fin S.card)).mp hW
  simp [decode, h]

end Decoding

/-- The decoding of well-formed structures into instances. -/
def decoding : CountDecoding L wellFormed Problem.count problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

/-- Theorem 5.11: #ADORNMENTS, on well-formed structures, is #P-hard under one-call
reductions. -/
def MainStatement : Prop :=
  DescriptiveComplexity.SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence)

