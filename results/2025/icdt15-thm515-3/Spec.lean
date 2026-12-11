import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Hierarchy

/-!
# `⪯^edit-dist`-Repair-Verification on finite structures

An instance of `Problem.Instance` is written as a *word* over a six-letter
alphabet of tokens (`Spec.Tok`), and the word is presented as a finite
structure in the usual way: the universe is the set of positions of the word,
`lt` is the order of the positions, and one unary predicate per token marks
the positions carrying that token.

* `Spec.serialize`: the word of an instance. Every natural number (relation
  name, variable, value) is written in binary, least significant digit first,
  and closed by the delimiter `endNum`; lists of numbers are closed by
  `endList`; queries and data examples by `endItem`; and the four parts of an
  instance (the query, the candidate, the positive examples, the negative
  examples) by `endGroup`.
* `Spec.parse`: the inverse reading of a word, total on all words;
  `Spec.parse_serialize` states that it inverts `Spec.serialize`.
* `Spec.wfSentence`: the structure is a word, i.e. `lt` is a strict linear
  order and each element carries exactly one token.
* `Spec.problem`: the word read along `lt` parses to a yes-instance.
-/

namespace FirstOrder.Language

/-- The relational language of the words encoding instances of
`⪯^edit-dist`-Repair-Verification: the order of the positions, and one unary
predicate per token. -/
fo_language editRepairWord with erw where
  /-- `lt a b`: position `a` comes strictly before position `b`. -/
  lt : 2
  /-- `digit0 a`: position `a` carries the binary digit `0`. -/
  digit0 : 1
  /-- `digit1 a`: position `a` carries the binary digit `1`. -/
  digit1 : 1
  /-- `endNum a`: position `a` closes a natural number. -/
  endNum : 1
  /-- `endList a`: position `a` closes a list of natural numbers. -/
  endList : 1
  /-- `endItem a`: position `a` closes a query or a data example. -/
  endItem : 1
  /-- `endGroup a`: position `a` closes one of the four parts of an instance. -/
  endGroup : 1

end FirstOrder.Language

namespace Spec

/-! ### Tokens, words, and the serialization of instances -/

/-- The six letters of the words encoding instances: the two binary digits and
four delimiters, one per nesting level. -/
inductive Tok where
  /-- the binary digit `0` -/
  | digit0
  /-- the binary digit `1` -/
  | digit1
  /-- closes a natural number -/
  | endNum
  /-- closes a list of natural numbers -/
  | endList
  /-- closes a query or a data example -/
  | endItem
  /-- closes one of the four parts of an instance -/
  | endGroup
  deriving DecidableEq, Repr

instance : Fintype Tok :=
  ⟨{.digit0, .digit1, .endNum, .endList, .endItem, .endGroup}, fun t => by cases t <;> simp⟩

/-- The nesting level of a token: `0` for digits, `k` for the delimiter of
level `k`. -/
def Tok.level : Tok → ℕ
  | .digit0 => 0
  | .digit1 => 0
  | .endNum => 1
  | .endList => 2
  | .endItem => 3
  | .endGroup => 4

/-- Each word of `xs` followed by the delimiter `d`, concatenated. -/
def termBy (d : Tok) (xs : List (List Tok)) : List Tok :=
  (xs.map (· ++ [d])).flatten

/-- The words of a word `w` closed by the delimiter `d`: the inverse of
`termBy d`. A trailing segment not closed by `d` is dropped. -/
def splitBy (d : Tok) (w : List Tok) : List (List Tok) :=
  (w.splitOn d).dropLast

/-- The token of a binary digit. -/
def digitTok (b : ℕ) : Tok := if b = 0 then .digit0 else .digit1

/-- The binary digit of a token (`1` for `digit1`, `0` otherwise). -/
def tokDigit (t : Tok) : ℕ := if t = .digit1 then 1 else 0

/-- A natural number, in binary, least significant digit first (`0` is the
empty word). -/
def serNum (n : ℕ) : List Tok := (Nat.digits 2 n).map digitTok

/-- A list of natural numbers: each number closed by `endNum`. -/
def serNums (ns : List ℕ) : List Tok := termBy .endNum (ns.map serNum)

/-- An atom as a nonempty list of numbers: its relation name, then its
arguments. -/
def atomNums (α : Problem.Atom) : List ℕ := α.rel :: α.args

/-- A query or a data example: a list of numbers (answer variables, or the
distinguished tuple) followed by a list of atoms (body atoms, or facts), each
of these lists of numbers closed by `endList`. -/
def serItem (first : List ℕ) (atoms : List Problem.Atom) : List Tok :=
  termBy .endList ((first :: atoms.map atomNums).map serNums)

/-- A conjunctive query: its answer variables, then its body atoms. -/
def serCQ (q : Problem.CQ) : List Tok := serItem q.head q.body

/-- A data example: its distinguished tuple, then its facts. -/
def serEx (e : Problem.DataExample) : List Tok := serItem e.tuple e.facts

/-- **The word of an instance**: four parts, each closed by `endGroup` – the
query `q`, the candidate `q'`, the positive examples, the negative examples –
each part a list of items closed by `endItem`. -/
def serialize (x : Problem.Instance) : List Tok :=
  termBy .endGroup
    [termBy .endItem [serCQ x.query], termBy .endItem [serCQ x.candidate],
      termBy .endItem (x.pos.map serEx), termBy .endItem (x.neg.map serEx)]

/-- Reading a natural number: the digits of the word, least significant first
(any token other than `digit1` reads as `0`). -/
def parseNum (w : List Tok) : ℕ := Nat.ofDigits 2 (w.map tokDigit)

/-- Reading a list of natural numbers. -/
def parseNums (w : List Tok) : List ℕ := (splitBy .endNum w).map parseNum

/-- Reading an atom from a list of numbers (relation name `0` if empty). -/
def numsAtom (l : List ℕ) : Problem.Atom := ⟨l.headD 0, l.tail⟩

/-- Reading a query or a data example: its first list of numbers, and its
atoms. -/
def parseItem (w : List Tok) : List ℕ × List Problem.Atom :=
  let ls := (splitBy .endList w).map parseNums
  (ls.headD [], ls.tail.map numsAtom)

/-- Reading a conjunctive query. -/
def parseCQ (w : List Tok) : Problem.CQ := ⟨(parseItem w).1, (parseItem w).2⟩

/-- Reading a data example. -/
def parseEx (w : List Tok) : Problem.DataExample := ⟨(parseItem w).2, (parseItem w).1⟩

/-- **Reading an instance from a word**, total on all words: missing parts read
as empty. -/
def parse (w : List Tok) : Problem.Instance :=
  let gs := splitBy .endGroup w
  { query := parseCQ ((splitBy .endItem (gs.getD 0 [])).headD [])
    candidate := parseCQ ((splitBy .endItem (gs.getD 1 [])).headD [])
    pos := (splitBy .endItem (gs.getD 2 [])).map parseEx
    neg := (splitBy .endItem (gs.getD 3 [])).map parseEx }

/-! ### Reading back -/

theorem termBy_eq_intercalate (d : Tok) (xs : List (List Tok)) :
    termBy d xs = [d].intercalate (xs ++ [[]]) := by
  induction xs with
  | nil => simp [termBy]
  | cons x xs ih =>
    rw [List.cons_append, List.intercalate_cons_of_ne_nil (by simp), ← ih]
    simp [termBy]

theorem splitBy_termBy (d : Tok) (xs : List (List Tok)) (h : ∀ x ∈ xs, d ∉ x) :
    splitBy d (termBy d xs) = xs := by
  rw [splitBy, termBy_eq_intercalate, List.splitOn_intercalate]
  · simp
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact h l hl
    · simp at hl; simp [hl]
  · simp

theorem level_of_mem_termBy {d : Tok} {k : ℕ} {xs : List (List Tok)} (hd : d.level ≤ k)
    (h : ∀ x ∈ xs, ∀ t ∈ x, t.level ≤ k) : ∀ t ∈ termBy d xs, t.level ≤ k := by
  intro t ht
  simp only [termBy, List.mem_flatten, List.mem_map] at ht
  obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := ht
  rcases List.mem_append.mp ht with ht | ht
  · exact h x hx t ht
  · simp at ht; subst ht; exact hd

theorem not_mem_of_level {d : Tok} {k : ℕ} {x : List Tok} (hk : k < d.level)
    (h : ∀ t ∈ x, t.level ≤ k) : d ∉ x := fun hd => absurd (h d hd) (by omega)

theorem level_serNum (n : ℕ) : ∀ t ∈ serNum n, t.level ≤ 0 := by
  intro t ht
  simp only [serNum, List.mem_map] at ht
  obtain ⟨b, -, rfl⟩ := ht
  unfold digitTok; split <;> simp [Tok.level]

theorem level_serNums (ns : List ℕ) : ∀ t ∈ serNums ns, t.level ≤ 1 := by
  refine level_of_mem_termBy (by simp [Tok.level]) ?_
  intro x hx t ht
  simp only [List.mem_map] at hx
  obtain ⟨n, -, rfl⟩ := hx
  have := level_serNum n t ht
  omega

theorem level_serItem (l : List ℕ) (as : List Problem.Atom) :
    ∀ t ∈ serItem l as, t.level ≤ 2 := by
  refine level_of_mem_termBy (by simp [Tok.level]) ?_
  intro x hx t ht
  simp only [List.mem_map] at hx
  obtain ⟨ns, -, rfl⟩ := hx
  have := level_serNums ns t ht
  omega

theorem parseNum_serNum (n : ℕ) : parseNum (serNum n) = n := by
  have h : ((Nat.digits 2 n).map digitTok).map tokDigit = Nat.digits 2 n := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    refine List.map_congr_left fun b hb => ?_
    have hb2 : b < 2 := Nat.digits_lt_base (by norm_num) hb
    simp only [Function.comp, digitTok, tokDigit, id]
    by_cases h0 : b = 0
    · simp [h0]
    · simp [h0]; omega
  rw [parseNum, serNum, h, Nat.ofDigits_digits]

theorem parseNums_serNums (ns : List ℕ) : parseNums (serNums ns) = ns := by
  rw [parseNums, serNums, splitBy_termBy, List.map_map]
  · conv_rhs => rw [← List.map_id ns]
    exact List.map_congr_left fun n _ => parseNum_serNum n
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨n, -, rfl⟩ := hx
    exact not_mem_of_level (k := 0) (by simp [Tok.level]) (level_serNum n)

theorem parseItem_serItem (l : List ℕ) (as : List Problem.Atom) :
    parseItem (serItem l as) = (l, as) := by
  rw [parseItem, serItem, splitBy_termBy]
  · simp only [List.map_cons, List.map_map, List.headD_cons, List.tail_cons, parseNums_serNums]
    congr 1
    conv_rhs => rw [← List.map_id as]
    refine List.map_congr_left fun α _ => ?_
    simp [Function.comp, parseNums_serNums, atomNums, numsAtom]
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨ns, -, rfl⟩ := hx
    exact not_mem_of_level (by simp [Tok.level]) (level_serNums ns)

theorem parseCQ_serCQ (q : Problem.CQ) : parseCQ (serCQ q) = q := by
  simp [parseCQ, serCQ, parseItem_serItem]

theorem parseEx_serEx (e : Problem.DataExample) : parseEx (serEx e) = e := by
  simp [parseEx, serEx, parseItem_serItem]

theorem level_termBy_endItem (xs : List (List Tok)) (h : ∀ x ∈ xs, ∀ t ∈ x, t.level ≤ 2) :
    ∀ t ∈ termBy .endItem xs, t.level ≤ 3 :=
  level_of_mem_termBy (by simp [Tok.level]) fun x hx t ht => by have := h x hx t ht; omega

theorem splitBy_endItem (xs : List (List Tok)) (h : ∀ x ∈ xs, ∀ t ∈ x, t.level ≤ 2) :
    splitBy .endItem (termBy .endItem xs) = xs :=
  splitBy_termBy _ _ fun x hx => not_mem_of_level (by simp [Tok.level]) (h x hx)

/-- **Reading back**: the word of an instance reads as that instance. -/
theorem parse_serialize (x : Problem.Instance) : parse (serialize x) = x := by
  have hcq : ∀ q : Problem.CQ, ∀ t ∈ serCQ q, t.level ≤ 2 := fun q => level_serItem _ _
  have hex : ∀ xs : List Problem.DataExample, ∀ y ∈ xs.map serEx, ∀ t ∈ y, t.level ≤ 2 := by
    intro xs y hy
    simp only [List.mem_map] at hy
    obtain ⟨e, -, rfl⟩ := hy
    exact level_serItem _ _
  have hsingle : ∀ q : Problem.CQ, ∀ y ∈ [serCQ q], ∀ t ∈ y, t.level ≤ 2 := by
    intro q y hy; simp at hy; subst hy; exact hcq q
  rw [parse, serialize, splitBy_termBy]
  · simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [splitBy_endItem _ (hsingle _), splitBy_endItem _ (hsingle _),
      splitBy_endItem _ (hex _), splitBy_endItem _ (hex _)]
    simp only [List.headD_cons, parseCQ_serCQ, List.map_map]
    have hm : ∀ xs : List Problem.DataExample, xs.map (parseEx ∘ serEx) = xs := by
      intro xs
      conv_rhs => rw [← List.map_id xs]
      exact List.map_congr_left fun e _ => parseEx_serEx e
    rw [hm, hm]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    refine not_mem_of_level (k := 3) (by simp [Tok.level]) ?_
    rcases hy with rfl | rfl | rfl | rfl
    · exact level_termBy_endItem _ (hsingle _)
    · exact level_termBy_endItem _ (hsingle _)
    · exact level_termBy_endItem _ (hex _)
    · exact level_termBy_endItem _ (hex _)

/-! ### Sizes -/

theorem length_termBy (d : Tok) (xs : List (List Tok)) :
    (termBy d xs).length = (xs.map fun x => x.length + 1).sum := by
  induction xs with
  | nil => simp [termBy]
  | cons x xs ih => simp only [termBy] at ih ⊢; simp [ih]; omega

theorem sum_map_le_mul {α : Type} (l : List α) (f g : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ l, f a ≤ c * g a) : (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sum_map_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  simpa using sum_map_le_mul l f g 1 (by simpa using h)

theorem length_serNum (n : ℕ) :
    (serNum n).length ≤ Problem.bitLen n ∧ Problem.bitLen n ≤ (serNum n).length + 1 := by
  simp only [serNum, List.length_map, Problem.bitLen]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.length_digits 2 n (by norm_num) hn.ne']
    omega

theorem length_serNums (ns : List ℕ) :
    (ns.map Problem.bitLen).sum ≤ (serNums ns).length ∧
      (serNums ns).length ≤ 2 * (ns.map Problem.bitLen).sum := by
  have hl : (serNums ns).length = (ns.map fun n => (serNum n).length + 1).sum := by
    rw [serNums, length_termBy, List.map_map]; rfl
  rw [hl]
  constructor
  · exact sum_map_le _ _ _ fun n _ => (length_serNum n).2
  · refine sum_map_le_mul _ _ _ 2 fun n _ => ?_
    have := length_serNum n
    have : 1 ≤ Problem.bitLen n := by simp [Problem.bitLen]
    omega

theorem length_serNums_atom (α : Problem.Atom) :
    Problem.atomSize α ≤ (serNums (atomNums α)).length + 1 ∧
      (serNums (atomNums α)).length + 1 ≤ 2 * Problem.atomSize α := by
  have h1 := length_serNum α.rel
  have h2 := length_serNums α.args
  have hl : (serNums (atomNums α)).length = (serNum α.rel).length + 1 + (serNums α.args).length := by
    simp [serNums, atomNums, termBy]
    omega
  have : 1 ≤ Problem.bitLen α.rel := by simp [Problem.bitLen]
  rw [hl]
  simp only [Problem.atomSize]
  omega

theorem length_serItem (l : List ℕ) (as : List Problem.Atom) :
    1 + (l.map Problem.bitLen).sum + (as.map Problem.atomSize).sum ≤ (serItem l as).length ∧
      (serItem l as).length ≤ 2 * (1 + (l.map Problem.bitLen).sum + (as.map Problem.atomSize).sum) := by
  have hl : (serItem l as).length = (serNums l).length + 1 +
      (as.map fun α => (serNums (atomNums α)).length + 1).sum := by
    simp [serItem, length_termBy, List.map_map, Function.comp_def]
  have h1 := length_serNums l
  have h2 : (as.map Problem.atomSize).sum ≤
      (as.map fun α => (serNums (atomNums α)).length + 1).sum :=
    sum_map_le _ _ _ fun α _ => (length_serNums_atom α).1
  have h3 : (as.map fun α => (serNums (atomNums α)).length + 1).sum ≤
      2 * (as.map Problem.atomSize).sum :=
    sum_map_le_mul _ _ _ 2 fun α _ => (length_serNums_atom α).2
  rw [hl]
  omega

theorem length_serCQ (q : Problem.CQ) :
    Problem.cqSize q ≤ (serCQ q).length ∧ (serCQ q).length ≤ 2 * Problem.cqSize q := by
  have := length_serItem q.head q.body
  simp only [Problem.cqSize, serCQ]
  omega

theorem length_serEx (e : Problem.DataExample) :
    Problem.exampleSize e ≤ (serEx e).length ∧ (serEx e).length ≤ 2 * Problem.exampleSize e := by
  have := length_serItem e.tuple e.facts
  simp only [Problem.exampleSize, serEx]
  omega

theorem length_serExs (xs : List Problem.DataExample) :
    (xs.map Problem.exampleSize).sum ≤ (termBy .endItem (xs.map serEx)).length ∧
      (termBy .endItem (xs.map serEx)).length ≤ 3 * (xs.map Problem.exampleSize).sum := by
  rw [length_termBy, List.map_map]
  constructor
  · exact sum_map_le _ _ _ fun e _ => by
      have := length_serEx e
      simp only [Function.comp]
      omega
  · refine sum_map_le_mul _ _ _ 3 fun e _ => ?_
    have := length_serEx e
    have : 1 ≤ Problem.exampleSize e := by simp only [Problem.exampleSize]; omega
    simp only [Function.comp]
    omega

/-- The length of the word of an instance is linear in its size, both ways. -/
theorem length_serialize (x : Problem.Instance) :
    Problem.size x ≤ (serialize x).length ∧ (serialize x).length ≤ 3 * Problem.size x + 6 := by
  have hl : (serialize x).length = ((serCQ x.query).length + 2) + ((serCQ x.candidate).length + 2) +
      ((termBy .endItem (x.pos.map serEx)).length + 1) +
      ((termBy .endItem (x.neg.map serEx)).length + 1) := by
    simp [serialize, length_termBy]
    omega
  have h1 := length_serCQ x.query
  have h2 := length_serCQ x.candidate
  have h3 := length_serExs x.pos
  have h4 := length_serExs x.neg
  rw [hl]
  simp only [Problem.size]
  omega

/-! ### The vocabulary and the structures -/

open FirstOrder FirstOrder.Language DescriptiveComplexity

/-- The vocabulary: words over the alphabet `Tok`, with their order. -/
abbrev L : Language := Language.editRepairWord

/-- The unary predicate of a token. -/
def tokRel : Tok → L.Relations 1
  | .digit0 => erwDigit0
  | .digit1 => erwDigit1
  | .endNum => erwEndNum
  | .endList => erwEndList
  | .endItem => erwEndItem
  | .endGroup => erwEndGroup

/-- The token selected by a set of tokens (given by its indicator): the first
token of the set in the order `digit1`, `endNum`, `endList`, `endItem`,
`endGroup`, and `digit0` if the set contains none of them. -/
def chooseTok (P : Tok → Bool) : Tok :=
  if P .digit1 then .digit1
  else if P .endNum then .endNum
  else if P .endList then .endList
  else if P .endItem then .endItem
  else if P .endGroup then .endGroup
  else .digit0

theorem chooseTok_eq (t : Tok) : chooseTok (fun t' => decide (t = t')) = t := by
  cases t <;> simp [chooseTok]

section Structure

variable {A : Type} [L.Structure A]

/-- `Lt a b`: position `a` comes strictly before position `b`. -/
def Lt (a b : A) : Prop := Structure.RelMap erwLt ![a, b]

/-- `HasTok a t`: position `a` carries the token `t`. -/
def HasTok (a : A) (t : Tok) : Prop := Structure.RelMap (tokRel t) ![a]

open Classical in
/-- The token read at a position: see `Spec.chooseTok`. On well-formed
structures, the unique token of the position. -/
noncomputable def tokAt (a : A) : Tok := chooseTok fun t => decide (HasTok a t)

variable (A) in
/-- **The problem on structures**: some list enumerating every element in
strictly increasing `lt`-order carries a word that reads (`parse`) as a
yes-instance of `Problem.IsYes`. On a strict linear order this list is the
unique increasing enumeration of the universe. -/
def Accepts : Prop :=
  ∃ l : List A, (∀ a, a ∈ l) ∧ l.Pairwise Lt ∧ Problem.IsYes (parse (l.map tokAt))

end Structure

section Invariance

variable {A B : Type} [L.Structure A] [L.Structure B]

theorem lt_equiv (e : A ≃[L] B) (a b : A) : Lt (e a) (e b) ↔ Lt a b := by
  have h : ![e a, e b] = e ∘ ![a, b] := by ext i; fin_cases i <;> rfl
  simp only [Lt, h]
  exact e.map_rel erwLt ![a, b]

theorem hasTok_equiv (e : A ≃[L] B) (a : A) (t : Tok) : HasTok (e a) t ↔ HasTok a t := by
  have h : ![e a] = e ∘ ![a] := by ext i; fin_cases i; rfl
  simp only [HasTok, h]
  exact e.map_rel (tokRel t) ![a]

theorem tokAt_equiv (e : A ≃[L] B) (a : A) : tokAt (e a) = tokAt a := by
  unfold tokAt
  congr 1
  funext t
  exact decide_eq_decide.mpr (hasTok_equiv e a t)

theorem accepts_of_equiv (e : A ≃[L] B) : Accepts A → Accepts B := by
  rintro ⟨l, hall, hlt, hyes⟩
  refine ⟨l.map e, fun b => ?_, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨e.symm b, hall _, by simp⟩
  · exact List.pairwise_map.mpr (hlt.imp fun h => (lt_equiv e _ _).mpr h)
  · rw [List.map_map]
    convert hyes using 3
    funext a
    exact tokAt_equiv e a

end Invariance

/-- **The decision problem**: the structures whose word, read along `lt`,
parses to a yes-instance (see `Spec.Accepts`). -/
def problem : DecisionProblem L where
  Holds A _ := Accepts A
  iso_invariant e := ⟨accepts_of_equiv e, accepts_of_equiv e.symm⟩

/-- **Well-formedness**: the structure is a word – `lt` is a strict linear
order, and every element carries exactly one token. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ x, ¬ erwLt(x, x)) ∧
    (∀ x y z, erwLt(x, y) ∧ erwLt(y, z) → erwLt(x, z)) ∧
    (∀ x y, x ≐ y ∨ erwLt(x, y) ∨ erwLt(y, x)) ∧
    (∀ x, ⋁ t : Tok, ((tokRel t)(x) ∧ ⋀ t' : Tok, if t' = t then ⊤ᶠ else ¬ (tokRel t')(x)))

/-- The structures that are words. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

section WF

variable {A : Type} [L.Structure A]

/-- The meaning of well-formedness. -/
def IsWord (A : Type) [L.Structure A] : Prop :=
  (∀ a : A, ¬ Lt a a) ∧ (∀ a b c : A, Lt a b → Lt b c → Lt a c) ∧
    (∀ a b : A, a = b ∨ Lt a b ∨ Lt b a) ∧
    (∀ a : A, ∃ t, HasTok a t ∧ ∀ t', t' ≠ t → ¬ HasTok a t')

theorem realize_wfSentence : A ⊨ wfSentence ↔ IsWord A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Formula.realize_iSup, Formula.realize_iInf, IsWord, Lt, HasTok]
  have hif : ∀ (i : Fin 1 → A) (t t' : Tok),
      ((if t' = t then ⊤ else ∼((tokRel t').formula₁ (Term.var (Sum.inr 0)))) :
          L.Formula (Empty ⊕ Fin 1)).Realize (Sum.elim default i) ↔
        (t' ≠ t → ¬ Structure.RelMap (tokRel t') ![i 0]) := by
    intro i t t'
    by_cases h : t' = t
    · simp [h]
    · simp [h]
  simp only [hif]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun a => by simpa using h1 ![a], fun a b c hab hbc => by
      simpa using h2 ![a, b, c] (by simpa using ⟨hab, hbc⟩), fun a b => by simpa using h3 ![a, b],
      fun a => by simpa using h4 ![a]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun i => h1 (i 0), fun i h => h2 _ _ _ h.1 h.2, fun i => h3 (i 0) (i 1),
      fun i => h4 (i 0)⟩

omit [L.Structure A] in
/-- Any two lists enumerating every element in strictly increasing order of a
strict order coincide. -/
theorem eq_of_enum {R : A → A → Prop} (hirr : ∀ a, ¬ R a a)
    (htr : ∀ a b c, R a b → R b c → R a c) {l₁ l₂ : List A} (h₁ : ∀ a, a ∈ l₁)
    (h₂ : ∀ a, a ∈ l₂) (p₁ : l₁.Pairwise R) (p₂ : l₂.Pairwise R) : l₁ = l₂ := by
  have : Std.Irrefl R := ⟨hirr⟩
  have n₁ : l₁.Nodup := p₁.nodup
  have n₂ : l₂.Nodup := p₂.nodup
  have hp : l₁.Perm l₂ := (List.perm_ext_iff_of_nodup n₁ n₂).mpr fun a => by simp [h₁, h₂]
  exact hp.eq_of_pairwise (fun a b _ _ hab hba => absurd (htr _ _ _ hab hba) (hirr a)) p₁ p₂

/-- On a strict order, the problem reads the word along any increasing
enumeration of the universe. -/
theorem accepts_iff (hirr : ∀ a : A, ¬ Lt a a) (htr : ∀ a b c : A, Lt a b → Lt b c → Lt a c)
    (l₀ : List A) (h₀ : ∀ a, a ∈ l₀) (p₀ : l₀.Pairwise Lt) :
    Accepts A ↔ Problem.IsYes (parse (l₀.map tokAt)) := by
  constructor
  · rintro ⟨l, hl, pl, hy⟩
    rwa [eq_of_enum hirr htr hl h₀ pl p₀] at hy
  · exact fun hy => ⟨l₀, h₀, p₀, hy⟩

end WF

/-! ### The encoding -/

/-- The relations of the structure of a word `w` on its positions
`Fin w.length`: `lt` is the order of the positions, and each token predicate
marks the positions carrying that token. -/
def relOf (w : List Tok) : ∀ {n}, L.Relations n → (Fin n → Fin w.length) → Bool
  | _, .lt => fun x => decide (x 0 < x 1)
  | _, .digit0 => fun x => decide (w.get (x 0) = .digit0)
  | _, .digit1 => fun x => decide (w.get (x 0) = .digit1)
  | _, .endNum => fun x => decide (w.get (x 0) = .endNum)
  | _, .endList => fun x => decide (w.get (x 0) = .endList)
  | _, .endItem => fun x => decide (w.get (x 0) = .endItem)
  | _, .endGroup => fun x => decide (w.get (x 0) = .endGroup)

theorem relOf_tokRel (w : List Tok) (t : Tok) (x : Fin 1 → Fin w.length) :
    relOf w (tokRel t) x = decide (w.get (x 0) = t) := by
  cases t <;> rfl

/-- **The encoding**: the structure of the word `serialize x` – its positions,
their order, and their tokens. -/
def encoding : Encoding L Problem.Instance where
  size := Problem.size
  Univ x := Fin (serialize x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x := relOf (serialize x)
  card_le := Encoding.linear_bound (c := 6) fun x => by
    have := length_serialize x
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun x => by
    have := length_serialize x
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

section Faithful

variable (x : Problem.Instance)

theorem enc_lt (a b : Fin (serialize x).length) :
    Lt (A := encoding.Univ x) a b ↔ a < b := by
  simp only [Lt, Encoding.relMap_iff]
  exact decide_eq_true_iff

theorem enc_hasTok (a : Fin (serialize x).length) (t : Tok) :
    HasTok (A := encoding.Univ x) a t ↔ (serialize x).get a = t := by
  simp only [HasTok, Encoding.relMap_iff]
  change relOf (serialize x) (tokRel t) ![a] = true ↔ _
  rw [relOf_tokRel]
  exact decide_eq_true_iff

theorem enc_tokAt (a : Fin (serialize x).length) :
    tokAt (A := encoding.Univ x) a = (serialize x).get a := by
  unfold tokAt
  conv_rhs => rw [← chooseTok_eq ((serialize x).get a)]
  congr 1
  funext t
  exact decide_eq_decide.mpr (enc_hasTok x a t)

theorem enc_isWord : IsWord (encoding.Univ x) := by
  refine ⟨fun a => ?_, fun a b c hab hbc => ?_, fun a b => ?_, fun a => ?_⟩
  · exact fun h => lt_irrefl (α := Fin (serialize x).length) a ((enc_lt x a a).mp h)
  · exact (enc_lt x a c).mpr (lt_trans (α := Fin (serialize x).length)
      ((enc_lt x a b).mp hab) ((enc_lt x b c).mp hbc))
  · rcases lt_trichotomy (α := Fin (serialize x).length) a b with h | h | h
    · exact Or.inr (Or.inl ((enc_lt x a b).mpr h))
    · exact Or.inl h
    · exact Or.inr (Or.inr ((enc_lt x b a).mpr h))
  · refine ⟨(serialize x).get a, (enc_hasTok x a _).mpr rfl, fun t' ht' h => ht' ?_⟩
    exact ((enc_hasTok x a t').mp h).symm

theorem enc_accepts : Accepts (encoding.Univ x) ↔ Problem.IsYes x := by
  obtain ⟨hirr, htr, -, -⟩ := enc_isWord x
  rw [accepts_iff hirr htr (List.finRange (serialize x).length) (List.mem_finRange)
    ((List.pairwise_lt_finRange (serialize x).length).imp fun h => (enc_lt x _ _).mpr h)]
  have : (List.finRange (serialize x).length).map (tokAt (A := encoding.Univ x)) =
      serialize x := by
    refine (List.map_congr_left fun a _ => enc_tokAt x a).trans ?_
    rw [← List.ofFn_eq_map, List.ofFn_get]
  rw [this, parse_serialize]

end Faithful

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding
is well-formed and accepted. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro x
  rw [DecisionProblem.min_holds]
  have hw : wellFormed (encoding.Univ x) :=
    (DecisionProblem.ofSentence_holds _ _).mpr (realize_wfSentence.mpr (enc_isWord x))
  exact ⟨fun h => ⟨hw, (enc_accepts x).mpr h⟩, fun h => (enc_accepts x).mp h.2⟩

/-! ### The decoding -/

section Decoding

variable (S : FinPresentation L)

/-- The order of a presented structure, as a computation. -/
def ltB (a b : Fin S.card) : Bool := S.relBool erwLt ![a, b]

/-- Whether the order of a presented structure is a strict linear order. -/
def isOrderB : Bool :=
  decide (∀ a, ltB S a a = false) &&
    decide (∀ a b c, ltB S a b = true → ltB S b c = true → ltB S a c = true) &&
    decide (∀ a b, a = b ∨ ltB S a b = true ∨ ltB S b a = true)

/-- The token read at a position of a presented structure, as `Spec.tokAt`. -/
def tokB (a : Fin S.card) : Tok := chooseTok fun t => S.relBool (tokRel t) ![a]

/-- The positions of a presented structure, sorted along its order. -/
def sortedB : List (Fin S.card) :=
  (List.finRange S.card).mergeSort fun a b => decide (a = b) || ltB S a b

/-- The word of a presented structure, read along its order. -/
def wordB : List Tok := (sortedB S).map (tokB S)

/-- **The decoder**: if the order of the presented structure is a strict
linear order, the instance its word reads as; otherwise nothing. -/
def decode : Option Problem.Instance :=
  if isOrderB S then some (parse (wordB S)) else none

theorem pres_lt (a b : Fin S.card) : Lt a b ↔ ltB S a b = true := Iff.rfl

theorem pres_tokAt (a : Fin S.card) : tokAt a = tokB S a := by
  unfold tokAt tokB
  congr 1
  funext t
  cases h : S.relBool (tokRel t) ![a] <;> simp [HasTok, h]

theorem isOrderB_iff : isOrderB S = true ↔
    (∀ a : Fin S.card, ¬ Lt a a) ∧ (∀ a b c : Fin S.card, Lt a b → Lt b c → Lt a c) ∧
      (∀ a b : Fin S.card, a = b ∨ Lt a b ∨ Lt b a) := by
  simp only [isOrderB, Bool.and_eq_true, decide_eq_true_eq, pres_lt, Bool.not_eq_true,
    and_assoc]

theorem decode_sound (x : Problem.Instance) (h : x ∈ decode S) :
    Problem.IsYes x ↔ problem (Fin S.card) := by
  unfold decode at h
  split at h
  · next hS =>
    obtain ⟨hirr, htr, htot⟩ := (isOrderB_iff S).mp hS
    have hx : x = parse (wordB S) := (Option.some.inj h).symm
    subst hx
    have hperm : (sortedB S).Perm (List.finRange S.card) := List.mergeSort_perm _ _
    have hnd : (sortedB S).Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
    have hle := List.pairwise_mergeSort (le := fun a b : Fin S.card => decide (a = b) || ltB S a b)
      (fun a b c hab hbc => by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hab hbc ⊢
        rcases hab with rfl | hab
        · exact hbc
        rcases hbc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inr (htr _ _ _ hab hbc))
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rcases htot a b with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h))
      (List.finRange S.card)
    have hlt : (sortedB S).Pairwise Lt := (hle.and hnd).imp fun ⟨h₁, h₂⟩ => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h₁
      exact h₁.resolve_left h₂
    change _ ↔ Accepts (Fin S.card)
    rw [accepts_iff hirr htr (sortedB S) (fun a => hperm.mem_iff.mpr (List.mem_finRange a)) hlt,
      wordB, List.map_congr_left fun a _ => pres_tokAt S a]
  · simp at h

theorem decode_total (_ : 0 < S.card) (hW : wellFormed (Fin S.card)) : (decode S).isSome := by
  obtain ⟨hirr, htr, htot, -⟩ := realize_wfSentence.mp hW
  have : isOrderB S = true := (isOrderB_iff S).mpr ⟨hirr, htr, htot⟩
  simp [decode, this]

end Decoding

/-- **The decoding**: the computable reading of presented structures back into
instances, total on well-formed structures. -/
def decoding : Decoding L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

end Spec

open DescriptiveComplexity in
/-- **Theorem 5.15(3)** of ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025):
`⪯^edit-dist`-Repair-Verification, on well-formed structures, is in `Σ₃ᵖ` and
`Π₂ᵖ`-hard. -/
def MainStatement : Prop :=
  ((Spec.wellFormed ⊓ Spec.problem) ∈ DescriptiveComplexity.SigmaP 3) ∧
  DescriptiveComplexity.ComplexityClass.Hard (DescriptiveComplexity.PiP 2) (Spec.wellFormed ⊓ Spec.problem)
