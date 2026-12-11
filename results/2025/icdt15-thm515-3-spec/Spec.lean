import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# ⪯^edit-dist-specialization-verification on finite structures

An instance (`Problem.Instance`) is written as a word over a seven-letter alphabet
(`Spec.Sym`): the binary digits `0`, `1` of the numbers (relation names, variables,
values) and five terminators `s0, …, s4`, one per nesting level of the instance. The
word is then presented as a finite structure of the vocabulary `Spec.L`: one element per
position, a strict linear order `lt` on the positions, and one unary predicate per letter
other than `0` (a position carrying none of them carries `0`).

* `Spec.word` writes an instance, `Spec.parse` reads any word back (total: every word
  denotes an instance), and `Spec.parse_word` states that reading inverts writing.
* `Spec.wfSentence`: `lt` is a strict linear order and no position carries two letters.
* `Spec.problem`: the structure spells some word whose reading is a yes-instance.
* `Spec.encoding`, `Spec.faithful`, `Spec.decoding`: the encoding of concrete instances,
  its faithfulness, and the computable decoding of well-formed structures.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### The alphabet, writing and reading -/

/-- The letters of the words encoding instances: the binary digits `b0`, `b1` of a
number, and the terminators `s0` (of a number), `s1` (of an atom), `s2` (of a section of
a query or of a data example), `s3` (of a data example) and `s4` (of one of the four
parts of an instance). -/
inductive Sym
  | b0
  | b1
  | s0
  | s1
  | s2
  | s3
  | s4
  deriving DecidableEq, Repr

/-- The binary digits of a number, least significant first, without leading zeros
(`bits 0 = []`): digit `i`, for `i < Nat.size n`, is bit `i` of `n`. -/
def bits (n : ℕ) : List Sym :=
  (List.range n.size).map fun i => if n.testBit i then Sym.b1 else Sym.b0

/-- The number written by a sequence of binary digits, least significant first; every
letter other than `b1` counts as the digit `0`. -/
def numOf : List Sym → ℕ
  | [] => 0
  | s :: l => (if s = Sym.b1 then 1 else 0) + 2 * numOf l

/-- A list of items, each followed by the terminator `x`. -/
def term (x : Sym) (L : List (List Sym)) : List Sym :=
  L.flatMap (· ++ [x])

/-- The items of a word, cut at each occurrence of the terminator `x`; what follows the
last terminator is dropped. -/
def unterm (x : Sym) (w : List Sym) : List (List Sym) :=
  (w.splitOn x).dropLast

/-- A list of numbers: their binary digits, each terminated by `s0`. -/
def wNums (l : List ℕ) : List Sym :=
  term .s0 (l.map bits)

/-- The content of an atom: its relation name followed by its arguments, as a list of
numbers. -/
def wAtom (f : Problem.Atom) : List Sym :=
  wNums (f.rel :: f.args)

/-- A list of atoms, each terminated by `s1`. -/
def wAtoms (l : List Problem.Atom) : List Sym :=
  term .s1 (l.map wAtom)

/-- The content of a CQ: the head section and the body section, each terminated
by `s2`. -/
def wCQ (q : Problem.CQ) : List Sym :=
  term .s2 [wNums q.head, wAtoms q.body]

/-- The content of a data example: the facts section and the tuple section, each
terminated by `s2`. -/
def wEx (e : Problem.DataExample) : List Sym :=
  term .s2 [wAtoms e.facts, wNums e.tuple]

/-- A list of data examples, each terminated by `s3`. -/
def wExs (l : List Problem.DataExample) : List Sym :=
  term .s3 (l.map wEx)

/-- The word of an instance: the query, the positive examples, the negative examples
and the candidate query, each terminated by `s4`. -/
def word (x : Problem.Instance) : List Sym :=
  term .s4 [wCQ x.query, wExs x.pos, wExs x.neg, wCQ x.candidate]

/-- Reading a list of numbers. -/
def pNums (w : List Sym) : List ℕ :=
  (unterm .s0 w).map numOf

/-- Reading an atom: the first number is the relation name (`0` if there is none), the
others are the arguments. -/
def pAtom (w : List Sym) : Problem.Atom :=
  match pNums w with
  | [] => ⟨0, []⟩
  | r :: as => ⟨r, as⟩

/-- Reading a list of atoms. -/
def pAtoms (w : List Sym) : List Problem.Atom :=
  (unterm .s1 w).map pAtom

/-- Reading a CQ: the first section is the head, the second the body (missing sections
are empty). -/
def pCQ (w : List Sym) : Problem.CQ :=
  ⟨pNums ((unterm .s2 w).getD 0 []), pAtoms ((unterm .s2 w).getD 1 [])⟩

/-- Reading a data example: the first section is the set of facts, the second the
tuple (missing sections are empty). -/
def pEx (w : List Sym) : Problem.DataExample :=
  ⟨pAtoms ((unterm .s2 w).getD 0 []), pNums ((unterm .s2 w).getD 1 [])⟩

/-- Reading a list of data examples. -/
def pExs (w : List Sym) : List Problem.DataExample :=
  (unterm .s3 w).map pEx

/-- Reading an instance from any word: the four parts are the first four items
terminated by `s4` (missing parts are empty). -/
def parse (w : List Sym) : Problem.Instance :=
  ⟨pCQ ((unterm .s4 w).getD 0 []), pExs ((unterm .s4 w).getD 1 []),
    pExs ((unterm .s4 w).getD 2 []), pCQ ((unterm .s4 w).getD 3 [])⟩

/-! ### Reading inverts writing -/

theorem size_eq_succ_size_div_two {n : ℕ} (h : n ≠ 0) : n.size = (n / 2).size + 1 := by
  have hb : Nat.bit (Nat.bodd n) (n / 2) = n := by
    rw [← Nat.div2_val]; exact Nat.bit_bodd_div2 n
  conv_lhs => rw [← hb]
  rw [Nat.size_bit (by rw [hb]; exact h)]

/-- The digits of `n`: none for `0`, otherwise the parity of `n` followed by the digits of
`n / 2`. -/
theorem bits_eq (n : ℕ) :
    bits n = if n = 0 then [] else (if n % 2 = 1 then Sym.b1 else Sym.b0) :: bits (n / 2) := by
  split_ifs with h0 h1
  · subst h0; rfl
  · rw [bits, bits, size_eq_succ_size_div_two h0, List.range_succ_eq_map]
    simp [Nat.testBit_zero, h1, Function.comp_def, Nat.testBit_add_one]
  · rw [bits, bits, size_eq_succ_size_div_two h0, List.range_succ_eq_map]
    simp [Nat.testBit_zero, h1, Function.comp_def, Nat.testBit_add_one]

theorem numOf_bits (n : ℕ) : numOf (bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bits_eq]
    split_ifs with h0 h1
    · simp [numOf, h0]
    · simp only [numOf, ite_true]
      rw [ih (n / 2) (by omega)]
      omega
    · simp only [numOf, reduceCtorEq, ite_false]
      rw [ih (n / 2) (by omega)]
      omega

theorem unterm_term (x : Sym) (L : List (List Sym)) (h : ∀ y ∈ L, x ∉ y) :
    unterm x (term x L) = L := by
  suffices hs : (term x L).splitOn x = L ++ [([] : List Sym)] by
    rw [unterm, hs, List.dropLast_concat]
  induction L with
  | nil => simp [term]
  | cons y L ih =>
    have hy : x ∉ y := h y List.mem_cons_self
    have : term x (y :: L) = y ++ x :: term x L := by simp [term]
    rw [this, List.splitOn_append_cons_self_of_not_mem hy,
      ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

/-- The rank of a letter: digits `0`, terminator `sk` rank `k + 1`. -/
def Sym.rank : Sym → ℕ
  | .b0 => 0
  | .b1 => 0
  | .s0 => 1
  | .s1 => 2
  | .s2 => 3
  | .s3 => 4
  | .s4 => 5

/-- All letters of a word have rank below `k`. -/
def Below (k : ℕ) (w : List Sym) : Prop := ∀ s ∈ w, s.rank < k

theorem not_mem_of_below {k : ℕ} {w : List Sym} {x : Sym} (h : Below k w)
    (hx : k ≤ x.rank) : x ∉ w := fun hm => absurd (h x hm) (by omega)

theorem below_mono {k k' : ℕ} {w : List Sym} (h : Below k w) (hk : k ≤ k') : Below k' w :=
  fun s hs => lt_of_lt_of_le (h s hs) hk

theorem below_term {k : ℕ} {x : Sym} {L : List (List Sym)} (h : ∀ y ∈ L, Below k y)
    (hx : x.rank < k) : Below k (term x L) := by
  intro s hs
  simp only [term, List.mem_flatMap, List.mem_append, List.mem_singleton] at hs
  obtain ⟨y, hy, hs | rfl⟩ := hs
  · exact h y hy s hs
  · exact hx

theorem below_bits (n : ℕ) : Below 1 (bits n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [bits_eq]
    split_ifs with h0 h1
    · intro s hs; simp at hs
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [Sym.rank]
      · exact ih (n / 2) (by omega) s hs
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [Sym.rank]
      · exact ih (n / 2) (by omega) s hs

theorem below_wNums (l : List ℕ) : Below 2 (wNums l) :=
  below_term (fun y hy => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
    exact below_mono (below_bits n) (by omega)) (by simp [Sym.rank])

theorem below_wAtoms (l : List Problem.Atom) : Below 3 (wAtoms l) :=
  below_term (fun y hy => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    exact below_mono (below_wNums _) (by omega)) (by simp [Sym.rank])

theorem below_wCQ (q : Problem.CQ) : Below 4 (wCQ q) :=
  below_term (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact below_mono (below_wNums _) (by omega)
    · exact below_mono (below_wAtoms _) (by omega)) (by simp [Sym.rank])

theorem below_wEx (e : Problem.DataExample) : Below 4 (wEx e) :=
  below_term (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact below_mono (below_wAtoms _) (by omega)
    · exact below_mono (below_wNums _) (by omega)) (by simp [Sym.rank])

theorem below_wExs (l : List Problem.DataExample) : Below 5 (wExs l) :=
  below_term (fun y hy => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
    exact below_mono (below_wEx e) (by omega)) (by simp [Sym.rank])

theorem pNums_wNums (l : List ℕ) : pNums (wNums l) = l := by
  rw [pNums, wNums, unterm_term]
  · simp only [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun n _ => numOf_bits n
  · intro y hy
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
    exact not_mem_of_below (below_bits n) (by simp [Sym.rank])

theorem pAtom_wAtom (f : Problem.Atom) : pAtom (wAtom f) = f := by
  rw [pAtom, wAtom, pNums_wNums]

theorem pAtoms_wAtoms (l : List Problem.Atom) : pAtoms (wAtoms l) = l := by
  rw [pAtoms, wAtoms, unterm_term]
  · simp [Function.comp_def, pAtom_wAtom]
  · intro y hy
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    exact not_mem_of_below (below_wNums _) (by simp [Sym.rank])

theorem unterm_two {x : Sym} {k : ℕ} {u v : List Sym} (hu : Below k u) (hv : Below k v)
    (hx : k ≤ x.rank) : unterm x (term x [u, v]) = [u, v] := by
  apply unterm_term
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact not_mem_of_below hu hx
  · exact not_mem_of_below hv hx

theorem pCQ_wCQ (q : Problem.CQ) : pCQ (wCQ q) = q := by
  rw [pCQ, wCQ, unterm_two (k := 3) (below_mono (below_wNums _) (by omega)) (below_wAtoms _)
    (by simp [Sym.rank])]
  simp [pNums_wNums, pAtoms_wAtoms]

theorem pEx_wEx (e : Problem.DataExample) : pEx (wEx e) = e := by
  rw [pEx, wEx, unterm_two (k := 3) (below_wAtoms _) (below_mono (below_wNums _) (by omega))
    (by simp [Sym.rank])]
  simp [pNums_wNums, pAtoms_wAtoms]

theorem pExs_wExs (l : List Problem.DataExample) : pExs (wExs l) = l := by
  rw [pExs, wExs, unterm_term]
  · simp [Function.comp_def, pEx_wEx]
  · intro y hy
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
    exact not_mem_of_below (below_wEx _) (by simp [Sym.rank])

/-- **Reading inverts writing.** -/
theorem parse_word (x : Problem.Instance) : parse (word x) = x := by
  have h : unterm .s4 (word x) = [wCQ x.query, wExs x.pos, wExs x.neg, wCQ x.candidate] := by
    apply unterm_term
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact not_mem_of_below (below_wCQ _) (by simp [Sym.rank])
    · exact not_mem_of_below (below_wExs _) (by simp [Sym.rank])
    · exact not_mem_of_below (below_wExs _) (by simp [Sym.rank])
    · exact not_mem_of_below (below_wCQ _) (by simp [Sym.rank])
  rw [parse, h]
  simp [pCQ_wCQ, pExs_wExs]

/-! ### Lengths of words against the size of instances -/

theorem length_bits (n : ℕ) :
    (bits n).length ≤ Problem.bitLen n ∧ Problem.bitLen n ≤ (bits n).length + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bits_eq, Problem.bitLen]
    · have hb : (bits n).length = (bits (n / 2)).length + 1 := by
        rw [bits_eq, ite_eq_right (by omega : ¬ n = 0)]
        split_ifs <;> simp
      rw [hb]
      rcases Nat.lt_or_ge n 2 with h1 | h2
      · have : n = 1 := by omega
        subst this
        simp [bits, Problem.bitLen]
      · have hl : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by omega) h2
        have := ih (n / 2) (by omega)
        simp only [Problem.bitLen] at this ⊢
        omega

theorem length_wNums_cons (n : ℕ) (l : List ℕ) :
    (wNums (n :: l)).length = (bits n).length + 1 + (wNums l).length := by
  simp [wNums, term]
  omega

theorem length_wNums (l : List ℕ) :
    (wNums l).length ≤ Problem.numsSize l ∧ Problem.numsSize l ≤ 2 * (wNums l).length := by
  induction l with
  | nil => simp [wNums, term, Problem.numsSize]
  | cons n l ih =>
    have hn := length_bits n
    have hs : Problem.numsSize (n :: l) = Problem.bitLen n + 1 + Problem.numsSize l := by
      simp [Problem.numsSize]
    rw [length_wNums_cons, hs]
    omega

theorem length_wAtoms (l : List Problem.Atom) :
    (wAtoms l).length ≤ 2 * Problem.atomsSize l ∧
      Problem.atomsSize l ≤ 2 * (wAtoms l).length := by
  induction l with
  | nil => simp [wAtoms, term, Problem.atomsSize]
  | cons f l ih =>
    have hw : (wAtoms (f :: l)).length = (wAtom f).length + 1 + (wAtoms l).length := by
      simp [wAtoms, term]
      omega
    have hs : Problem.atomsSize (f :: l) = f.size + Problem.atomsSize l := by
      simp [Problem.atomsSize]
    have ha : (wAtom f).length = (bits f.rel).length + 1 + (wNums f.args).length :=
      length_wNums_cons _ _
    have hr := length_bits f.rel
    have hargs := length_wNums f.args
    have hf : f.size = 1 + Problem.bitLen f.rel + Problem.numsSize f.args := rfl
    rw [hw, hs]
    omega

theorem length_wCQ (q : Problem.CQ) :
    (wCQ q).length ≤ 2 * q.size + 2 ∧ q.size ≤ 2 * (wCQ q).length := by
  have hw : (wCQ q).length = (wNums q.head).length + 1 + (wAtoms q.body).length + 1 := by
    simp [wCQ, term]
    omega
  have h1 := length_wNums q.head
  have h2 := length_wAtoms q.body
  have hs : q.size = Problem.numsSize q.head + Problem.atomsSize q.body := rfl
  rw [hw, hs]
  omega

theorem length_wExs (l : List Problem.DataExample) :
    (wExs l).length ≤ 3 * (l.map Problem.DataExample.size).sum ∧
      (l.map Problem.DataExample.size).sum ≤ 2 * (wExs l).length := by
  induction l with
  | nil => simp [wExs, term]
  | cons e l ih =>
    have hw : (wExs (e :: l)).length = (wEx e).length + 1 + (wExs l).length := by
      simp [wExs, term]
      omega
    have he : (wEx e).length = (wAtoms e.facts).length + 1 + (wNums e.tuple).length + 1 := by
      simp [wEx, term]
      omega
    have h1 := length_wAtoms e.facts
    have h2 := length_wNums e.tuple
    have hs : e.size = 1 + Problem.atomsSize e.facts + Problem.numsSize e.tuple := rfl
    simp only [List.map_cons, List.sum_cons]
    rw [hw, he, hs]
    omega

theorem length_word (x : Problem.Instance) :
    (word x).length ≤ 8 * (Problem.size x + 1) ∧ Problem.size x ≤ 2 * ((word x).length + 1) := by
  have hw : (word x).length = (wCQ x.query).length + 1 + (wExs x.pos).length + 1 +
      (wExs x.neg).length + 1 + (wCQ x.candidate).length + 1 := by
    simp [word, term]
    omega
  have h1 := length_wCQ x.query
  have h2 := length_wExs x.pos
  have h3 := length_wExs x.neg
  have h4 := length_wCQ x.candidate
  have hs : Problem.size x = 1 + x.query.size + (x.pos.map Problem.DataExample.size).sum +
      (x.neg.map Problem.DataExample.size).sum + x.candidate.size := rfl
  rw [hw, hs]
  omega

/-! ### The vocabulary -/

/-- The vocabulary of words: a strict linear order on the positions and one unary
predicate per letter other than `b0`. -/
fo_language L with sl where
  /-- `lt x y`: position `x` comes before position `y`. -/
  lt : 2
  /-- `one x`: position `x` carries the digit `1` (letter `b1`). -/
  one : 1
  /-- `sep0 x`: position `x` carries the terminator `s0`. -/
  sep0 : 1
  /-- `sep1 x`: position `x` carries the terminator `s1`. -/
  sep1 : 1
  /-- `sep2 x`: position `x` carries the terminator `s2`. -/
  sep2 : 1
  /-- `sep3 x`: position `x` carries the terminator `s3`. -/
  sep3 : 1
  /-- `sep4 x`: position `x` carries the terminator `s4`. -/
  sep4 : 1

section Predicates

variable {A : Type} [Spec.L.Structure A]

/-- `x` comes before `y`. -/
def Lt (x y : A) : Prop := RelMap slLt ![x, y]
/-- `x` carries `b1`. -/
def One (x : A) : Prop := RelMap slOne ![x]
/-- `x` carries `s0`. -/
def Sep0 (x : A) : Prop := RelMap slSep0 ![x]
/-- `x` carries `s1`. -/
def Sep1 (x : A) : Prop := RelMap slSep1 ![x]
/-- `x` carries `s2`. -/
def Sep2 (x : A) : Prop := RelMap slSep2 ![x]
/-- `x` carries `s3`. -/
def Sep3 (x : A) : Prop := RelMap slSep3 ![x]
/-- `x` carries `s4`. -/
def Sep4 (x : A) : Prop := RelMap slSep4 ![x]

/-- Position `x` carries exactly the letter `s`: the unary predicate of `s` holds at `x`
and no other does (for `s = b0`, none holds). -/
def SymAt (x : A) (s : Sym) : Prop :=
  (One x ↔ s = .b1) ∧ (Sep0 x ↔ s = .s0) ∧ (Sep1 x ↔ s = .s1) ∧ (Sep2 x ↔ s = .s2) ∧
    (Sep3 x ↔ s = .s3) ∧ (Sep4 x ↔ s = .s4)

/-- The structure spells the word `w`: its elements, listed in increasing `lt` order,
are the positions of `w`, each carrying exactly its letter. -/
def Spells (A : Type) [Spec.L.Structure A] (w : List Sym) : Prop :=
  ∃ f : Fin w.length → A, Function.Bijective f ∧ (∀ i j, i < j ↔ Lt (f i) (f j)) ∧
    ∀ i, SymAt (f i) (w.get i)

/-- No position carries two letters. -/
def AtMostOneSym (x : A) : Prop :=
  (One x → ¬Sep0 x ∧ ¬Sep1 x ∧ ¬Sep2 x ∧ ¬Sep3 x ∧ ¬Sep4 x) ∧
  (Sep0 x → ¬Sep1 x ∧ ¬Sep2 x ∧ ¬Sep3 x ∧ ¬Sep4 x) ∧
  (Sep1 x → ¬Sep2 x ∧ ¬Sep3 x ∧ ¬Sep4 x) ∧
  (Sep2 x → ¬Sep3 x ∧ ¬Sep4 x) ∧
  (Sep3 x → ¬Sep4 x)

/-- Well-formedness: `lt` is a strict linear order and no position carries two
letters. -/
def WF (A : Type) [Spec.L.Structure A] : Prop :=
  (∀ x : A, ¬Lt x x) ∧ (∀ x y z : A, Lt x y → Lt y z → Lt x z) ∧
    (∀ x y : A, Lt x y ∨ x = y ∨ Lt y x) ∧ ∀ x : A, AtMostOneSym x

end Predicates

/-- The well-formedness sentence: `lt` is a strict linear order (irreflexive, transitive,
total) and no position carries two letters. -/
noncomputable def wfSentence : Spec.L.Sentence :=
  fo% (∀ x, ¬ slLt(x, x)) ∧ (∀ x y z, slLt(x, y) ∧ slLt(y, z) → slLt(x, z)) ∧
    (∀ x y, slLt(x, y) ∨ x ≐ y ∨ slLt(y, x)) ∧
    (∀ x, (slOne(x) → ¬ slSep0(x) ∧ ¬ slSep1(x) ∧ ¬ slSep2(x) ∧ ¬ slSep3(x) ∧ ¬ slSep4(x)) ∧
      (slSep0(x) → ¬ slSep1(x) ∧ ¬ slSep2(x) ∧ ¬ slSep3(x) ∧ ¬ slSep4(x)) ∧
      (slSep1(x) → ¬ slSep2(x) ∧ ¬ slSep3(x) ∧ ¬ slSep4(x)) ∧
      (slSep2(x) → ¬ slSep3(x) ∧ ¬ slSep4(x)) ∧
      (slSep3(x) → ¬ slSep4(x)))

theorem realize_wfSentence (A : Type) [Spec.L.Structure A] : A ⊨ wfSentence ↔ WF A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_imp, Formula.realize_sup, Formula.realize_rel₂,
    Formula.realize_rel₁, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  unfold WF AtMostOneSym Lt One Sep0 Sep1 Sep2 Sep3 Sep4
  exact and_congr ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
    (and_congr ⟨fun h x y z hxy hyz => h ![x, y, z] ⟨hxy, hyz⟩, fun h i hi => h _ _ _ hi.1 hi.2⟩
      (and_congr ⟨fun h x y => h ![x, y], fun h i => h (i 0) (i 1)⟩
        ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩))

/-! ### The problem on structures -/

section Invariance

variable {A B : Type} [Spec.L.Structure A] [Spec.L.Structure B]

theorem symAt_equiv (e : A ≃[Spec.L] B) (x : A) (s : Sym) : SymAt x s ↔ SymAt (e x) s := by
  unfold SymAt One Sep0 Sep1 Sep2 Sep3 Sep4
  rw [relMap_equiv₁ e slOne x, relMap_equiv₁ e slSep0 x, relMap_equiv₁ e slSep1 x,
    relMap_equiv₁ e slSep2 x, relMap_equiv₁ e slSep3 x, relMap_equiv₁ e slSep4 x]

theorem spells_equiv (e : A ≃[Spec.L] B) {w : List Sym} (h : Spells A w) : Spells B w := by
  obtain ⟨f, hb, hlt, hsym⟩ := h
  exact ⟨e ∘ f, e.toEquiv.bijective.comp hb,
    fun i j => (hlt i j).trans (relMap_equiv₂ e slLt _ _),
    fun i => (symAt_equiv e (f i) _).mp (hsym i)⟩

theorem symAt_unique {x : A} {s s' : Sym} (h : SymAt x s) (h' : SymAt x s') : s = s' := by
  unfold SymAt at h h'
  cases s <;> cases s' <;>
    simp only [reduceCtorEq, iff_false, iff_true] at h h' <;>
    first | rfl | tauto

theorem atMostOneSym_of_symAt {x : A} {s : Sym} (h : SymAt x s) : AtMostOneSym x := by
  unfold SymAt at h
  unfold AtMostOneSym
  cases s <;> simp only [reduceCtorEq, iff_false, iff_true] at h <;> tauto

/-- A structure spells at most one word. -/
theorem spells_unique {w w' : List Sym} (h : Spells A w) (h' : Spells A w') : w = w' := by
  obtain ⟨f, hf, hfl, hfs⟩ := h
  obtain ⟨g, hg, hgl, hgs⟩ := h'
  let G := Equiv.ofBijective g hg
  have hlen : w.length = w'.length := by
    simpa using Fintype.card_congr ((Equiv.ofBijective f hf).trans G.symm)
  have hgG : ∀ a, g (G.symm a) = a := fun a => G.apply_symm_apply a
  let k : Fin w.length → Fin w.length := fun i => Fin.cast hlen.symm (G.symm (f i))
  have hk : StrictMono k := by
    intro i j hij
    have h1 := (hfl i j).mp hij
    rw [← hgG (f i), ← hgG (f j)] at h1
    have h2 := (hgl _ _).mpr h1
    exact h2
  have hfg : ∀ i, f i = g (Fin.cast hlen i) := by
    intro i
    have h1 : k i = i := congrFun hk.eq_id i
    have h2 : G.symm (f i) = Fin.cast hlen i := by
      ext
      have := congrArg Fin.val h1
      simpa [k] using this
    rw [← h2, hgG]
  apply List.ext_get hlen
  intro n h1 h2
  have hs := hfs ⟨n, h1⟩
  rw [hfg] at hs
  exact symAt_unique hs (hgs ⟨n, h2⟩)

end Invariance

/-- **The problem on structures**: the structure spells a word whose reading (`parse`)
is a yes-instance of ⪯^edit-dist-specialization-verification. -/
def problem : DecisionProblem Spec.L where
  Holds A _ := ∃ w, Spells A w ∧ Problem.IsYes (parse w)
  iso_invariant e :=
    ⟨fun ⟨w, h, hy⟩ => ⟨w, spells_equiv e h, hy⟩, fun ⟨w, h, hy⟩ => ⟨w, spells_equiv e.symm h, hy⟩⟩

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem Spec.L :=
  DecisionProblem.ofSentence wfSentence

theorem problem_iff_of_spells {A : Type} [Spec.L.Structure A] {w : List Sym} (h : Spells A w) :
    problem A ↔ Problem.IsYes (parse w) :=
  ⟨fun ⟨_, h', hy⟩ => spells_unique h' h ▸ hy, fun hy => ⟨w, h, hy⟩⟩

/-! ### The encoding -/

/-- The encoder: the structure on the positions `Fin (word x).length` of the word of
`x`, with the order of positions and the letter predicates read off the word. -/
def encRel (x : Problem.Instance) {n : ℕ} (R : Spec.L.Relations n) :
    (Fin n → Fin (word x).length) → Bool :=
  match n, R with
  | _, .lt => fun v => decide (v 0 < v 1)
  | _, .one => fun v => (word x).get (v 0) == .b1
  | _, .sep0 => fun v => (word x).get (v 0) == .s0
  | _, .sep1 => fun v => (word x).get (v 0) == .s1
  | _, .sep2 => fun v => (word x).get (v 0) == .s2
  | _, .sep3 => fun v => (word x).get (v 0) == .s3
  | _, .sep4 => fun v => (word x).get (v 0) == .s4

/-- The encoding of instances: the word of the instance, as a structure. -/
def encoding : Encoding Spec.L Problem.Instance where
  size := Problem.size
  Univ x := Fin (word x).length
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x {_} R := encRel x R
  card_le := Encoding.linear_bound (c := 8) fun x => by
    simpa [Nat.card_eq_fintype_card] using (length_word x).1
  le_card := Encoding.linear_bound (c := 2) fun x => by
    simpa [Nat.card_eq_fintype_card] using (length_word x).2

theorem encoding_size : encoding.size = Problem.size := rfl

theorem enc_lt (x : Problem.Instance) (i j : Fin (word x).length) :
    Lt (A := encoding.Univ x) i j ↔ i < j :=
  show decide (i < j) = true ↔ i < j from decide_eq_true_iff

theorem enc_symAt (x : Problem.Instance) (i : Fin (word x).length) (s : Sym) :
    SymAt (A := encoding.Univ x) i s ↔
      (((word x).get i = .b1 ↔ s = .b1) ∧ ((word x).get i = .s0 ↔ s = .s0) ∧
        ((word x).get i = .s1 ↔ s = .s1) ∧ ((word x).get i = .s2 ↔ s = .s2) ∧
        ((word x).get i = .s3 ↔ s = .s3) ∧ ((word x).get i = .s4 ↔ s = .s4)) :=
  and_congr (iff_congr beq_iff_eq Iff.rfl) (and_congr (iff_congr beq_iff_eq Iff.rfl)
    (and_congr (iff_congr beq_iff_eq Iff.rfl) (and_congr (iff_congr beq_iff_eq Iff.rfl)
      (and_congr (iff_congr beq_iff_eq Iff.rfl) (iff_congr beq_iff_eq Iff.rfl)))))

theorem spells_encoding (x : Problem.Instance) : Spells (encoding.Univ x) (word x) := by
  refine ⟨id, Function.bijective_id, fun i j => (enc_lt x i j).symm, fun i => ?_⟩
  exact (enc_symAt x i _).mpr (by simp)

theorem wf_encoding (x : Problem.Instance) : WF (encoding.Univ x) := by
  show (∀ a : Fin (word x).length, ¬Lt (A := encoding.Univ x) a a) ∧
    (∀ a b c : Fin (word x).length, Lt (A := encoding.Univ x) a b →
      Lt (A := encoding.Univ x) b c → Lt (A := encoding.Univ x) a c) ∧
    (∀ a b : Fin (word x).length, Lt (A := encoding.Univ x) a b ∨ a = b ∨
      Lt (A := encoding.Univ x) b a) ∧
    ∀ a : Fin (word x).length, AtMostOneSym (A := encoding.Univ x) a
  simp only [enc_lt]
  refine ⟨fun a => lt_irrefl a, fun a b c => lt_trans, fun a b => lt_trichotomy a b,
    fun a => atMostOneSym_of_symAt ((enc_symAt x a ((word x).get a)).mpr (by simp))⟩

/-- **The encoding is faithful**: an instance is a yes-instance exactly when its encoding
is well-formed and a yes-instance of `problem`. -/
theorem faithful : encoding.Faithful Problem.IsYes (wellFormed ⊓ problem) := by
  intro x
  rw [DecisionProblem.min_holds, problem_iff_of_spells (spells_encoding x), parse_word]
  exact ⟨fun h => ⟨(realize_wfSentence _).mpr (wf_encoding x), h⟩, And.right⟩

/-! ### The decoding -/

section Decoder

variable (S : FinPresentation Spec.L)

/-- The order of positions of a presented structure. -/
def ltB (x y : Fin S.card) : Bool := S.relBool slLt ![x, y]

/-- The letter carried by a position (`b0` when no letter predicate holds; on
well-formed structures at most one does). -/
def symB (x : Fin S.card) : Sym :=
  if S.relBool slOne ![x] then .b1
  else if S.relBool slSep0 ![x] then .s0
  else if S.relBool slSep1 ![x] then .s1
  else if S.relBool slSep2 ![x] then .s2
  else if S.relBool slSep3 ![x] then .s3
  else if S.relBool slSep4 ![x] then .s4
  else .b0

/-- No position carries two letters, as a computation. -/
def amoB (x : Fin S.card) : Bool :=
  (List.count true [S.relBool slOne ![x], S.relBool slSep0 ![x], S.relBool slSep1 ![x],
    S.relBool slSep2 ![x], S.relBool slSep3 ![x], S.relBool slSep4 ![x] ]) ≤ 1

/-- Well-formedness, as a computation. -/
def wfB : Bool :=
  decide (∀ x : Fin S.card, ltB S x x = false) &&
  decide (∀ x y z : Fin S.card, ltB S x y = true → ltB S y z = true → ltB S x z = true) &&
  decide (∀ x y : Fin S.card, ltB S x y = true ∨ x = y ∨ ltB S y x = true) &&
  decide (∀ x : Fin S.card, amoB S x = true)

/-- The positions of a presented structure, sorted along its order. -/
def sortB : List (Fin S.card) :=
  (List.finRange S.card).mergeSort fun x y => ltB S x y || decide (x = y)

/-- The word spelled by a presented structure. -/
def wordB : List Sym := (sortB S).map (symB S)

/-- The decoder: on a well-formed presented structure, read the word it spells. -/
def decode : Option Problem.Instance :=
  if wfB S then some (parse (wordB S)) else none

theorem amoB_iff (x : Fin S.card) : amoB S x = true ↔ AtMostOneSym x := by
  unfold amoB AtMostOneSym One Sep0 Sep1 Sep2 Sep3 Sep4
  simp only [FinPresentation.relMap_iff]
  generalize S.relBool slOne ![x] = a
  generalize S.relBool slSep0 ![x] = b
  generalize S.relBool slSep1 ![x] = c
  generalize S.relBool slSep2 ![x] = d
  generalize S.relBool slSep3 ![x] = e
  generalize S.relBool slSep4 ![x] = f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem wfB_iff : wfB S = true ↔ WF (Fin S.card) := by
  rw [wfB]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  unfold WF Lt ltB
  simp only [FinPresentation.relMap_iff, amoB_iff, Bool.not_eq_true]

theorem symAt_symB (x : Fin S.card) (h : AtMostOneSym x) : SymAt x (symB S x) := by
  unfold AtMostOneSym One Sep0 Sep1 Sep2 Sep3 Sep4 at h
  unfold SymAt symB One Sep0 Sep1 Sep2 Sep3 Sep4
  simp only [FinPresentation.relMap_iff] at h ⊢
  revert h
  generalize S.relBool slOne ![x] = a
  generalize S.relBool slSep0 ![x] = b
  generalize S.relBool slSep1 ![x] = c
  generalize S.relBool slSep2 ![x] = d
  generalize S.relBool slSep3 ![x] = e
  generalize S.relBool slSep4 ![x] = f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem spells_wordB (h : WF (Fin S.card)) : Spells (Fin S.card) (wordB S) := by
  obtain ⟨hirr, htr, htot, hamo⟩ := h
  have hlt : ∀ x y : Fin S.card, Lt x y ↔ ltB S x y = true := fun x y => Iff.rfl
  set l := sortB S with hl
  have hperm : l.Perm (List.finRange S.card) := List.mergeSort_perm _ _
  have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
  have hmem : ∀ y, y ∈ l := fun y => hperm.mem_iff.mpr (List.mem_finRange y)
  have hsorted : l.Pairwise fun x y => (ltB S x y || decide (x = y)) = true := by
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hab hbc ⊢
      rcases hab with hab | rfl
      · rcases hbc with hbc | rfl
        · exact Or.inl ((hlt _ _).mp (htr _ _ _ ((hlt _ _).mpr hab) ((hlt _ _).mpr hbc)))
        · exact Or.inl hab
      · exact hbc
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rcases htot a b with h | h | h
      · simp [(hlt _ _).mp h]
      · simp [h]
      · simp [(hlt _ _).mp h]
  have hstrict : l.Pairwise fun x y => Lt x y := by
    refine (hsorted.and (List.nodup_iff_pairwise_ne.mp hnd)).imp ?_
    rintro a b ⟨h1, h2⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact (hlt _ _).mpr h1
    · exact absurd h1 h2
  have hlen : (wordB S).length = l.length := by simp [wordB, l]
  let f : Fin (wordB S).length → Fin S.card := fun i => l.get (Fin.cast hlen i)
  have hmono : ∀ i j : Fin (wordB S).length, i < j → Lt (f i) (f j) := by
    intro i j hij
    exact List.pairwise_iff_get.mp hstrict (Fin.cast hlen i) (Fin.cast hlen j) hij
  refine ⟨f, ⟨fun i j hij => ?_, fun y => ?_⟩, fun i j => ⟨hmono i j, fun h => ?_⟩, fun i => ?_⟩
  · have := (List.Nodup.get_inj_iff hnd).mp hij
    ext
    simpa [Fin.ext_iff] using this
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hmem y)
    refine ⟨Fin.cast hlen.symm i, ?_⟩
    rw [← hi]
    simp [f]
  · rcases lt_trichotomy i j with hij | rfl | hij
    · exact hij
    · exact absurd h (hirr _)
    · exact absurd (htr _ _ _ h (hmono j i hij)) (hirr _)
  · have : (wordB S).get i = symB S (f i) := by
      show (wordB S)[i.1] = symB S l[i.1]
      simp [wordB, l]
    rw [this]
    exact symAt_symB S _ (hamo _)

theorem decode_sound (x : Problem.Instance) (hx : x ∈ decode S) :
    (Problem.IsYes x ↔ problem (Fin S.card)) := by
  unfold decode at hx
  split at hx
  · next h =>
    rw [Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (problem_iff_of_spells (spells_wordB S ((wfB_iff S).mp h))).symm
  · exact absurd hx (by simp)

theorem decode_total (_hpos : 0 < S.card) (hW : wellFormed (Fin S.card)) :
    (decode S).isSome := by
  have h : wfB S = true := (wfB_iff S).mpr ((realize_wfSentence _).mp hW)
  simp [decode, h]

end Decoder

/-- **The decoding**: well-formed presented structures are read back into instances,
equidecided with them. -/
def decoding : Decoding Spec.L wellFormed Problem.IsYes problem where
  dec := decode
  sound := decode_sound
  total := decode_total

/-! ### Running the encoder and the decoder -/

/-- A small instance: the query `q(x₁) :- R₅(x₁, x₂), R₅(x₂, x₃)`, one positive and two
negative examples, and a candidate with one more atom. -/
def exampleInstance : Problem.Instance :=
  { query := ⟨[1], [⟨5, [1, 2]⟩, ⟨5, [2, 3]⟩]⟩
    pos := [⟨[⟨5, [10, 11]⟩, ⟨5, [11, 12]⟩], [10]⟩]
    neg := [⟨[⟨5, [7, 8]⟩], [8]⟩, ⟨[], [0]⟩]
    candidate := ⟨[1], [⟨5, [1, 2]⟩, ⟨5, [2, 3]⟩, ⟨5, [3, 1000]⟩]⟩ }

/-- The encoded structure of an instance, as a presented structure. -/
def presentEncoding (x : Problem.Instance) : FinPresentation Spec.L :=
  ⟨(word x).length, fun R v => encoding.relBool x R v⟩

/-- The same structure with its positions renumbered in reverse. -/
def presentEncodingRev (x : Problem.Instance) : FinPresentation Spec.L :=
  ⟨(word x).length, fun R v => encoding.relBool x R (fun k => Fin.rev (v k))⟩

#guard decode (presentEncoding exampleInstance) == some exampleInstance
#guard decode (presentEncodingRev exampleInstance) == some exampleInstance
#guard (word exampleInstance).length ≤ 8 * (Problem.size exampleInstance + 1)

end Spec

/-- Theorem 5.15(3) of the paper, with the closing sentence of the theorem, for
⪯^edit-dist-specialization-verification: the problem is in Σ^p_3 and Π^p_2-hard. -/
def MainStatement : Prop :=
  ((Spec.wellFormed ⊓ Spec.problem) ∈ DescriptiveComplexity.SigmaP 3) ∧
  DescriptiveComplexity.ComplexityClass.Hard (DescriptiveComplexity.PiP 2) (Spec.wellFormed ⊓ Spec.problem)
