import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax

/-!
# APPROX(q, Σ, ε) on finite structures

Kolaitis, Pardal, Virtema, Wijsen, *Rewriting Consistent Answers on Annotated Data*
(PODS 2025), Corollary 5.2, second item, stated with the DescriptiveComplexity library for
the family of decision problems of `Problem.lean` (one problem for each fixed part
`q : Problem.Param`).

* `Spec.L q`: the vocabulary, with symbols `le` (binary), `fact` (unary), `rel`, `arg`,
  `annBit` (binary) and `argBit` (ternary). It does not depend on `q`.
* `Spec.encoding q`: an instance `D` (a list of facts `(R, t, n)`) is encoded on the
  universe `Fin (size D + bound q)`, ordered by `le` as `Fin` is. Every element serves as an
  index: `fact j` marks the indices `j` of the facts of the list; `rel j k` holds for
  `k < min R (bound q)` (the relation symbol `R` of the `j`-th fact, capped at
  `bound q = 1 + max relation symbol of q`, written in unary as the size of a marked set);
  `arg j i` marks the positions `i` of the tuple `t` of the `j`-th fact; `argBit j i p` and
  `annBit j p` give bit `p` of the entry at position `i` of `t` and of the annotation `n`
  (binary, place value `2 ^ p` for the element `p`).
* `Spec.readNat q S`: the instance read from a presentation `S` along the order of `Fin`.
* `Spec.problem q`: the structure is isomorphic to a presentation whose `le` is the order of
  `Fin`, and the instance read from that presentation is a yes-instance.
* `Spec.wfSentence q`: `le` is a linear order; `fact`, `rel j ·` and `arg j ·` are initial
  segments of it; `rel`, `arg`, `argBit` and `annBit` only occur on facts and on tuple
  positions of facts; no fact has more than `bound q` elements marked by `rel`.
* `Spec.decoding q`: sort the elements of a presented structure by their rank in `le` and
  read the instance; on a structure whose `le` is not a linear order, return the empty
  instance (which is not valid).
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-! ## The vocabulary -/

/-- The relation symbols of the vocabulary. -/
inductive Sym : ℕ → Type
  | le : Sym 2
  | fact : Sym 1
  | rel : Sym 2
  | arg : Sym 2
  | argBit : Sym 3
  | annBit : Sym 2
  deriving DecidableEq

/-- The relational vocabulary of encoded N-databases. -/
protected def lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Sym⟩

instance : Spec.lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The vocabulary, for the fixed part `q` (it does not depend on `q`). -/
abbrev L (_ : Problem.Param) : FirstOrder.Language.{0, 0} := Spec.lang

instance (q : Problem.Param) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-! ## The cap on relation symbols -/

/-- The largest relation symbol of a query (`0` for the empty query). -/
def maxRel (q : Problem.Query) : ℕ := q.foldr (fun a m => max a.rel m) 0

/-- The cap on relation symbols: one more than every relation symbol of `q`. -/
def bound (q : Problem.Param) : ℕ := maxRel q.q + 1

/-- A fact with its relation symbol capped at `bound q`. -/
def capFact (q : Problem.Param) (f : ℕ × List ℕ × ℕ) : ℕ × List ℕ × ℕ :=
  (min f.1 (bound q), f.2)

/-- An instance with every relation symbol capped at `bound q`. -/
def capInst (q : Problem.Param) (D : Problem.Instance) : Problem.Instance :=
  ⟨D.facts.map (capFact q)⟩

/-! ## The encoding -/

/-- The number of elements of the encoded structure: the size of the instance plus
the cap on relation symbols. -/
def univSize (q : Problem.Param) (D : Problem.Instance) : ℕ := Problem.size D + bound q

/-- The `j`-th fact of an instance, or `(0, [], 0)` past the end of the list. -/
def factAt (D : Problem.Instance) (j : ℕ) : ℕ × List ℕ × ℕ := D.facts.getD j (0, [], 0)

/-- The relations of the encoded structure, on the universe `Fin (univSize q D)`:
* `le x y`: `x ≤ y`;
* `fact j`: `j` is the index of a fact of the list;
* `rel j k`: `k < min R (bound q)`, for the relation symbol `R` of the `j`-th fact;
* `arg j i`: the tuple of the `j`-th fact has an entry at position `i`;
* `argBit j i p`: bit `p` of the entry at position `i` of the tuple of the `j`-th fact is `1`;
* `annBit j p`: bit `p` of the annotation of the `j`-th fact is `1`. -/
def relB (q : Problem.Param) (D : Problem.Instance) :
    ∀ {n}, (L q).Relations n → (Fin n → Fin (univSize q D)) → Bool
  | _, .le => fun x => decide (x 0 ≤ x 1)
  | _, .fact => fun x => decide ((x 0 : ℕ) < D.facts.length)
  | _, .rel => fun x => decide ((x 1 : ℕ) < min (factAt D (x 0)).1 (bound q))
  | _, .arg => fun x => decide ((x 1 : ℕ) < (factAt D (x 0)).2.1.length)
  | _, .argBit => fun x => ((factAt D (x 0)).2.1.getD (x 1) 0).testBit (x 2)
  | _, .annBit => fun x => (factAt D (x 0)).2.2.testBit (x 1)

/-- The cap is positive. -/
theorem one_le_bound (q : Problem.Param) : 1 ≤ bound q := Nat.le_add_left 1 _

/-- The encoding of instances. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ D := Fin (univSize q D)
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool D := relB q D
  card_le := Encoding.linear_bound (c := bound q) fun D => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, univSize]
    have := one_le_bound q
    nlinarith
  le_card := Encoding.linear_bound (c := 1) fun D => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, univSize]
    omega

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Reading a presented structure along the order of `Fin` -/

/-- The number of elements satisfying a test. -/
def cnt {n : ℕ} (p : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => p i = true).card

/-- The number whose bit `p` is the test at the `p`-th element. -/
def num {n : ℕ} (b : Fin n → Bool) : ℕ := ∑ p : Fin n, if b p then 2 ^ (p : ℕ) else 0

/-- The `j`-th fact of a presented structure, read along the order of `Fin`. -/
def readFact (q : Problem.Param) (S : FinPresentation (L q)) (j : Fin S.card) :
    ℕ × List ℕ × ℕ :=
  (cnt fun k => S.relBool (n := 2) Sym.rel ![j, k],
   (List.range (cnt fun i => S.relBool (n := 2) Sym.arg ![j, i])).map fun i =>
      if h : i < S.card then num fun p => S.relBool (n := 3) Sym.argBit ![j, ⟨i, h⟩, p]
      else 0,
   num fun p => S.relBool (n := 2) Sym.annBit ![j, p])

/-- The instance of a presented structure, read along the order of `Fin`. -/
def readNat (q : Problem.Param) (S : FinPresentation (L q)) : Problem.Instance :=
  ⟨(List.range (cnt fun j => S.relBool (n := 1) Sym.fact ![j])).map fun j =>
      if h : j < S.card then readFact q S ⟨j, h⟩ else (0, [], 0)⟩

/-- The presentation of an encoded instance. -/
def presOf (q : Problem.Param) (D : Problem.Instance) : FinPresentation (L q) :=
  ⟨univSize q D, relB q D⟩

/-! ### Reading an encoded instance -/

/-- The number of elements of `Fin M` below `k ≤ M` is `k`. -/
theorem cnt_lt {M k : ℕ} (h : k ≤ M) : cnt (fun j : Fin M => decide ((j : ℕ) < k)) = k := by
  simp only [cnt, decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]
  omega

/-- Summing the place values of the bits of `v` below `M` gives `v % 2 ^ M`. -/
theorem num_eq_mod (v : ℕ) :
    ∀ M : ℕ, (∑ p : Fin M, if v.testBit p then 2 ^ (p : ℕ) else 0) = v % 2 ^ M
  | 0 => by simp [Nat.mod_one]
  | M + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [num_eq_mod v M, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ M) with h | h <;> simp [h]

/-- The bits of `v < 2 ^ M` below `M` read back as `v`. -/
theorem num_eq {v M : ℕ} (h : v < 2 ^ M) : num (fun p : Fin M => v.testBit p) = v := by
  exact (num_eq_mod v M).trans (Nat.mod_eq_of_lt h)

/-- Every number takes at least one bit. -/
theorem one_le_numLen (n : ℕ) : 1 ≤ Problem.numLen n := le_max_left _ _

/-- A number is below two to the power of its length. -/
theorem lt_two_pow_numLen (n : ℕ) : n < 2 ^ Problem.numLen n :=
  lt_of_lt_of_le n.lt_size_self (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

/-- The size of one fact. -/
def factSize (f : ℕ × List ℕ × ℕ) : ℕ :=
  1 + Problem.numLen f.1 + (f.2.1.map Problem.numLen).sum + Problem.numLen f.2.2

/-- The size of an instance is the sum of the sizes of its facts. -/
theorem size_eq (D : Problem.Instance) : Problem.size D = (D.facts.map factSize).sum := rfl

/-- A fact is no larger than the instance. -/
theorem factSize_le {D : Problem.Instance} {f} (hf : f ∈ D.facts) :
    factSize f ≤ Problem.size D := by
  rw [size_eq]
  exact List.le_sum_of_mem (List.mem_map_of_mem hf)

/-- The number of facts is at most the size. -/
theorem length_le_size (D : Problem.Instance) : D.facts.length ≤ Problem.size D := by
  rw [size_eq]
  calc D.facts.length = (D.facts.map factSize).length := (List.length_map _).symm
    _ ≤ _ := List.length_le_sum_of_one_le _ (by
      intro i hi
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hi
      simp only [factSize]
      omega)

/-- The length of a tuple is at most the size. -/
theorem tuple_length_le {D : Problem.Instance} {f} (hf : f ∈ D.facts) :
    f.2.1.length ≤ Problem.size D := by
  refine le_trans ?_ (factSize_le hf)
  calc f.2.1.length = (f.2.1.map Problem.numLen).length := (List.length_map _).symm
    _ ≤ (f.2.1.map Problem.numLen).sum := List.length_le_sum_of_one_le _ (by
      intro i hi
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hi
      exact one_le_numLen x)
    _ ≤ factSize f := by simp only [factSize]; omega

/-- Every entry of a tuple fits in `M ≥ size` bits. -/
theorem entry_lt {D : Problem.Instance} {f} (hf : f ∈ D.facts) {x} (hx : x ∈ f.2.1) (M : ℕ)
    (hM : Problem.size D ≤ M) : x < 2 ^ M := by
  refine lt_of_lt_of_le (lt_two_pow_numLen x) (Nat.pow_le_pow_right (by norm_num) ?_)
  refine le_trans ?_ (le_trans (factSize_le hf) hM)
  have : Problem.numLen x ≤ (f.2.1.map Problem.numLen).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hx)
  simp only [factSize]
  omega

/-- Every annotation fits in `M ≥ size` bits. -/
theorem ann_lt {D : Problem.Instance} {f} (hf : f ∈ D.facts) (M : ℕ)
    (hM : Problem.size D ≤ M) : f.2.2 < 2 ^ M := by
  refine lt_of_lt_of_le (lt_two_pow_numLen _) (Nat.pow_le_pow_right (by norm_num) ?_)
  refine le_trans ?_ (le_trans (factSize_le hf) hM)
  simp only [factSize]
  omega

/-- Reading a fact of an encoded instance. -/
theorem readFact_presOf (q : Problem.Param) (D : Problem.Instance) (j : ℕ)
    (hj : j < D.facts.length) (hj' : j < (presOf q D).card) :
    readFact q (presOf q D) ⟨j, hj'⟩ = capFact q D.facts[j] := by
  have hmem : D.facts[j] ∈ D.facts := List.getElem_mem hj
  have hfa : factAt D j = D.facts[j] := by simp [factAt, List.getD_eq_getElem?_getD, hj]
  have hM : Problem.size D ≤ univSize q D := Nat.le_add_right _ _
  simp only [readFact, presOf, capFact]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [relB, Matrix.cons_val_zero, Matrix.cons_val_one, hfa]
    exact cnt_lt (le_trans (min_le_right _ _) (Nat.le_add_left _ _))
  · simp only [relB, Matrix.cons_val_zero, Matrix.cons_val_one, hfa]
    rw [cnt_lt (le_trans (tuple_length_le hmem) hM)]
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range]
    have hi' : i < D.facts[j].2.1.length := by simpa using hi
    have hi'' : i < univSize q D := lt_of_lt_of_le hi' (le_trans (tuple_length_le hmem) hM)
    simp only [hi'', ↓reduceDIte]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact num_eq (entry_lt hmem (List.getElem_mem hi') _ hM)
  · simp only [relB, Matrix.cons_val_zero, Matrix.cons_val_one, hfa]
    exact num_eq (ann_lt hmem _ hM)

/-- Reading the encoding of an instance gives back the instance, with its relation
symbols capped. -/
theorem readNat_presOf (q : Problem.Param) (D : Problem.Instance) :
    readNat q (presOf q D) = capInst q D := by
  have hM : Problem.size D ≤ univSize q D := Nat.le_add_right _ _
  have hlen : cnt (fun j => (presOf q D).relBool (n := 1) Sym.fact ![j]) = D.facts.length := by
    simp only [presOf, relB, Matrix.cons_val_zero]
    exact cnt_lt (le_trans (length_le_size D) hM)
  simp only [readNat, capInst, hlen]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.getElem_map, List.getElem_range]
  have hj' : j < D.facts.length := by simpa using hj
  have hj'' : j < (presOf q D).card := lt_of_lt_of_le hj' (le_trans (length_le_size D) hM)
  simp only [hj'', ↓reduceDIte]
  exact readFact_presOf q D j hj' _


/-! ## The problem on finite structures -/

/-- A presentation is sorted when its relation `le` is the order of `Fin`. -/
def Sorted (q : Problem.Param) (S : FinPresentation (L q)) : Prop :=
  ∀ a b : Fin S.card, S.relBool (n := 2) Sym.le ![a, b] = true ↔ a ≤ b

/-- Composing with a pair. -/
theorem comp_vec2 {α β : Type} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i
  fin_cases i <;> rfl

/-- Two sorted presentations related by an isomorphism read as the same instance. -/
theorem readNat_eq_of_equiv (q : Problem.Param) {S S' : FinPresentation (L q)}
    (hS : Sorted q S) (hS' : Sorted q S') (f : Fin S.card ≃[L q] Fin S'.card) :
    readNat q S = readNat q S' := by
  have hle : ∀ a b, a ≤ b ↔ f a ≤ f b := fun a b => by
    rw [← hS, ← hS']
    have h := f.map_rel (Sym.le : (L q).Relations 2) ![a, b]
    rw [comp_vec2] at h
    exact h.symm
  have hmono : StrictMono f := fun a b hab =>
    lt_of_le_of_ne ((hle a b).mp hab.le) (fun h => hab.ne (f.injective h))
  have hcard : S.card = S'.card := by
    simpa using Fintype.card_congr f.toEquiv
  have hval : ∀ x, ((f x : Fin S'.card) : ℕ) = x := by
    intro x
    have h := congrFun (StrictMono.eq_id (f := fun y : Fin S.card => Fin.cast hcard.symm (f y))
      (fun a b hab => (Fin.lt_def.mp (hmono hab) :))) x
    exact congrArg Fin.val h
  have hr0 : ∀ {k} (R : (L q).Relations k) (x : Fin k → Fin S.card),
      S.relBool R x = S'.relBool R (f ∘ x) := fun R x =>
    Bool.eq_iff_iff.mpr (f.map_rel R x).symm
  obtain ⟨n, r⟩ := S
  obtain ⟨n', r'⟩ := S'
  simp only at hcard
  subst hcard
  have hr : ∀ {k} (R : (L q).Relations k) (x : Fin k → Fin n), r R x = r' R x := by
    intro k R x
    have hx : (fun i => f (x i)) = x := funext fun i => Fin.ext (hval (x i))
    have h := hr0 R x
    simp only [Function.comp_def, hx] at h
    exact h
  have : @r = @r' := by
    funext k R x
    exact hr R x
  subst this
  rfl

/-- The problem on finite structures: the structure is isomorphic to a sorted
presentation (its relation `le` is a linear order), and the instance read from it along
that order is a yes-instance. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds A _ := ∃ S : FinPresentation (L q), Sorted q S ∧ Nonempty (A ≃[L q] Fin S.card) ∧
    Problem.IsYes q (readNat q S)
  iso_invariant e :=
    ⟨fun ⟨S, hS, ⟨f⟩, hy⟩ => ⟨S, hS, ⟨f.comp e.symm⟩, hy⟩,
     fun ⟨S, hS, ⟨f⟩, hy⟩ => ⟨S, hS, ⟨f.comp e⟩, hy⟩⟩

/-! ### Capping relation symbols does not change the answer -/

/-- Every relation symbol of a query is at most `maxRel`. -/
theorem rel_le_maxRel : ∀ {l : Problem.Query} {a : Problem.Atom}, a ∈ l → a.rel ≤ maxRel l
  | [], _, h => by simp at h
  | b :: l, a, h => by
    simp only [maxRel, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (rel_le_maxRel h) (le_max_right _ _)

/-- Capping changes nothing when every relation symbol is below the cap. -/
theorem capInst_eq_self {q : Problem.Param} {D : Problem.Instance}
    (h : ∀ f ∈ D.facts, f.1 < bound q) : capInst q D = D := by
  obtain ⟨l⟩ := D
  simp only [capInst, Problem.Instance.mk.injEq]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun f hf => ?_
  simp [capFact, (h f hf).le]

/-- In a valid instance every relation symbol is below the cap. -/
theorem valid_lt_bound {q : Problem.Param} {D : Problem.Instance}
    (h : Problem.Valid q.q D) : ∀ f ∈ D.facts, f.1 < bound q := by
  intro f hf
  obtain ⟨a, ha, hrel, -⟩ := h.1 f hf
  rw [← hrel]
  exact Nat.lt_succ_of_le (rel_le_maxRel ha)

/-- Capping relation symbols does not change the answer. -/
theorem isYes_capInst_iff (q : Problem.Param) (D : Problem.Instance) :
    Problem.IsYes q (capInst q D) ↔ Problem.IsYes q D := by
  constructor
  · intro h
    have hlt := valid_lt_bound h.1
    have hD : ∀ f ∈ D.facts, f.1 < bound q := by
      intro f hf
      have := hlt (capFact q f) (List.mem_map_of_mem hf)
      simp only [capFact] at this
      exact lt_of_not_ge fun hge => by simp [min_eq_right hge] at this
    rwa [capInst_eq_self hD] at h
  · intro h
    rwa [capInst_eq_self (valid_lt_bound h.1)]

/-! ### Faithfulness of the encoding -/

/-- The encoded structure of an instance is its presentation. -/
def presEquiv (q : Problem.Param) (D : Problem.Instance) :
    Fin (presOf q D).card ≃[L q] (encoding q).Univ D where
  toEquiv := Equiv.refl _
  map_fun' := fun {_} f _ => isEmptyElim f
  map_rel' := fun _ _ => Iff.rfl

/-- The presentation of an encoded instance is sorted. -/
theorem sorted_presOf (q : Problem.Param) (D : Problem.Instance) : Sorted q (presOf q D) := by
  intro a b
  exact decide_eq_true_iff

/-- The problem on an encoded instance is the concrete question. -/
theorem problem_encoding_iff (q : Problem.Param) (D : Problem.Instance) :
    problem q ((encoding q).Univ D) ↔ Problem.IsYes q D := by
  constructor
  · rintro ⟨S, hS, ⟨f⟩, hy⟩
    rwa [← readNat_eq_of_equiv q (sorted_presOf q D) hS (f.comp (presEquiv q D)),
      readNat_presOf, isYes_capInst_iff] at hy
  · intro h
    exact ⟨presOf q D, sorted_presOf q D, ⟨(presEquiv q D).symm⟩,
      by rwa [readNat_presOf, isYes_capInst_iff]⟩


/-! ## Well-formedness -/

/-- The symbol `le`. -/
abbrev sLe (q : Problem.Param) : (L q).Relations 2 := Sym.le
/-- The symbol `fact`. -/
abbrev sFact (q : Problem.Param) : (L q).Relations 1 := Sym.fact
/-- The symbol `rel`. -/
abbrev sRel (q : Problem.Param) : (L q).Relations 2 := Sym.rel
/-- The symbol `arg`. -/
abbrev sArg (q : Problem.Param) : (L q).Relations 2 := Sym.arg
/-- The symbol `argBit`. -/
abbrev sArgBit (q : Problem.Param) : (L q).Relations 3 := Sym.argBit
/-- The symbol `annBit`. -/
abbrev sAnnBit (q : Problem.Param) : (L q).Relations 2 := Sym.annBit

/-- `le` is a linear order. -/
noncomputable def wfOrder (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ x, (sLe q)(x, x)) ∧ (∀ x y z, (sLe q)(x, y) ∧ (sLe q)(y, z) → (sLe q)(x, z)) ∧
    (∀ x y, (sLe q)(x, y) ∧ (sLe q)(y, x) → x ≐ y) ∧ (∀ x y, (sLe q)(x, y) ∨ (sLe q)(y, x))

/-- The shape of the relations: facts, relation counters and tuple positions form initial
segments of the order, and bits only occur on facts and on tuple positions of facts. -/
noncomputable def wfShape (q : Problem.Param) : (L q).Sentence :=
  fo% (∀ j j', (sFact q)(j) ∧ (sLe q)(j', j) → (sFact q)(j')) ∧
    (∀ j k k', (sRel q)(j, k) ∧ (sLe q)(k', k) → (sRel q)(j, k')) ∧
    (∀ j k, (sRel q)(j, k) → (sFact q)(j)) ∧
    (∀ j i i', (sArg q)(j, i) ∧ (sLe q)(i', i) → (sArg q)(j, i')) ∧
    (∀ j i, (sArg q)(j, i) → (sFact q)(j)) ∧
    (∀ j i p, (sArgBit q)(j, i, p) → (sArg q)(j, i)) ∧
    (∀ j p, (sAnnBit q)(j, p) → (sFact q)(j))

/-- No fact has more than `bound q` relation counters: there are no `bound q + 1` pairwise
distinct elements `k` with `rel j k`. -/
noncomputable def wfRelBound (q : Problem.Param) : (L q).Sentence :=
  Formula.iAlls (Fin 1) (∼ (Formula.iExs (Fin (bound q + 1))
    ((Formula.iInf fun p : {p : Fin (bound q + 1) × Fin (bound q + 1) // p.1 ≠ p.2} =>
        ∼ (Term.equal (Term.var (Sum.inr p.1.1)) (Term.var (Sum.inr p.1.2)))) ⊓
      Formula.iInf fun i : Fin (bound q + 1) =>
        Relations.formula₂ (sRel q) (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inr i)))))

/-- The well-formedness sentence. -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  wfOrder q ⊓ wfShape q ⊓ wfRelBound q

/-- The structures satisfying `wfSentence q`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- Realizing a triple of terms. -/
theorem realize_vec3 {q : Problem.Param} {α A : Type} [(L q).Structure A] (v : α → A)
    (a b c : (L q).Term α) :
    (fun i => Term.realize v (![a, b, c] i)) = ![a.realize v, b.realize v, c.realize v] := by
  funext i
  fin_cases i <;> rfl

/-- Past the end of the list, `factAt` is the default fact. -/
theorem factAt_eq_default {D : Problem.Instance} {j : ℕ} (h : D.facts.length ≤ j) :
    factAt D j = (0, [], 0) := by
  unfold factAt
  rw [List.getD_eq_default _ _ h]

/-- The position of an element of an encoded structure in the order of `Fin`. -/
def pos {q : Problem.Param} {D : Problem.Instance} (a : (encoding q).Univ D) : ℕ :=
  Fin.val (n := univSize q D) a

/-- Elements of an encoded structure are determined by their position. -/
theorem pos_injective {q : Problem.Param} {D : Problem.Instance} {a b : (encoding q).Univ D}
    (h : pos a = pos b) : a = b := Fin.ext h

section EncodedRelations

variable {q : Problem.Param} {D : Problem.Instance}

/-- `le` on an encoded structure. -/
theorem enc_le (a b : (encoding q).Univ D) : RelMap (sLe q) ![a, b] ↔ pos a ≤ pos b :=
  decide_eq_true_iff

/-- `fact` on an encoded structure. -/
theorem enc_fact (j : (encoding q).Univ D) :
    RelMap (sFact q) ![j] ↔ pos j < D.facts.length :=
  decide_eq_true_iff

/-- `rel` on an encoded structure. -/
theorem enc_rel (j k : (encoding q).Univ D) :
    RelMap (sRel q) ![j, k] ↔ pos k < min (factAt D (pos j)).1 (bound q) :=
  decide_eq_true_iff

/-- `arg` on an encoded structure. -/
theorem enc_arg (j i : (encoding q).Univ D) :
    RelMap (sArg q) ![j, i] ↔ pos i < (factAt D (pos j)).2.1.length :=
  decide_eq_true_iff

/-- `argBit` on an encoded structure. -/
theorem enc_argBit (j i p : (encoding q).Univ D) :
    RelMap (sArgBit q) ![j, i, p] ↔ ((factAt D (pos j)).2.1.getD (pos i) 0).testBit (pos p) :=
  Iff.rfl

/-- `annBit` on an encoded structure. -/
theorem enc_annBit (j p : (encoding q).Univ D) :
    RelMap (sAnnBit q) ![j, p] ↔ (factAt D (pos j)).2.2.testBit (pos p) :=
  Iff.rfl

end EncodedRelations

/-- Every encoded instance is well-formed. -/
theorem wellFormed_encoding (q : Problem.Param) (D : Problem.Instance) :
    wellFormed q ((encoding q).Univ D) := by
  simp only [wellFormed, DecisionProblem.ofSentence_holds, wfSentence, wfOrder, wfShape,
    wfRelBound, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_not,
    Formula.realize_iInf, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    enc_le, enc_fact, enc_rel, enc_arg, enc_argBit, enc_annBit]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> intro i
  · exact le_rfl
  · exact fun h => le_trans h.1 h.2
  · exact fun h => pos_injective (le_antisymm h.1 h.2)
  · exact le_total _ _
  · exact fun h => lt_of_le_of_lt h.2 h.1
  · exact fun h => lt_of_le_of_lt h.2 h.1
  · intro h
    by_contra hj
    rw [factAt_eq_default (le_of_not_gt hj)] at h
    simp at h
  · exact fun h => lt_of_le_of_lt h.2 h.1
  · intro h
    by_contra hj
    rw [factAt_eq_default (le_of_not_gt hj)] at h
    simp at h
  · intro h
    by_contra hj
    rw [List.getD_eq_default _ _ (le_of_not_gt hj)] at h
    simp at h
  · intro h
    by_contra hj
    rw [factAt_eq_default (le_of_not_gt hj)] at h
    simp at h
  · rintro ⟨k, hinj, hk⟩
    let g : Fin (bound q + 1) → Fin (bound q) := fun b =>
      ⟨pos (k b), lt_of_lt_of_le (hk b) (min_le_right _ _)⟩
    have hg : Function.Injective g := by
      intro a b hab
      by_contra hne
      exact hinj ⟨(a, b), hne⟩ (pos_injective (congrArg Fin.val hab :))
    have := Fintype.card_le_of_injective g hg
    simp at this

/-! ## Faithfulness -/

/-- The encoding is faithful for the problem on well-formed structures. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun D =>
  (problem_encoding_iff q D).symm.trans
    ⟨fun h => (DecisionProblem.min_holds _ _ _).mpr ⟨wellFormed_encoding q D, h⟩,
     fun h => ((DecisionProblem.min_holds _ _ _).mp h).2⟩

/-! ## The decoding -/

section Decoder

variable (q : Problem.Param) (S : FinPresentation (L q))

/-- The relation `le` of a presentation. -/
def leB (a b : Fin S.card) : Bool := S.relBool (n := 2) Sym.le ![a, b]

/-- The relation `le` of a presentation is a linear order. -/
def IsLin : Prop :=
  ∀ a b c : Fin S.card, leB q S a a = true ∧
    (leB q S a b = true → leB q S b c = true → leB q S a c = true) ∧
    (leB q S a b = true → leB q S b a = true → a = b) ∧
    (leB q S a b = true ∨ leB q S b a = true)

/-- Linearity of `le` is decidable. -/
instance : Decidable (IsLin q S) := by unfold IsLin; infer_instance

/-- The rank of an element: the number of elements strictly below it. -/
def rankN (a : Fin S.card) : ℕ := cnt fun b => leB q S b a && decide (b ≠ a)

/-- The element of a given rank (the rank itself if there is none). -/
def unrank (i : Fin S.card) : Fin S.card :=
  ((List.finRange S.card).find? fun a => rankN q S a == i.val).getD i

/-- The presentation relabeled along the ranks: element `i` of the result is the element
of rank `i` of `S`. -/
def sortPres : FinPresentation (L q) :=
  ⟨S.card, fun R y => S.relBool R (fun t => unrank q S (y t))⟩

/-- The decoder: when `le` is a linear order, relabel the elements by their ranks and
read the instance along the order; otherwise return the empty instance (which is not
valid, hence a no-instance). -/
def dec : Option Problem.Instance :=
  if IsLin q S then some (readNat q (sortPres q S)) else some ⟨[]⟩

variable {q S}

/-- A rank is below the number of elements. -/
theorem rankN_lt (a : Fin S.card) : rankN q S a < S.card := by
  unfold rankN cnt
  calc _ < (Finset.univ : Finset (Fin S.card)).card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, Finset.mem_univ _, by simp⟩)
    _ = S.card := by simp

/-- Ranks are strictly monotone along a linear `le`. -/
theorem rankN_lt_rankN (hl : IsLin q S) {a b : Fin S.card} (hab : leB q S a b = true)
    (hne : a ≠ b) : rankN q S a < rankN q S b := by
  unfold rankN cnt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · simp [hab, hne]
    · simp
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hc ⊢
    refine ⟨(hl c a b).2.1 hc.1 hab, fun hcb => ?_⟩
    subst hcb
    exact hne ((hl a c c).2.2.1 hab hc.1)

/-- Along a linear `le`, `le` compares ranks. -/
theorem leB_iff (hl : IsLin q S) (a b : Fin S.card) :
    leB q S a b = true ↔ rankN q S a ≤ rankN q S b := by
  constructor
  · intro h
    by_cases hab : a = b
    · subst hab; exact le_rfl
    · exact (rankN_lt_rankN hl h hab).le
  · intro h
    rcases (hl a b b).2.2.2 with h' | h'
    · exact h'
    · by_cases hab : b = a
      · subst hab; exact h'
      · exact absurd h (not_le.mpr (rankN_lt_rankN hl h' hab))

/-- Along a linear `le`, ranks are injective. -/
theorem rankN_injective (hl : IsLin q S) : Function.Injective (rankN q S) := by
  intro a b h
  by_contra hne
  rcases (hl a b b).2.2.2 with h' | h'
  · exact absurd h (rankN_lt_rankN hl h' hne).ne
  · exact absurd h (rankN_lt_rankN hl h' (Ne.symm hne)).ne'

/-- The rank, as an element. -/
def rankF (a : Fin S.card) : Fin S.card := ⟨rankN q S a, rankN_lt a⟩

/-- Along a linear `le`, every rank is taken. -/
theorem rankF_surjective (hl : IsLin q S) : Function.Surjective (rankF (q := q) (S := S)) :=
  Finite.injective_iff_surjective.mp fun _ _ h =>
    rankN_injective hl (congrArg Fin.val h :)

/-- `unrank` inverts the rank, on the left. -/
theorem unrank_rankF (hl : IsLin q S) (a : Fin S.card) : unrank q S (rankF a) = a := by
  unfold unrank
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun b => rankN q S b == (rankF a : Fin S.card).val)).mpr
      ⟨a, List.mem_finRange a, beq_iff_eq.mpr rfl⟩)
  have hpb := List.find?_some hb
  rw [hb, Option.getD_some]
  simp only [rankF, beq_iff_eq] at hpb
  exact rankN_injective hl hpb

/-- `unrank` inverts the rank, on the right. -/
theorem rankF_unrank (hl : IsLin q S) (i : Fin S.card) : rankF (unrank q S i) = i := by
  obtain ⟨a, rfl⟩ := rankF_surjective hl i
  rw [unrank_rankF hl]

/-- The relabeling along the ranks is an isomorphism. -/
def sortIso (hl : IsLin q S) : Fin S.card ≃[L q] Fin (sortPres q S).card where
  toEquiv := ⟨rankF, unrank q S, unrank_rankF hl, rankF_unrank hl⟩
  map_fun' := fun {_} f _ => isEmptyElim f
  map_rel' := fun R x => by
    change S.relBool R (fun t => unrank q S (rankF (x t))) = true ↔ S.relBool R x = true
    simp only [unrank_rankF hl]

/-- `le` in the relabeled presentation is the order of `Fin`. -/
theorem sortPres_le (hl : IsLin q S) (i j : Fin S.card) :
    S.relBool (sLe q) (unrank q S ∘ ![i, j]) = true ↔ i ≤ j := by
  rw [comp_vec2]
  change leB q S (unrank q S i) (unrank q S j) = true ↔ i ≤ j
  rw [leB_iff hl, Fin.le_def]
  have hi := congrArg Fin.val (rankF_unrank hl i)
  have hj := congrArg Fin.val (rankF_unrank hl j)
  simp only [rankF] at hi hj
  rw [hi, hj]

/-- The relabeled presentation is sorted. -/
theorem sorted_sortPres (hl : IsLin q S) : Sorted q (sortPres q S) :=
  fun i j => sortPres_le hl i j

/-- A yes-instance of the problem has a linear `le`. -/
theorem isLin_of_problem (h : problem q (Fin S.card)) : IsLin q S := by
  obtain ⟨S', hS', ⟨f⟩, -⟩ := h
  have hle : ∀ a b, leB q S a b = true ↔ f a ≤ f b := fun a b => by
    rw [← hS']
    have h := f.map_rel (Sym.le : (L q).Relations 2) ![a, b]
    rw [comp_vec2] at h
    exact h.symm
  intro a b c
  simp only [hle]
  exact ⟨le_rfl, le_trans, fun h1 h2 => f.injective (le_antisymm h1 h2), le_total _ _⟩

/-- The empty instance is a no-instance. -/
theorem not_isYes_empty : ¬ Problem.IsYes q ⟨[]⟩ := by
  rintro ⟨⟨-, -, f, hf, -⟩, -⟩
  simp at hf

/-- Decoded instances have the answer of the presented structure. -/
theorem dec_sound (D : Problem.Instance) (h : D ∈ dec q S) :
    Problem.IsYes q D ↔ problem q (Fin S.card) := by
  unfold dec at h
  split at h
  · next hl =>
    rw [Option.mem_def, Option.some.injEq] at h
    subst h
    constructor
    · intro hy
      exact ⟨sortPres q S, sorted_sortPres hl, ⟨sortIso hl⟩, hy⟩
    · rintro ⟨S', hS', ⟨f⟩, hy⟩
      rwa [readNat_eq_of_equiv q (sorted_sortPres hl) hS' (f.comp (sortIso hl).symm)]
  · next hl =>
    rw [Option.mem_def, Option.some.injEq] at h
    subst h
    exact iff_of_false not_isYes_empty fun hp => hl (isLin_of_problem hp)

end Decoder

/-- The decoding of presented structures into instances. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := dec q
  sound _ D h := dec_sound D h
  total S _ _ := by
    unfold dec
    split <;> rfl

end Spec

/-- Corollary 5.2, second item: for every value of the fixed part, the problem is NP-hard
under first-order reductions, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
