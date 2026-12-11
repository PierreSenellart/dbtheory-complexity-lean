import Problem
import DescriptiveComplexity.Counting.Encoding
import DescriptiveComplexity.Counting.Restrict
import DescriptiveComplexity.Counting.Reduction
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Decoding

/-!
# Shapley value of a fact for `α ∘ τ ∘ Q`, as a counting problem on finite structures

Statement of Theorem 5.1, item 2 of Standke and Kimelfeld (PODS 2025) with the
`DescriptiveComplexity` library, for the counting problems `Problem.count q` of `Problem.lean`.

* **Vocabulary** (`Language.shapleyDb`, the same for every value of the fixed part). The
  universe has *fact elements*, of three sorts (`endo`: a fact of `Dⁿ`, `exo`: a fact of `Dˣ`,
  `target`: the fact `f`), and *positions* (`pos`), linearly ordered by `lt`; the rank of a
  position is the number of positions before it. A fact `R(a₀, …, a_{k−1})` is described on
  its element `e` by
  - `relMark(e, p)`: `rank(p) < R`, so that the relation name `R` is written in unary, as the
    number of positions marked for `e`;
  - `hasArg(e, i)`: `rank(i) < k`, so that the arity `k` is written in unary, and `i` stands
    for the argument index `rank(i)`;
  - `argNeg(e, i)`: the argument `a_{rank(i)}` is negative;
  - `argBit(e, i, p)`: the binary digit of rank `rank(p)` of `|a_{rank(i)}|` is `1`.
* **Problem** (`problem`): the count of a finite structure is `Problem.count q` of the
  instance that it describes (`decodeTable`, read off its relations).
* **Well-formedness** (`wfSentence`): the sorts partition the universe, there is exactly one
  `target` element, `lt` is a strict linear order of the positions, the relations have their
  arguments in the right sorts, the marked positions and the argument indices of a fact form
  initial segments of the positions, a negative argument has a nonzero absolute value, and two
  distinct `endo` (or `exo`) elements describe distinct facts.
* **Encoding** (`encoding`): relation names are first capped at `nameBound q`, one more than
  the largest relation name of the schema (`capInst`; no relation name at least this bound is
  in the schema, and the count is unchanged, `count_capInst`). Then one element per fact of
  `Dⁿ`, one per fact of `Dˣ`, one for `f`, and `Problem.size I + nameBound q` positions.
* **Decoding** (`decoding`): a presented structure is read as the instance that its relations
  describe, on every presented structure, by `decodePres`, which works on the universe
  `Fin S.card` of the presentation and computes the same instance as `decodeTable`
  (`decodePres_eq`).
-/

namespace FirstOrder.Language

open DescriptiveComplexity

/-- The vocabulary of databases with a distinguished fact: fact elements of three sorts,
positions with their order, relation names and arities in unary, and the signs and binary
digits of the arguments. -/
fo_language shapleyDb with sd where
  /-- `endo(e)`: `e` is a fact of the endogenous part `Dⁿ`. -/
  endo : 1
  /-- `exo(e)`: `e` is a fact of the exogenous part `Dˣ`. -/
  exo : 1
  /-- `target(e)`: `e` is the fact `f` whose Shapley value is asked for. -/
  target : 1
  /-- `pos(p)`: `p` is a position (a digit index, or an argument index). -/
  pos : 1
  /-- `lt(p, p')`: the position `p` is before the position `p'`. -/
  lt : 2
  /-- `relMark(e, p)`: the rank of the position `p` is less than the (capped) relation name
  of the fact `e`, which is the number of positions so marked. -/
  relMark : 2
  /-- `hasArg(e, i)`: the fact `e` has an argument at index (the rank of) `i`; the arity of `e`
  is the number of such `i`. -/
  hasArg : 2
  /-- `argNeg(e, i)`: the argument of the fact `e` at index `i` is negative. -/
  argNeg : 2
  /-- `argBit(e, i, p)`: the digit of rank `p` of the absolute value of the argument of the
  fact `e` at index `i` is `1`. -/
  argBit : 3

end FirstOrder.Language

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem: `Language.shapleyDb`, whatever the fixed part. -/
abbrev L (_q : Problem.Param) : Language := Language.shapleyDb

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.shapleyDb.IsRelational

/-! ## Reading an instance off a relation table -/

section Table

variable {A : Type} [Fintype A] (T : ∀ {n}, Language.shapleyDb.Relations n → (Fin n → A) → Bool)

/-- The rank of a position: the number of elements before it. -/
def rank (p : A) : ℕ := ∑ p' : A, if T sdLt ![p', p] then 1 else 0

/-- The natural number written in binary by a set of positions: the sum of `2 ^ rank(p)`
over its positions `p`. -/
def bitsVal (b : A → Bool) : ℕ := ∑ p : A, if b p then 2 ^ rank T p else 0

/-- The relation name of a fact element: the number of its marked positions. -/
def relName (e : A) : ℕ := ∑ p : A, if T sdRelMark ![e, p] then 1 else 0

/-- The arity of a fact element: the number of its argument indices. -/
def arity (e : A) : ℕ := ∑ i : A, if T sdHasArg ![e, i] then 1 else 0

/-- The argument at index `k` of a fact element: its sign and its absolute value, read at
the argument index of rank `k`. -/
def argVal (e : A) (k : ℕ) : ℤ :=
  ∑ i : A, if T sdHasArg ![e, i] && rank T i == k then
    (if T sdArgNeg ![e, i] then -1 else 1) * ((bitsVal T fun p => T sdArgBit ![e, i, p] : ℕ) : ℤ)
  else 0

/-- The fact described by a fact element. -/
def factOf (e : A) : Problem.Fact :=
  (relName T e, (List.range (arity T e)).map (argVal T e))

/-- The facts described by the elements of a sort. -/
def factsOf (s : Language.shapleyDb.Relations 1) : Finset Problem.Fact :=
  (Finset.univ.filter fun e => T s ![e]).image (factOf T)

/-- The fact described by the `target` elements (by the unique one, on well-formed
structures): its relation name, arity, and arguments are the sums of those of the `target`
elements. -/
def targetFact : Problem.Fact :=
  (∑ e : A, if T sdTarget ![e] then relName T e else 0,
    (List.range (∑ e : A, if T sdTarget ![e] then arity T e else 0)).map fun k =>
      ∑ e : A, if T sdTarget ![e] then argVal T e k else 0)

/-- The instance described by a relation table: the facts of the `endo` elements, the facts of
the `exo` elements, and the fact of the `target` element. -/
def decodeTable : Problem.Instance :=
  ⟨factsOf T sdEndo, factsOf T sdExo, targetFact T⟩

end Table

section Invariance

variable {A B : Type} [Fintype A] [Fintype B]
  {TA : ∀ {n}, Language.shapleyDb.Relations n → (Fin n → A) → Bool}
  {TB : ∀ {n}, Language.shapleyDb.Relations n → (Fin n → B) → Bool}

private theorem vec1_comp {α β : Type} (f : α → β) (a : α) : f ∘ ![a] = ![f a] := by
  funext i; fin_cases i; rfl

private theorem vec2_comp {α β : Type} (f : α → β) (a b : α) : f ∘ ![a, b] = ![f a, f b] := by
  funext i; fin_cases i <;> rfl

private theorem vec3_comp {α β : Type} (f : α → β) (a b c : α) :
    f ∘ ![a, b, c] = ![f a, f b, f c] := by
  funext i; fin_cases i <;> rfl

/-- Reading off two relation tables related by a bijection gives the same instance. -/
theorem decodeTable_equiv (e : A ≃ B)
    (h : ∀ {n} (R : Language.shapleyDb.Relations n) (x : Fin n → A), TB R (e ∘ x) = TA R x) :
    decodeTable TB = decodeTable TA := by
  have h1 : ∀ (R : Language.shapleyDb.Relations 1) a, TB R ![e a] = TA R ![a] := fun R a => by
    rw [← vec1_comp, h]
  have h2 : ∀ (R : Language.shapleyDb.Relations 2) a b, TB R ![e a, e b] = TA R ![a, b] :=
    fun R a b => by rw [← vec2_comp, h]
  have h3 : ∀ (R : Language.shapleyDb.Relations 3) a b c,
      TB R ![e a, e b, e c] = TA R ![a, b, c] := fun R a b c => by rw [← vec3_comp, h]
  have hrank : ∀ p, rank TB (e p) = rank TA p := fun p => by
    unfold rank
    rw [← Equiv.sum_comp e]
    simp only [h2]
  have hbits : ∀ (bA : A → Bool) (bB : B → Bool), (∀ a, bB (e a) = bA a) →
      bitsVal TB bB = bitsVal TA bA := fun bA bB hb => by
    unfold bitsVal
    rw [← Equiv.sum_comp e]
    simp only [hb, hrank]
  have hrel : ∀ a, relName TB (e a) = relName TA a := fun a => by
    unfold relName
    rw [← Equiv.sum_comp e]
    simp only [h2]
  have har : ∀ a, arity TB (e a) = arity TA a := fun a => by
    unfold arity
    rw [← Equiv.sum_comp e]
    simp only [h2]
  have harg : ∀ a k, argVal TB (e a) k = argVal TA a k := fun a k => by
    unfold argVal
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbits (fun p => TA sdArgBit ![a, i, p]) (fun p => TB sdArgBit ![e a, e i, p])
      fun p => h3 _ _ _ _]
    simp only [h2, hrank]
  have hfact : ∀ a, factOf TB (e a) = factOf TA a := fun a => by
    unfold factOf
    rw [hrel, har]
    congr 1
    exact List.map_congr_left fun k _ => harg a k
  have hfacts : ∀ s, factsOf TB s = factsOf TA s := fun s => by
    unfold factsOf
    ext g
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨e.symm b, ?_, ?_⟩
      · rw [← h1, e.apply_symm_apply]; exact hb
      · rw [← hfact, e.apply_symm_apply]
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e a, by rw [h1]; exact ha, hfact a⟩
  have htarget : targetFact TB = targetFact TA := by
    unfold targetFact
    simp only [← Equiv.sum_comp e, h1, hrel, har, harg]
  unfold decodeTable
  rw [hfacts, hfacts, htarget]

end Invariance

/-- The empty instance, read off infinite structures. -/
def emptyInstance : Problem.Instance := ⟨∅, ∅, (0, [])⟩

open Classical in
/-- The instance described by a structure: read off its relations if it is finite (the
empty instance otherwise). -/
noncomputable def decodeStr (A : Type) [Language.shapleyDb.Structure A] : Problem.Instance :=
  if _ : Finite A then
    @decodeTable A (Fintype.ofFinite A) fun R x => decide (RelMap R x)
  else emptyInstance

theorem decodeStr_iso {A B : Type} [Language.shapleyDb.Structure A]
    [Language.shapleyDb.Structure B] (e : A ≃[Language.shapleyDb] B) :
    decodeStr A = decodeStr B := by
  unfold decodeStr
  by_cases hA : Finite A
  · have hB : Finite B := Finite.of_equiv A e.toEquiv
    simp only [hA, hB, ↓reduceDIte]
    exact (@decodeTable_equiv A B (Fintype.ofFinite A) (Fintype.ofFinite B) _ _ e.toEquiv
      fun R x => decide_eq_decide.mpr (e.map_rel R x)).symm
  · have hB : ¬ Finite B := fun hB => hA (Finite.of_equiv B e.toEquiv.symm)
    simp only [hA, hB, ↓reduceDIte]

/-- **The problem on structures**: the code `Problem.count q` of the Shapley value of the
instance that the structure describes. -/
noncomputable def problem (q : Problem.Param) : CountingProblem (L q) where
  Count := fun A _ => Problem.count q (decodeStr A)
  iso_invariant := fun e => by
    rw [decodeStr_iso e]

/-! ## The encoding -/

/-- One more than the largest relation name of the schema: no relation name at least this
bound is in the schema. -/
def nameBound (q : Problem.Param) : ℕ := q.schema.sup Prod.fst + 1

/-- A fact with its relation name capped at `nameBound q`. -/
def capFact (q : Problem.Param) (g : Problem.Fact) : Problem.Fact := (min g.1 (nameBound q), g.2)

/-- The instance with every relation name capped at `nameBound q`. -/
def capInst (q : Problem.Param) (I : Problem.Instance) : Problem.Instance :=
  ⟨I.endo.image (capFact q), I.exo.image (capFact q), capFact q I.fact⟩

/-- The number of positions of the encoding of an instance. -/
def numPos (q : Problem.Param) (I : Problem.Instance) : ℕ := Problem.size I + nameBound q

/-- The universe of the encoding of an instance `I`: one element per fact of `Dⁿ`, one per
fact of `Dˣ` (relation names capped, `capInst`), one for the fact `f`, and the positions
`0, …, numPos q I − 1`. -/
abbrev Univ (q : Problem.Param) (I : Problem.Instance) : Type :=
  {g // g ∈ (capInst q I).endo} ⊕ {g // g ∈ (capInst q I).exo} ⊕ Unit ⊕ Fin (numPos q I)

variable {q : Problem.Param} {I : Problem.Instance}

/-- The fact described by an element of the encoding (`none` for a position). -/
def factAt : Univ q I → Option Problem.Fact
  | .inl g => some g.1
  | .inr (.inl g) => some g.1
  | .inr (.inr (.inl _)) => some (capInst q I).fact
  | .inr (.inr (.inr _)) => none

/-- The index of a position of the encoding (`none` for a fact element). -/
def posAt : Univ q I → Option ℕ
  | .inr (.inr (.inr k)) => some k.1
  | _ => none

/-- The argument at index `k` of a fact (`0` beyond its arity). -/
def argAt (g : Problem.Fact) (k : ℕ) : ℤ := g.2.getD k 0

/-- The relations of the encoding of an instance, as computations: the capped relation name
in unary (the positions of rank below it), the arity in unary (the positions of rank below it),
and the sign and the binary digits of each argument. -/
def encRel (q : Problem.Param) (I : Problem.Instance) :
    ∀ {n}, Language.shapleyDb.Relations n → (Fin n → Univ q I) → Bool
  | _, .endo, x => match x 0 with
    | .inl _ => true
    | _ => false
  | _, .exo, x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .target, x => match x 0 with
    | .inr (.inr (.inl _)) => true
    | _ => false
  | _, .pos, x => (posAt (x 0)).isSome
  | _, .lt, x => match posAt (x 0), posAt (x 1) with
    | some a, some b => decide (a < b)
    | _, _ => false
  | _, .relMark, x => match factAt (x 0), posAt (x 1) with
    | some g, some j => decide (j < g.1)
    | _, _ => false
  | _, .hasArg, x => match factAt (x 0), posAt (x 1) with
    | some g, some k => decide (k < g.2.length)
    | _, _ => false
  | _, .argNeg, x => match factAt (x 0), posAt (x 1) with
    | some g, some k => decide (k < g.2.length) && decide (argAt g k < 0)
    | _, _ => false
  | _, .argBit, x => match factAt (x 0), posAt (x 1), posAt (x 2) with
    | some g, some k, some j => decide (k < g.2.length) && (argAt g k).natAbs.testBit j
    | _, _, _ => false

private theorem one_le_factSize (g : Problem.Fact) : 1 ≤ Problem.factSize g := by
  unfold Problem.factSize; omega

private theorem card_univ (q : Problem.Param) (I : Problem.Instance) :
    Nat.card (Univ q I) =
      (capInst q I).endo.card + (capInst q I).exo.card + 1 + (Problem.size I + nameBound q) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_unit, Fintype.card_fin]
  unfold numPos
  omega

private theorem card_le_size (s : Finset Problem.Fact) :
    (s.image (capFact q)).card ≤ s.sum Problem.factSize :=
  (Finset.card_image_le).trans (by
    simpa using Finset.card_nsmul_le_sum s Problem.factSize 1 fun g _ => one_le_factSize g)

/-- **The encoding of the instances.** -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ q
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I => encRel q I
  card_le := Encoding.linear_bound (c := nameBound q + 4) fun I => by
    rw [card_univ]
    have h1 := card_le_size (q := q) I.endo
    have h2 := card_le_size (q := q) I.exo
    have h3 : nameBound q + 3 * Problem.size I + 1 ≤ (nameBound q + 4) * (Problem.size I + 1) := by
      nlinarith
    unfold capInst
    unfold Problem.size at *
    simp only at *
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    rw [card_univ]; omega

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-! ## Reading an encoded instance back -/

section DecodeEncode

private theorem sum_fin_lt (M k : ℕ) (h : k ≤ M) :
    ∑ j : Fin M, (if (j : ℕ) < k then 1 else 0) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0), Finset.sum_boole]
  have : (Finset.range M).filter (· < k) = Finset.range k := by
    ext x; simp; omega
  simp [this]

private theorem sum_testBit : ∀ (N n : ℕ), n < 2 ^ N →
    ∑ j ∈ Finset.range N, (if n.testBit j then 2 ^ j else 0) = n
  | 0, n, h => by simp at h; simp [h]
  | N + 1, n, h => by
    rw [Finset.sum_range_succ']
    have ih := sum_testBit N (n / 2) (by rw [pow_succ] at h; omega)
    simp only [Nat.testBit_add_one, pow_succ, pow_zero, Nat.testBit_zero]
    have : ∑ j ∈ Finset.range N, (if (n / 2).testBit j = true then 2 ^ j * 2 else 0) =
        2 * (n / 2) := by
      calc _ = ∑ j ∈ Finset.range N, 2 * (if (n / 2).testBit j = true then 2 ^ j else 0) :=
              Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ = _ := by rw [← Finset.mul_sum, ih]
    rw [this]
    split_ifs with h2 <;> simp at h2 <;> omega

private theorem sum_fin_testBit (N n : ℕ) (h : n < 2 ^ N) :
    ∑ j : Fin N, (if n.testBit j then 2 ^ (j : ℕ) else 0) = n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if n.testBit j then 2 ^ j else 0)]
  exact sum_testBit N n h

private theorem map_getD_range (l : List ℤ) : (List.range l.length).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h _; simp [List.getElem?_eq_getElem (by simpa using h : i < l.length)]

variable (q : Problem.Param) (I : Problem.Instance)

theorem rank_pos (k : Fin (numPos q I)) :
    rank (encRel q I) (.inr (.inr (.inr k)) : Univ q I) = k := by
  unfold rank
  simp only [Fintype.sum_sum_type]
  simp [encRel, posAt]
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]

private theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ Problem.bitLen n :=
  Nat.lt_pow_succ_log_self (by norm_num) n

/-- The arguments of a fact of size at most `M` have at most `M` binary digits, and its arity
is at most `M`. -/
theorem fact_bounds (g : Problem.Fact) {M : ℕ} (h : Problem.factSize g ≤ M) :
    g.2.length ≤ M ∧ ∀ k, (argAt g k).natAbs < 2 ^ M := by
  unfold Problem.factSize at h
  have hpow : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun hab => Nat.pow_le_pow_right (by norm_num) hab
  refine ⟨?_, fun k => ?_⟩
  · have := List.length_le_sum_of_one_le (g.2.map fun a => Problem.bitLen a.natAbs + 1)
      (by simp)
    simp only [List.length_map] at this
    omega
  · unfold argAt
    by_cases hk : k < g.2.length
    · rw [List.getD_eq_getElem _ _ hk]
      have hmem : Problem.bitLen (g.2[k]).natAbs + 1 ∈
          g.2.map fun a => Problem.bitLen a.natAbs + 1 :=
        List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩
      have := List.le_sum_of_mem hmem
      exact lt_of_lt_of_le (lt_two_pow_bitLen _) (hpow (by omega))
    · rw [List.getD_eq_default _ _ (by omega)]
      simp

/-- The capped facts of an instance fit in the positions of its encoding. -/
theorem capFact_bounds {g : Problem.Fact} (h : Problem.factSize g ≤ Problem.size I) :
    (capFact q g).1 ≤ numPos q I ∧ (capFact q g).2.length ≤ numPos q I ∧
      ∀ k, (argAt (capFact q g) k).natAbs < 2 ^ numPos q I := by
  obtain ⟨h1, h2⟩ := fact_bounds g h
  refine ⟨?_, ?_, fun k => ?_⟩
  · unfold capFact numPos; simp only; omega
  · unfold numPos; exact le_trans h1 (by omega)
  · exact lt_of_lt_of_le (h2 k) (Nat.pow_le_pow_right (by norm_num) (by unfold numPos; omega))

theorem factAt_bound {x : Univ q I} {g : Problem.Fact} (hx : factAt x = some g) :
    g.1 ≤ numPos q I ∧ g.2.length ≤ numPos q I ∧ ∀ k, (argAt g k).natAbs < 2 ^ numPos q I := by
  rcases x with ⟨g', hg'⟩ | ⟨g', hg'⟩ | ⟨⟩ | k
  · cases hx
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg'
    have : Problem.factSize g₀ ≤ I.endo.sum Problem.factSize :=
      Finset.single_le_sum (f := Problem.factSize) (fun _ _ => Nat.zero_le _) hg₀
    exact capFact_bounds q I (by unfold Problem.size; omega)
  · cases hx
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hg'
    have : Problem.factSize g₀ ≤ I.exo.sum Problem.factSize :=
      Finset.single_le_sum (f := Problem.factSize) (fun _ _ => Nat.zero_le _) hg₀
    exact capFact_bounds q I (by unfold Problem.size; omega)
  · cases hx
    exact capFact_bounds q I (by unfold Problem.size; omega)
  · cases hx

theorem relName_enc {x : Univ q I} {g : Problem.Fact} (hx : factAt x = some g)
    (hb : g.1 ≤ numPos q I) : relName (encRel q I) x = g.1 := by
  unfold relName
  simp only [Fintype.sum_sum_type]
  simp [encRel, posAt, hx]
  simpa using sum_fin_lt _ _ hb

theorem arity_enc {x : Univ q I} {g : Problem.Fact} (hx : factAt x = some g)
    (hb : g.2.length ≤ numPos q I) : arity (encRel q I) x = g.2.length := by
  unfold arity
  simp only [Fintype.sum_sum_type]
  simp [encRel, posAt, hx]
  simpa using sum_fin_lt _ _ hb

theorem argBits_enc {x : Univ q I} {g : Problem.Fact} (hx : factAt x = some g)
    (hb : ∀ k, (argAt g k).natAbs < 2 ^ numPos q I) (j : Fin (numPos q I)) :
    bitsVal (encRel q I) (fun p => encRel q I sdArgBit ![x, .inr (.inr (.inr j)), p]) =
      if (j : ℕ) < g.2.length then (argAt g j).natAbs else 0 := by
  unfold bitsVal
  simp only [Fintype.sum_sum_type]
  by_cases hj : (j : ℕ) < g.2.length
  · simpa [encRel, posAt, hx, rank_pos, hj] using sum_fin_testBit _ _ (hb j)
  · simp [encRel, posAt, hx, hj]

theorem argVal_enc {x : Univ q I} {g : Problem.Fact} (hx : factAt x = some g)
    (hl : g.2.length ≤ numPos q I)
    (hb : ∀ k, (argAt g k).natAbs < 2 ^ numPos q I) (k : ℕ) (hk : k < g.2.length) :
    argVal (encRel q I) x k = argAt g k := by
  unfold argVal
  rw [Fintype.sum_eq_single (.inr (.inr (.inr ⟨k, by omega⟩)) : Univ q I)]
  · simp only [argBits_enc q I hx hb]
    simp [encRel, posAt, hx, rank_pos, hk]
    split_ifs with h
    · rw [abs_of_neg h, neg_neg]
    · rw [abs_of_nonneg (not_lt.mp h)]
  · intro i hi
    rcases i with i | i | i | j
    · simp [encRel, posAt, hx]
    · simp [encRel, posAt, hx]
    · simp [encRel, posAt, hx]
    · have : (j : ℕ) ≠ k := fun h => hi (by simp [Fin.ext_iff, h])
      simp [encRel, posAt, hx, rank_pos, this]

theorem factOf_enc {x : Univ q I} {g : Problem.Fact} (hx : factAt x = some g) :
    factOf (encRel q I) x = g := by
  obtain ⟨h1, h2, h3⟩ := factAt_bound q I hx
  unfold factOf
  rw [relName_enc q I hx h1, arity_enc q I hx h2]
  refine Prod.ext rfl ?_
  conv_rhs => rw [← map_getD_range g.2]
  exact List.map_congr_left fun k hk => argVal_enc q I hx h2 h3 k (List.mem_range.mp hk)

/-- Reading the relations of the encoding of an instance gives back the instance, with its
relation names capped. -/
theorem decodeTable_enc : decodeTable (encRel q I) = capInst q I := by
  have hsingle : ∀ {β : Type} [AddCommMonoid β] (f : Univ q I → β),
      (∑ e : Univ q I, if encRel q I sdTarget ![e] then f e else 0) =
        f (.inr (.inr (.inl ()))) := by
    intro β _ f
    rw [Fintype.sum_eq_single (.inr (.inr (.inl ())) : Univ q I)]
    · simp [encRel]
    · intro e he
      rcases e with e | e | ⟨⟩ | e
      · simp [encRel]
      · simp [encRel]
      · exact absurd rfl he
      · simp [encRel]
  have htarget : targetFact (encRel q I) = (capInst q I).fact := by
    rw [← factOf_enc q I (x := (.inr (.inr (.inl ())) : Univ q I)) rfl]
    unfold targetFact factOf
    simp only [hsingle]
  have hendo : factsOf (encRel q I) sdEndo = (capInst q I).endo := by
    ext g
    simp only [factsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases e with ⟨g', hg'⟩ | e | e | e
      · rw [factOf_enc q I (x := .inl ⟨g', hg'⟩) rfl]; exact hg'
      all_goals simp [encRel] at he
    · intro hg
      exact ⟨.inl ⟨g, hg⟩, rfl, factOf_enc q I rfl⟩
  have hexo : factsOf (encRel q I) sdExo = (capInst q I).exo := by
    ext g
    simp only [factsOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases e with e | ⟨g', hg'⟩ | e | e
      · simp [encRel] at he
      · rw [factOf_enc q I (x := .inr (.inl ⟨g', hg'⟩)) rfl]; exact hg'
      all_goals simp [encRel] at he
    · intro hg
      exact ⟨.inr (.inl ⟨g, hg⟩), rfl, factOf_enc q I rfl⟩
  unfold decodeTable
  rw [hendo, hexo, htarget]

end DecodeEncode

/-! ## Well-formedness -/

/-- The sorts: every element is exactly one of a fact of `Dⁿ`, a fact of `Dˣ`, the fact `f`,
and a position. -/
noncomputable def wfSorts : Language.shapleyDb.Sentence :=
  fo% ∀ x, (sdEndo(x) ∨ sdExo(x) ∨ sdTarget(x) ∨ sdPos(x)) ∧
    ¬(sdEndo(x) ∧ sdExo(x)) ∧ ¬(sdEndo(x) ∧ sdTarget(x)) ∧ ¬(sdEndo(x) ∧ sdPos(x)) ∧
    ¬(sdExo(x) ∧ sdTarget(x)) ∧ ¬(sdExo(x) ∧ sdPos(x)) ∧ ¬(sdTarget(x) ∧ sdPos(x))

/-- There is exactly one `target` element. -/
noncomputable def wfTarget : Language.shapleyDb.Sentence :=
  fo% ∃ x, sdTarget(x) ∧ ∀ y, sdTarget(y) → y ≐ x

/-- `lt` is a strict linear order of the positions. -/
noncomputable def wfOrder : Language.shapleyDb.Sentence :=
  fo% (∀ x y, sdLt(x, y) → sdPos(x) ∧ sdPos(y)) ∧ (∀ x, ¬sdLt(x, x)) ∧
    (∀ x y z, sdLt(x, y) ∧ sdLt(y, z) → sdLt(x, z)) ∧
    (∀ x y, sdPos(x) ∧ sdPos(y) → sdLt(x, y) ∨ x ≐ y ∨ sdLt(y, x))

/-- The marks of relation names are those of fact elements, at positions, and the marked
positions of a fact form an initial segment of the positions. -/
noncomputable def wfRelMark : Language.shapleyDb.Sentence :=
  fo% (∀ e p, sdRelMark(e, p) → (sdEndo(e) ∨ sdExo(e) ∨ sdTarget(e)) ∧ sdPos(p)) ∧
    (∀ e p p', sdRelMark(e, p) ∧ sdLt(p', p) → sdRelMark(e, p'))

/-- The argument indices are those of fact elements, at positions, and the argument indices
of a fact form an initial segment of the positions. -/
noncomputable def wfHasArg : Language.shapleyDb.Sentence :=
  fo% (∀ e i, sdHasArg(e, i) → (sdEndo(e) ∨ sdExo(e) ∨ sdTarget(e)) ∧ sdPos(i)) ∧
    (∀ e i j, sdHasArg(e, i) ∧ sdLt(j, i) → sdHasArg(e, j))

/-- A negative argument is an argument, with a nonzero absolute value. -/
noncomputable def wfArgNeg : Language.shapleyDb.Sentence :=
  fo% ∀ e i, sdArgNeg(e, i) → sdHasArg(e, i) ∧ ∃ p, sdArgBit(e, i, p)

/-- The digits of arguments are those of arguments, at positions. -/
noncomputable def wfArgBit : Language.shapleyDb.Sentence :=
  fo% ∀ e i p, sdArgBit(e, i, p) → sdHasArg(e, i) ∧ sdPos(p)

/-- Two distinct elements of `Dⁿ` (or of `Dˣ`) describe distinct facts. -/
noncomputable def wfDistinct : Language.shapleyDb.Sentence :=
  fo% ∀ e e', ((sdEndo(e) ∧ sdEndo(e')) ∨ (sdExo(e) ∧ sdExo(e'))) ∧ ¬(e ≐ e') →
    (∃ p, ¬(sdRelMark(e, p) ↔ sdRelMark(e', p))) ∨ (∃ i, ¬(sdHasArg(e, i) ↔ sdHasArg(e', i))) ∨
    (∃ i, ¬(sdArgNeg(e, i) ↔ sdArgNeg(e', i))) ∨
    (∃ i p, ¬(sdArgBit(e, i, p) ↔ sdArgBit(e', i, p)))

/-- **Well-formedness**: the structure describes an instance (see the module docstring). -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  wfSorts ⊓ wfTarget ⊓ wfOrder ⊓ wfRelMark ⊓ wfHasArg ⊓ wfArgNeg ⊓ wfArgBit ⊓ wfDistinct

/-- The well-formed structures, as a decision problem. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section EncWF

set_option linter.unusedSimpArgs false

variable (q : Problem.Param) (I : Problem.Instance)

private theorem cons3_two {α : Type} (a b c : α) (f : Fin 0 → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → α) 2 = c := rfl

/-- Two fact elements of the encoding with the same marked positions, argument indices, signs,
and digits describe the same fact. -/
theorem fact_eq_of_rows {x y : Univ q I} {g g' : Problem.Fact} (hx : factAt x = some g)
    (hy : factAt y = some g')
    (h1 : ∀ p, encRel q I sdRelMark ![x, p] = encRel q I sdRelMark ![y, p])
    (h2 : ∀ i, encRel q I sdHasArg ![x, i] = encRel q I sdHasArg ![y, i])
    (h3 : ∀ i, encRel q I sdArgNeg ![x, i] = encRel q I sdArgNeg ![y, i])
    (h4 : ∀ i p, encRel q I sdArgBit ![x, i, p] = encRel q I sdArgBit ![y, i, p]) : g = g' := by
  rw [← factOf_enc q I hx, ← factOf_enc q I hy]
  unfold factOf relName arity argVal
  simp only [h1, h2, h3, h4]

private theorem realize_vec3 {M : Type} [Language.shapleyDb.Structure M] {α : Type} {v : α → M}
    (t₀ t₁ t₂ : Language.shapleyDb.Term α) :
    (fun i => Term.realize v (![t₀, t₁, t₂] i)) = ![t₀.realize v, t₁.realize v, t₂.realize v] := by
  funext i; fin_cases i <;> rfl

private theorem exists_digit {g : Problem.Fact}
    (hb : ∀ k, (argAt g k).natAbs < 2 ^ numPos q I) {k : ℕ} (hk : argAt g k < 0) :
    ∃ j : Fin (numPos q I), (argAt g k).natAbs.testBit j = true := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (Int.natAbs_ne_zero.mpr (ne_of_lt hk))
  have hjM : j < numPos q I := by
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hb k)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))] at hj
    exact absurd hj (by simp)
  exact ⟨⟨j, hjM⟩, hj⟩

theorem enc_wfSorts : (encoding q).Univ I ⊨ wfSorts := by
  simp only [wfSorts, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  intro a
  rcases a with a | a | a | a <;> simp [encRel, posAt]

theorem enc_wfTarget : (encoding q).Univ I ⊨ wfTarget := by
  simp only [wfTarget, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  refine ⟨.inr (.inr (.inl ())), by simp [encRel], ?_⟩
  rintro (a | a | ⟨⟩ | a) h <;> simp [encRel] at h ⊢

theorem enc_wfOrder : (encoding q).Univ I ⊨ wfOrder := by
  simp only [wfOrder, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (a | a | a | a) (b | b | b | b) h <;> simp [encRel, posAt] at h ⊢
  · rintro (a | a | a | a) <;> simp [encRel, posAt]
  · rintro (a | a | a | a) (b | b | b | b) (c | c | c | c) ⟨h1, h2⟩ <;>
      simp [encRel, posAt] at h1 h2 ⊢
    omega
  · rintro (a | a | a | a) (b | b | b | b) ⟨h1, h2⟩ <;> simp [encRel, posAt] at h1 h2 ⊢
    rw [Fin.ext_iff]
    omega

theorem enc_wfRelMark : (encoding q).Univ I ⊨ wfRelMark := by
  simp only [wfRelMark, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  refine ⟨?_, ?_⟩
  · rintro (a | a | a | a) (b | b | b | b) h <;> simp [encRel, posAt, factAt] at h ⊢
  · rintro (a | a | a | a) (b | b | b | b) (c | c | c | c) ⟨h1, h2⟩ <;>
      simp [encRel, posAt, factAt] at h1 h2 ⊢ <;> omega

theorem enc_wfHasArg : (encoding q).Univ I ⊨ wfHasArg := by
  simp only [wfHasArg, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  refine ⟨?_, ?_⟩
  · rintro (a | a | a | a) (b | b | b | b) h <;> simp [encRel, posAt, factAt] at h ⊢
  · rintro (a | a | a | a) (b | b | b | b) (c | c | c | c) ⟨h1, h2⟩ <;>
      simp [encRel, posAt, factAt] at h1 h2 ⊢ <;> omega

theorem enc_wfArgNeg : (encoding q).Univ I ⊨ wfArgNeg := by
  simp only [wfArgNeg, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  rintro (a | a | a | a) (b | b | b | b) h <;> simp [encRel, posAt, factAt] at h ⊢
  · exact ⟨h.1, exists_digit q I (factAt_bound q I (x := .inl a) rfl).2.2 h.2⟩
  · exact ⟨h.1, exists_digit q I (factAt_bound q I (x := .inr (.inl a)) rfl).2.2 h.2⟩
  · exact ⟨h.1, exists_digit q I (factAt_bound q I (x := .inr (.inr (.inl a))) rfl).2.2 h.2⟩

theorem enc_wfArgBit : (encoding q).Univ I ⊨ wfArgBit := by
  simp only [wfArgBit, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  rintro (a | a | a | a) (b | b | b | b) (c | c | c | c) h <;> simp [encRel, posAt, factAt] at h ⊢ <;>
    exact h.1

theorem enc_wfDistinct : (encoding q).Univ I ⊨ wfDistinct := by
  simp only [wfDistinct, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not, Formula.realize_iff,
    Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_rel,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, realize_vec3,
    Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one, cons3_two, Encoding.relMap_iff]
  simp only [encoding]
  rintro e e' ⟨hs, hne⟩
  by_contra hcon
  simp only [not_or, not_exists, not_not] at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  have key : ∀ g g', factAt e = some g → factAt e' = some g' → g = g' := fun g g' hx hy =>
    fact_eq_of_rows q I hx hy (fun p => Bool.eq_iff_iff.mpr (h1 p))
      (fun i => Bool.eq_iff_iff.mpr (h2 i)) (fun i => Bool.eq_iff_iff.mpr (h3 i))
      (fun i p => Bool.eq_iff_iff.mpr (h4 i p))
  rcases e with e | e | e | e <;> rcases e' with e' | e' | e' | e' <;> simp [encRel] at hs
  · exact hne (congrArg Sum.inl (Subtype.ext (key _ _ rfl rfl)))
  · exact hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (key _ _ rfl rfl)))

/-- Every encoded instance is well-formed. -/
theorem enc_wf : (encoding q).Univ I ⊨ wfSentence q := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨enc_wfSorts q I, enc_wfTarget q I⟩, enc_wfOrder q I⟩, enc_wfRelMark q I⟩,
    enc_wfHasArg q I⟩, enc_wfArgNeg q I⟩, enc_wfArgBit q I⟩, enc_wfDistinct q I⟩

end EncWF

/-! ## Faithfulness and decoding -/

/-- On a finite structure whose relations are given by a table, the instance described by the
structure is the one read off the table. -/
theorem decodeStr_of_table (A : Type) [Fintype A] [Language.shapleyDb.Structure A]
    (T : ∀ {n}, Language.shapleyDb.Relations n → (Fin n → A) → Bool)
    (hT : ∀ {n} (R : Language.shapleyDb.Relations n) (x : Fin n → A), RelMap R x ↔ T R x = true) :
    decodeStr A = decodeTable T := by
  unfold decodeStr
  simp only [Finite.of_fintype A, ↓reduceDIte]
  exact @decodeTable_equiv A A _ (Fintype.ofFinite A) T
    (fun R x => @decide (RelMap R x) (Classical.dec _))
    (Equiv.refl A) fun R x => Bool.eq_iff_iff.mpr (by simp [hT])

/-- The relation name of a fact over the schema is below `nameBound q`. -/
theorem name_lt_of_conforms {g : Problem.Fact} (h : Problem.Conforms q.schema g) :
    g.1 < nameBound q := by
  unfold Problem.Conforms at h
  unfold nameBound
  have := Finset.le_sup (f := Prod.fst) h
  simp only at this
  omega

/-- Capping leaves a relation name below `nameBound q` unchanged. -/
theorem capFact_of_lt {g : Problem.Fact} (h : g.1 < nameBound q) : capFact q g = g := by
  unfold capFact
  rw [min_eq_left h.le]

private theorem lt_of_capFact_lt {g : Problem.Fact} (h : (capFact q g).1 < nameBound q) :
    g.1 < nameBound q := by
  unfold capFact at h
  simp only at h
  omega

/-- If the instance or its capped version is legal, capping changes nothing. -/
theorem capInst_eq (h : Problem.Valid q (capInst q I) ∨ Problem.Valid q I) :
    capInst q I = I := by
  have hall : ∀ g ∈ I.endo ∪ I.exo, g.1 < nameBound q := by
    intro g hg
    rcases h with ⟨hc, -, -⟩ | ⟨hc, -, -⟩
    · have hmem : capFact q g ∈ (capInst q I).endo ∪ (capInst q I).exo := by
        rcases Finset.mem_union.mp hg with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      exact lt_of_capFact_lt (name_lt_of_conforms (hc _ hmem))
    · exact name_lt_of_conforms (hc g hg)
  have hendo : I.endo.image (capFact q) = I.endo := by
    conv_rhs => rw [← Finset.image_id (s := I.endo)]
    exact Finset.image_congr fun g hg => capFact_of_lt (hall g (Finset.mem_union_left _ hg))
  have hexo : I.exo.image (capFact q) = I.exo := by
    conv_rhs => rw [← Finset.image_id (s := I.exo)]
    exact Finset.image_congr fun g hg => capFact_of_lt (hall g (Finset.mem_union_right _ hg))
  have hfact : capFact q I.fact = I.fact := by
    rcases h with ⟨hc, -, hf⟩ | ⟨-, -, hf⟩
    · exact capFact_of_lt (lt_of_capFact_lt (name_lt_of_conforms (hc _ (Finset.mem_union_left _ hf))))
    · exact capFact_of_lt (hall _ (Finset.mem_union_left _ hf))
  unfold capInst
  rw [hendo, hexo, hfact]

/-- Capping the relation names does not change the count. -/
theorem count_capInst : Problem.count q (capInst q I) = Problem.count q I := by
  by_cases hv : Problem.Valid q I
  · rw [capInst_eq (Or.inr hv)]
  · have hv' : ¬ Problem.Valid q (capInst q I) := fun h => hv (capInst_eq (Or.inl h) ▸ h)
    unfold Problem.count
    simp only [hv, hv', ↓reduceIte]

/-- **The encoding is faithful**: on every encoded instance, the problem restricted to
well-formed structures returns `Problem.count q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).CountFaithful (Problem.count q) ((problem q).restrict (wfSentence q)) := by
  intro I
  rw [CountingProblem.restrict_of_realize _ _ _ (enc_wf q I)]
  change Problem.count q I = Problem.count q (decodeStr ((encoding q).Univ I))
  rw [decodeStr_of_table ((encoding q).Univ I) (encRel q I) fun R x => Iff.rfl]
  exact (count_capInst.symm.trans (congrArg (Problem.count q) (decodeTable_enc q I).symm))

/-! ## Reading an instance off a presented structure

The decoder reads the instance off the relation table of a presented structure, on the
universe `Fin S.card`. It computes what `decodeTable S.relBool` computes (`decodePres_eq`):
ranks, relation names, and arities are numbers of elements satisfying a test, and each
argument is the difference of the values of its positive and of its negative parts. -/

section Presentation

variable (S : FinPresentation Language.shapleyDb)

/-- The rank of a position: the number of elements before it. -/
def pRank (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun p' => S.relBool sdLt ![p', p] = true).card

/-- The natural number written in binary by the digits of the argument of the fact element
`e` at index `i`: the sum of `2 ^ rank(p)` over the positions `p` with `argBit(e, i, p)`. -/
def pBits (e i : Fin S.card) : ℕ :=
  ∑ p : Fin S.card, if S.relBool sdArgBit ![e, i, p] = true then 2 ^ pRank S p else 0

/-- The relation name of a fact element: the number of its marked positions. -/
def pRelName (e : Fin S.card) : ℕ :=
  (Finset.univ.filter fun p => S.relBool sdRelMark ![e, p] = true).card

/-- The arity of a fact element: the number of its argument indices. -/
def pArity (e : Fin S.card) : ℕ :=
  (Finset.univ.filter fun i => S.relBool sdHasArg ![e, i] = true).card

/-- The absolute values of the arguments at index `k` of a fact element with the sign `neg`
(`true` for the negative ones), summed over the argument indices of rank `k`. -/
def pArgPart (neg : Bool) (e : Fin S.card) (k : ℕ) : ℕ :=
  ∑ i : Fin S.card,
    if (S.relBool sdHasArg ![e, i] && pRank S i == k && S.relBool sdArgNeg ![e, i] == neg) = true
    then pBits S e i else 0

/-- The argument at index `k` of a fact element: its non-negative part minus its negative
part. -/
def pArgVal (e : Fin S.card) (k : ℕ) : ℤ :=
  (pArgPart S false e k : ℤ) - (pArgPart S true e k : ℤ)

/-- The fact described by a fact element. -/
def pFactOf (e : Fin S.card) : Problem.Fact :=
  (pRelName S e, (List.range (pArity S e)).map (pArgVal S e))

/-- The facts described by the elements of a sort. -/
def pFactsOf (s : Language.shapleyDb.Relations 1) : Finset Problem.Fact :=
  (Finset.univ.filter fun e => S.relBool s ![e] = true).image (pFactOf S)

/-- The sum of the relation names of the `target` elements. -/
def pTargetName : ℕ :=
  ∑ e : Fin S.card, if S.relBool sdTarget ![e] = true then pRelName S e else 0

/-- The sum of the arities of the `target` elements. -/
def pTargetArity : ℕ :=
  ∑ e : Fin S.card, if S.relBool sdTarget ![e] = true then pArity S e else 0

/-- The sum of the arguments at index `k` of the `target` elements: the sum of their
non-negative parts minus the sum of their negative parts. -/
def pTargetArg (k : ℕ) : ℤ :=
  ((∑ e : Fin S.card, if S.relBool sdTarget ![e] = true then pArgPart S false e k else 0 : ℕ) : ℤ) -
    ((∑ e : Fin S.card, if S.relBool sdTarget ![e] = true then pArgPart S true e k else 0 : ℕ) : ℤ)

/-- The fact described by the `target` elements (by the unique one, on well-formed
structures). -/
def pTargetFact : Problem.Fact :=
  (pTargetName S, (List.range (pTargetArity S)).map (pTargetArg S))

/-- The instance described by a presented structure. -/
def decodePres : Problem.Instance :=
  ⟨pFactsOf S sdEndo, pFactsOf S sdExo, pTargetFact S⟩

end Presentation

namespace Bound

/-- The sum of the arities of the `target` elements is at most the square of the number of
elements. -/
theorem pTargetArity_le (S : FinPresentation Language.shapleyDb) :
    pTargetArity S ≤ S.card * S.card := by
  unfold pTargetArity
  calc _ ≤ ∑ _e : Fin S.card, S.card := Finset.sum_le_sum fun e _ => by
          split_ifs
          · exact (Finset.card_filter_le _ _).trans (by simp)
          · exact Nat.zero_le _
    _ = S.card * S.card := by simp

end Bound

section PresentationEq

variable (S : FinPresentation Language.shapleyDb)

private theorem card_filter_eq_sum {α : Type} [Fintype α] (f : α → Bool) :
    (Finset.univ.filter fun a => f a = true).card = ∑ a : α, if f a = true then 1 else 0 :=
  Finset.card_filter _ _

theorem pRank_eq (p : Fin S.card) : pRank S p = rank S.relBool p := by
  unfold pRank rank; exact card_filter_eq_sum _

theorem pRelName_eq (e : Fin S.card) : pRelName S e = relName S.relBool e := by
  unfold pRelName relName; exact card_filter_eq_sum _

theorem pArity_eq (e : Fin S.card) : pArity S e = arity S.relBool e := by
  unfold pArity arity; exact card_filter_eq_sum _

theorem pBits_eq (e i : Fin S.card) :
    pBits S e i = bitsVal S.relBool fun p => S.relBool sdArgBit ![e, i, p] := by
  unfold pBits bitsVal; simp only [pRank_eq]

/-- An argument is the difference of its non-negative part and of its negative part. -/
private theorem argVal_split {α : Type} [Fintype α] (c n : α → Bool) (b : α → ℕ) :
    (∑ i : α, if c i = true then (if n i = true then -1 else 1) * (b i : ℤ) else 0) =
      ((∑ i : α, if (c i && n i == false) = true then b i else 0 : ℕ) : ℤ) -
        ((∑ i : α, if (c i && n i == true) = true then b i else 0 : ℕ) : ℤ) := by
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases c i <;> cases n i <;> simp

theorem pArgVal_eq (e : Fin S.card) (k : ℕ) : pArgVal S e k = argVal S.relBool e k := by
  unfold pArgVal pArgPart argVal
  have := argVal_split (fun i => S.relBool sdHasArg ![e, i] && rank S.relBool i == k)
    (fun i => S.relBool sdArgNeg ![e, i]) (fun i => pBits S e i)
  simp only [pRank_eq, pBits_eq] at this ⊢
  rw [this]

theorem pFactOf_eq (e : Fin S.card) : pFactOf S e = factOf S.relBool e := by
  unfold pFactOf factOf
  rw [pRelName_eq, pArity_eq]
  congr 1
  exact List.map_congr_left fun k _ => pArgVal_eq S e k

theorem pFactsOf_eq (s : Language.shapleyDb.Relations 1) :
    pFactsOf S s = factsOf S.relBool s := by
  unfold pFactsOf factsOf
  congr 1
  funext e
  exact pFactOf_eq S e

theorem pTargetFact_eq : pTargetFact S = targetFact S.relBool := by
  unfold pTargetFact targetFact pTargetName pTargetArity
  simp only [pRelName_eq, pArity_eq]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  unfold pTargetArg
  simp only [← pArgVal_eq]
  unfold pArgVal
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The decoder computes the instance described by the relation table of the presented
structure. -/
theorem decodePres_eq : decodePres S = decodeTable S.relBool := by
  unfold decodePres decodeTable
  rw [pFactsOf_eq, pFactsOf_eq, pTargetFact_eq]

end PresentationEq

/-- **The decoding**: a presented structure is read as the instance its relations describe. -/
def decoding (q : Problem.Param) :
    CountDecoding (L q) (wellFormed q) (Problem.count q) (problem q) where
  dec S := some (decodePres S)
  sound S i hi := by
    rw [Option.mem_def, Option.some.injEq] at hi
    subst hi
    change _ = Problem.count q (decodeStr (Fin S.card))
    rw [decodePres_eq, decodeStr_of_table (Fin S.card) S.relBool fun R x => Iff.rfl]
  total _ _ _ := rfl

end Spec

open DescriptiveComplexity in
/-- **Theorem 5.1 (2)**: for every self-join-free CQ `Q` that is not q-hierarchical and every
`α ∈ {Avg} ∪ {Qnt_q | q ∈ (0, 1) ∩ ℚ}`, there is a value of the fixed part with that case
(a schema and a localized, efficiently computable value function `τ`) for which computing
`Shapley(f, α ∘ τ ∘ Q)` on well-formed structures is `#P`-hard under one-call reductions. -/
def MainStatement : Prop :=
  ∀ c, ∃ q, Problem.caseOf q = c ∧
    DescriptiveComplexity.SharpP.OneCallHard ((Spec.problem q).restrict (Spec.wfSentence q))
