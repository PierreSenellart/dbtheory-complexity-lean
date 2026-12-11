import Problem
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Encoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Numbers.Unary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# k-Minimum Sufficient Reason(ℝ, D_p) on finite structures

Statement of Theorem 4.1 (1) of Barceló, Kozachinskiy, Romero, Subercaseaux and Verschae,
"Explaining k-Nearest Neighbors: Abductive and Counterfactual Explanations" (PODS 2025):
k-Minimum Sufficient Reason(ℝ, D_p) is NP-hard for every fixed odd `k ≥ 1` and `p > 0`.

* `Spec.gYes` and its parts: the problem on real vectors indexed by an arbitrary type of
  dimensions, sets of examples being sets of real vectors.
* `Spec.msr`, `Spec.L`: the vocabulary. Elements are vectors (`pos`, `neg`, `inp`), dimensions
  (`dim`) and bit positions (`posn`, ordered by `le`). The coordinate of a vector `v` in a
  dimension `d` is the rational `±N / D`, with sign `minus v d` and `N`, `D` written in binary
  by `num v d ·` and `den v d ·` over the positions; `has v d` says that `v` has a coordinate in
  dimension `d`; the bound `ℓ` is the number of elements marked by `ell`.
* `Spec.Holds`, `Spec.problem`: the problem on structures.
* `Spec.enc`, `Spec.encoding`: the encoding of `Problem.Instance`, `Spec.wfAll`,
  `Spec.wfSentence`, `Spec.wellFormed`: well-formedness, `Spec.Dec.dec`, `Spec.decoding`: the
  decoder.
* `MainStatement`: the result.

See `Spec.NOTES.md` for the choices made in the encoding.
-/

open Set
open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ### The problem on real vectors -/


/-- The `ℓ_p` distance `(∑ᵢ |y i - z i|^p)^(1/p)` between two real vectors indexed by an
arbitrary type `ι` of dimensions (a finite sum when `ι` is finite). -/
noncomputable def gDist (p : ℕ) {ι : Type} (y z : ι → ℝ) : ℝ :=
  (∑ᶠ i, |y i - z i| ^ p) ^ (1 / (p : ℝ))

/-- The optimistic `k`-NN vote on a set `Sp ∪ Sn` of examples, for a distance `dist` to the
query point: some `k`-element subset `T` of the examples has a strict majority in `Sp` and
every example of `T` is at most as far as every example outside `T`. -/
def kNN {V : Type} (k : ℕ) (dist : V → ℝ) (Sp Sn : Set V) : Prop :=
  ∃ T : Set V, T ⊆ Sp ∪ Sn ∧ T.ncard = k ∧ k < 2 * (T ∩ Sp).ncard ∧
    ∀ a ∈ T, ∀ c ∈ (Sp ∪ Sn) \ T, dist a ≤ dist c

/-- `f^k_{Sp,Sn}(y) = 1` for the `ℓ_p` distance, on real vectors indexed by `ι`. -/
def gPos (k p : ℕ) {ι : Type} (Sp Sn : Set (ι → ℝ)) (y : ι → ℝ) : Prop :=
  kNN k (gDist p y) Sp Sn

/-- `X` is a sufficient reason for `x`: every `y` agreeing with `x` on `X` is classified as `x`. -/
def gSuff (k p : ℕ) {ι : Type} (Sp Sn : Set (ι → ℝ)) (x : ι → ℝ) (X : Set ι) : Prop :=
  ∀ y : ι → ℝ, (∀ i ∈ X, y i = x i) → (gPos k p Sp Sn y ↔ gPos k p Sp Sn x)

/-- Yes-instances on real vectors indexed by `ι`: at least one dimension, at least `k` distinct
examples, a positive bound `ell`, and a sufficient reason of size at most `ell`. -/
def gYes (k p : ℕ) {ι : Type} (Sp Sn : Set (ι → ℝ)) (x : ι → ℝ) (ell : ℕ) : Prop :=
  Nonempty ι ∧ k ≤ (Sp ∪ Sn).ncard ∧ 0 < ell ∧
    ∃ X : Set ι, X.ncard ≤ ell ∧ gSuff k p Sp Sn x X

theorem kNN_image {V W : Type} (k : ℕ) (d : W → ℝ) (f : V → W) (Sp Sn : Set V)
    (hf : InjOn f (Sp ∪ Sn)) :
    kNN k (fun a => d (f a)) Sp Sn ↔ kNN k d (f '' Sp) (f '' Sn) := by
  have key : ∀ T ⊆ Sp ∪ Sn, (f '' T).ncard = T.ncard ∧
      (f '' T ∩ f '' Sp).ncard = (T ∩ Sp).ncard ∧
      ((∀ a ∈ f '' T, ∀ c ∈ (f '' Sp ∪ f '' Sn) \ f '' T, d a ≤ d c) ↔
        (∀ a ∈ T, ∀ c ∈ (Sp ∪ Sn) \ T, d (f a) ≤ d (f c))) := by
    intro T hT
    refine ⟨(hf.mono hT).ncard_image, ?_, ?_⟩
    · rw [← hf.image_inter hT subset_union_left]
      exact (hf.mono (inter_subset_left.trans hT)).ncard_image
    · rw [← image_union]
      constructor
      · intro h a ha c hc
        refine h (f a) (mem_image_of_mem f ha) (f c) ⟨mem_image_of_mem f hc.1, ?_⟩
        rintro ⟨c', hc', hfc⟩
        exact hc.2 (hf (hT hc') hc.1 hfc ▸ hc')
      · rintro h _ ⟨a, ha, rfl⟩ _ ⟨⟨c, hc, rfl⟩, hcT⟩
        exact h a ha c ⟨hc, fun hcT' => hcT (mem_image_of_mem f hcT')⟩
  constructor
  · rintro ⟨T, hT, hk, hmaj, hd⟩
    obtain ⟨h1, h2, h3⟩ := key T hT
    refine ⟨f '' T, ?_, h1.trans hk, h2 ▸ hmaj, h3.mpr hd⟩
    rw [← image_union]
    exact image_mono hT
  · rintro ⟨T', hT', hk, hmaj, hd⟩
    rw [← image_union] at hT'
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.mp hT'
    obtain ⟨h1, h2, h3⟩ := key T hT
    exact ⟨T, hT, h1 ▸ hk, h2 ▸ hmaj, h3.mp hd⟩

/-! ### Reindexing the dimensions -/

/-- Transport of a real vector along a bijection of the dimensions. -/
def reindex {ι κ : Type} (e : ι ≃ κ) (v : ι → ℝ) : κ → ℝ := fun j => v (e.symm j)

theorem reindex_injective {ι κ : Type} (e : ι ≃ κ) : Function.Injective (reindex e) :=
  fun v w h => funext fun i => by simpa [reindex] using congrFun h (e i)

theorem gDist_reindex (p : ℕ) {ι κ : Type} (e : ι ≃ κ) (y z : ι → ℝ) :
    gDist p (reindex e y) (reindex e z) = gDist p y z := by
  unfold gDist reindex
  congr 1
  exact finsum_comp_equiv e.symm (f := fun i => |y i - z i| ^ p)

theorem gPos_reindex (k p : ℕ) {ι κ : Type} (e : ι ≃ κ) (Sp Sn : Set (ι → ℝ)) (y : ι → ℝ) :
    gPos k p (reindex e '' Sp) (reindex e '' Sn) (reindex e y) ↔ gPos k p Sp Sn y := by
  unfold gPos
  rw [← kNN_image k _ (reindex e) Sp Sn (reindex_injective e).injOn]
  simp only [gDist_reindex]

theorem gSuff_reindex (k p : ℕ) {ι κ : Type} (e : ι ≃ κ) (Sp Sn : Set (ι → ℝ)) (x : ι → ℝ)
    (X : Set ι) :
    gSuff k p (reindex e '' Sp) (reindex e '' Sn) (reindex e x) (e '' X) ↔
      gSuff k p Sp Sn x X := by
  unfold gSuff
  constructor
  · intro h y hy
    rw [← gPos_reindex k p e, ← gPos_reindex k p e Sp Sn x]
    apply h
    rintro _ ⟨i, hi, rfl⟩
    simp [reindex, hy i hi]
  · intro h y' hy'
    have hy : y' = reindex e (fun i => y' (e i)) := funext fun j => by simp [reindex]
    rw [hy, gPos_reindex, gPos_reindex]
    apply h
    intro i hi
    simpa [reindex] using hy' (e i) ⟨i, hi, rfl⟩

theorem gYes_reindex (k p : ℕ) {ι κ : Type} (e : ι ≃ κ) (Sp Sn : Set (ι → ℝ)) (x : ι → ℝ)
    (ell : ℕ) :
    gYes k p (reindex e '' Sp) (reindex e '' Sn) (reindex e x) ell ↔ gYes k p Sp Sn x ell := by
  unfold gYes
  rw [← image_union, (reindex_injective e).injOn.ncard_image]
  refine and_congr ⟨fun ⟨j⟩ => ⟨e.symm j⟩, fun ⟨i⟩ => ⟨e i⟩⟩
    (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · rintro ⟨X', hX', hs⟩
    rw [← e.image_preimage X'] at hX' hs
    rw [e.injective.injOn.ncard_image] at hX'
    exact ⟨_, hX', (gSuff_reindex k p e Sp Sn x _).mp hs⟩
  · rintro ⟨X, hX, hs⟩
    refine ⟨e '' X, ?_, (gSuff_reindex k p e Sp Sn x X).mpr hs⟩
    rwa [e.injective.injOn.ncard_image]

theorem gYes_min (k p : ℕ) {ι : Type} [Finite ι] (Sp Sn : Set (ι → ℝ)) (x : ι → ℝ)
    (ell : ℕ) :
    gYes k p Sp Sn x (min ell (Nat.card ι)) ↔ gYes k p Sp Sn x ell := by
  unfold gYes
  have hX : ∀ X : Set ι, X.ncard ≤ Nat.card ι := fun X => by
    rw [← ncard_univ]; exact ncard_le_ncard (subset_univ X)
  constructor
  · rintro ⟨hne, hk, hl, X, hXc, hs⟩
    exact ⟨hne, hk, lt_of_lt_of_le hl (min_le_left _ _), X, hXc.trans (min_le_left _ _), hs⟩
  · rintro ⟨hne, hk, hl, X, hXc, hs⟩
    have : 0 < Nat.card ι := Nat.card_pos
    exact ⟨hne, hk, lt_min hl this, X, le_min hXc (hX X), hs⟩

theorem gYes_min_fin (k p m : ℕ) (Sp Sn : Set (Fin m → ℝ)) (x : Fin m → ℝ) (ell : ℕ) :
    gYes k p Sp Sn x (min ell m) ↔ gYes k p Sp Sn x ell := by
  have := gYes_min k p Sp Sn x ell
  rwa [Nat.card_fin] at this

/-! ### The concrete problem, read on real vectors -/

theorem toVec_injOn (n : ℕ) : InjOn (Problem.toVec n) {v : List ℚ | v.length = n} := by
  intro a ha b hb h
  simp only [mem_ofPred_eq] at ha hb
  apply List.ext_getElem (ha.trans hb.symm)
  intro i hia hib
  have := congrFun h ⟨i, ha ▸ hia⟩
  simp only [Problem.toVec, Rat.cast_inj] at this
  rwa [List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hib] at this

theorem lpDist_eq (p n : ℕ) (y z : Fin n → ℝ) : Problem.lpDist p n y z = gDist p y z := by
  unfold Problem.lpDist gDist
  rw [finsum_eq_sum_of_fintype]

theorem kNN_finset {V : Type} [DecidableEq V] (k : ℕ) (d : V → ℝ) (Sp Sn : Finset V) :
    kNN k d ↑Sp ↑Sn ↔ ∃ T : Finset V, T ⊆ Sp ∪ Sn ∧ T.card = k ∧
      k < 2 * (T.filter (· ∈ Sp)).card ∧ ∀ a ∈ T, ∀ c ∈ (Sp ∪ Sn) \ T, d a ≤ d c := by
  have key : ∀ T : Finset V, ((↑T : Set V) ∩ ↑Sp).ncard = (T.filter (· ∈ Sp)).card ∧
      ((∀ a ∈ (↑T : Set V), ∀ c ∈ ((↑Sp : Set V) ∪ ↑Sn) \ ↑T, d a ≤ d c) ↔
        ∀ a ∈ T, ∀ c ∈ (Sp ∪ Sn) \ T, d a ≤ d c) := by
    intro T
    refine ⟨?_, ?_⟩
    · rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.filter_mem_eq_inter]
    · simp only [Finset.mem_coe, Set.mem_sdiff, Set.mem_union, Finset.mem_sdiff,
        Finset.mem_union]
  constructor
  · rintro ⟨T, hT, hk, hmaj, hd⟩
    have hfin : T.Finite := (Sp ∪ Sn).finite_toSet.subset (by rwa [Finset.coe_union])
    obtain ⟨h1, h2⟩ := key hfin.toFinset
    refine ⟨hfin.toFinset, ?_, ?_, ?_, ?_⟩
    · intro a ha
      have := hT ((Set.Finite.mem_toFinset hfin).mp ha)
      simpa using this
    · rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hk
    · rw [← h1, Set.Finite.coe_toFinset]; exact hmaj
    · rw [← h2, Set.Finite.coe_toFinset]; exact hd
  · rintro ⟨T, hT, hk, hmaj, hd⟩
    obtain ⟨h1, h2⟩ := key T
    refine ⟨↑T, ?_, by rw [Set.ncard_coe_finset]; exact hk, h1 ▸ hmaj, h2.mpr hd⟩
    rw [← Finset.coe_union]
    exact Finset.coe_subset.mpr hT

theorem classifies_iff (k p n : ℕ) (Spos Sneg : Finset (List ℚ))
    (hlen : ∀ v ∈ Spos ∪ Sneg, v.length = n) (y : Fin n → ℝ) :
    Problem.classifiesPositive k p n Spos Sneg y ↔
      gPos k p (Problem.toVec n '' ↑Spos) (Problem.toVec n '' ↑Sneg) y := by
  unfold gPos
  rw [← kNN_image k _ (Problem.toVec n) _ _
    ((toVec_injOn n).mono fun v hv => hlen v (by simpa using hv)), kNN_finset]
  unfold Problem.classifiesPositive
  simp only [lpDist_eq]


/-- All example vectors have the dimension of `x`. -/
def LengthsOK (I : Problem.Instance) : Prop :=
  (∀ v ∈ I.pos, v.length = I.x.length) ∧ (∀ v ∈ I.neg, v.length = I.x.length)

theorem isYes_iff (q : Problem.Param) (I : Problem.Instance) :
    Problem.IsYes q I ↔ LengthsOK I ∧
      gYes q.k q.p (Problem.toVec I.x.length '' {v | v ∈ I.pos})
        (Problem.toVec I.x.length '' {v | v ∈ I.neg}) (Problem.toVec I.x.length I.x) I.ell := by
  unfold Problem.IsYes Problem.WellFormed Problem.IsSufficientReason
  by_cases hL : LengthsOK I
  · obtain ⟨hp, hn⟩ := hL
    have hlen : ∀ v ∈ I.pos.toFinset ∪ I.neg.toFinset, v.length = I.x.length := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact hp v (List.mem_toFinset.mp h)
      · exact hn v (List.mem_toFinset.mp h)
    have hcl := classifies_iff q.k q.p I.x.length I.pos.toFinset I.neg.toFinset hlen
    simp only [List.coe_toFinset] at hcl
    have hcard : (I.pos.toFinset ∪ I.neg.toFinset).card =
        (Problem.toVec I.x.length '' {v | v ∈ I.pos} ∪
          Problem.toVec I.x.length '' {v | v ∈ I.neg}).ncard := by
      rw [← image_union, ((toVec_injOn _).mono fun v hv => hlen v (by simpa using hv)).ncard_image,
        ← Set.ncard_coe_finset, Finset.coe_union, List.coe_toFinset, List.coe_toFinset]
    simp only [hcl, hcard, gYes, gSuff]
    constructor
    · rintro ⟨⟨hx, -, -, hk, hl⟩, X, hX, hs⟩
      exact ⟨⟨hp, hn⟩, Fin.pos_iff_nonempty.mp hx, hk, hl, ↑X, by rwa [Set.ncard_coe_finset],
        fun y hy => hs y fun i hi => hy i hi⟩
    · rintro ⟨-, hx, hk, hl, X, hX, hs⟩
      refine ⟨⟨Fin.pos_iff_nonempty.mpr hx, hp, hn, hk, hl⟩, X.toFinite.toFinset, ?_, ?_⟩
      · rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      · intro y hy
        exact hs y fun i hi => hy i (by simpa using hi)
  · constructor
    · rintro ⟨⟨-, hp, hn, -⟩, -⟩
      exact absurd ⟨hp, hn⟩ hL
    · rintro ⟨h, -⟩
      exact absurd h hL


/-! ### The vocabulary and the problem on structures -/

/-- The vocabulary of k-Minimum Sufficient Reason instances. -/
fo_language msr with ms where
  /-- `pos v`: `v` is a positive example. -/
  pos : 1
  /-- `neg v`: `v` is a negative example. -/
  neg : 1
  /-- `inp v`: `v` is the input vector. -/
  inp : 1
  /-- `dim d`: `d` is a dimension. -/
  dim : 1
  /-- `posn t`: `t` is a bit position. -/
  posn : 1
  /-- `ell d`: `d` is marked; the number of marked elements is the bound. -/
  ell : 1
  /-- `le t t'`: the order of bit positions. -/
  le : 2
  /-- `has v d`: the vector `v` has a coordinate in dimension `d`. -/
  has : 2
  /-- `minus v d`: the coordinate of `v` in dimension `d` is negative. -/
  minus : 2
  /-- `num v d t`: the numerator of the coordinate has bit 1 at position `t`. -/
  num : 3
  /-- `den v d t`: the denominator of the coordinate has bit 1 at position `t`. -/
  den : 3

fo_predicates Spec.msr ms

section Struct

variable {A : Type} [Spec.msr.Structure A]

/-- The numerator (absolute value) of the coordinate of `v` in dimension `d`, read in binary. -/
noncomputable def numVal (v d : A) : ℕ := binNum MSLe MSPosn (fun t => MSNum v d t)
/-- The denominator of the coordinate of `v` in dimension `d`, read in binary. -/
noncomputable def denVal (v d : A) : ℕ := binNum MSLe MSPosn (fun t => MSDen v d t)

open Classical in
/-- The real coordinate of `v` in dimension `d`: `±num / den`, negative when `minus v d`. -/
noncomputable def coordVal (v d : A) : ℝ :=
  (if MSMinus v d then -(numVal v d : ℝ) else (numVal v d : ℝ)) / (denVal v d : ℝ)

variable (A) in
/-- The dimensions of a structure. -/
def Dims : Type := {d : A // MSDim d}

/-- The real vector of `v`, indexed by the dimensions. -/
noncomputable def vecVal (v : A) : Dims A → ℝ := fun d => coordVal v d.1

/-- `v` is a vector: a positive example, a negative example, or the input vector. -/
def IsVec (v : A) : Prop := MSPos v ∨ MSNeg v ∨ MSInp v

variable (A) in
/-- Yes-instances on structures: the structure is finite, and for an input vector `x₀`, every
vector has a coordinate in every dimension and the real-vector problem `gYes` holds, with `S⁺`
and `S⁻` the sets of real vectors of the positive and negative examples, `x̄` the vector of
`x₀`, and `ℓ` the number of marked elements. -/
def Holds (k p : ℕ) : Prop :=
  Finite A ∧ ∃ x₀ : A, MSInp x₀ ∧ (∀ v d : A, IsVec v → MSDim d → MSHas v d) ∧
    gYes k p (vecVal '' {v : A | MSPos v}) (vecVal '' {v : A | MSNeg v}) (vecVal x₀)
      {a : A | MSEll a}.ncard

end Struct

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Spec.msr.Structure A] [Spec.msr.Structure B]

theorem relMap_equiv₃' (e : A ≃[Spec.msr] B) (r : Spec.msr.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

theorem coordVal_iso (e : A ≃[Spec.msr] B) (v d : A) : coordVal (e v) (e d) = coordVal v d := by
  have hle : ∀ a a' : A, MSLe a a' ↔ MSLe (e a) (e a') := fun a a' => relMap_equiv₂ e msLe a a'
  have hposn : ∀ a : A, MSPosn a ↔ MSPosn (e a) := fun a => relMap_equiv₁ e msPosn a
  have hnum : numVal v d = numVal (e v) (e d) :=
    binNum_equiv e.toEquiv hle hposn fun t => relMap_equiv₃' e msNum v d t
  have hden : denVal v d = denVal (e v) (e d) :=
    binNum_equiv e.toEquiv hle hposn fun t => relMap_equiv₃' e msDen v d t
  have hm : MSMinus v d ↔ MSMinus (e v) (e d) := relMap_equiv₂ e msMinus v d
  unfold coordVal
  rw [← hnum, ← hden]
  by_cases h : MSMinus v d
  · simp only [h, hm.mp h, ite_true]
  · have h' : ¬ MSMinus (e v) (e d) := fun h' => h (hm.mpr h')
    simp only [h, h', ite_false]

/-- The dimensions of isomorphic structures correspond. -/
def dimsEquiv (e : A ≃[Spec.msr] B) : Dims A ≃ Dims B :=
  e.toEquiv.subtypeEquiv fun a => relMap_equiv₁ e msDim a

theorem reindex_vecVal (e : A ≃[Spec.msr] B) (v : A) :
    reindex (dimsEquiv e) (vecVal v) = vecVal (e v) := by
  funext d
  simp only [reindex, vecVal, dimsEquiv]
  rw [← coordVal_iso e]
  congr 1
  exact e.apply_symm_apply d.1

theorem holds_of_iso (k p : ℕ) (e : A ≃[Spec.msr] B) (h : Holds A k p) : Holds B k p := by
  obtain ⟨hfin, x₀, hx, hhas, hy⟩ := h
  have h1 : ∀ (r : Spec.msr.Relations 1) (a : A), RelMap r ![a] ↔ RelMap r ![e a] :=
    fun r a => relMap_equiv₁ e r a
  have hsurj : ∀ b : B, ∃ a : A, e a = b := fun b => ⟨e.symm b, e.apply_symm_apply b⟩
  have hset : ∀ r : Spec.msr.Relations 1,
      reindex (dimsEquiv e) '' (vecVal '' {a : A | RelMap r ![a]}) =
        vecVal '' {b : B | RelMap r ![b]} := by
    intro r
    rw [image_image]
    ext f
    simp only [mem_image, mem_ofPred_eq, reindex_vecVal]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨e a, (h1 r a).mp ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, rfl⟩ := hsurj b
      exact ⟨a, (h1 r a).mpr hb, rfl⟩
  refine ⟨e.toEquiv.finite_iff.mp hfin, e x₀, (h1 msInp x₀).mp hx, ?_, ?_⟩
  · intro v d hv hd
    obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨d, rfl⟩ := hsurj d
    refine (relMap_equiv₂ e msHas v d).mp (hhas v d ?_ ((h1 msDim d).mpr hd))
    rcases hv with hv | hv | hv
    · exact Or.inl ((h1 msPos v).mpr hv)
    · exact Or.inr (Or.inl ((h1 msNeg v).mpr hv))
    · exact Or.inr (Or.inr ((h1 msInp v).mpr hv))
  · rw [← gYes_reindex k p (dimsEquiv e)] at hy
    have hell : {a : A | MSEll a}.ncard = {b : B | MSEll b}.ncard :=
      ncard_setOf_equiv e.toEquiv fun a => h1 msEll a
    have hp := hset msPos
    have hn := hset msNeg
    simp only [MSPos, MSNeg, MSEll] at hp hn hell hy ⊢
    rwa [hp, hn, reindex_vecVal, hell] at hy

end Iso


/-- The vocabulary of the problem (it does not depend on the fixed part). -/
abbrev L (_q : Problem.Param) : Language := Spec.msr

instance (q : Problem.Param) : (L q).IsRelational := inferInstanceAs Spec.msr.IsRelational

/-- **k-Minimum Sufficient Reason(ℝ, D_p)** on finite structures: `Holds` with the fixed
`k` and `p` of `q`. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds A q.k q.p
  iso_invariant := fun e => ⟨holds_of_iso _ _ e, holds_of_iso _ _ e.symm⟩

/-! ### The encoding -/

/-- The vectors of a concrete instance: one per entry of `pos`, one per entry of `neg`, and the
input vector `x`. -/
abbrev VIdx (I : Problem.Instance) : Type := Fin I.pos.length ⊕ Fin I.neg.length ⊕ Unit

/-- The list of coordinates of a vector of a concrete instance. -/
def vecOf (I : Problem.Instance) : VIdx I → List ℚ
  | .inl j => I.pos.get j
  | .inr (.inl j) => I.neg.get j
  | .inr (.inr _) => I.x

/-- The `i`-th coordinate of a vector, `0` past the end of its list. -/
def coord (I : Problem.Instance) (w : VIdx I) (i : ℕ) : ℚ := (vecOf I w).getD i 0

/-- The maximal length of a list of vectors. -/
def maxLen : List (List ℚ) → ℕ
  | [] => 0
  | v :: l => max v.length (maxLen l)

/-- The number of dimension elements of the encoding: the largest length among all vectors. -/
def dimCount (I : Problem.Instance) : ℕ := maxLen (I.x :: (I.pos ++ I.neg))

/-- The universe of the encoding of an instance: its vectors, `dimCount I` dimensions, and
`size I` bit positions. -/
abbrev EUniv (I : Problem.Instance) : Type := VIdx I ⊕ Fin (dimCount I) ⊕ Fin (Problem.size I)

/-- The relations of the encoding, as computations. A coordinate `c` of the vector `w` in
dimension `i` is written as: `minus` iff `c < 0`, the bits of `|num c|` in `num`, the bits of
`den c` in `den`; `has w i` iff `i` is below the length of the list of `w`; the marked set `ell`
is the set of the first `min ℓ (dimCount I)` dimensions; `le` is the order of the bit positions. -/
def encRel (I : Problem.Instance) : ∀ {n}, Spec.msr.Relations n → (Fin n → EUniv I) → Bool
  | _, .pos, x => match x 0 with
    | .inl (.inl _) => true
    | _ => false
  | _, .neg, x => match x 0 with
    | .inl (.inr (.inl _)) => true
    | _ => false
  | _, .inp, x => match x 0 with
    | .inl (.inr (.inr _)) => true
    | _ => false
  | _, .dim, x => match x 0 with
    | .inr (.inl _) => true
    | _ => false
  | _, .posn, x => match x 0 with
    | .inr (.inr _) => true
    | _ => false
  | _, .ell, x => match x 0 with
    | .inr (.inl i) => decide (i.val < I.ell)
    | _ => false
  | _, .le, x => match x 0, x 1 with
    | .inr (.inr t), .inr (.inr t') => decide (t ≤ t')
    | _, _ => false
  | _, .has, x => match x 0, x 1 with
    | .inl w, .inr (.inl i) => decide (i.val < (vecOf I w).length)
    | _, _ => false
  | _, .minus, x => match x 0, x 1 with
    | .inl w, .inr (.inl i) => decide (coord I w i < 0)
    | _, _ => false
  | _, .num, x => match x 0, x 1, x 2 with
    | .inl w, .inr (.inl i), .inr (.inr t) => (coord I w i).num.natAbs.testBit t
    | _, _, _ => false
  | _, .den, x => match x 0, x 1, x 2 with
    | .inl w, .inr (.inl i), .inr (.inr t) => (coord I w i).den.testBit t
    | _, _, _ => false

theorem one_le_ratSize (c : ℚ) : 1 ≤ Problem.ratSize c := by
  unfold Problem.ratSize; omega

theorem length_le_vecSize (v : List ℚ) : v.length + 1 ≤ Problem.vecSize v := by
  unfold Problem.vecSize
  induction v with
  | nil => simp
  | cons c v ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := one_le_ratSize c
    omega

theorem length_le_sum_vecSize (l : List (List ℚ)) : l.length ≤ (l.map Problem.vecSize).sum := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := length_le_vecSize v
    omega

theorem vecSize_le_size (I : Problem.Instance) (v : List ℚ) (hv : v ∈ I.x :: (I.pos ++ I.neg)) :
    Problem.vecSize v ≤ Problem.size I := by
  unfold Problem.size
  rcases List.mem_cons.mp hv with rfl | hv
  · omega
  rcases List.mem_append.mp hv with hv | hv
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.vecSize) hv)
    omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.vecSize) hv)
    omega

theorem le_maxLen {l : List (List ℚ)} {v : List ℚ} (hv : v ∈ l) : v.length ≤ maxLen l := by
  induction l with
  | nil => simp at hv
  | cons u l ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_max_left _ _
    · exact (ih hv).trans (le_max_right _ _)

theorem maxLen_le {l : List (List ℚ)} {N : ℕ} (h : ∀ v ∈ l, v.length ≤ N) : maxLen l ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons u l ih =>
    exact max_le (h u (List.mem_cons_self ..)) (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem vecOf_mem (I : Problem.Instance) (w : VIdx I) : vecOf I w ∈ I.x :: (I.pos ++ I.neg) := by
  rcases w with j | j | _
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.get_mem _ _))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.get_mem _ _))
  · exact List.mem_cons_self ..

theorem dimCount_le_size (I : Problem.Instance) : dimCount I ≤ Problem.size I :=
  maxLen_le fun v hv => (Nat.le_succ _).trans ((length_le_vecSize v).trans (vecSize_le_size I v hv))

theorem pos_length_le_size (I : Problem.Instance) : I.pos.length ≤ Problem.size I := by
  have := length_le_sum_vecSize I.pos
  unfold Problem.size; omega

theorem neg_length_le_size (I : Problem.Instance) : I.neg.length ≤ Problem.size I := by
  have := length_le_sum_vecSize I.neg
  unfold Problem.size; omega

theorem two_le_size (I : Problem.Instance) : 2 ≤ Problem.size I := by
  have := length_le_vecSize I.x
  unfold Problem.size; omega

/-- The encoding of concrete instances, with its two size bounds. -/
def enc : Encoding Spec.msr Problem.Instance where
  size := Problem.size
  Univ := EUniv
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I => encRel I
  card_le := Encoding.linear_bound (c := 5) fun I => by
    have h1 := dimCount_le_size I
    have h2 := pos_length_le_size I
    have h3 := neg_length_le_size I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega


/-! ### The encoded structures -/

namespace Enc

variable {I : Problem.Instance}

/-- The element of an encoded universe carrying the vector `w`. -/
def vecPt (w : VIdx I) : enc.Univ I := Sum.inl w
/-- The element of an encoded universe carrying the dimension `i`. -/
def dimPt (i : Fin (dimCount I)) : enc.Univ I := Sum.inr (Sum.inl i)
/-- The element of an encoded universe carrying the bit position `t` (of place value `2^t`). -/
def posnPt (t : Fin (Problem.size I)) : enc.Univ I := Sum.inr (Sum.inr t)
/-- The index of the input vector `x` among the vectors of an instance. -/
def xIdx (I : Problem.Instance) : VIdx I := Sum.inr (Sum.inr ())

theorem relMap_enc {n : ℕ} (R : Spec.msr.Relations n) (x : Fin n → enc.Univ I) :
    RelMap R x ↔ encRel I R x = true := Iff.rfl

theorem pt_cases (a : enc.Univ I) :
    (∃ w, a = vecPt w) ∨ (∃ i, a = dimPt i) ∨ ∃ t, a = posnPt t := by
  rcases a with w | i | t
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨t, rfl⟩)

theorem vecPt_injective : Function.Injective (vecPt (I := I)) := fun _ _ h => Sum.inl_injective h
theorem dimPt_injective : Function.Injective (dimPt (I := I)) :=
  fun _ _ h => Sum.inl_injective (Sum.inr_injective h)
theorem posnPt_injective : Function.Injective (posnPt (I := I)) :=
  fun _ _ h => Sum.inr_injective (Sum.inr_injective h)

theorem pos_iff (a : enc.Univ I) : MSPos a ↔ ∃ j, a = vecPt (.inl j) := by
  simp only [MSPos, relMap_enc]
  constructor
  · intro h
    rcases a with (j | j | _) | i | t
    · exact ⟨j, rfl⟩
    all_goals simp [encRel] at h
  · rintro ⟨j, rfl⟩; rfl

theorem neg_iff (a : enc.Univ I) : MSNeg a ↔ ∃ j, a = vecPt (.inr (.inl j)) := by
  simp only [MSNeg, relMap_enc]
  constructor
  · intro h
    rcases a with (j | j | _) | i | t
    · simp [encRel] at h
    · exact ⟨j, rfl⟩
    all_goals simp [encRel] at h
  · rintro ⟨j, rfl⟩; rfl

theorem inp_iff (a : enc.Univ I) : MSInp a ↔ a = vecPt (xIdx I) := by
  simp only [MSInp, relMap_enc]
  constructor
  · intro h
    rcases a with (j | j | _) | i | t
    · simp [encRel] at h
    · simp [encRel] at h
    · rfl
    all_goals simp [encRel] at h
  · rintro rfl; rfl

theorem isVec_iff (a : enc.Univ I) : IsVec a ↔ ∃ w, a = vecPt w := by
  constructor
  · intro h
    simp only [IsVec, MSPos, MSNeg, MSInp, relMap_enc] at h
    rcases a with w | i | t
    · exact ⟨w, rfl⟩
    all_goals rcases h with h | h | h <;> simp [encRel] at h
  · rintro ⟨(j | j | _), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem dim_iff (a : enc.Univ I) : MSDim a ↔ ∃ i, a = dimPt i := by
  simp only [MSDim, relMap_enc]
  constructor
  · intro h
    rcases a with w | i | t
    · simp [encRel] at h
    · exact ⟨i, rfl⟩
    · simp [encRel] at h
  · rintro ⟨i, rfl⟩; rfl

theorem posn_iff (a : enc.Univ I) : MSPosn a ↔ ∃ t, a = posnPt t := by
  simp only [MSPosn, relMap_enc]
  constructor
  · intro h
    rcases a with w | i | t
    · simp [encRel] at h
    · simp [encRel] at h
    · exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩; rfl

theorem ell_iff (a : enc.Univ I) :
    MSEll a ↔ ∃ i : Fin (dimCount I), i.val < I.ell ∧ a = dimPt i := by
  simp only [MSEll, relMap_enc]
  constructor
  · intro h
    rcases a with w | i | t
    · simp [encRel] at h
    · exact ⟨i, by simpa [encRel] using h, rfl⟩
    · simp [encRel] at h
  · rintro ⟨i, hi, rfl⟩
    simpa [encRel, dimPt] using hi

theorem le_posnPt (t t' : Fin (Problem.size I)) : MSLe (posnPt t) (posnPt t') ↔ t ≤ t' := by
  simp only [MSLe, relMap_enc]
  simp [encRel, posnPt]

theorem has_pt (w : VIdx I) (i : Fin (dimCount I)) :
    MSHas (vecPt w) (dimPt i) ↔ i.val < (vecOf I w).length := by
  simp only [MSHas, relMap_enc]
  simp [encRel, vecPt, dimPt]

theorem minus_pt (w : VIdx I) (i : Fin (dimCount I)) :
    MSMinus (vecPt w) (dimPt i) ↔ coord I w i < 0 := by
  simp only [MSMinus, relMap_enc]
  simp [encRel, vecPt, dimPt]

theorem num_pt (w : VIdx I) (i : Fin (dimCount I)) (t : Fin (Problem.size I)) :
    MSNum (vecPt w) (dimPt i) (posnPt t) ↔ (coord I w i).num.natAbs.testBit t := by
  simp only [MSNum, relMap_enc]
  simp [encRel, vecPt, dimPt, posnPt]

theorem den_pt (w : VIdx I) (i : Fin (dimCount I)) (t : Fin (Problem.size I)) :
    MSDen (vecPt w) (dimPt i) (posnPt t) ↔ (coord I w i).den.testBit t := by
  simp only [MSDen, relMap_enc]
  simp [encRel, vecPt, dimPt, posnPt]

theorem binEnum : BinEnum (MSLe (A := enc.Univ I)) MSPosn (posnPt (I := I)) where
  injective := posnPt_injective
  posn_iff := posn_iff
  le_iff := le_posnPt

theorem ratSize_coord_le (w : VIdx I) (i : ℕ) : Problem.ratSize (coord I w i) ≤ Problem.size I := by
  have hv := vecSize_le_size I _ (vecOf_mem I w)
  unfold coord
  by_cases hi : i < (vecOf I w).length
  · rw [List.getD_eq_getElem _ _ hi]
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := Problem.ratSize)
      (List.getElem_mem hi))
    unfold Problem.vecSize at hv
    omega
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    have := two_le_size I
    simp [Problem.ratSize]
    omega

theorem numVal_pt (w : VIdx I) (i : Fin (dimCount I)) :
    numVal (vecPt w) (dimPt i) = (coord I w i).num.natAbs := by
  have h := ratSize_coord_le w i
  refine binEnum.binNum_eq_of_testBit _ (Nat.size_le.mp ?_) _ fun t => num_pt w i t
  unfold Problem.ratSize at h
  omega

theorem denVal_pt (w : VIdx I) (i : Fin (dimCount I)) :
    denVal (vecPt w) (dimPt i) = (coord I w i).den := by
  have h := ratSize_coord_le w i
  refine binEnum.binNum_eq_of_testBit _ (Nat.size_le.mp ?_) _ fun t => den_pt w i t
  unfold Problem.ratSize at h
  omega

theorem rat_eq (c : ℚ) :
    ((if c < 0 then -(c.num.natAbs : ℝ) else (c.num.natAbs : ℝ)) / (c.den : ℝ)) = (c : ℝ) := by
  rw [Rat.cast_def]
  congr 1
  rw [Nat.cast_natAbs, Int.cast_abs]
  split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast Rat.num_neg.mpr h), neg_neg]
  · rw [abs_of_nonneg (by exact_mod_cast Rat.num_nonneg.mpr (not_lt.mp h))]

theorem coordVal_pt (w : VIdx I) (i : Fin (dimCount I)) :
    coordVal (vecPt w) (dimPt i) = (coord I w i : ℝ) := by
  unfold coordVal
  rw [numVal_pt, denVal_pt, ← rat_eq]
  by_cases h : coord I w i < 0
  · simp only [(minus_pt w i).mpr h, h, ite_true]
  · have h' : ¬ MSMinus (vecPt w) (dimPt i) := fun h' => h ((minus_pt w i).mp h')
    simp only [h, h', ite_false]

theorem lengths_eq_of_ok (h : LengthsOK I) :
    ∀ v ∈ I.x :: (I.pos ++ I.neg), v.length = I.x.length := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · rfl
  rcases List.mem_append.mp hv with hv | hv
  · exact h.1 v hv
  · exact h.2 v hv

theorem dimCount_eq (h : LengthsOK I) : dimCount I = I.x.length :=
  le_antisymm (maxLen_le fun v hv => (lengths_eq_of_ok h v hv).le)
    (le_maxLen (List.mem_cons_self ..))

theorem hasAll_iff :
    (∀ v d : enc.Univ I, IsVec v → MSDim d → MSHas v d) ↔ LengthsOK I := by
  constructor
  · intro h
    have hlen : ∀ w : VIdx I, (vecOf I w).length = dimCount I := by
      intro w
      refine le_antisymm (le_maxLen (vecOf_mem I w)) ?_
      rcases Nat.eq_zero_or_pos (dimCount I) with h0 | h0
      · rw [h0]; exact Nat.zero_le _
      · have := (has_pt w ⟨dimCount I - 1, by omega⟩).mp
          (h _ _ ((isVec_iff _).mpr ⟨w, rfl⟩) ((dim_iff _).mpr ⟨_, rfl⟩))
        simp only at this
        omega
    have hx := hlen (xIdx I)
    simp only [vecOf, xIdx] at hx
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨j, rfl⟩ := List.get_of_mem hv
      exact (hlen (.inl j)).trans hx.symm
    · obtain ⟨j, rfl⟩ := List.get_of_mem hv
      exact (hlen (.inr (.inl j))).trans hx.symm
  · intro h v d hv hd
    obtain ⟨w, rfl⟩ := (isVec_iff v).mp hv
    obtain ⟨i, rfl⟩ := (dim_iff d).mp hd
    rw [has_pt, lengths_eq_of_ok h _ (vecOf_mem I w), ← dimCount_eq h]
    exact i.isLt

/-- The dimensions of an encoded universe, indexed by `Fin (dimCount I)`. -/
noncomputable def dimsEq (I : Problem.Instance) : Fin (dimCount I) ≃ Dims (enc.Univ I) :=
  Equiv.ofBijective (fun i => ⟨dimPt i, (dim_iff _).mpr ⟨i, rfl⟩⟩)
    ⟨fun i i' h => dimPt_injective (congrArg Subtype.val h), fun d => by
      obtain ⟨i, hi⟩ := (dim_iff d.1).mp d.2
      exact ⟨i, Subtype.ext hi.symm⟩⟩

theorem reindex_vecVal_pt (w : VIdx I) :
    reindex (dimsEq I).symm (vecVal (vecPt w)) = Problem.toVec (dimCount I) (vecOf I w) := by
  funext i
  show coordVal (vecPt w) (dimPt i) = _
  rw [coordVal_pt]
  rfl

theorem image_posV :
    reindex (dimsEq I).symm '' (vecVal '' {a : enc.Univ I | MSPos a}) =
      Problem.toVec (dimCount I) '' {v | v ∈ I.pos} := by
  rw [image_image]
  ext f
  simp only [mem_image, mem_ofPred_eq, pos_iff]
  constructor
  · rintro ⟨a, ⟨j, rfl⟩, rfl⟩
    exact ⟨I.pos.get j, List.get_mem _ _, (reindex_vecVal_pt (I := I) (.inl j)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hv
    exact ⟨vecPt (.inl j), ⟨j, rfl⟩, reindex_vecVal_pt _⟩

theorem image_negV :
    reindex (dimsEq I).symm '' (vecVal '' {a : enc.Univ I | MSNeg a}) =
      Problem.toVec (dimCount I) '' {v | v ∈ I.neg} := by
  rw [image_image]
  ext f
  simp only [mem_image, mem_ofPred_eq, neg_iff]
  constructor
  · rintro ⟨a, ⟨j, rfl⟩, rfl⟩
    exact ⟨I.neg.get j, List.get_mem _ _, (reindex_vecVal_pt (I := I) (.inr (.inl j))).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hv
    exact ⟨vecPt (.inr (.inl j)), ⟨j, rfl⟩, reindex_vecVal_pt _⟩

theorem ncard_ell : {a : enc.Univ I | MSEll a}.ncard = min I.ell (dimCount I) := by
  have hset : {a : enc.Univ I | MSEll a} = dimPt '' initSeg (dimCount I) (min I.ell (dimCount I)) := by
    ext a
    simp only [mem_ofPred_eq, ell_iff, mem_image, initSeg]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, lt_min hi i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, lt_of_lt_of_le hi (min_le_left _ _), rfl⟩
  rw [hset, dimPt_injective.injOn.ncard_image, ncard_initSeg _ _ (min_le_right _ _)]

end Enc

theorem gYes_cast {m n : ℕ} (h : m = n) (k p : ℕ) (P N : Set (List ℚ)) (x : List ℚ) (ell : ℕ) :
    gYes k p (Problem.toVec m '' P) (Problem.toVec m '' N) (Problem.toVec m x) ell ↔
      gYes k p (Problem.toVec n '' P) (Problem.toVec n '' N) (Problem.toVec n x) ell := by
  subst h; rfl

open Enc in
theorem enc_faithful (k p : ℕ) (q : Problem.Param) (hk : q.k = k) (hp : q.p = p)
    (I : Problem.Instance) : Problem.IsYes q I ↔ Holds (enc.Univ I) k p := by
  subst hk hp
  rw [isYes_iff]
  unfold Holds
  have hx : ∀ x₀ : enc.Univ I, MSInp x₀ ↔ x₀ = vecPt (xIdx I) := inp_iff
  simp only [hx, exists_eq_left, hasAll_iff]
  constructor
  · rintro ⟨hL, hy⟩
    refine ⟨Finite.of_fintype _, hL, ?_⟩
    rw [← gYes_reindex _ _ (dimsEq I).symm, image_posV, image_negV, reindex_vecVal_pt, ncard_ell,
      gYes_min_fin, gYes_cast (dimCount_eq hL)]
    exact hy
  · rintro ⟨-, hL, hy⟩
    refine ⟨hL, ?_⟩
    rw [← gYes_reindex _ _ (dimsEq I).symm, image_posV, image_negV, reindex_vecVal_pt, ncard_ell,
      gYes_min_fin, gYes_cast (dimCount_eq hL)] at hy
    exact hy



/-! ### Well-formedness -/

/-- There is exactly one input vector. -/
noncomputable def wfInput : Spec.msr.Sentence :=
  fo% ∃ x, msInp(x) ∧ ∀ y, msInp(y) → y ≐ x

/-- `le` is a linear order on the bit positions. -/
noncomputable def wfOrder : Spec.msr.Sentence :=
  fo% (∀ a, msPosn(a) → msLe(a, a)) ∧
    (∀ a b c, msPosn(a) ∧ msPosn(b) ∧ msPosn(c) ∧ msLe(a, b) ∧ msLe(b, c) → msLe(a, c)) ∧
    (∀ a b, msPosn(a) ∧ msPosn(b) ∧ msLe(a, b) ∧ msLe(b, a) → a ≐ b) ∧
    (∀ a b, msPosn(a) ∧ msPosn(b) → msLe(a, b) ∨ msLe(b, a))

/-- Every element is exactly one of: a positive example, a negative example, the input vector,
a dimension, a bit position. -/
noncomputable def wfSorts : Spec.msr.Sentence :=
  fo% ∀ a,
    (msPos(a) ∧ ¬ msNeg(a) ∧ ¬ msInp(a) ∧ ¬ msDim(a) ∧ ¬ msPosn(a)) ∨
    (¬ msPos(a) ∧ msNeg(a) ∧ ¬ msInp(a) ∧ ¬ msDim(a) ∧ ¬ msPosn(a)) ∨
    (¬ msPos(a) ∧ ¬ msNeg(a) ∧ msInp(a) ∧ ¬ msDim(a) ∧ ¬ msPosn(a)) ∨
    (¬ msPos(a) ∧ ¬ msNeg(a) ∧ ¬ msInp(a) ∧ msDim(a) ∧ ¬ msPosn(a)) ∨
    (¬ msPos(a) ∧ ¬ msNeg(a) ∧ ¬ msInp(a) ∧ ¬ msDim(a) ∧ msPosn(a))

/-- Each relation only relates elements of the expected sorts: `ell` marks dimensions, `le`
relates positions, `has` and `minus` relate a vector and a dimension, `num` and `den` a vector,
a dimension and a position. -/
noncomputable def wfTyping : Spec.msr.Sentence :=
  fo% (∀ a, msEll(a) → msDim(a)) ∧
    (∀ a b, msLe(a, b) → msPosn(a) ∧ msPosn(b)) ∧
    (∀ a b, msHas(a, b) ∨ msMinus(a, b) →
      (msPos(a) ∨ msNeg(a) ∨ msInp(a)) ∧ msDim(b)) ∧
    (∀ a b c, msNum(a, b, c) ∨ msDen(a, b, c) →
      (msPos(a) ∨ msNeg(a) ∨ msInp(a)) ∧ msDim(b) ∧ msPosn(c))

/-- Every coordinate has a nonzero denominator: some bit position carries a bit `1` of it. -/
noncomputable def wfDen : Spec.msr.Sentence :=
  fo% ∀ a b, (msPos(a) ∨ msNeg(a) ∨ msInp(a)) ∧ msDim(b) → ∃ c, msPosn(c) ∧ msDen(a, b, c)

section WF

variable (A : Type) [Spec.msr.Structure A]

/-- The element `a` has exactly one sort (the meaning of `wfSorts`). -/
def SortOf (a : A) : Prop :=
  (MSPos a ∧ ¬ MSNeg a ∧ ¬ MSInp a ∧ ¬ MSDim a ∧ ¬ MSPosn a) ∨
    (¬ MSPos a ∧ MSNeg a ∧ ¬ MSInp a ∧ ¬ MSDim a ∧ ¬ MSPosn a) ∨
    (¬ MSPos a ∧ ¬ MSNeg a ∧ MSInp a ∧ ¬ MSDim a ∧ ¬ MSPosn a) ∨
    (¬ MSPos a ∧ ¬ MSNeg a ∧ ¬ MSInp a ∧ MSDim a ∧ ¬ MSPosn a) ∨
    (¬ MSPos a ∧ ¬ MSNeg a ∧ ¬ MSInp a ∧ ¬ MSDim a ∧ MSPosn a)

/-- The meaning of `wfTyping`. -/
def Typed : Prop :=
  (∀ a : A, MSEll a → MSDim a) ∧
    (∀ a b : A, MSLe a b → MSPosn a ∧ MSPosn b) ∧
    (∀ a b : A, MSHas a b ∨ MSMinus a b → IsVec a ∧ MSDim b) ∧
    (∀ a b c : A, MSNum a b c ∨ MSDen a b c → IsVec a ∧ MSDim b ∧ MSPosn c)

/-- The meaning of `wfOrder`. -/
def PosnOrder : Prop :=
  (∀ a : A, MSPosn a → MSLe a a) ∧
    (∀ a b c : A, MSPosn a ∧ MSPosn b ∧ MSPosn c ∧ MSLe a b ∧ MSLe b c → MSLe a c) ∧
    (∀ a b : A, MSPosn a ∧ MSPosn b ∧ MSLe a b ∧ MSLe b a → a = b) ∧
    (∀ a b : A, MSPosn a ∧ MSPosn b → MSLe a b ∨ MSLe b a)

/-- The meaning of `wfDen`. -/
def DenNonzero : Prop :=
  ∀ v d : A, IsVec v ∧ MSDim d → ∃ t : A, MSPosn t ∧ MSDen v d t

theorem realize_wfDen : A ⊨ wfDen ↔ DenNonzero A := by
  simp only [wfDen, DenNonzero, IsVec, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_rel₁,
    realize_rel₃, Term.realize_var, Sum.elim_inr, Sum.elim_inl, MSPos, MSNeg, MSInp, MSDim,
    MSPosn, MSDen]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]

theorem realize_wfInput : A ⊨ wfInput ↔ ∃ x : A, MSInp x ∧ ∀ y : A, MSInp y → y = x := by
  simp only [wfInput, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, MSInp]
  constructor
  · rintro ⟨i, hr, hu⟩
    exact ⟨i 0, hr, fun y hy => hu (fun _ => y) hy⟩
  · rintro ⟨x, hr, hu⟩
    exact ⟨fun _ => x, hr, fun j hj => hu (j 0) hj⟩

theorem realize_wfOrder : A ⊨ wfOrder ↔ PosnOrder A := by
  simp only [wfOrder, PosnOrder, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, MSPosn, MSLe]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one]
  exact Iff.rfl

theorem realize_wfSorts : A ⊨ wfSorts ↔ ∀ a : A, SortOf A a := by
  simp only [wfSorts, SortOf, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_not, Formula.realize_rel₁,
    Term.realize_var, Sum.elim_inr, MSPos, MSNeg, MSInp, MSDim, MSPosn]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero]

theorem realize_wfTyping : A ⊨ wfTyping ↔ Typed A := by
  simp only [wfTyping, Typed, IsVec, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    realize_rel₃, Term.realize_var, Sum.elim_inr, MSPos, MSNeg, MSInp, MSDim, MSPosn, MSEll, MSLe,
    MSHas, MSMinus, MSNum, MSDen]
  simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one]
  exact Iff.rfl

end WF

/-- The well-formedness sentence: the conjunction of the five conditions above. -/
noncomputable def wfAll : Spec.msr.Sentence := wfInput ⊓ wfOrder ⊓ wfSorts ⊓ wfTyping ⊓ wfDen

theorem realize_wfAll (A : Type) [Spec.msr.Structure A] :
    A ⊨ wfAll ↔ ((∃ x : A, MSInp x ∧ ∀ y : A, MSInp y → y = x) ∧ PosnOrder A ∧
      (∀ a : A, SortOf A a) ∧ Typed A ∧ DenNonzero A) := by
  simp only [wfAll, Sentence.realize_inf, realize_wfInput, realize_wfOrder, realize_wfSorts,
    realize_wfTyping, realize_wfDen, and_assoc]


namespace Enc

variable {I : Problem.Instance}

theorem lt_size_of_testBit {n i : ℕ} (h : n.testBit i = true) : i < n.size := by
  by_contra hi
  have : n < 2 ^ i :=
    lt_of_lt_of_le n.lt_size_self (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))
  rw [Nat.testBit_eq_false_of_lt this] at h
  exact absurd h (by simp)

theorem wf_enc : enc.Univ I ⊨ wfAll := by
  rw [realize_wfAll]
  refine ⟨⟨vecPt (xIdx I), (inp_iff _).mpr rfl, fun y hy => (inp_iff y).mp hy⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun a ha => ?_, fun a b c h => ?_, fun a b h => ?_, fun a b h => ?_⟩
    · obtain ⟨t, rfl⟩ := (posn_iff a).mp ha
      exact (le_posnPt t t).mpr le_rfl
    · obtain ⟨ha, hb, hc, hab, hbc⟩ := h
      obtain ⟨t, rfl⟩ := (posn_iff a).mp ha
      obtain ⟨t', rfl⟩ := (posn_iff b).mp hb
      obtain ⟨t'', rfl⟩ := (posn_iff c).mp hc
      exact (le_posnPt _ _).mpr (((le_posnPt _ _).mp hab).trans ((le_posnPt _ _).mp hbc))
    · obtain ⟨ha, hb, hab, hba⟩ := h
      obtain ⟨t, rfl⟩ := (posn_iff a).mp ha
      obtain ⟨t', rfl⟩ := (posn_iff b).mp hb
      exact congrArg posnPt (le_antisymm ((le_posnPt _ _).mp hab) ((le_posnPt _ _).mp hba))
    · obtain ⟨ha, hb⟩ := h
      obtain ⟨t, rfl⟩ := (posn_iff a).mp ha
      obtain ⟨t', rfl⟩ := (posn_iff b).mp hb
      rcases le_total t t' with h | h
      · exact Or.inl ((le_posnPt _ _).mpr h)
      · exact Or.inr ((le_posnPt _ _).mpr h)
  · intro a
    simp only [SortOf, MSPos, MSNeg, MSInp, MSDim, MSPosn, relMap_enc]
    rcases a with (j | j | _) | i | t <;> simp [encRel]
  · refine ⟨fun a h => ?_, fun a b h => ?_, fun a b h => ?_, fun a b c h => ?_⟩
    · simp only [MSEll, MSDim, relMap_enc] at h ⊢
      rcases a with (j | j | _) | i | t <;> simp [encRel] at h ⊢
    · simp only [MSLe, MSPosn, relMap_enc] at h ⊢
      rcases a with (j | j | _) | i | t <;> rcases b with (j' | j' | _) | i' | t' <;>
        simp [encRel] at h ⊢
    · simp only [IsVec, MSHas, MSMinus, MSPos, MSNeg, MSInp, MSDim, relMap_enc] at h ⊢
      rcases a with (j | j | _) | i | t <;> rcases b with (j' | j' | _) | i' | t' <;>
        simp [encRel] at h ⊢
    · simp only [IsVec, MSNum, MSDen, MSPos, MSNeg, MSInp, MSDim, MSPosn, relMap_enc] at h ⊢
      rcases a with (j | j | _) | i | t <;> rcases b with (j' | j' | _) | i' | t' <;>
        rcases c with (j'' | j'' | _) | i'' | t'' <;> simp [encRel] at h ⊢
  · rintro v d ⟨hv, hd⟩
    obtain ⟨w, rfl⟩ := (isVec_iff v).mp hv
    obtain ⟨i, rfl⟩ := (dim_iff d).mp hd
    obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero (coord I w i).den_nz
    have h1 := lt_size_of_testBit ht
    have h2 := ratSize_coord_le w i
    unfold Problem.ratSize at h2
    exact ⟨posnPt ⟨t, by omega⟩, (posn_iff _).mpr ⟨_, rfl⟩, (den_pt w i _).mpr ht⟩

end Enc


/-! ### Decoding -/

namespace Dec

variable (S : FinPresentation Spec.msr)

/-- A unary relation of a presentation, as a `Bool`. -/
def b1 (r : Spec.msr.Relations 1) (a : Fin S.card) : Bool := S.relBool r ![a]
/-- A binary relation of a presentation, as a `Bool`. -/
def b2 (r : Spec.msr.Relations 2) (a b : Fin S.card) : Bool := S.relBool r ![a, b]
/-- A ternary relation of a presentation, as a `Bool`. -/
def b3 (r : Spec.msr.Relations 3) (a b c : Fin S.card) : Bool := S.relBool r ![a, b, c]

/-- The rank of a bit position: the number of positions strictly below it. -/
def rankB (t : Fin S.card) : ℕ :=
  (Finset.univ.filter fun u => b1 S msPosn u = true ∧ b2 S msLe u t = true ∧ u ≠ t).card

/-- The natural number written in binary by the set of positions `b`. -/
def natB (b : Fin S.card → Bool) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t => b1 S msPosn t = true ∧ b t = true), 2 ^ rankB S t

/-- The rational coordinate of the vector `v` in dimension `d`: `±num / den`. -/
def ratB (v d : Fin S.card) : ℚ :=
  (if b2 S msMinus v d then -(natB S (b3 S msNum v d) : ℚ) else (natB S (b3 S msNum v d) : ℚ)) /
    (natB S (b3 S msDen v d) : ℚ)

/-- The elements of a presentation satisfying a unary relation, in increasing order. -/
def elems (r : Spec.msr.Relations 1) : List (Fin S.card) :=
  (List.finRange S.card).filter (b1 S r)

/-- The coordinates of the vector `v`, one per dimension, dimensions in increasing order. -/
def row (v : Fin S.card) : List ℚ := (elems S msDim).map (ratB S v)

/-- Every vector has a coordinate in every dimension. -/
def hasAllB : Bool :=
  decide (∀ v d : Fin S.card, (b1 S msPos v || b1 S msNeg v || b1 S msInp v) = true →
    b1 S msDim d = true → b2 S msHas v d = true)

/-- The decoded instance, `x₀` being the input vector: positive and negative examples, input
vector and the size of the marked set `ell`; a fixed no-instance (an empty input vector) when
some vector lacks a coordinate. -/
def decodeAt (x₀ : Fin S.card) : Problem.Instance :=
  if hasAllB S then
    ⟨(elems S msPos).map (row S), (elems S msNeg).map (row S), row S x₀, (elems S msEll).length⟩
  else ⟨[], [], [], 0⟩

/-- The decoder: `none` unless there is exactly one input vector. -/
def dec : Option Problem.Instance :=
  match elems S msInp with
  | [x₀] => some (decodeAt S x₀)
  | _ => none

variable {S}

theorem natB_eq (b : Fin S.card → Bool) :
    natB S b = binNum (MSLe (A := Fin S.card)) MSPosn (fun t => b t = true) := by
  classical
  unfold binNum natB
  have hset : {t : Fin S.card | MSPosn t ∧ b t = true} =
      ↑(Finset.univ.filter (fun t => b1 S msPosn t = true ∧ b t = true)) := by
    ext t; simp only [Finset.coe_filter, Finset.mem_univ, true_and]; rfl
  rw [hset, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  unfold bitRank rankB
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u; simp only [Finset.coe_filter, Finset.mem_univ, true_and]; rfl

theorem ratB_eq (v d : Fin S.card) : (ratB S v d : ℝ) = coordVal v d := by
  unfold ratB coordVal numVal denVal
  have h1 : ∀ t, (b3 S msNum v d t = true) ↔ MSNum v d t := fun t => Iff.rfl
  have h2 : ∀ t, (b3 S msDen v d t = true) ↔ MSDen v d t := fun t => Iff.rfl
  rw [← binNum_congr (Le := MSLe) (Posn := MSPosn) h1, ← binNum_congr (Le := MSLe) (Posn := MSPosn) h2,
    ← natB_eq, ← natB_eq]
  by_cases h : MSMinus v d
  · have h' : b2 S msMinus v d = true := h
    simp [h, h']
  · have h' : b2 S msMinus v d = false := Bool.eq_false_iff.mpr h
    simp [h, h']

theorem mem_elems (r : Spec.msr.Relations 1) (a : Fin S.card) :
    a ∈ elems S r ↔ RelMap r ![a] := by
  simp [elems, b1, List.mem_filter]

theorem elems_nodup (r : Spec.msr.Relations 1) : (elems S r).Nodup :=
  (List.nodup_finRange _).filter _

/-- The dimensions of a presentation, indexed by their rank. -/
def dimsEquiv (S : FinPresentation Spec.msr) : Fin (elems S msDim).length ≃ Dims (Fin S.card) :=
  ((elems_nodup msDim).getEquiv _).trans (Equiv.subtypeEquivRight fun a => mem_elems msDim a)

theorem reindex_vecVal (v : Fin S.card) :
    reindex (dimsEquiv S).symm (vecVal v) = Problem.toVec (elems S msDim).length (row S v) := by
  funext i
  simp only [reindex, Equiv.symm_symm, vecVal, Problem.toVec, row]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, ratB_eq]
  rfl

theorem image_elems (r : Spec.msr.Relations 1) :
    Problem.toVec (elems S msDim).length '' {w | w ∈ (elems S r).map (row S)} =
      reindex (dimsEquiv S).symm '' (vecVal '' {a : Fin S.card | RelMap r ![a]}) := by
  rw [image_image]
  ext f
  simp only [mem_image, mem_ofPred_eq, List.mem_map, mem_elems, reindex_vecVal]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

theorem length_elems (r : Spec.msr.Relations 1) :
    (elems S r).length = {a : Fin S.card | RelMap r ![a]}.ncard := by
  classical
  rw [← List.toFinset_card_of_nodup (elems_nodup r), ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp [mem_elems]

theorem hasAll_iff :
    (∀ v d : Fin S.card, IsVec v → MSDim d → MSHas v d) ↔ hasAllB S = true := by
  simp [hasAllB, IsVec, MSPos, MSNeg, MSInp, MSDim, MSHas, b1, b2, or_assoc]

theorem eq_singleton {α : Type} {l : List α} {x : α} (hl : l.Nodup) (h : ∀ a, a ∈ l ↔ a = x) :
    l = [x] := by
  match l, hl with
  | [], _ => exact absurd ((h x).mpr rfl) (by simp)
  | [a], _ => rw [(h a).mp (by simp)]
  | a :: b :: t, hl =>
    have ha := (h a).mp (by simp)
    have hb := (h b).mp (by simp)
    exact absurd (by rw [ha, ← hb]; simp) (List.nodup_cons.mp hl).1

theorem not_isYes_empty (q : Problem.Param) : ¬ Problem.IsYes q ⟨[], [], [], 0⟩ := by
  rintro ⟨⟨h, -⟩, -⟩
  exact absurd h (by simp)

theorem holds_iff (k p : ℕ) (x₀ : Fin S.card) (hx : ∀ a : Fin S.card, MSInp a ↔ a = x₀) :
    Holds (Fin S.card) k p ↔ hasAllB S = true ∧
      gYes k p (vecVal '' {v : Fin S.card | MSPos v}) (vecVal '' {v : Fin S.card | MSNeg v})
        (vecVal x₀) {a : Fin S.card | MSEll a}.ncard := by
  unfold Holds
  simp only [hx, exists_eq_left, hasAll_iff]
  exact ⟨fun h => h.2, fun h => ⟨Finite.of_fintype _, h⟩⟩

theorem sound (q : Problem.Param) (I : Problem.Instance) (hI : I ∈ dec S) :
    Problem.IsYes q I ↔ Holds (Fin S.card) q.k q.p := by
  unfold dec at hI
  split at hI
  · next x₀ hx₀ =>
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    have hx : ∀ a : Fin S.card, MSInp a ↔ a = x₀ := fun a => by
      show RelMap msInp ![a] ↔ _
      rw [← mem_elems, hx₀, List.mem_singleton]
    rw [holds_iff _ _ x₀ hx]
    unfold decodeAt
    split_ifs with hH
    · rw [isYes_iff]
      have hlen : (row S x₀).length = (elems S msDim).length := List.length_map _
      have hL : LengthsOK ⟨(elems S msPos).map (row S), (elems S msNeg).map (row S), row S x₀,
          (elems S msEll).length⟩ := by
        refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;>
        · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hv
          simp [row]
      simp only [hL, hH, true_and]
      rw [gYes_cast hlen, image_elems, image_elems, length_elems msEll, ← reindex_vecVal,
        gYes_reindex]
      rfl
    · exact iff_of_false (not_isYes_empty q) (fun h => hH h.1)
  · exact absurd hI (by simp)

theorem total (hW : (Fin S.card) ⊨ wfAll) : (dec S).isSome := by
  obtain ⟨⟨x₀, hx₀, hu⟩, -⟩ := (realize_wfAll _).mp hW
  have h : elems S msInp = [x₀] :=
    eq_singleton (elems_nodup _) fun a => by
      rw [mem_elems]
      exact ⟨fun ha => hu a ha, fun ha => ha ▸ hx₀⟩
  unfold dec
  rw [h]
  rfl

end Dec

/-! ### The statement -/

/-- The well-formedness sentence `wfAll` (it does not depend on the fixed part). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence := wfAll

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The encoding of concrete instances (it does not depend on the fixed part). -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance := enc

/-- The declared size of the encoding is the size of `Problem.size`. -/
theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-- On every encoded instance, the well-formed problem holds exactly on concrete yes-instances. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun I =>
  (enc_faithful q.k q.p q rfl rfl I).trans ⟨fun h => ⟨Enc.wf_enc, h⟩, And.right⟩

/-- The computable decoding of well-formed structures. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := Dec.dec
  sound := fun _ i hi => Dec.sound q i hi
  total := fun _ _ hW => Dec.total hW

end Spec

/-- Theorem 4.1 (1): k-Minimum Sufficient Reason(ℝ, D_p) is NP-hard, for every fixed odd `k ≥ 1`
and `p > 0`, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
