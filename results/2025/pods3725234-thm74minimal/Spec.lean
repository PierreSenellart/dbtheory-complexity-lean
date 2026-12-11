import Problem
import DescriptiveComplexity

/-!
# k-Minimal Sufficient Reason({0,1}, D_H) on finite structures

The problem `Problem.IsYes q` of `Problem.lean` (`k-Minimal Sufficient Reason({0,1}, D_H)`,
`k = q.val`), restated as a decision problem on finite relational structures of the
vocabulary `Language.kmsr`, with a faithful, size-honest encoding of the concrete instances
and a computable decoding of the well-formed structures.

A structure has two kinds of elements:

* *coordinates*, on which the unary relations `dim` (the coordinate is one of the `n`
  dimensions of the space), `xbit` (the input vector `x̄` has a `1` there) and `inX` (the
  coordinate belongs to the set `X`) live;
* *points*, the vectors of `S⁺ ∪ S⁻`, marked by `pos` (the point is in `S⁺`) and `neg` (the
  point is in `S⁻`); `bit p c` says that the point `p` has a `1` at coordinate `c`, and
  `len p c` marks, in unary, the coordinates that lie within the length of `p`.

See `Spec.NOTES.md` for the encoding and every choice made in it.
-/

namespace FirstOrder

namespace Language

/-- The relational vocabulary of `k`-Minimal Sufficient Reason instances over `{0,1}`. -/
fo_language kmsr with ms where
  /-- `dim c`: the coordinate `c` is one of the dimensions of the space `{0,1}ⁿ`. -/
  dim : 1
  /-- `xbit c`: the input vector `x̄` has a `1` at the coordinate `c`. -/
  xbit : 1
  /-- `inX c`: the coordinate `c` belongs to the set of components `X`. -/
  inX : 1
  /-- `pos p`: the point `p` is a positive example (in `S⁺`). -/
  pos : 1
  /-- `neg p`: the point `p` is a negative example (in `S⁻`). -/
  neg : 1
  /-- `len p c`: the coordinate `c` lies within the length of the vector `p`. -/
  len : 2
  /-- `bit p c`: the vector `p` has a `1` at the coordinate `c`. -/
  bit : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem: `Language.kmsr`, the same for every `k`. -/
abbrev L (_q : Problem.Param) : Language := Language.kmsr

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs Language.kmsr.IsRelational

/-! ### Generic `k`-NN semantics

The classification and the (minimal) sufficient reasons, stated once over an abstract type
`Pt` of points, a type `V` of vectors with a distance `d : V → Pt → ℕ`, and a type `S` of
sets of components with an agreement relation and a strict-inclusion relation. Both the
concrete problem and the structure semantics are instances of these definitions. -/

section Generic

variable {Pt V S : Type*}

/-- `k`-NN positive classification (optimistic tie-breaking): some set `T` of `k` points,
a strict majority of them positive, all at least as close to `z` as every point outside
`T`. -/
def GCls (k : ℕ) (isPos : Pt → Prop) (d : V → Pt → ℕ) (z : V) : Prop :=
  ∃ T : Set Pt, T.ncard = k ∧ k < 2 * (T ∩ {p | isPos p}).ncard ∧
    ∀ y ∈ T, ∀ w, w ∉ T → d z y ≤ d z w

/-- `Y` is a sufficient reason for `x`: every vector agreeing with `x` on `Y` is classified
as `x` is. -/
def GSuff (cls : V → Prop) (agree : S → V → Prop) (x : V) (Y : S) : Prop :=
  ∀ z, agree Y z → (cls z ↔ cls x)

/-- `X` is a minimal sufficient reason for `x`: a sufficient reason with no sufficient
reason strictly below it. -/
def GMin (cls : V → Prop) (agree : S → V → Prop) (x : V) (lt : S → S → Prop) (X : S) :
    Prop :=
  GSuff cls agree x X ∧ ¬ ∃ Y, lt Y X ∧ GSuff cls agree x Y

end Generic

section GenericTransfer

variable {Pt₁ Pt₂ V₁ V₂ S₁ S₂ : Type*}

private theorem gCls_of_equiv (k : ℕ) {pos₁ : Pt₁ → Prop} {pos₂ : Pt₂ → Prop}
    {d₁ : V₁ → Pt₁ → ℕ} {d₂ : V₂ → Pt₂ → ℕ} (e : Pt₁ ≃ Pt₂)
    (hpos : ∀ p, pos₂ (e p) ↔ pos₁ p) (z₁ : V₁) (z₂ : V₂)
    (hd : ∀ p, d₂ z₂ (e p) = d₁ z₁ p) :
    GCls k pos₁ d₁ z₁ → GCls k pos₂ d₂ z₂ := by
  rintro ⟨T, hcard, hmaj, hnear⟩
  refine ⟨e '' T, ?_, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective T e.injective, hcard]
  · have h : e '' T ∩ {p | pos₂ p} = e '' (T ∩ {p | pos₁ p}) := by
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        exact ⟨p, ⟨hp, (hpos p).mp hq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (hpos p).mpr hp'⟩
    rw [h, Set.ncard_image_of_injective _ e.injective]
    exact hmaj
  · rintro _ ⟨y, hy, rfl⟩ w hw
    have hw' : e.symm w ∉ T := fun h => hw ⟨_, h, e.apply_symm_apply w⟩
    have := hnear y hy _ hw'
    rw [hd, ← e.apply_symm_apply w, hd]
    exact this

/-- The classification transfers along a bijection of the points that preserves the
positive points and the distances. -/
theorem gCls_congr (k : ℕ) {pos₁ : Pt₁ → Prop} {pos₂ : Pt₂ → Prop}
    {d₁ : V₁ → Pt₁ → ℕ} {d₂ : V₂ → Pt₂ → ℕ} (e : Pt₁ ≃ Pt₂)
    (hpos : ∀ p, pos₂ (e p) ↔ pos₁ p) (z₁ : V₁) (z₂ : V₂)
    (hd : ∀ p, d₂ z₂ (e p) = d₁ z₁ p) :
    GCls k pos₁ d₁ z₁ ↔ GCls k pos₂ d₂ z₂ := by
  refine ⟨gCls_of_equiv k e hpos z₁ z₂ hd, gCls_of_equiv k e.symm ?_ z₂ z₁ ?_⟩
  · intro q
    rw [← hpos, e.apply_symm_apply]
  · intro q
    rw [← hd, e.apply_symm_apply]

/-- Sufficient reasons transfer along a surjection of the vectors that preserves the
classification and the agreement. -/
theorem gSuff_congr {cls₁ : V₁ → Prop} {cls₂ : V₂ → Prop} {agree₁ : S₁ → V₁ → Prop}
    {agree₂ : S₂ → V₂ → Prop} {x₁ : V₁} {x₂ : V₂} (f : V₁ → V₂)
    (hf : Function.Surjective f) (hcls : ∀ z, cls₂ (f z) ↔ cls₁ z) (hx : f x₁ = x₂)
    (g : S₁ → S₂) (hagree : ∀ Y z, agree₂ (g Y) (f z) ↔ agree₁ Y z) (Y : S₁) :
    GSuff cls₁ agree₁ x₁ Y ↔ GSuff cls₂ agree₂ x₂ (g Y) := by
  constructor
  · intro h z₂ hz₂
    obtain ⟨z, rfl⟩ := hf z₂
    rw [← hx, hcls, hcls]
    exact h z ((hagree Y z).mp hz₂)
  · intro h z hz
    rw [← hcls, ← hcls, hx]
    exact h (f z) ((hagree Y z).mpr hz)

/-- Minimal sufficient reasons transfer along a surjection of the vectors and a map of the
sets of components that preserves agreement and is onto the sets strictly below. -/
theorem gMin_congr {cls₁ : V₁ → Prop} {cls₂ : V₂ → Prop} {agree₁ : S₁ → V₁ → Prop}
    {agree₂ : S₂ → V₂ → Prop} {x₁ : V₁} {x₂ : V₂} {lt₁ : S₁ → S₁ → Prop}
    {lt₂ : S₂ → S₂ → Prop} {X₁ : S₁} {X₂ : S₂} (f : V₁ → V₂)
    (hf : Function.Surjective f) (hcls : ∀ z, cls₂ (f z) ↔ cls₁ z) (hx : f x₁ = x₂)
    (g : S₁ → S₂) (hagree : ∀ Y z, agree₂ (g Y) (f z) ↔ agree₁ Y z) (hX : g X₁ = X₂)
    (hlt : ∀ Y, lt₁ Y X₁ → lt₂ (g Y) X₂)
    (hlt' : ∀ Y', lt₂ Y' X₂ → ∃ Y, lt₁ Y X₁ ∧ g Y = Y') :
    GMin cls₁ agree₁ x₁ lt₁ X₁ ↔ GMin cls₂ agree₂ x₂ lt₂ X₂ := by
  have hs := gSuff_congr f hf hcls hx g hagree
  unfold GMin
  rw [hs, hX]
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro ⟨Y, hY, hsY⟩
    exact ⟨g Y, hlt Y hY, (hs Y).mp hsY⟩
  · rintro ⟨Y', hY', hsY'⟩
    obtain ⟨Y, hY, rfl⟩ := hlt' Y' hY'
    exact ⟨Y, hY, (hs Y).mpr hsY'⟩

end GenericTransfer

/-! ### The semantics on structures -/

/- The predicates `MSDim a`, `MSXbit a`, `MSInX a`, `MSPos a`, `MSNeg a`, `MSLen a b` and
`MSBit a b` reading the symbols off a structure. -/
fo_predicates Language.kmsr ms

section Semantics

variable {A : Type} [Language.kmsr.Structure A]

/-- A point: an element marked positive or negative, i.e. an element of `S⁺ ∪ S⁻`. -/
def IsPoint (a : A) : Prop := MSPos a ∨ MSNeg a

/-- The Hamming distance between a vector `z` (a predicate on the coordinates, `true` = 1)
and a point `p`: the number of dimensions on which they differ. -/
noncomputable def dist (z : A → Prop) (p : A) : ℕ :=
  {c : A | MSDim c ∧ ¬(z c ↔ MSBit p c)}.ncard

/-- The `k`-NN classifier of the structure classifies the vector `z` positively. -/
def Classifies (k : ℕ) (z : A → Prop) : Prop :=
  GCls k (fun p : {a : A // IsPoint a} => MSPos p.1) (fun z p => dist z p.1) z

/-- The vector `z` agrees with the input vector `x̄` on every dimension in `Y`. -/
def Agree (Y : Set A) (z : A → Prop) : Prop :=
  ∀ c, MSDim c → c ∈ Y → (z c ↔ MSXbit c)

variable (A) in
/-- The structure is a yes-instance: it has at least `k` points, and the marked set `X` is a
minimal sufficient reason for the input vector `x̄` with respect to the `k`-NN classifier. -/
def Holds (k : ℕ) : Prop :=
  k ≤ Nat.card {a : A // IsPoint a} ∧
    GMin (Classifies (A := A) k) Agree (fun c => MSXbit c) (· ⊂ ·) {c : A | MSInX c}

end Semantics

section Invariance

variable {A B : Type} [Language.kmsr.Structure A] [Language.kmsr.Structure B]

private theorem holds_of_equiv (e : A ≃[Language.kmsr] B) (k : ℕ) :
    Holds A k → Holds B k := by
  have hdim : ∀ a, MSDim a ↔ MSDim (e a) := fun a => relMap_equiv₁ e msDim a
  have hx : ∀ a, MSXbit a ↔ MSXbit (e a) := fun a => relMap_equiv₁ e msXbit a
  have hinX : ∀ a, MSInX a ↔ MSInX (e a) := fun a => relMap_equiv₁ e msInX a
  have hpos : ∀ a, MSPos a ↔ MSPos (e a) := fun a => relMap_equiv₁ e msPos a
  have hneg : ∀ a, MSNeg a ↔ MSNeg (e a) := fun a => relMap_equiv₁ e msNeg a
  have hbit : ∀ a b, MSBit a b ↔ MSBit (e a) (e b) := fun a b => relMap_equiv₂ e msBit a b
  have hpt : ∀ a, IsPoint a ↔ IsPoint (e a) := fun a => or_congr (hpos a) (hneg a)
  let ePt : {a : A // IsPoint a} ≃ {b : B // IsPoint b} :=
    e.toEquiv.subtypeEquiv fun a => hpt a
  have hX : e '' {a : A | MSInX a} = {b : B | MSInX b} := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hinX a).mp ha
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      show MSInX _
      rw [hinX, e.apply_symm_apply]
      exact hb
  rintro ⟨hk, hmin⟩
  refine ⟨le_of_le_of_eq hk (Nat.card_congr ePt), ?_⟩
  refine (gMin_congr (fun z b => z (e.symm b)) ?_ ?_ ?_ (fun Y => e '' Y) ?_ ?_ ?_ ?_).mp hmin
  · intro z
    exact ⟨fun a => z (e a), funext fun b => by simp⟩
  · intro z
    unfold Classifies
    refine gCls_congr k ePt.symm ?_ _ _ ?_
    · intro p
      change MSPos (e.symm p.1) ↔ MSPos p.1
      rw [hpos, e.apply_symm_apply]
    · intro p
      change dist _ (e.symm p.1) = dist _ p.1
      unfold dist
      rw [← Set.ncard_image_of_injective _ e.injective]
      congr 1
      ext c
      constructor
      · rintro ⟨a, ⟨ha, hza⟩, rfl⟩
        refine ⟨(hdim a).mp ha, ?_⟩
        simpa [hbit] using hza
      · rintro ⟨hc, hzc⟩
        refine ⟨e.symm c, ⟨by rwa [hdim, e.apply_symm_apply], ?_⟩, e.apply_symm_apply c⟩
        simpa [hbit] using hzc
  · funext b
    simp [hx]
  · intro Y z
    constructor
    · intro h a ha hY
      have := h (e a) ((hdim a).mp ha) ⟨a, hY, rfl⟩
      simpa [hx] using this
    · rintro h _ hc ⟨a, hY, rfl⟩
      have := h a ((hdim a).mpr hc) hY
      simpa [hx] using this
  · exact hX
  · intro Y hY
    rw [← hX]
    exact (e.injective.image_strictMono) hY
  · intro Y' hY'
    refine ⟨e.symm '' Y', ?_, ?_⟩
    · have h : e.symm '' {b : B | MSInX b} = {a : A | MSInX a} := by
        rw [← hX, Set.image_image]
        simp
      rw [← h]
      exact e.symm.injective.image_strictMono hY'
    · rw [Set.image_image]
      simp

/-- The semantics is invariant under isomorphisms. -/
theorem holds_iso (e : A ≃[Language.kmsr] B) (k : ℕ) : Holds A k ↔ Holds B k :=
  ⟨holds_of_equiv e k, holds_of_equiv e.symm k⟩

end Invariance

/-! ### The concrete problem in the generic form -/

section Concrete

theorem classifiesPositive_iff (k : ℕ) (pos neg : Finset (List Bool)) (z : List Bool) :
    Problem.classifiesPositive k pos neg z ↔
      GCls k (fun p : {v // v ∈ pos ∪ neg} => p.1 ∈ pos)
        (fun z p => Problem.hamming z p.1) z := by
  classical
  have hrange : ∀ T : Finset (List Bool), T ⊆ pos ∪ neg →
      (T : Set (List Bool)) ⊆ Set.range (Subtype.val : {v // v ∈ pos ∪ neg} → List Bool) :=
    fun T hT v hv => ⟨⟨v, hT hv⟩, rfl⟩
  have key : ∀ T : Finset (List Bool), T ⊆ pos ∪ neg →
      ((Subtype.val ⁻¹' (T : Set (List Bool)) : Set {v // v ∈ pos ∪ neg}).ncard = T.card ∧
      (Subtype.val ⁻¹' (T : Set (List Bool)) ∩
        {p : {v // v ∈ pos ∪ neg} | p.1 ∈ pos}).ncard = (T ∩ pos).card) := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [Set.ncard_preimage_of_injective_subset_range Subtype.val_injective (hrange T hT),
        Set.ncard_coe_finset]
    · have h : Subtype.val ⁻¹' (T : Set (List Bool)) ∩
          {p : {v // v ∈ pos ∪ neg} | p.1 ∈ pos} =
          Subtype.val ⁻¹' ((T ∩ pos : Finset (List Bool)) : Set (List Bool)) := by
        ext p
        simp
      rw [h, Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
        (hrange _ (Finset.inter_subset_left.trans hT)), Set.ncard_coe_finset]
  constructor
  · rintro ⟨T, hTU, hcard, hmaj, hnear⟩
    obtain ⟨h1, h2⟩ := key T hTU
    refine ⟨Subtype.val ⁻¹' (T : Set (List Bool)), by rw [h1, hcard], by rw [h2]; exact hmaj,
      ?_⟩
    intro y hy w hw
    exact hnear y.1 hy w.1 (Finset.mem_sdiff.mpr ⟨w.2, hw⟩)
  · rintro ⟨T', hcard, hmaj, hnear⟩
    let T : Finset (List Bool) :=
      (pos ∪ neg).filter fun v => ∃ h : v ∈ pos ∪ neg, (⟨v, h⟩ : {v // v ∈ pos ∪ neg}) ∈ T'
    have hTU : T ⊆ pos ∪ neg := Finset.filter_subset _ _
    have hT : Subtype.val ⁻¹' (T : Set (List Bool)) = T' := by
      ext p
      have := p.2
      simp only [Finset.mem_union] at this
      simp [T, this]
    obtain ⟨h1, h2⟩ := key T hTU
    rw [hT] at h1 h2
    refine ⟨T, hTU, by rw [← h1, hcard], by rw [← h2]; exact hmaj, ?_⟩
    intro y hy w hw
    obtain ⟨hwU, hwT⟩ := Finset.mem_sdiff.mp hw
    have hyT' : (⟨y, hTU hy⟩ : {v // v ∈ pos ∪ neg}) ∈ T' := by
      rw [← hT]
      exact hy
    have hwT' : (⟨w, hwU⟩ : {v // v ∈ pos ∪ neg}) ∉ T' := by
      rw [← hT]
      exact hwT
    exact hnear _ hyT' _ hwT'

theorem isMinimalSufficientReason_iff (k : ℕ) (pos neg : Finset (List Bool))
    (x : List Bool) (X : Finset ℕ) :
    Problem.IsMinimalSufficientReason k pos neg x X ↔
      GMin (fun y : {y : List Bool // y.length = x.length} =>
          Problem.classifiesPositive k pos neg y.1)
        (fun (Y : Finset ℕ) y => ∀ i ∈ Y, y.1[i]? = x[i]?) ⟨x, rfl⟩ (· ⊂ ·) X := by
  have h : ∀ Y, Problem.IsSufficientReason k pos neg x Y ↔
      GSuff (fun y : {y : List Bool // y.length = x.length} =>
          Problem.classifiesPositive k pos neg y.1)
        (fun (Y : Finset ℕ) y => ∀ i ∈ Y, y.1[i]? = x[i]?) ⟨x, rfl⟩ Y :=
    fun Y => ⟨fun h y hy => h y.1 y.2 hy, fun h y hl hy => h ⟨y, hl⟩ hy⟩
  unfold Problem.IsMinimalSufficientReason GMin
  simp only [h]

end Concrete

/-! ### Lists of booleans representing predicates -/

section Rep

/-- The list `l` represents the predicate `P` on `Fin n`: it has length `n`, and its `j`-th
entry is `true` exactly when `P j` holds. -/
def Rep (l : List Bool) {n : ℕ} (P : Fin n → Prop) : Prop :=
  l.length = n ∧ ∀ j : Fin n, (l[(j : ℕ)]? = some true ↔ P j)

theorem Rep.eq_ofFn {l : List Bool} {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (h : Rep l P) : l = List.ofFn fun j => decide (P j) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have hj := h.2 ⟨i, hi⟩
    have hl : i < l.length := h.1 ▸ hi
    rw [List.getElem?_eq_getElem hl] at hj ⊢
    rw [List.getElem?_ofFn]
    simp only [hi, Option.some.injEq] at hj ⊢
    by_cases hP : P ⟨i, hi⟩
    · simp [hP, hj.mpr hP]
    · simp only [hP, iff_false] at hj
      simp [hP, hj]
  · rw [List.getElem?_eq_none (by rw [h.1]; omega), List.getElem?_eq_none (by simp; omega)]

theorem rep_ofFn {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Rep (List.ofFn fun j => decide (P j)) P :=
  ⟨by simp, fun j => by simp⟩

theorem hamming_ofFn : ∀ {n : ℕ} (g h : Fin n → Bool),
    Problem.hamming (List.ofFn g) (List.ofFn h) =
      (Finset.univ.filter fun j => g j ≠ h j).card
  | 0, g, h => by simp [Problem.hamming]
  | n + 1, g, h => by
    have ih := hamming_ofFn (fun j => g j.succ) (fun j => h j.succ)
    simp only [Problem.hamming] at ih ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.count_cons, ih]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    cases g 0 <;> cases h 0 <;> simp [add_comm]

theorem hamming_rep {u v : List Bool} {n : ℕ} {P Q : Fin n → Prop} (hu : Rep u P)
    (hv : Rep v Q) : Problem.hamming u v = {j | ¬(P j ↔ Q j)}.ncard := by
  classical
  rw [hu.eq_ofFn, hv.eq_ofFn, hamming_ofFn, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

theorem getElem?_eq_iff_of_rep {u v : List Bool} {n : ℕ} {P Q : Fin n → Prop} (hu : Rep u P)
    (hv : Rep v Q) (j : Fin n) : u[(j : ℕ)]? = v[(j : ℕ)]? ↔ (P j ↔ Q j) := by
  classical
  rw [hu.eq_ofFn, hv.eq_ofFn]
  simp

end Rep

/-! ### Structures read as concrete instances -/

section Correspondence

variable {A : Type} [Language.kmsr.Structure A]

/-- A structure whose dimensions are enumerated by `σ`, and whose input vector, set `X`
and points are read off as the lists and sets of a concrete instance `I`, is a yes-instance
exactly when `I` has at least `k` points and `I.X` is a minimal sufficient reason. -/
theorem holds_iff_of_rep (k : ℕ) (I : Problem.Instance) {n : ℕ} (σ : Fin n → A)
    (hσ : Function.Injective σ) (hdim : ∀ c, MSDim c ↔ ∃ j, σ j = c)
    (hx : Rep I.x fun j => MSXbit (σ j))
    (ePt : {a : A // IsPoint a} ≃ {v // v ∈ I.pos ∪ I.neg})
    (hvec : ∀ p, Rep (ePt p).1 fun j => MSBit p.1 (σ j))
    (hpos : ∀ p, (ePt p).1 ∈ I.pos ↔ MSPos p.1)
    (hX : ∀ i, i ∈ I.X ↔ ∃ j : Fin n, (j : ℕ) = i ∧ MSInX (σ j))
    (hXdim : ∀ c : A, MSInX c → MSDim c) :
    Holds A k ↔ k ≤ (I.pos ∪ I.neg).card ∧
      Problem.IsMinimalSufficientReason k I.pos I.neg I.x I.X := by
  classical
  refine and_congr ?_ ?_
  · rw [Nat.card_congr ePt, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [isMinimalSufficientReason_iff]
  let f : (A → Prop) → {y : List Bool // y.length = I.x.length} := fun z =>
    ⟨List.ofFn (fun j : Fin n => decide (z (σ j))), by rw [List.length_ofFn, hx.1]⟩
  have hfrep : ∀ z, Rep (f z).1 (fun j => z (σ j)) := fun z => rep_ofFn _
  let g : Set A → Finset ℕ := fun Y =>
    (Finset.univ.filter (fun j : Fin n => σ j ∈ Y)).map Fin.valEmbedding
  have hg : ∀ Y i, i ∈ g Y ↔ ∃ j : Fin n, (j : ℕ) = i ∧ σ j ∈ Y := by
    intro Y i
    simp only [g, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨j, hj, he⟩ => ⟨j, he, hj⟩, fun ⟨j, he, hj⟩ => ⟨j, hj, he⟩⟩
  have hdimσ : ∀ j, MSDim (σ j) := fun j => (hdim _).mpr ⟨j, rfl⟩
  refine gMin_congr f ?_ ?_ ?_ g ?_ ?_ ?_ ?_
  · -- every vector of the right length is read off a predicate
    rintro ⟨y, hy⟩
    refine ⟨fun c => ∃ j, σ j = c ∧ y[(j : ℕ)]? = some true, Subtype.ext ?_⟩
    have hr : Rep y fun j => ∃ j', σ j' = σ j ∧ y[(j' : ℕ)]? = some true := by
      refine ⟨hy.trans hx.1, fun j => ⟨fun h => ⟨j, rfl, h⟩, ?_⟩⟩
      rintro ⟨j', hj', h⟩
      rwa [← hσ hj']
    show List.ofFn _ = y
    convert (hr.eq_ofFn).symm
  · intro z
    rw [classifiesPositive_iff]
    unfold Classifies
    refine (gCls_congr k ePt hpos z (f z).1 ?_).symm
    intro p
    rw [hamming_rep (hfrep z) (hvec p)]
    unfold dist
    have hset : {c : A | MSDim c ∧ ¬(z c ↔ MSBit p.1 c)} =
        σ '' {j | ¬(z (σ j) ↔ MSBit p.1 (σ j))} := by
      ext c
      constructor
      · rintro ⟨hc, hzc⟩
        obtain ⟨j, rfl⟩ := (hdim c).mp hc
        exact ⟨j, hzc, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hdimσ j, hj⟩
    rw [hset, Set.ncard_image_of_injective _ hσ]
  · exact Subtype.ext hx.eq_ofFn.symm
  · intro Y z
    constructor
    · intro h c hc hcY
      obtain ⟨j, rfl⟩ := (hdim c).mp hc
      exact (getElem?_eq_iff_of_rep (hfrep z) hx j).mp (h j ((hg Y j).mpr ⟨j, rfl, hcY⟩))
    · intro h i hi
      obtain ⟨j, rfl, hjY⟩ := (hg Y i).mp hi
      exact (getElem?_eq_iff_of_rep (hfrep z) hx j).mpr (h (σ j) (hdimσ j) hjY)
  · ext i
    rw [hg, hX]
    rfl
  · intro Y hY
    obtain ⟨c, hcX, hcY⟩ := Set.exists_of_ssubset hY
    obtain ⟨j, rfl⟩ := (hdim c).mp (hXdim c hcX)
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨j, (hX j).mpr ⟨j, rfl, hcX⟩, ?_⟩
    · intro i hi
      obtain ⟨j', rfl, hj'⟩ := (hg Y i).mp hi
      exact (hX j').mpr ⟨j', rfl, hY.1 hj'⟩
    · intro hj
      obtain ⟨j', hj', hj'Y⟩ := (hg Y j).mp hj
      rw [Fin.ext hj'] at hj'Y
      exact hcY hj'Y
  · intro Y' hY'
    have hY'n : ∀ i ∈ Y', ∃ j : Fin n, (j : ℕ) = i ∧ MSInX (σ j) :=
      fun i hi => (hX i).mp (hY'.1 hi)
    refine ⟨{c | ∃ j : Fin n, σ j = c ∧ (j : ℕ) ∈ Y'}, ?_, ?_⟩
    · obtain ⟨i, hiX, hiY⟩ := Finset.exists_of_ssubset hY'
      obtain ⟨j, rfl, hjX⟩ := (hX i).mp hiX
      refine (Set.ssubset_iff_of_subset ?_).mpr ⟨σ j, hjX, ?_⟩
      · rintro _ ⟨j', rfl, hj'⟩
        obtain ⟨j'', hj'', hX''⟩ := hY'n _ hj'
        rw [Fin.ext hj''] at hX''
        exact hX''
      · rintro ⟨j', hj', hj'Y⟩
        rw [hσ hj'] at hj'Y
        exact hiY hj'Y
    · ext i
      rw [hg]
      constructor
      · rintro ⟨j, rfl, j', hj', hj'Y⟩
        rwa [hσ hj'] at hj'Y
      · intro hi
        obtain ⟨j, rfl, -⟩ := hY'n i hi
        exact ⟨j, rfl, j, rfl, hi⟩

end Correspondence

/-! ### The problem and the well-formedness condition -/

/-- `k-Minimal Sufficient Reason({0,1}, D_H)` on finite structures, for `k = q.val`: the
structure has at least `k` points and the marked set `X` is a minimal sufficient reason for
the input vector `x̄` with respect to the `k`-NN classifier of its points (`Holds`). -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds A q.val
  iso_invariant := fun e => holds_iso e q.val

/-- The well-formedness condition: some coordinate is a dimension (`n > 0`); every component
of `X` is a dimension (`X ⊆ {0,…,n-1}`); every point has the dimensions as its length
(`S⁺, S⁻ ⊆ {0,1}ⁿ`); and two points with the same bits on every dimension are equal
(`S⁺ ∪ S⁻` is a set of vectors). -/
noncomputable def wfSentence (q : Problem.Param) : (L q).Sentence :=
  fo% (∃ c, msDim(c)) ∧ (∀ c, msInX(c) → msDim(c)) ∧
    (∀ p c, (msPos(p) ∨ msNeg(p)) → (msLen(p, c) ↔ msDim(c))) ∧
    (∀ p p', (msPos(p) ∨ msNeg(p)) → (msPos(p') ∨ msNeg(p')) →
      (∀ c, msDim(c) → (msBit(p, c) ↔ msBit(p', c))) → p ≐ p')

/-- The structures satisfying `wfSentence`. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

/-- The well-formedness condition, as a predicate on structures. -/
def WFCond (A : Type) [Language.kmsr.Structure A] : Prop :=
  (∃ c : A, MSDim c) ∧ (∀ c : A, MSInX c → MSDim c) ∧
    (∀ p c : A, IsPoint p → (MSLen p c ↔ MSDim c)) ∧
    (∀ p p' : A, IsPoint p → IsPoint p' → (∀ c, MSDim c → (MSBit p c ↔ MSBit p' c)) →
      p = p')

theorem realize_wfSentence (q : Problem.Param) (A : Type) [Language.kmsr.Structure A] :
    A ⊨ wfSentence q ↔ WFCond A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_sup, Formula.realize_iff, Formula.realize_equal,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl, WFCond, MSDim, MSInX, MSPos, MSNeg, MSLen,
    MSBit, IsPoint]
  simp only [Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero, Fin.cons_one]

/-! ### The encoding -/

section Encoding

/-- The number of coordinates of the encoding, minus one: the largest of the length of `x̄`,
the lengths of the vectors of `S⁺ ∪ S⁻`, the binary lengths of the components of `X`, and the
number of components of `X`. Each component `i` of `X` is written as the coordinate
`min i (bound I)`. -/
def bound (I : Problem.Instance) : ℕ :=
  max I.x.length (max ((I.pos ∪ I.neg).sup List.length) (max (I.X.sup Nat.size) I.X.card))

/-- The universe of the encoded instance: the coordinates `0, …, bound I`, then one point per
vector of `S⁺ ∪ S⁻`. -/
abbrev Univ (I : Problem.Instance) : Type :=
  Fin (bound I + 1) ⊕ {v : List Bool // v ∈ I.pos ∪ I.neg}

/-- The encoder: the relations of the encoded instance, as computations. -/
def relBool (I : Problem.Instance) {m : ℕ} (R : Language.kmsr.Relations m) :
    (Fin m → Univ I) → Bool :=
  match m, R with
  | _, .dim => fun a => match a 0 with
    | .inl c => decide (c.1 < I.x.length)
    | .inr _ => false
  | _, .xbit => fun a => match a 0 with
    | .inl c => decide (I.x[c.1]? = some true)
    | .inr _ => false
  | _, .inX => fun a => match a 0 with
    | .inl c => decide (c.1 ∈ I.X.image fun i => min i (bound I))
    | .inr _ => false
  | _, .pos => fun a => match a 0 with
    | .inl _ => false
    | .inr v => decide (v.1 ∈ I.pos)
  | _, .neg => fun a => match a 0 with
    | .inl _ => false
    | .inr v => decide (v.1 ∈ I.neg)
  | _, .len => fun a => match a 0, a 1 with
    | .inr v, .inl c => decide (c.1 < v.1.length)
    | _, _ => false
  | _, .bit => fun a => match a 0, a 1 with
    | .inr v, .inl c => decide (v.1[c.1]? = some true)
    | _, _ => false

theorem le_bound_x (I : Problem.Instance) : I.x.length ≤ bound I := le_max_left _ _

theorem le_bound_vec (I : Problem.Instance) {v : List Bool} (hv : v ∈ I.pos ∪ I.neg) :
    v.length ≤ bound I :=
  le_trans (Finset.le_sup (f := List.length) hv)
    (le_trans (le_max_left _ _) (le_max_right _ _))

theorem le_bound_size (I : Problem.Instance) {i : ℕ} (hi : i ∈ I.X) :
    Nat.size i ≤ bound I :=
  le_trans (Finset.le_sup (f := Nat.size) hi)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem le_bound_card (I : Problem.Instance) : I.X.card ≤ bound I :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem card_univ (I : Problem.Instance) :
    Nat.card (Univ I) = bound I + 1 + (I.pos ∪ I.neg).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]

private theorem bound_le_size (I : Problem.Instance) :
    bound I + (I.pos ∪ I.neg).card ≤ 2 * Problem.size I := by
  have hpos : ∀ v ∈ I.pos, v.length + 1 ≤ ∑ v ∈ I.pos, (v.length + 1) :=
    fun v hv => Finset.single_le_sum (f := fun v : List Bool => v.length + 1)
      (fun _ _ => Nat.zero_le _) hv
  have hneg : ∀ v ∈ I.neg, v.length + 1 ≤ ∑ v ∈ I.neg, (v.length + 1) :=
    fun v hv => Finset.single_le_sum (f := fun v : List Bool => v.length + 1)
      (fun _ _ => Nat.zero_le _) hv
  have hX : ∀ i ∈ I.X, Nat.size i + 1 ≤ ∑ i ∈ I.X, (Nat.size i + 1) :=
    fun i hi => Finset.single_le_sum (f := fun i : ℕ => Nat.size i + 1)
      (fun _ _ => Nat.zero_le _) hi
  have hcpos : I.pos.card ≤ ∑ v ∈ I.pos, (v.length + 1) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _
  have hcneg : I.neg.card ≤ ∑ v ∈ I.neg, (v.length + 1) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _
  have hcX : I.X.card ≤ ∑ i ∈ I.X, (Nat.size i + 1) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _
  have hU : (I.pos ∪ I.neg).card ≤ I.pos.card + I.neg.card := Finset.card_union_le _ _
  have hsup1 : (I.pos ∪ I.neg).sup List.length ≤ Problem.size I := by
    refine Finset.sup_le fun v hv => ?_
    rcases Finset.mem_union.mp hv with h | h
    · have := hpos v h
      unfold Problem.size
      omega
    · have := hneg v h
      unfold Problem.size
      omega
  have hsup2 : I.X.sup Nat.size ≤ Problem.size I := by
    refine Finset.sup_le fun i hi => ?_
    have := hX i hi
    unfold Problem.size
    omega
  have hb : bound I ≤ Problem.size I := by
    unfold bound
    refine max_le ?_ (max_le hsup1 (max_le hsup2 ?_))
    · unfold Problem.size
      omega
    · unfold Problem.size
      omega
  have : (I.pos ∪ I.neg).card ≤ Problem.size I := by
    unfold Problem.size
    omega
  omega

private theorem size_le_card (I : Problem.Instance) :
    Problem.size I ≤ 4 * (Nat.card (Univ I) + 1) ^ 2 := by
  rw [card_univ]
  set b := bound I
  set m := (I.pos ∪ I.neg).card
  have hpos : ∑ v ∈ I.pos, (v.length + 1) ≤ m * (b + 1) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (b + 1) fun v hv =>
      Nat.succ_le_succ (le_bound_vec I (Finset.mem_union_left _ hv))) ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.subset_union_left)
  have hneg : ∑ v ∈ I.neg, (v.length + 1) ≤ m * (b + 1) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (b + 1) fun v hv =>
      Nat.succ_le_succ (le_bound_vec I (Finset.mem_union_right _ hv))) ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.subset_union_right)
  have hX : ∑ i ∈ I.X, (Nat.size i + 1) ≤ b * (b + 1) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (b + 1) fun i hi =>
      Nat.succ_le_succ (le_bound_size I hi)) ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_bound_card I)
  have hx : I.x.length ≤ b := le_bound_x I
  have h : Problem.size I ≤ 2 * (m * (b + 1)) + (b + 1) + b * (b + 1) + 1 := by
    unfold Problem.size
    omega
  refine le_trans h ?_
  nlinarith

/-- The encoding of the concrete instances: coordinates `0, …, bound I` and one point per
vector of `S⁺ ∪ S⁻`, related by `relBool`. -/
def encoding (q : Problem.Param) : Encoding (L q) Problem.Instance where
  size := Problem.size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R => relBool I R
  card_le := Encoding.linear_bound (c := 2) fun I => by
    have := bound_le_size I
    rw [card_univ]
    omega
  le_card := ⟨4, 2, size_le_card⟩

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

end Encoding

/-! ### Faithfulness of the encoding -/

section Faithful

variable (I : Problem.Instance)

/-- The structure of an encoded instance (the one `Encoding.str` derives from `relBool`). -/
instance encStr : Language.kmsr.Structure (Univ I) where
  funMap f := isEmptyElim f
  RelMap R x := relBool I R x = true

variable {I}

theorem enc_dim_inl (c : Fin (bound I + 1)) :
    MSDim (Sum.inl c : Univ I) ↔ c.1 < I.x.length := by
  show relBool I msDim ![Sum.inl c] = true ↔ _
  simp [relBool]

theorem enc_dim_inr (v : {v : List Bool // v ∈ I.pos ∪ I.neg}) :
    ¬ MSDim (Sum.inr v : Univ I) := by
  show ¬ relBool I msDim ![Sum.inr v] = true
  simp [relBool]

theorem enc_xbit_inl (c : Fin (bound I + 1)) :
    MSXbit (Sum.inl c : Univ I) ↔ I.x[c.1]? = some true := by
  show relBool I msXbit ![Sum.inl c] = true ↔ _
  simp [relBool]

theorem enc_inX_inl (c : Fin (bound I + 1)) :
    MSInX (Sum.inl c : Univ I) ↔ ∃ i ∈ I.X, min i (bound I) = c.1 := by
  show relBool I msInX ![Sum.inl c] = true ↔ _
  simp [relBool]

theorem enc_inX_inr (v : {v : List Bool // v ∈ I.pos ∪ I.neg}) :
    ¬ MSInX (Sum.inr v : Univ I) := by
  show ¬ relBool I msInX ![Sum.inr v] = true
  simp [relBool]

theorem enc_pos_inl (c : Fin (bound I + 1)) : ¬ MSPos (Sum.inl c : Univ I) := by
  show ¬ relBool I msPos ![Sum.inl c] = true
  simp [relBool]

theorem enc_pos_inr (v : {v : List Bool // v ∈ I.pos ∪ I.neg}) :
    MSPos (Sum.inr v : Univ I) ↔ v.1 ∈ I.pos := by
  show relBool I msPos ![Sum.inr v] = true ↔ _
  simp [relBool]

theorem enc_neg_inl (c : Fin (bound I + 1)) : ¬ MSNeg (Sum.inl c : Univ I) := by
  show ¬ relBool I msNeg ![Sum.inl c] = true
  simp [relBool]

theorem enc_neg_inr (v : {v : List Bool // v ∈ I.pos ∪ I.neg}) :
    MSNeg (Sum.inr v : Univ I) ↔ v.1 ∈ I.neg := by
  show relBool I msNeg ![Sum.inr v] = true ↔ _
  simp [relBool]

theorem enc_len_inr_inl (v : {v : List Bool // v ∈ I.pos ∪ I.neg}) (c : Fin (bound I + 1)) :
    MSLen (Sum.inr v : Univ I) (Sum.inl c) ↔ c.1 < v.1.length := by
  show relBool I msLen ![Sum.inr v, Sum.inl c] = true ↔ _
  simp [relBool]

theorem enc_len_inr_inr (v w : {v : List Bool // v ∈ I.pos ∪ I.neg}) :
    ¬ MSLen (Sum.inr v : Univ I) (Sum.inr w) := by
  show ¬ relBool I msLen ![Sum.inr v, Sum.inr w] = true
  simp [relBool]

theorem enc_bit_inr_inl (v : {v : List Bool // v ∈ I.pos ∪ I.neg}) (c : Fin (bound I + 1)) :
    MSBit (Sum.inr v : Univ I) (Sum.inl c) ↔ v.1[c.1]? = some true := by
  show relBool I msBit ![Sum.inr v, Sum.inl c] = true ↔ _
  simp [relBool]

theorem enc_isPoint_inl (c : Fin (bound I + 1)) : ¬ IsPoint (Sum.inl c : Univ I) :=
  fun h => h.elim (enc_pos_inl c) (enc_neg_inl c)

theorem enc_isPoint_inr (v : {v : List Bool // v ∈ I.pos ∪ I.neg}) :
    IsPoint (Sum.inr v : Univ I) := by
  unfold IsPoint
  rw [enc_pos_inr, enc_neg_inr]
  exact Finset.mem_union.mp v.2

variable (I)

/-- The dimensions of an encoded instance: the coordinates `0, …, n-1`. -/
def encσ : Fin I.x.length → Univ I :=
  fun j => Sum.inl ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt j.2) (le_bound_x I))⟩

/-- The vector of a point of an encoded instance. -/
def ptVec : Univ I → List Bool
  | .inl _ => []
  | .inr v => v.1

theorem ptVec_mem (a : {a : Univ I // IsPoint a}) : ptVec I a.1 ∈ I.pos ∪ I.neg := by
  obtain ⟨a | v, h⟩ := a
  · exact absurd h (enc_isPoint_inl a)
  · exact v.2

/-- The points of an encoded instance are the vectors of `S⁺ ∪ S⁻`. -/
def encPt : {a : Univ I // IsPoint a} ≃ {v // v ∈ I.pos ∪ I.neg} where
  toFun a := ⟨ptVec I a.1, ptVec_mem I a⟩
  invFun v := ⟨Sum.inr v, enc_isPoint_inr v⟩
  left_inv a := by
    obtain ⟨a | v, h⟩ := a
    · exact absurd h (enc_isPoint_inl a)
    · rfl
  right_inv v := rfl

/-- The conditions of `Problem.WellFormed` other than the number of points. -/
def Base : Prop :=
  0 < I.x.length ∧ (∀ v ∈ I.pos ∪ I.neg, v.length = I.x.length) ∧
    I.X ⊆ Finset.range I.x.length

variable {I}

theorem encσ_injective : Function.Injective (encσ I) := by
  intro j j' h
  simp only [encσ, Sum.inl.injEq, Fin.mk.injEq] at h
  exact Fin.ext h

theorem enc_dim_iff (c : Univ I) : MSDim c ↔ ∃ j, encσ I j = c := by
  rcases c with c | v
  · rw [enc_dim_inl]
    constructor
    · intro h
      exact ⟨⟨c.1, h⟩, rfl⟩
    · rintro ⟨j, hj⟩
      simp only [encσ, Sum.inl.injEq] at hj
      rw [← hj]
      exact j.2
  · simp only [enc_dim_inr v, false_iff, not_exists]
    intro j hj
    simp [encσ] at hj

theorem enc_rep_vec (hB : Base I) (a : {a : Univ I // IsPoint a}) :
    Rep (encPt I a).1 fun j => MSBit a.1 (encσ I j) := by
  obtain ⟨a | v, h⟩ := a
  · exact absurd h (enc_isPoint_inl a)
  · refine ⟨hB.2.1 v.1 v.2, fun j => ?_⟩
    show v.1[(j : ℕ)]? = some true ↔ MSBit (Sum.inr v : Univ I) (Sum.inl _)
    rw [enc_bit_inr_inl]

theorem enc_inX_iff (hB : Base I) (c : Fin (bound I + 1)) :
    MSInX (Sum.inl c : Univ I) ↔ c.1 ∈ I.X := by
  rw [enc_inX_inl]
  constructor
  · rintro ⟨i, hi, hic⟩
    have hin := Finset.mem_range.mp (hB.2.2 hi)
    rw [min_eq_left (le_trans (le_of_lt hin) (le_bound_x I))] at hic
    exact hic ▸ hi
  · intro hc
    have hin := Finset.mem_range.mp (hB.2.2 hc)
    exact ⟨c.1, hc, min_eq_left (le_trans (le_of_lt hin) (le_bound_x I))⟩

/-- On an encoded instance satisfying `Base`, the structure semantics is the concrete one. -/
theorem enc_holds_iff (k : ℕ) (hB : Base I) :
    Holds (Univ I) k ↔ k ≤ (I.pos ∪ I.neg).card ∧
      Problem.IsMinimalSufficientReason k I.pos I.neg I.x I.X := by
  refine holds_iff_of_rep k I (encσ I) encσ_injective enc_dim_iff ?_ (encPt I)
    (enc_rep_vec hB) ?_ ?_ ?_
  · refine ⟨rfl, fun j => ?_⟩
    show _ ↔ MSXbit (Sum.inl _ : Univ I)
    rw [enc_xbit_inl]
  · rintro ⟨a | v, h⟩
    · exact absurd h (enc_isPoint_inl a)
    · exact (enc_pos_inr v).symm
  · intro i
    constructor
    · intro hi
      have hin := Finset.mem_range.mp (hB.2.2 hi)
      refine ⟨⟨i, hin⟩, rfl, ?_⟩
      show MSInX (Sum.inl _ : Univ I)
      rw [enc_inX_iff hB]
      exact hi
    · rintro ⟨j, rfl, hj⟩
      exact (enc_inX_iff hB _).mp hj
  · rintro (c | v) hc
    · rw [enc_dim_inl]
      obtain ⟨i, hi, hic⟩ := (enc_inX_inl c).mp hc
      have hin := Finset.mem_range.mp (hB.2.2 hi)
      rw [min_eq_left (le_trans (le_of_lt hin) (le_bound_x I))] at hic
      exact hic ▸ hin
    · exact absurd hc (enc_inX_inr v)

/-- An encoded instance is well-formed exactly when the concrete instance satisfies
`Base`. -/
theorem enc_wf_iff : WFCond (Univ I) ↔ Base I := by
  constructor
  · rintro ⟨⟨c, hc⟩, hX, hlen, -⟩
    have hn : 0 < I.x.length := by
      rcases c with c | v
      · exact lt_of_le_of_lt (Nat.zero_le _) ((enc_dim_inl c).mp hc)
      · exact absurd hc (enc_dim_inr v)
    refine ⟨hn, ?_, ?_⟩
    · intro v hv
      have hl := hlen (Sum.inr ⟨v, hv⟩)
      have hvb := le_bound_vec I hv
      have hxb := le_bound_x I
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hl (Sum.inl ⟨v.length, by omega⟩) (enc_isPoint_inr _)
        rw [enc_len_inr_inl, enc_dim_inl] at this
        simp only [lt_self_iff_false, false_iff, not_lt] at this
        omega
      · have := hl (Sum.inl ⟨I.x.length, by omega⟩) (enc_isPoint_inr _)
        rw [enc_len_inr_inl, enc_dim_inl] at this
        simp only [lt_self_iff_false, iff_false] at this
        exact this hgt
    · intro i hi
      rw [Finset.mem_range]
      have hc : MSInX (Sum.inl ⟨min i (bound I), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Univ I) := (enc_inX_inl _).mpr ⟨i, hi, rfl⟩
      have := (enc_dim_inl _).mp (hX _ hc)
      simp only at this
      rcases le_total i (bound I) with h | h
      · rwa [min_eq_left h] at this
      · rw [min_eq_right h] at this
        exact absurd (le_bound_x I) (not_le.mpr this)
  · intro hB
    refine ⟨⟨encσ I ⟨0, hB.1⟩, (enc_dim_iff _).mpr ⟨_, rfl⟩⟩, ?_, ?_, ?_⟩
    · rintro (c | v) hc
      · rw [enc_inX_iff hB] at hc
        rw [enc_dim_inl]
        exact Finset.mem_range.mp (hB.2.2 hc)
      · exact absurd hc (enc_inX_inr v)
    · rintro (c | v) c' hp
      · exact absurd hp (enc_isPoint_inl c)
      · rcases c' with c' | w
        · rw [enc_len_inr_inl, enc_dim_inl, hB.2.1 v.1 v.2]
        · simp only [enc_len_inr_inr, enc_dim_inr]
    · rintro (c | v) (c' | w) hp hp' hbit
      · exact absurd hp (enc_isPoint_inl c)
      · exact absurd hp (enc_isPoint_inl c)
      · exact absurd hp' (enc_isPoint_inl c')
      · classical
        have h1 := (enc_rep_vec hB ⟨Sum.inr v, hp⟩).eq_ofFn
        have h2 := (enc_rep_vec hB ⟨Sum.inr w, hp'⟩).eq_ofFn
        have hvw : v.1 = w.1 := by
          change (encPt I ⟨Sum.inr v, hp⟩).1 = (encPt I ⟨Sum.inr w, hp'⟩).1
          rw [h1, h2]
          congr 1
          funext j
          exact decide_eq_decide.mpr (hbit _ ((enc_dim_iff _).mpr ⟨j, rfl⟩))
        rw [Subtype.ext hvw]

/-- **Faithfulness**: an instance is a yes-instance of `k-Minimal Sufficient
Reason({0,1}, D_H)` exactly when its encoding is well-formed and a yes-instance of
`problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := by
  intro I
  show Problem.IsYes q I ↔ (Univ I ⊨ wfSentence q) ∧ Holds (Univ I) q.val
  rw [realize_wfSentence, enc_wf_iff]
  unfold Problem.IsYes Problem.WellFormed
  constructor
  · rintro ⟨⟨hn, hp, hneg, hX, hk⟩, hmin⟩
    have hB : Base I := ⟨hn, fun v hv => (Finset.mem_union.mp hv).elim (hp v) (hneg v), hX⟩
    exact ⟨hB, (enc_holds_iff q.val hB).mpr ⟨hk, hmin⟩⟩
  · rintro ⟨hB, hH⟩
    obtain ⟨hk, hmin⟩ := (enc_holds_iff q.val hB).mp hH
    exact ⟨⟨hB.1, fun v hv => hB.2.1 v (Finset.mem_union_left _ hv),
      fun v hv => hB.2.1 v (Finset.mem_union_right _ hv), hB.2.2, hk⟩, hmin⟩

end Faithful

/-! ### The decoding -/

section Decoding

variable (S : FinPresentation Language.kmsr)

/-- The dimensions of a presented structure, in increasing order. -/
def dims : List (Fin S.card) :=
  (List.finRange S.card).filter fun c => S.relBool msDim ![c]

/-- An element is a point (marked positive or negative). -/
def isPt (p : Fin S.card) : Bool :=
  S.relBool msPos ![p] || S.relBool msNeg ![p]

/-- The vector of an element: its bits on the dimensions, in increasing order. -/
def vecOf (p : Fin S.card) : List Bool :=
  (dims S).map fun c => S.relBool msBit ![p, c]

/-- The instance read off a presented structure. -/
def decodeInst : Problem.Instance where
  pos := (Finset.univ.filter fun p => S.relBool msPos ![p]).image (vecOf S)
  neg := (Finset.univ.filter fun p => S.relBool msNeg ![p]).image (vecOf S)
  x := (dims S).map fun c => S.relBool msXbit ![c]
  X := (Finset.univ.filter fun j : Fin (dims S).length =>
    S.relBool msInX ![(dims S).get j]).map Fin.valEmbedding

/-- The checks of the decoder: some dimension, every component of `X` a dimension, and
distinct points with distinct vectors. -/
def checks : Bool :=
  decide ((∃ c, S.relBool msDim ![c] = true) ∧
    (∀ c, S.relBool msInX ![c] = true → S.relBool msDim ![c] = true) ∧
    (∀ p p', isPt S p = true → isPt S p' = true → vecOf S p = vecOf S p' → p = p'))

/-- The decoder: the instance read off the structure, or `none` when the checks fail. -/
def decode : Option Problem.Instance :=
  if checks S then some (decodeInst S) else none

variable {S}

theorem dims_nodup : (dims S).Nodup :=
  (List.nodup_finRange _).filter _

theorem mem_dims (c : Fin S.card) : c ∈ dims S ↔ MSDim c := by
  simp [dims, MSDim]

theorem isPt_iff (p : Fin S.card) : isPt S p = true ↔ IsPoint p := by
  simp [isPt, IsPoint, MSPos, MSNeg]

theorem rep_map (f : Fin S.card → Bool) (P : Fin S.card → Prop) (hP : ∀ c, f c = true ↔ P c) :
    Rep ((dims S).map f) fun j => P ((dims S).get j) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simp)]
  simp only [Option.map_some, Option.some.injEq]
  rw [hP]
  rfl

theorem decode_sound (k : ℕ) (hc : checks S = true) :
    Problem.WellFormed k (decodeInst S) ∧
        Problem.IsMinimalSufficientReason k (decodeInst S).pos (decodeInst S).neg
          (decodeInst S).x (decodeInst S).X ↔ Holds (Fin S.card) k := by
  classical
  simp only [checks, decide_eq_true_eq] at hc
  obtain ⟨⟨c₀, hc₀⟩, hXdim, hinj⟩ := hc
  have hinj' : ∀ p p' : Fin S.card, IsPoint p → IsPoint p' → vecOf S p = vecOf S p' → p = p' :=
    fun p p' hp hp' => hinj p p' ((isPt_iff p).mpr hp) ((isPt_iff p').mpr hp')
  have hvecmem : ∀ a : {a : Fin S.card // IsPoint a},
      vecOf S a.1 ∈ (decodeInst S).pos ∪ (decodeInst S).neg := by
    rintro ⟨a, ha | ha⟩
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
  let ePt : {a : Fin S.card // IsPoint a} ≃ {v // v ∈ (decodeInst S).pos ∪ (decodeInst S).neg} :=
    Equiv.ofBijective (fun a => ⟨vecOf S a.1, hvecmem a⟩) (by
      constructor
      · intro a b h
        exact Subtype.ext (hinj' a.1 b.1 a.2 b.2 (congrArg Subtype.val h))
      · rintro ⟨v, hv⟩
        rcases Finset.mem_union.mp hv with h | h
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
          exact ⟨⟨a, Or.inl (Finset.mem_filter.mp ha).2⟩, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
          exact ⟨⟨a, Or.inr (Finset.mem_filter.mp ha).2⟩, rfl⟩)
  have hrep : ∀ p : Fin S.card, Rep (vecOf S p) fun j => MSBit p ((dims S).get j) :=
    fun p => rep_map _ _ fun c => Iff.rfl
  have hdim : ∀ c : Fin S.card, MSDim c ↔ ∃ j, (dims S).get j = c := by
    intro c
    rw [← mem_dims, List.mem_iff_get]
  have hX : ∀ i, i ∈ (decodeInst S).X ↔ ∃ j : Fin (dims S).length, (j : ℕ) = i ∧
      MSInX ((dims S).get j) := by
    intro i
    simp only [decodeInst, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨j, hj, he⟩ => ⟨j, he, hj⟩, fun ⟨j, he, hj⟩ => ⟨j, hj, he⟩⟩
  have hH := holds_iff_of_rep k (decodeInst S) ((dims S).get)
    (List.nodup_iff_injective_get.mp dims_nodup) hdim
    (rep_map _ _ fun c => Iff.rfl) ePt (fun a => hrep a.1) ?_ hX (fun c h => hXdim c h)
  · rw [hH]
    have hlen : ∀ v ∈ (decodeInst S).pos ∪ (decodeInst S).neg,
        v.length = (decodeInst S).x.length := by
      intro v hv
      obtain ⟨⟨a, ha⟩, he⟩ := ePt.surjective ⟨v, hv⟩
      have hva : v = vecOf S a := (congrArg Subtype.val he).symm
      subst hva
      simp [vecOf, decodeInst]
    have hn : 0 < (decodeInst S).x.length := by
      simp only [decodeInst, List.length_map]
      exact List.length_pos_of_mem ((mem_dims c₀).mpr hc₀)
    have hXr : (decodeInst S).X ⊆ Finset.range (decodeInst S).x.length := by
      intro i hi
      obtain ⟨j, rfl, -⟩ := (hX i).mp hi
      simp [decodeInst]
    unfold Problem.WellFormed
    constructor
    · rintro ⟨⟨-, -, -, -, hk⟩, hmin⟩
      exact ⟨hk, hmin⟩
    · rintro ⟨hk, hmin⟩
      exact ⟨⟨hn, fun v hv => hlen v (Finset.mem_union_left _ hv),
        fun v hv => hlen v (Finset.mem_union_right _ hv), hXr, hk⟩, hmin⟩
  · intro a
    change vecOf S a.1 ∈ (decodeInst S).pos ↔ MSPos a.1
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp h
      have hb' : MSPos b := (Finset.mem_filter.mp hb).2
      rw [← hinj' b a.1 (Or.inl hb') a.2 he]
      exact hb'
    · intro h
      exact Finset.mem_image.mpr ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem decode_total (hW : WFCond (Fin S.card)) : checks S = true := by
  obtain ⟨hdim, hX, -, hpt⟩ := hW
  simp only [checks, decide_eq_true_eq]
  refine ⟨hdim, hX, fun p p' hp hp' he => hpt p p' ((isPt_iff p).mp hp) ((isPt_iff p').mp hp')
    fun c hc => ?_⟩
  have hm := List.map_inj_left.mp he c ((mem_dims c).mpr hc)
  show S.relBool msBit ![p, c] = true ↔ S.relBool msBit ![p', c] = true
  rw [hm]

end Decoding

/-- **The decoding** of well-formed structures into concrete instances: the computation
`decode`, sound for `Problem.IsYes q` against `problem q`, and defined on every well-formed
structure. -/
def decoding (q : Problem.Param) :
    Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := decode
  sound := by
    intro S I hI
    unfold decode at hI
    split at hI
    · next hc =>
      rw [Option.mem_def, Option.some.injEq] at hI
      subst hI
      exact decode_sound q.val hc
    · exact absurd hI (by simp)
  total := by
    intro S _ hW
    have hc := decode_total ((realize_wfSentence q (Fin S.card)).mp hW)
    simp [decode, hc]

end Spec

/-- **Theorem 7.4** (k-Minimal Sufficient Reason part): for every odd `k ≥ 3`,
`k-Minimal Sufficient Reason({0,1}, D_H)` is NP-hard, on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
