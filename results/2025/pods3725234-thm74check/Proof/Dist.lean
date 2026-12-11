import Proof.Interp

/-!
# Hamming distances in the interpreted instance

For a point `z` that is `0` on the components of `X` (as `x̄` is), the
distances to the vectors only depend on the set `Z` of vertices `x` such that
`z` is `1` at the vertex component of `x`; we compute them.
-/

namespace VCRed

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} {p : ℕ}

/-- The universe of the interpreted structure. -/
abbrev M (p : ℕ) (A : Type) : Type := Tg p × (Fin 2 → A)

section Preds

variable [Language.markedGraph.Structure A] [LinearOrder A]

/-- Components, on `M`. -/
def Comp' : M p A → Prop := fun c => CompC c.1 c.2
/-- Positive vectors, on `M`. -/
def Pos' : M p A → Prop := fun c => PosC c.1 c.2
/-- Negative vectors, on `M`. -/
def Neg' : M p A → Prop := fun c => NegC c.1 c.2
/-- `x̄`, on `M`. -/
def XOne' : M p A → Prop := fun c => XOneC c.1 c.2
/-- `X`, on `M`. -/
def InX' : M p A → Prop := fun c => InXC c.1 c.2
/-- The bits, on `M`. -/
def One' : M p A → M p A → Prop := fun v c => OneC v.1 v.2 c.1 c.2

end Preds

/-- The point with bit `1` exactly at the vertex components of the vertices
of `Z`. -/
def zOf (Z : A → Prop) : M p A → Prop := fun c => c.1 = .vc ∧ Z (c.2 0)

/-- The diagonal elements of tag `t` over the vertices satisfying `D`. -/
def Dg (t : Tg p) (D : A → Prop) : Set (M p A) :=
  {c | c.1 = t ∧ c.2 0 = c.2 1 ∧ D (c.2 0)}

theorem fin2_eta {w : Fin 2 → A} (h : w 0 = w 1) : w = ![w 0, w 0] := by
  funext i
  fin_cases i <;> simp [h]

theorem Dg_eq_image (t : Tg p) (D : A → Prop) :
    Dg t D = (fun x => ((t, ![x, x]) : M p A)) '' {x | D x} := by
  ext ⟨t', c⟩
  simp only [Dg, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h01, hD⟩
    exact ⟨c 0, hD, rfl, (fin2_eta h01).symm⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    simp [hx]

theorem ncard_Dg [Finite A] (t : Tg p) (D : A → Prop) :
    (Dg t D).ncard = {x | D x}.ncard := by
  rw [Dg_eq_image]
  refine Set.ncard_image_of_injective _ fun x y h => ?_
  simp only [Prod.mk.injEq] at h
  have := congrFun h.2 0
  simpa using this

theorem disjoint_Dg {t t' : Tg p} (h : t ≠ t') (D D' : A → Prop) :
    Disjoint (Dg t D) (Dg t' D') := by
  rw [Set.disjoint_left]
  rintro c ⟨h1, -⟩ ⟨h2, -⟩
  exact h (h1.symm.trans h2)

theorem not_mem_Dg {t : Tg p} {c : M p A} (h : c.1 ≠ t) (D : A → Prop) : c ∉ Dg t D :=
  fun hc => h hc.1

/-- `hdist` only reads the point on the components. -/
theorem hdist_congr {B : Type} {Comp : B → Prop} {One : B → B → Prop} {z z' : B → Prop}
    (h : ∀ c, Comp c → (z c ↔ z' c)) (v : B) :
    hdist Comp One z v = hdist Comp One z' v := by
  unfold hdist
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hne⟩
    exact ⟨hc, by rwa [← h c hc]⟩
  · rintro ⟨hc, hne⟩
    exact ⟨hc, by rwa [h c hc]⟩

/-- The number of marked vertices. -/
noncomputable def qq (A : Type) [Language.markedGraph.Structure A] : ℕ :=
  {x : A | MGMarked x}.ncard

variable [Language.markedGraph.Structure A] [LinearOrder A] [Finite A]

theorem hdist_neg (Z : A → Prop) (h : Fin (p + 1)) (w : Fin 2 → A)
    (hw : VecP (VT.neg h) w) :
    hdist Comp' One' (zOf Z) ((Tg.vec (VT.neg h), w) : M p A) =
      {x | ¬(Z x ↔ (x = w 0 ∨ x = w 1))}.ncard + 2 * qq A + 1 := by
  have hset : {c : M p A | Comp' c ∧ ¬(zOf Z c ↔ One' (Tg.vec (VT.neg h), w) c)} =
      Dg .vc (fun x => ¬(Z x ↔ (x = w 0 ∨ x = w 1))) ∪
        (Dg (.padP false) MGMarked ∪ (Dg (.padP true) MGMarked ∪ {(.idc (.neg h), w)})) := by
    ext ⟨t, c⟩
    rcases t with _ | i | _ | t | t
    · simp only [Comp', zOf, One', CompC, OneC, Set.mem_ofPred_eq, Set.mem_union, Dg,
        Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨h01, hne⟩
        left
        exact ⟨h01, hne⟩
      · rintro (⟨h01, hne⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h1)
        · exact ⟨h01, hne⟩
        · cases h1
        · cases h1
        · simp at h1
    · cases i <;> simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
      constructor
      · rintro ⟨-, rfl, h0, h1⟩
        refine ⟨rfl, ?_⟩
        funext i
        fin_cases i
        · exact h0.symm
        · exact h1.symm
      · rintro ⟨rfl, rfl⟩
        exact ⟨hw, rfl, rfl, rfl⟩
  unfold hdist
  rw [hset, Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_union_eq, ncard_Dg, ncard_Dg,
    ncard_Dg, Set.ncard_singleton, qq]
  · ring
  · exact Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)
  · exact Set.disjoint_union_right.mpr ⟨disjoint_Dg (by simp) _ _,
      Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)⟩
  · exact Set.disjoint_union_right.mpr ⟨disjoint_Dg (by simp) _ _,
      Set.disjoint_union_right.mpr ⟨disjoint_Dg (by simp) _ _,
        Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)⟩⟩

theorem hdist_posA (Z : A → Prop) (w : Fin 2 → A) (hw : VecP (VT.posA : VT p) w) :
    hdist Comp' One' (zOf Z) ((Tg.vec VT.posA, w) : M p A) =
      {x | Z x}.ncard + 2 * qq A + 1 := by
  have hset : {c : M p A | Comp' c ∧ ¬(zOf Z c ↔ One' (Tg.vec VT.posA, w) c)} =
      Dg .vc Z ∪
        (Dg (.padP false) MGMarked ∪ (Dg (.padP true) MGMarked ∪ {(.idc .posA, w)})) := by
    ext ⟨t, c⟩
    rcases t with _ | i | _ | t | t
    · simp only [Comp', zOf, One', CompC, OneC, Set.mem_ofPred_eq, Set.mem_union, Dg,
        Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨h01, hne⟩
        left
        exact ⟨h01, by simpa using hne⟩
      · rintro (⟨h01, hne⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h1)
        · exact ⟨h01, by simpa using hne⟩
        · cases h1
        · cases h1
        · simp at h1
    · cases i <;> simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
      constructor
      · rintro ⟨-, rfl, h0, h1⟩
        refine ⟨rfl, ?_⟩
        funext i
        fin_cases i
        · exact h0.symm
        · exact h1.symm
      · rintro ⟨rfl, rfl⟩
        exact ⟨hw, rfl, rfl, rfl⟩
  unfold hdist
  rw [hset, Set.ncard_union_eq, Set.ncard_union_eq, Set.ncard_union_eq, ncard_Dg, ncard_Dg,
    ncard_Dg, Set.ncard_singleton, qq]
  · ring
  · exact Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)
  · exact Set.disjoint_union_right.mpr ⟨disjoint_Dg (by simp) _ _,
      Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)⟩
  · exact Set.disjoint_union_right.mpr ⟨disjoint_Dg (by simp) _ _,
      Set.disjoint_union_right.mpr ⟨disjoint_Dg (by simp) _ _,
        Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)⟩⟩

theorem hdist_posB (Z : A → Prop) (h : Fin p) (w : Fin 2 → A) (hw : VecP (VT.posB h) w) :
    hdist Comp' One' (zOf Z) ((Tg.vec (VT.posB h), w) : M p A) =
      {x | ¬Z x}.ncard + Nat.card A + 1 := by
  have hset : {c : M p A | Comp' c ∧ ¬(zOf Z c ↔ One' (Tg.vec (VT.posB h), w) c)} =
      Dg .vc (fun x => ¬Z x) ∪ (Dg .padQ (fun _ => True) ∪ {(.idc (.posB h), w)}) := by
    ext ⟨t, c⟩
    rcases t with _ | i | _ | t | t
    · simp only [Comp', zOf, One', CompC, OneC, Set.mem_ofPred_eq, Set.mem_union, Dg,
        Set.mem_singleton_iff, true_and]
      constructor
      · rintro ⟨h01, hne⟩
        left
        exact ⟨h01, by simpa using hne⟩
      · rintro (⟨h01, hne⟩ | ⟨h1, -⟩ | h1)
        · exact ⟨h01, by simpa using hne⟩
        · cases h1
        · simp at h1
    · cases i <;> simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
    · simp [Comp', zOf, One', CompC, OneC, Dg]
      constructor
      · rintro ⟨-, rfl, h0, h1⟩
        refine ⟨rfl, ?_⟩
        funext i
        fin_cases i
        · exact h0.symm
        · exact h1.symm
      · rintro ⟨rfl, rfl⟩
        exact ⟨hw, rfl, rfl, rfl⟩
  unfold hdist
  rw [hset, Set.ncard_union_eq, Set.ncard_union_eq, ncard_Dg, ncard_Dg,
    Set.ncard_singleton]
  · have : {x : A | True}.ncard = Nat.card A := by
      rw [← Set.ncard_univ]
      rfl
    omega
  · exact Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)
  · exact Set.disjoint_union_right.mpr ⟨disjoint_Dg (by simp) _ _,
      Set.disjoint_singleton_right.mpr (not_mem_Dg (by simp) _)⟩

/-- The vertices at whose component the point `z` has a `1`. -/
def zSet (z : M p A → Prop) : A → Prop := fun x => z (.vc, ![x, x])

omit [Finite A] in
/-- A point that agrees with `x̄` on `X` is, on the components, the point
`zOf (zSet z)`. -/
theorem agree_zOf (z : M p A → Prop) (hz : ∀ c, Comp' c → InX' c → (z c ↔ XOne' c)) :
    ∀ c, Comp' c → (z c ↔ zOf (zSet z) c) := by
  rintro ⟨t, c⟩ hc
  rcases t with _ | i | _ | t | t
  · have h01 : c 0 = c 1 := hc
    simp only [zOf, zSet, true_and]
    rw [← fin2_eta h01]
  · simpa [zOf, XOne', XOneC] using hz _ hc (by simpa [Comp', InX', InXC] using hc)
  · simpa [zOf, XOne', XOneC] using hz _ hc (by simpa [Comp', InX', InXC] using hc)
  · exact absurd hc (by simp [Comp', CompC])
  · simpa [zOf, XOne', XOneC] using hz _ hc (by simpa [Comp', InX', InXC] using hc)

omit [Language.markedGraph.Structure A] [LinearOrder A] [Finite A] in
theorem zSet_zOf (Z : A → Prop) : zSet (zOf (p := p) Z) = Z := by
  funext x
  simp [zSet, zOf]

omit [Finite A] in
theorem zOf_agree (Z : A → Prop) :
    ∀ c : M p A, Comp' c → InX' c → (zOf Z c ↔ XOne' c) := by
  rintro ⟨t, c⟩ - hX
  rcases t with _ | i | _ | t | t <;> simp_all [zOf, XOne', XOneC, InX', InXC]

end VCRed
