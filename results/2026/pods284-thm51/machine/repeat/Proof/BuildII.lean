import Proof.BuildCommon

/-!
# Polynomial-time builders: case II
-/

open Turing.MultiTapeTM Finset Cslib.Complexity

namespace Problem

/-- The membership pairs, as a list. -/
def membL (n : ℕ) (EL : List (ℕ × ℕ)) (ρ d P : ℕ) (el : ℕ → ℕ → ℤ) (padv : ℕ → ℤ) : List (ℤ × ℤ) :=
  EL.flatMap (fun e => (List.range ρ).map fun l => (el e.1 l, ev n e))
    ++ EL.flatMap (fun e => (List.range ρ).map fun l => (el (n + e.2) l, ev n e))
    ++ (List.range ρ).map (fun l => (el (2 * n) l, 1))
    ++ (List.range d).flatMap (fun t => (List.range ρ).map fun l => (el (2 * n) l, bv t))
    ++ (List.range P).map (fun j => (padv j, 0))

theorem membL_toFinset (n : ℕ) (EL : List (ℕ × ℕ)) (ρ d P : ℕ) (el : ℕ → ℕ → ℤ) (padv : ℕ → ℤ) :
    (membL n EL ρ d P el padv).toFinset = memb n EL.toFinset ρ d P el padv := by
  ext ⟨u, v⟩
  rw [mem_memb, List.mem_toFinset]
  unfold membL
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq, List.mem_toFinset, Prod.exists]
  constructor
  · rintro ((((⟨a, b, he, l, hl, rfl, rfl⟩ | ⟨a, b, he, l, hl, rfl, rfl⟩) | ⟨l, hl, rfl, rfl⟩) |
      ⟨t, ht, l, hl, rfl, rfl⟩) | ⟨j, hj, rfl, rfl⟩)
    · exact Or.inl ⟨a, b, he, a, Or.inl rfl, l, hl, rfl, rfl⟩
    · exact Or.inl ⟨a, b, he, n + b, Or.inr rfl, l, hl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨l, hl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t, ht, l, hl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))
  · rintro (⟨a, b, he, w, hw, l, hl, rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩ | ⟨t, ht, l, hl, rfl, rfl⟩ |
      ⟨j, hj, rfl, rfl⟩)
    · rcases hw with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨w, b, he, l, hl, rfl, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b, he, l, hl, rfl, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨l, hl, rfl, rfl⟩))
    · exact Or.inl (Or.inr ⟨t, ht, l, hl, rfl, rfl⟩)
    · exact Or.inr ⟨j, hj, rfl, rfl⟩

/-- The endogenous sets, as a list. -/
def setsPL (n : ℕ) (EL : List (ℕ × ℕ)) (d : ℕ) : List ℤ :=
  1 :: (EL.map (ev n) ++ (List.range d).map bv)

theorem setsPL_toFinset (n : ℕ) (EL : List (ℕ × ℕ)) (d : ℕ) :
    (setsPL n EL d).toFinset = setsP n EL.toFinset d := by
  ext v
  unfold setsPL setsP
  simp [List.mem_toFinset]

section
variable {Q : CQ} (D : IIData Q)

/-- The endogenous facts of `instII`, as a list. -/
def endoIIL (Vp : List ℤ) : List Fact := Vp.map fun v => toFact D.xe D.ys (D.aY, (0, v))

/-- The exogenous facts of `instII`, as a list. -/
noncomputable def exoIIL (M : List (ℤ × ℤ)) (Ve : List ℤ) : List Fact :=
  fullPartL D.xe D.ys Q {D.aY} M ++ Ve.map fun v => toFact D.xe D.ys (D.aY, (0, v))

theorem instII_poly {γ : Type} {encIn : γ ↪ List Bool} {M : γ → List (ℤ × ℤ)} {Vp Ve : γ → List ℤ}
    (vf : ℤ) (hM : ComputableInPolyTime M encIn (encList (encPair encIntBin encIntBin)))
    (hVp : ComputableInPolyTime Vp encIn (encList encIntBin))
    (hVe : ComputableInPolyTime Ve encIn (encList encIntBin)) :
    ComputableInPolyTime (fun g => instII D (M g).toFinset (Vp g).toFinset (Ve g).toFinset vf)
      encIn Spec.enc := by
  have hset : ComputableInPolyTime (fun v : ℤ => toFact D.xe D.ys (D.aY, (0, v))) encIntBin
      Spec.encFact := (toFact_poly D.xe D.ys D.aY).comp (by polytime)
  apply enc_poly _ (fun g => endoIIL D (Vp g)) (fun g => exoIIL D (M g) (Ve g))
    (fun _ => toFact D.xe D.ys (D.aY, (0, vf)))
  · intro g
    unfold endoIIL instII DBof
    ext f; simp [setKP]
  · intro g
    unfold exoIIL instII
    rw [List.toFinset_append, fullPartL_toFinset]
    unfold DBof
    rw [image_union]
    congr 1
    ext f; simp [setKP]
  · intro g; rfl
  · unfold endoIIL
    exact ComputableInPolyTime.mapWithInput hVp (hset.comp (ComputableInPolyTime.snd _ _))
  · unfold exoIIL
    exact ComputableInPolyTime.listAppend' (fullPartL_poly D.xe D.ys Q {D.aY} hM)
      (ComputableInPolyTime.mapWithInput hVe (hset.comp (ComputableInPolyTime.snd _ _)))
  · exact ComputableInPolyTime.const _

end

end Problem
