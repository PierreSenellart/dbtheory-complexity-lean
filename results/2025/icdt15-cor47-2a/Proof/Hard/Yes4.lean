import Proof.Hard.Yes3

/-!
# Hardness, part 15: a homomorphism from the product gives a solution of the constraints
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The tile and flag of a value of `J`. -/
noncomputable def decodeJ (e : Out A) : A × Bool :=
  match e.1.1 with
  | .num (.jv b) => (e.1.2 0, b)
  | _ => (m0 A, false)

theorem decodeJ_of {e : Out A} {b : Bool} (h : e.1.1 = .num (.jv b)) : decodeJ e = (e.1.2 0, b) := by
  unfold decodeJ; rw [h]

theorem jrel_param {σ : SK} {f1 f2 : Bool} {p q t1 t2 : A} (h : σ.np ≠ 0 → p = q)
    (hj : jrel σ f1 f2 p t1 t2) : jrel σ f1 f2 q t1 t2 := by
  cases σ <;> simp_all [jrel, SK.np]

/-- What a homomorphism from the product says of a rectangle. -/
theorem extract (h : (Out A → Out A → Prop) → Out A)
    (hPF : ∀ F, IsPF F → ∃ c, CAtom c ∧ (∀ a, QAtom a → F a a → SameRel a c ∧ SameAr a c) ∧
      ∀ i, (∃ a n, QAtom a ∧ F a a ∧ Arg a i n) → Arg c i (h (argvec F i)))
    {σ : SK} {p p' : A} (hsym : symCond σ p p') {x1 y1 x2 y2 : A → Prop}
    (hr : Rect σ p p' x1 y1 x2 y2) :
    Lin A ∧ WTTile (decodeJ (h (cellRel x1 y1))).1 ∧
      (σ.ar = 2 → WTTile (decodeJ (h (cellRel x2 y2))).1) ∧
      jrel σ (decodeJ (h (cellRel x1 y1))).2 (decodeJ (h (cellRel x2 y2))).2 p
        (decodeJ (h (cellRel x1 y1))).1 (decodeJ (h (cellRel x2 y2))).1 := by
  set a0 := qaE σ ![p, p', p, p] hsym
  have ha0 : QAtom a0 := qaE_qatom _ _ _
  obtain ⟨c, hc, hca, hcarg⟩ := hPF _ (isPF_PF hsym hr)
  have hcc := hc
  rw [catom_iff] at hcc
  obtain ⟨σ', f1, f2, hT⟩ : ∃ σ f1 f2, c.1.1 = .ca σ f1 f2 := by
    revert hcc; generalize c.1.1 = τ; intro hcc; cases τ <;> simp [OT.isCA] at hcc
    exact ⟨_, _, _, rfl⟩
  have hs0 : relSpec a0.1.1 = some (σ, 0) := rfl
  have hsc : relSpec c.1.1 = some (σ', 0) := by rw [hT]; rfl
  obtain ⟨hrel, -⟩ := hca a0 ha0 (Or.inl ⟨rfl, rfl⟩)
  have hσ := sym_of_sameRel a0 c hs0 hsc hrel
  subst hσ
  -- the parameters
  have hpar : σ.np ≠ 0 → c.1.2 0 = p := by
    intro hnp
    obtain ⟨n, hn⟩ := rel_exists a0 (Or.inl ha0)
    have hn' := (hrel n).mp hn
    rw [rel_iff] at hn hn'
    simp only [RelS, hs0, hsc] at hn hn'
    have := (hn.2 0 (by omega)).symm.trans (hn'.2 0 (by omega))
    rw [ix_val] at this
    rw [← this]
    show tupN σ.np ![p, p', p, p] 0 = p
    rw [tupN_lt (by simp; omega)]; rfl
  have hcond := (condD_of c).2
  rw [hT] at hcond
  obtain ⟨-, hlin, ht1, ht2, hj, -⟩ := hcond
  -- the arguments
  have har0 : (0 : Fin 2).1 < σ.ar := by cases σ <;> simp [SK.ar]
  have hargq : ∀ q : Fin 2, q.1 < σ.ar →
      (h (cellRel (if q = 0 then x1 else x2) (if q = 0 then y1 else y2))).1.1 =
        .num (.jv (if q = 0 then f1 else f2)) ∧
      (h (cellRel (if q = 0 then x1 else x2) (if q = 0 then y1 else y2))).1.2 0 =
        c.1.2 (ix (σ.np + q.1)) := by
    intro q hq
    have hi : (idxE (A := A) (posK q) (m0 A)).1.1 = .idx (posK q) := rfl
    have := hcarg (idxE (posK q) (m0 A)) ⟨a0, xvE, ha0, Or.inl ⟨rfl, rfl⟩,
      (arg_qa _ _ _ (σ := σ) rfl).mpr ⟨⟨q, hq, hi⟩, rfl⟩⟩
    rw [argvec_PF hsym hr q hq _ hi, arg_iff, hT, hi] at this
    obtain ⟨p1, ν, o, hp1, hs, hn, ho⟩ := argS_iff.mp this
    rw [posOf_posK] at hp1
    cases hp1
    simp only [argSpec, if_pos hq, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hn, ho _ rfl⟩
  obtain ⟨hn1, hv1⟩ := hargq 0 har0
  simp only [if_true, Nat.add_zero] at hn1 hv1
  rw [decodeJ_of hn1, hv1]
  have h2 : σ.ar = 2 → decodeJ (h (cellRel x2 y2)) = (c.1.2 (ix (σ.np + 1)), f2) := by
    intro har2
    obtain ⟨hn2, hv2⟩ := hargq 1 (by simp [har2])
    have h10 : ¬((1 : Fin 2) = 0) := by decide
    simp only [h10, if_false] at hn2 hv2
    rw [decodeJ_of hn2, hv2]; rfl
  refine ⟨hlin, ht1, fun har2 => by rw [h2 har2]; exact ht2 har2, ?_⟩
  by_cases har2 : σ.ar = 2
  · rw [h2 har2]
    exact jrel_param hpar hj
  · have hu : σ.ar = 1 := by cases σ <;> simp_all [SK.ar]
    have hj' := jrel_param hpar hj
    cases σ <;> simp_all [jrel, SK.ar]

end HYes
