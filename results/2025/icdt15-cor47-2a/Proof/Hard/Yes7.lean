import Proof.Hard.Yes6

/-!
# Hardness, part 18: elements and the homomorphism built from a solution
-/

namespace HYes

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp
  HWF SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The example of a digit. -/
noncomputable def exE (d : A) (hd : WTDig d) : Out A :=
  mkE .ex (tupN 1 ![d, d, d, d]) ⟨tupN_nrm _ _, by
    show WTDig (tupN 1 _ 0); rw [tupN_lt (by simp [OT.np])]; exact hd⟩

theorem exE_ex (d : A) (hd : WTDig d) : Ex (exE d hd) := (ex_iff _).mpr trivial

theorem exE_param (d : A) (hd : WTDig d) : (exE d hd).1.2 0 = d := by
  show tupN 1 _ 0 = d; rw [tupN_lt (by simp [OT.np])]; rfl

theorem ex_eq {k k' : Out A} (hk : Ex k) (hk' : Ex k') (h : k.1.2 0 = k'.1.2 0) : k = k' := by
  apply out_ext ((ex_tag k hk).trans (ex_tag k' hk').symm)
  intro c hc
  rw [ex_tag k hk] at hc
  simp only [OT.np] at hc
  have : c = 0 := Fin.ext (by omega)
  subst this; exact h

/-- The gadget value with given bits. -/
noncomputable def ivE (bx bY : Bool) (h : ∃ d : A, WTDig d) : Out A :=
  mkE (.num (.iv bx bY)) (tupN 0 ![m0 A, m0 A, m0 A, m0 A]) ⟨tupN_nrm _ _, h⟩

/-- The value of `J` with a tile and a flag. -/
noncomputable def jvE (b : Bool) (t : A) (h : Lin A ∧ WTTile t) : Out A :=
  mkE (.num (.jv b)) (tupN 1 ![t, t, t, t]) ⟨tupN_nrm _ _, h.1, by
    rw [tupN_lt (by simp [OT.np, NK.np])]; exact h.2⟩

theorem jvE_tup (b : Bool) (t : A) (h : Lin A ∧ WTTile t) : (jvE b t h).1.2 0 = t := by
  show tupN 1 _ 0 = t; rw [tupN_lt (by simp [OT.np, NK.np])]; rfl

/-- The value of `J` for a tile and a flag, if it is one. -/
noncomputable def jvOf (v : A × Bool) : Out A :=
  if h : Lin A ∧ WTTile v.1 then jvE v.2 v.1 h else xvE

noncomputable instance : Nonempty (Out A) := ⟨xvE⟩

/-- Being a value of `J`. -/
def IsJ (n : Out A) : Prop := ∃ b, n.1.1 = .num (.jv b)

/-- The examples where a product element takes a value of `J`. -/
def JK (R : Out A → Out A → Prop) (k : Out A) : Prop := Ex k ∧ ∃ n, R k n ∧ IsJ n

/-- The column and row bits of a product element. -/
def cx (R : Out A → Out A → Prop) : A → Prop := fun d =>
  WTDig d ∧ ∃ k n, Ex k ∧ k.1.2 0 = d ∧ R k n ∧ ∃ b, n.1.1 = .num (.iv true b)
def cy (R : Out A → Out A → Prop) : A → Prop := fun d =>
  WTDig d ∧ ∃ k n, Ex k ∧ k.1.2 0 = d ∧ R k n ∧ ∃ b, n.1.1 = .num (.iv b true)

/-- **The homomorphism built from a solution**: a product element taking values of `J` goes
to its value at a fixed example among those; a cell goes to the value of `J` of the
solution. -/
noncomputable def hOf (τ' : (A → Prop) → (A → Prop) → A × Bool) (R : Out A → Out A → Prop) :
    Out A :=
  if _ : ∃ k, JK R k then
    (if hn : ∃ n, R (Classical.epsilon (JK R)) n then Classical.choose hn else xvE)
  else jvOf (τ' (cx R) (cy R))

theorem num_not_ex (k : Out A) (hk : Num k) : ¬Ex k := by
  rw [num_iff] at hk; rw [ex_iff]
  revert hk; generalize k.1.1 = τ; intro hk; cases τ <;> simp_all [OT.isNum, OT.isEx]

theorem hOf_cell (τ' : (A → Prop) → (A → Prop) → A × Bool) {x y : A → Prop}
    (hx : Pos WTDig x) (hy : Pos WTDig y) : hOf τ' (cellRel x y) = jvOf (τ' x y) := by
  have hnJ : ¬∃ k, JK (cellRel x y) k := by
    rintro ⟨k, hk, n, (⟨-, hn⟩ | ⟨hnum, -⟩), b, hb⟩
    · rw [hn] at hb; cases hb
    · exact num_not_ex k hnum hk
  have hcx : cx (cellRel x y) = x := by
    funext d
    apply propext
    constructor
    · rintro ⟨hd, k, n, hk, hkd, (⟨-, hn⟩ | ⟨hnum, -⟩), b, hb⟩
      · rw [hn] at hb
        simp only [OT.num.injEq, NK.iv.injEq] at hb
        rw [← hkd]; exact cdT_iff.mp hb.1
      · exact absurd hk (num_not_ex k hnum)
    · intro hxd
      have hd := hx d hxd
      refine ⟨hd, exE d hd, ivE true (decide (y d)) ⟨d, hd⟩, exE_ex d hd, exE_param d hd,
        Or.inl ⟨exE_ex d hd, ?_⟩, _, rfl⟩
      rw [exE_param]
      show OT.num (.iv true _) = _
      rw [cdT hxd]
  have hcy : cy (cellRel x y) = y := by
    funext d
    apply propext
    constructor
    · rintro ⟨hd, k, n, hk, hkd, (⟨-, hn⟩ | ⟨hnum, -⟩), b, hb⟩
      · rw [hn] at hb
        simp only [OT.num.injEq, NK.iv.injEq] at hb
        rw [← hkd]; exact cdT_iff.mp hb.2
      · exact absurd hk (num_not_ex k hnum)
    · intro hyd
      have hd := hy d hyd
      refine ⟨hd, exE d hd, ivE (decide (x d)) true ⟨d, hd⟩, exE_ex d hd, exE_param d hd,
        Or.inl ⟨exE_ex d hd, ?_⟩, _, rfl⟩
      rw [exE_param]
      show OT.num (.iv _ true) = _
      rw [cdT hyd]
  rw [hOf, dif_neg hnJ, hcx, hcy]

theorem hOf_J (τ' : (A → Prop) → (A → Prop) → A × Bool) {R : Out A → Out A → Prop}
    (hJ : ∃ k, JK R k) {n : Out A} (hn : R (Classical.epsilon (JK R)) n)
    (hu : ∀ n', R (Classical.epsilon (JK R)) n' → n' = n) : hOf τ' R = n := by
  rw [hOf, dif_pos hJ, dif_pos ⟨n, hn⟩]
  exact hu _ (Classical.choose_spec (⟨n, hn⟩ : ∃ n, R (Classical.epsilon (JK R)) n))

end HYes
