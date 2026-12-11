import Proof.HardOut
import Proof.Read

/-!
# The reduction from SAT-UNSAT: the instance read from the output
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Hard

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem dom_of_ne {t : HT} (h0 : t ≠ .p0) (h1 : t ≠ .p1) (x : Fin 3 → A) : Dom t x := by
  cases t <;> first | exact absurd rfl h0 | exact absurd rfl h1 | trivial

variable (A) in
/-- Numbers of the output. -/
noncomputable abbrev nE (S : Out A → Prop) : ℕ := Spec.numE 1 (Out A) S

variable (A) in
/-- The number whose bits are the positions of tag `t` whose coordinates satisfy `P`. -/
noncomputable def box (t : HT) (P : (Fin 3 → A) → Prop) : ℕ :=
  nE A fun y => tg y = t ∧ P (cr y)

theorem nE_eq_iff (S S' : Out A → Prop) : nE A S = nE A S' ↔ ∀ y, S y ↔ S' y :=
  Spec.numE_eq_iff linLt S S'

theorem nE_false : nE A (fun _ => False) = 0 := by
  simp [nE, Spec.numE, Spec.num]

theorem box_eq {t t' : HT} {P P' : (Fin 3 → A) → Prop} (h0 : t ≠ .p0) (h1 : t ≠ .p1)
    {x : Fin 3 → A} (hx : P x) (h : box A t P = box A t' P') : t' = t ∧ P' x := by
  unfold box at h
  have := ((nE_eq_iff _ _).mp h (mk t x (dom_of_ne h0 h1 x))).mp ⟨rfl, hx⟩
  exact ⟨this.1.symm, this.2⟩

theorem box_ne_zero {t : HT} {P : (Fin 3 → A) → Prop} (h0 : t ≠ .p0) (h1 : t ≠ .p1)
    {x : Fin 3 → A} (hx : P x) : box A t P ≠ 0 := by
  intro h
  unfold box at h
  replace h := h.trans (nE_false (A := A)).symm
  exact ((nE_eq_iff _ _).mp h (mk t x (dom_of_ne h0 h1 x))).mp ⟨rfl, hx⟩

/-! ## The codes -/

variable (A) in
noncomputable def nmOcc (σ : Bool) (c v : A) : ℕ := box A (.qocc σ) fun y => y 0 = c ∧ y 1 = v
variable (A) in
noncomputable def nmCl (σ : Bool) (c : A) : ℕ := box A (.qcl σ) fun y => y 0 = c
variable (A) in
noncomputable def vZ (σ : Bool) (c : A) : ℕ := box A (.vz σ) fun y => y 0 = c
variable (A) in
noncomputable def vX (σ : Bool) (v : A) : ℕ := box A (.vx σ) fun y => y 0 = v
variable (A) in
noncomputable def vO (s : Bool) (c w : A) : ℕ := box A (.vo s) fun y => y 0 = c ∧ y 1 = w
variable (A) in
noncomputable def vT : ℕ := box A .vt fun _ => True
variable (A) in
noncomputable def vF : ℕ := box A .vf fun _ => True
variable (A) in
noncomputable def wO (σ s : Bool) (c w : A) : ℕ := box A (.wo σ s) fun y => y 0 = c ∧ y 1 = w
variable (A) in
noncomputable def wT (σ : Bool) : ℕ := box A (.wt σ) fun _ => True
variable (A) in
noncomputable def wF (σ : Bool) : ℕ := box A (.wf σ) fun _ => True
variable (A) in
/-- The junk value of a position. -/
noncomputable def jk (f : Out A) : ℕ := nE A fun y => y = f

/-- The real atom at tag `t` and coordinates `x`. -/
noncomputable def realAtom : HT → (Fin 3 → A) → Problem.Atom
  | .qocc σ, x => (nmOcc A σ (x 0) (x 1), [vZ A σ (x 0), vX A σ (x 1)])
  | .qcl σ, x => (nmCl A σ (x 0), [vZ A σ (x 0)])
  | .docc s t, x => (nmOcc A true (x 0) (x 1), [vO A s (x 0) (x 2), if t then vT A else vF A])
  | .dcl s, x => (nmCl A true (x 0), [vO A s (x 0) (x 1)])
  | _, _ => (0, [0])

open Classical in
/-- The atom of the query `s` at tag `t` and coordinates `x`. -/
noncomputable def atomSpec (s : Bool) (t : HT) (x : Fin 3 → A) : Problem.Atom :=
  if RealA s t x then realAtom t x else (0, [0])

/-- The real fact at tag `t` and coordinates `x`. -/
noncomputable def realFact : HT → (Fin 3 → A) → Problem.Fact
  | .focc σ s t, x => (nmOcc A σ (x 0) (x 1),
      [wO A σ s (x 0) (x 2), if t then wT A σ else wF A σ])
  | .fcl σ s, x => (nmCl A σ (x 0), [wO A σ s (x 0) (x 1)])
  | _, _ => (0, [0])

open Classical in
/-- The fact of the negative example at position `f`. -/
noncomputable def factSpec (f : Out A) : Problem.Fact :=
  if RealF (tg f) (cr f) then realFact (tg f) (cr f) else (0, [jk A f])

/-! ## Reading lists -/

theorem lstE_rank {α : Type} (P : Out A → Prop) (m : ℕ)
    (hP : ∀ k, P k ↔ Spec.rank 1 (Out A) k < m) (hm : m ≤ Nat.card (Out A)) (f : Out A → α) :
    Spec.lstE 1 (Out A) P f = (List.range m).map fun i => f (Spec.elt 1 i) := by
  classical
  have hd : Spec.DownClosed 1 P := by
    intro x y hy hxy
    rw [hP] at hy ⊢
    exact lt_trans (Spec.rank_lt_of_lt linLt hxy) hy
  rw [Spec.lstE_of_downClosed linLt P hd]
  congr 1
  have hc : Spec.cnt 1 P = m := by
    unfold Spec.cnt
    have : (Finset.range (Nat.card (Out A))).filter (fun i => P (Spec.elt 1 i)) =
        Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, h⟩
        rw [hP, Spec.rank_elt linLt hi] at h
        exact h
      · intro hi
        refine ⟨by omega, ?_⟩
        rw [hP, Spec.rank_elt linLt (by omega)]
        exact hi
    rw [this, Finset.card_range]
  rw [hc]

theorem lstE_one {α : Type} (P : Out A → Prop) (hP : ∀ k, P k ↔ tg k = .p0) (f : Out A → α) :
    Spec.lstE 1 (Out A) P f = [f e0] := by
  rw [lstE_rank P 1 (fun k => (hP k).trans (rank_lt_one_iff k).symm)
    (by have := two_le_card (A := A); omega)]
  simp [elt_zero]

theorem lstE_two {α : Type} (P : Out A → Prop) (hP : ∀ k, P k ↔ tg k = .p0 ∨ tg k = .p1)
    (f : Out A → α) : Spec.lstE 1 (Out A) P f = [f e0, f e1] := by
  rw [lstE_rank P 2 (fun k => (hP k).trans (rank_lt_two_iff k).symm) two_le_card]
  simp [List.range_succ, elt_zero, elt_one]

theorem lstE_nil {α : Type} (P : Out A → Prop) (hP : ∀ k, ¬ P k) (f : Out A → α) :
    Spec.lstE 1 (Out A) P f = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro y hy
  obtain ⟨a, ha, -⟩ := (Spec.mem_lstE linLt P f y).mp hy
  exact hP a ha

theorem tg_e0 : tg (e0 : Out A) = .p0 := rfl
theorem tg_e1 : tg (e1 : Out A) = .p1 := rfl

/-! ## Atoms and facts -/

theorem eAtom_eq (s : Bool) (a : Out A) : Spec.eAtom 1 (Out A) s a = atomSpec s (tg a) (cr a) := by
  classical
  unfold Spec.eAtom atomSpec
  by_cases hr : RealA s (tg a) (cr a)
  · rw [if_pos hr]
    generalize ht : tg a = t at hr ⊢
    cases t with
    | qocc σ =>
      rw [lstE_two _ (fun k => by rw [o_atomArity]; simp [hr, ht, BinA])]
      simp only [realAtom, nmOcc, nmCl, vZ, vX, vO, vT, vF, box, Prod.mk.injEq, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomName]; simp [hr, ht, NameA, and_assoc]
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomArg]; simp [hr, ht, tg_e0, Arg0A]
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomArg]; simp [hr, ht, tg_e1, Arg1A, BinA]
    | qcl σ =>
      rw [lstE_one _ (fun k => by rw [o_atomArity]; simp [hr, ht, BinA])]
      simp only [realAtom, nmOcc, nmCl, vZ, vX, vO, vT, vF, box, Prod.mk.injEq, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomName]; simp [hr, ht, NameA]
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomArg]; simp [hr, ht, tg_e0, Arg0A]
    | docc s' t =>
      rw [lstE_two _ (fun k => by rw [o_atomArity]; simp [hr, ht, BinA])]
      simp only [realAtom, nmOcc, nmCl, vZ, vX, vO, vT, vF, box, Prod.mk.injEq, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomName]; simp [hr, ht, NameA, and_assoc]
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomArg]; simp [hr, ht, tg_e0, Arg0A, and_assoc]
      · cases t <;> simp only [↓reduceIte, Bool.false_eq_true]
        · refine (nE_eq_iff _ _).mpr fun y => ?_
          rw [o_atomArg]; simp [hr, ht, tg_e1, Arg1A, BinA]
        · refine (nE_eq_iff _ _).mpr fun y => ?_
          rw [o_atomArg]; simp [hr, ht, tg_e1, Arg1A, BinA]
    | dcl s' =>
      rw [lstE_one _ (fun k => by rw [o_atomArity]; simp [hr, ht, BinA])]
      simp only [realAtom, nmOcc, nmCl, vZ, vX, vO, vT, vF, box, Prod.mk.injEq, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomName]; simp [hr, ht, NameA]
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_atomArg]; simp [hr, ht, tg_e0, Arg0A, and_assoc]
    | _ => exact absurd hr (by simp [RealA])
  · rw [if_neg hr]
    rw [lstE_one _ (fun k => by rw [o_atomArity]; simp [hr])]
    simp only [Prod.mk.injEq, List.cons.injEq, and_true]
    constructor
    · refine Eq.trans ?_ (nE_false (A := A))
      refine (nE_eq_iff _ _).mpr fun y => ?_
      rw [o_atomName]; simp [hr]
    · refine Eq.trans ?_ (nE_false (A := A))
      refine (nE_eq_iff _ _).mpr fun y => ?_
      rw [o_atomArg]; simp [hr]

theorem eFact_eq (f : Out A) : Spec.eFact 1 (Out A) false e0 f = factSpec f := by
  classical
  unfold Spec.eFact factSpec
  by_cases hr : RealF (tg f) (cr f)
  · rw [if_pos hr]
    generalize ht : tg f = t at hr ⊢
    cases t with
    | focc σ s t =>
      rw [lstE_two _ (fun k => by rw [o_factArity]; simp [hr, ht, BinF, tg_e0])]
      simp only [realFact, nmOcc, nmCl, wO, wT, wF, box, Prod.mk.injEq, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_factName]; simp [hr, ht, NameF, tg_e0, and_assoc]
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_factArg]; simp [hr, ht, tg_e0, Arg0F, and_assoc]
      · cases t <;> simp only [↓reduceIte, Bool.false_eq_true]
        · refine (nE_eq_iff _ _).mpr fun y => ?_
          rw [o_factArg]; simp [hr, ht, tg_e0, tg_e1, Arg1F, BinF]
        · refine (nE_eq_iff _ _).mpr fun y => ?_
          rw [o_factArg]; simp [hr, ht, tg_e0, tg_e1, Arg1F, BinF]
    | fcl σ s =>
      rw [lstE_one _ (fun k => by rw [o_factArity]; simp [hr, ht, BinF, tg_e0])]
      simp only [realFact, nmOcc, nmCl, wO, wT, wF, box, Prod.mk.injEq, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_factName]; simp [hr, ht, NameF, tg_e0]
      · refine (nE_eq_iff _ _).mpr fun y => ?_
        rw [o_factArg]; simp [hr, ht, tg_e0, Arg0F, and_assoc]
    | _ => exact absurd hr (by simp [RealF])
  · rw [if_neg hr]
    rw [lstE_one _ (fun k => by rw [o_factArity]; simp [hr, tg_e0])]
    simp only [Prod.mk.injEq, List.cons.injEq, and_true]
    constructor
    · refine Eq.trans ?_ (nE_false (A := A))
      refine (nE_eq_iff _ _).mpr fun y => ?_
      rw [o_factName]; simp [hr]
    · unfold jk
      refine (nE_eq_iff _ _).mpr fun y => ?_
      rw [o_factArg]; simp [hr, tg_e0]

end Hard
