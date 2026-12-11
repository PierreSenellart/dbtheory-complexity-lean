import Proof.SemBasic

/-!
# Semantics of the built instance: facts and body

The values of constants, the ground `W`-atoms (`wAtom`), the ground facts (`Dfacts`),
and the decomposition of `LhsHolds` into the facts and the body conditions (`BodyHolds`).
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

/-- Facts. -/
def AT.isFact : AT → Bool
  | .fW | .fCase _ _ | .fKF _ _ _ _ | .fEq _ | .fUpd _ _ | .fSV _ _ | .fAI _ _ | .fStOK _
  | .fMB _ | .fA2 _ _ _ | .fMI _ _ => true
  | _ => false

section Vals

variable {A : Type} [LinearOrder A] [Fintype A]
variable (M : ATMData A) (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ)

/-- The value of an element constant. -/
def cE (a : A) : ℕ := N .el (c1 m0 a)
/-- The value of a special constant. -/
def cS (s : Spc) : ℕ := N (.sp s) (zc m0)
/-- The name of a predicate. -/
def pN (P : PredT) : ℕ := N (.pred P) (zc m0)

/-- A ground `W`-atom. -/
noncomputable def wAtom (mo q h : ℕ) (cl : A → ℕ) : GAtom :=
  ⟨pN m0 N .W, [mo, q, h] ++ List.ofFn (fun k => cl (ordE A k))⟩

theorem wAtom_inj {mo q h mo' q' h' : ℕ} {cl cl' : A → ℕ} :
    wAtom m0 N mo q h cl = wAtom m0 N mo' q' h' cl' ↔
      mo = mo' ∧ q = q' ∧ h = h' ∧ cl = cl' := by
  constructor
  · intro e
    simp only [wAtom, GAtom.mk.injEq, true_and, List.cons_append, List.cons.injEq,
      List.nil_append, List.ofFn_inj] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    refine ⟨rfl, rfl, rfl, funext fun p => ?_⟩
    have := congrFun e ((ordE A).symm p)
    simpa using this
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- The ground facts. -/
noncomputable def Dfacts : Database := by
  classical
  exact (Finset.univ.filter fun x : AT × (Fin 4 → A) =>
    ValidAtom M m0 gOK x.1 x.2 ∧ x.1.isFact = true).image
      fun x => (atomOf m0 N x.1 x.2).subst (fun _ => 0)

theorem mem_Dfacts {g : GAtom} : g ∈ Dfacts M m0 gOK N ↔
    ∃ a c, ValidAtom M m0 gOK a c ∧ a.isFact = true ∧
      (atomOf m0 N a c).subst (fun _ => 0) = g := by
  classical
  unfold Dfacts
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, c, ⟨h1, h2⟩, h3⟩
    convert (⟨a, c, h1, h2, h3⟩ : ∃ a c, ValidAtom M m0 gOK a c ∧ a.isFact = true ∧
      (atomOf m0 N a c).subst (fun _ => 0) = g)
  · rintro ⟨a, c, h1, h2, h3⟩
    exact ⟨a, c, ⟨h1, h2⟩, by convert h3⟩

theorem fact_subst {a : AT} (ha : a.isFact = true) (c : Fin 4 → A) (σ : ℕ → ℕ) :
    (atomOf m0 N a c).subst σ = (atomOf m0 N a c).subst (fun _ => 0) := by
  cases a <;> simp [AT.isFact] at ha <;>
    simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV, atomOf_fAI,
      atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst, List.map_ofFn,
      Function.comp_def]

theorem rhs_false_of_fact {a : AT} (ha : a.isFact = true) : a.rhs = false := by
  cases a <;> simp [AT.isFact] at ha <;> rfl

/-! ### Canonical coordinates -/

theorem canon0 {c : Fin 4 → A} (h : ∀ d : Fin 4, 0 ≤ d.val → c d = m0) : c = zc m0 := by
  funext d; exact h d (Nat.zero_le _)

theorem canon1 {c : Fin 4 → A} (h : ∀ d : Fin 4, 1 ≤ d.val → c d = m0) : c = c1 m0 (c 0) := by
  funext d; fin_cases d
  · rfl
  all_goals exact h _ (by simp)

theorem canon3 {c : Fin 4 → A} (h : ∀ d : Fin 4, 3 ≤ d.val → c d = m0) :
    c = c3 m0 (c 0) (c 1) (c 2) := by
  funext d; fin_cases d
  · rfl
  · rfl
  · rfl
  · exact h _ (by simp)

theorem canon4 (c : Fin 4 → A) : c = c4 (c 0) (c 1) (c 2) (c 3) := by
  funext d; fin_cases d <;> rfl

theorem valid_zc (a : AT) (hr : rowP M m0 gOK a (zc m0)) : ValidAtom M m0 gOK a (zc m0) :=
  ⟨hr, fun _ _ => rfl⟩

theorem valid_c1 (a : AT) (ha : 1 ≤ a.k) (p : A) (hr : rowP M m0 gOK a (c1 m0 p)) :
    ValidAtom M m0 gOK a (c1 m0 p) := by
  refine ⟨hr, fun d hd => ?_⟩
  fin_cases d
  · simp at hd; omega
  all_goals rfl

theorem valid_c3 (a : AT) (ha : 3 ≤ a.k) (x y z : A) (hr : rowP M m0 gOK a (c3 m0 x y z)) :
    ValidAtom M m0 gOK a (c3 m0 x y z) := by
  refine ⟨hr, fun d hd => ?_⟩
  fin_cases d
  all_goals first | rfl | (simp at hd; omega)

theorem valid_c4 (a : AT) (x y z w : A) (hr : rowP M m0 gOK a (c4 x y z w)) (ha : 4 ≤ a.k) :
    ValidAtom M m0 gOK a (c4 x y z w) := by
  refine ⟨hr, fun d hd => ?_⟩
  have := d.isLt
  omega

end Vals

end Proof
