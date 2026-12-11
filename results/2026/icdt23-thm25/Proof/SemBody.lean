import Proof.SemFacts

/-!
# Semantics of the built instance: the body of the rule

`BodyHolds σ D` lists the body atoms of the rule, instantiated by `σ`, as members of `D`;
`lhsHolds_iff` decomposes `LhsHolds` into the facts and the body.
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

section Body

variable {A : Type} [LinearOrder A] [Fintype A]
variable (M : ATMData A) (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ)

/-- The value of a variable with no coordinate. -/
def vz (σ : ℕ → ℕ) (v : VN) : ℕ := σ (N (.var v) (zc m0))
/-- The value of a variable with one coordinate. -/
def v1 (σ : ℕ → ℕ) (v : VN) (p : A) : ℕ := σ (N (.var v) (c1 m0 p))
/-- The value of a variable with three coordinates. -/
def v3 (σ : ℕ → ℕ) (v : VN) (x y z : A) : ℕ := σ (N (.var v) (c3 m0 x y z))
/-- The value of a variable with four coordinates. -/
def v4 (σ : ℕ → ℕ) (v : VN) (x y z w : A) : ℕ := σ (N (.var v) (c4 x y z w))

/-- The value of a bit. -/
def cB (b : Bool) : ℕ := cS m0 N (.bit b)
/-- The value of a mode. -/
def cM (m : Mode) : ℕ := cS m0 N (.mode m)
/-- The value of a case. -/
def cK (k : Kase) : ℕ := cS m0 N (.kase k)

/-- The body of the rule, instantiated by `σ`, holds in `D`. -/
structure BodyHolds (σ : ℕ → ℕ) (D : Database) : Prop where
  hS : wAtom m0 N (vz m0 N σ .sM) (vz m0 N σ .sQ) (vz m0 N σ .sH) (fun p => v1 m0 N σ .sC p) ∈ D
  hWi : ∀ τ q s, Ok3 M τ q s →
    wAtom m0 N (v3 m0 N σ .wM τ q s) (v3 m0 N σ .wQ τ q s) (v3 m0 N σ .wH τ q s)
      (fun p => v4 N σ .wC τ q s p) ∈ D
  hCase : (⟨pN m0 N .caseT, [vz m0 N σ .kK, vz m0 N σ .uM, vz m0 N σ .uQ]⟩ : GAtom) ∈ D
  hKF : (⟨pN m0 N .kf, [vz m0 N σ .kK, vz m0 N σ .sM, vz m0 N σ .gX, vz m0 N σ .gU]⟩ : GAtom) ∈ D
  hEq : ∀ p, (⟨pN m0 N .eq, [vz m0 N σ .uH, cE m0 N p, v1 m0 N σ .E p]⟩ : GAtom) ∈ D
  hRd : ∀ p, (⟨pN m0 N .upd, [cB m0 N true, v1 m0 N σ .E p, vz m0 N σ .Sr, v1 m0 N σ .uC p,
    vz m0 N σ .Sr]⟩ : GAtom) ∈ D
  hNx : ∀ p, (⟨pN m0 N .upd, [cB m0 N true, v1 m0 N σ .E p, v1 m0 N σ .uC p, vz m0 N σ .Sw,
    v1 m0 N σ .Nx p]⟩ : GAtom) ∈ D
  hSVq : (⟨pN m0 N (.sv .q), [vz m0 N σ .kK, cE m0 N m0, vz m0 N σ .Qd, vz m0 N σ .sQ]⟩ : GAtom) ∈ D
  hSVh : (⟨pN m0 N (.sv .h), [vz m0 N σ .kK, cE m0 N m0, vz m0 N σ .Hd, vz m0 N σ .sH]⟩ : GAtom) ∈ D
  hSVc : ∀ p, (⟨pN m0 N (.sv .c), [vz m0 N σ .kK, cE m0 N p, v1 m0 N σ .Nx p,
    v1 m0 N σ .sC p]⟩ : GAtom) ∈ D
  hAIx : (⟨pN m0 N .ai, [vz m0 N σ .gX, vz m0 N σ .T, vz m0 N σ .uQ, vz m0 N σ .Sr,
    vz m0 N σ .gX]⟩ : GAtom) ∈ D
  hStOK : (⟨pN m0 N .stok, [vz m0 N σ .gX, vz m0 N σ .T, vz m0 N σ .Qd, vz m0 N σ .Sw]⟩ : GAtom) ∈ D
  hMBx : (⟨pN m0 N .mb, [vz m0 N σ .T, vz m0 N σ .uH, vz m0 N σ .Hd, vz m0 N σ .bX]⟩ : GAtom) ∈ D
  hA2x : (⟨pN m0 N .a2, [vz m0 N σ .gX, vz m0 N σ .bX, vz m0 N σ .gX]⟩ : GAtom) ∈ D
  hAIi : ∀ τ q s, Ok3 M τ q s → (⟨pN m0 N .ai, [vz m0 N σ .gU, cE m0 N τ, vz m0 N σ .uQ,
    vz m0 N σ .Sr, v3 m0 N σ .ai τ q s]⟩ : GAtom) ∈ D
  hMBi : ∀ τ q s, Ok3 M τ q s → (⟨pN m0 N .mb, [cE m0 N τ, vz m0 N σ .uH, v3 m0 N σ .Hi τ q s,
    v3 m0 N σ .bm τ q s]⟩ : GAtom) ∈ D
  hA2i : ∀ τ q s, Ok3 M τ q s → (⟨pN m0 N .a2, [v3 m0 N σ .ai τ q s, v3 m0 N σ .bm τ q s,
    v3 m0 N σ .fi τ q s]⟩ : GAtom) ∈ D
  hMIi : ∀ τ q s, Ok3 M τ q s → (⟨pN m0 N .mi, [v3 m0 N σ .fi τ q s,
    v3 m0 N σ .wM τ q s]⟩ : GAtom) ∈ D
  hUQi : ∀ τ q s, Ok3 M τ q s → (⟨pN m0 N .upd, [v3 m0 N σ .fi τ q s, cB m0 N false, cE m0 N q,
    cE m0 N q, v3 m0 N σ .wQ τ q s]⟩ : GAtom) ∈ D
  hUHi : ∀ τ q s, Ok3 M τ q s → (⟨pN m0 N .upd, [v3 m0 N σ .fi τ q s, cB m0 N false,
    v3 m0 N σ .Hi τ q s, v3 m0 N σ .Hi τ q s, v3 m0 N σ .wH τ q s]⟩ : GAtom) ∈ D
  hUCi : ∀ τ q s, Ok3 M τ q s → ∀ p, (⟨pN m0 N .upd, [v3 m0 N σ .fi τ q s, v1 m0 N σ .E p,
    v1 m0 N σ .uC p, cE m0 N s, v4 N σ .wC τ q s p]⟩ : GAtom) ∈ D

/-- The head of the rule, instantiated by `σ`. -/
noncomputable def hdAtom (σ : ℕ → ℕ) : GAtom :=
  wAtom m0 N (vz m0 N σ .uM) (vz m0 N σ .uQ) (vz m0 N σ .uH) (fun p => v1 m0 N σ .uC p)

/-- The goal atom. -/
noncomputable def goalG : GAtom :=
  wAtom m0 N (cM m0 N .ini) (cE m0 N m0) (cE m0 N m0) (fun _ => cE m0 N m0)

@[simp] theorem c1_self : c1 m0 m0 = zc m0 := by funext i; fin_cases i <;> rfl

theorem subst_hU (σ : ℕ → ℕ) : (atomOf m0 N .hU (zc m0)).subst σ = hdAtom m0 N σ := by
  simp [atomOf_hU, Atom.subst, Term.subst, hdAtom, wAtom, pN, vz, v1, List.map_ofFn,
    Function.comp_def, zc]

theorem subst_hG (σ : ℕ → ℕ) : (atomOf m0 N .hG (zc m0)).subst σ = goalG m0 N := by
  simp [atomOf_hG, Atom.subst, Term.subst, goalG, wAtom, pN, cM, cS, cE, List.map_ofFn,
    Function.comp_def, zc]

theorem rhs_cases {r : Atom} (hr : r ∈ (inst M m0 gOK N).rhs) :
    r = atomOf m0 N .hG (zc m0) ∨ r = atomOf m0 N .hU (zc m0) := by
  obtain ⟨a, c, hv, ha, rfl⟩ := (mem_inst_rhs M m0 gOK N r).mp hr
  have hc := canon0 m0 (c := c) (fun d _ => hv.2 d (by cases a <;> simp [AT.rhs, AT.k] at ha ⊢))
  subst hc
  cases a <;> simp [AT.rhs] at ha
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem hU_mem : atomOf m0 N .hU (zc m0) ∈ (inst M m0 gOK N).rhs :=
  (mem_inst_rhs M m0 gOK N _).mpr ⟨.hU, zc m0, valid_zc M m0 gOK _ trivial, rfl, rfl⟩

theorem hG_mem (h : gOK) : atomOf m0 N .hG (zc m0) ∈ (inst M m0 gOK N).rhs :=
  (mem_inst_rhs M m0 gOK N _).mpr ⟨.hG, zc m0, valid_zc M m0 gOK _ h, rfl, rfl⟩

theorem hG_not_mem (h : ¬gOK) : ∀ r ∈ (inst M m0 gOK N).rhs, r = atomOf m0 N .hU (zc m0) := by
  intro r hr
  obtain ⟨a, c, hv, ha, rfl⟩ := (mem_inst_rhs M m0 gOK N r).mp hr
  have hc := canon0 m0 (c := c) (fun d _ => hv.2 d (by cases a <;> simp [AT.rhs, AT.k] at ha ⊢))
  subst hc
  cases a <;> simp [AT.rhs] at ha
  · rfl
  · exact absurd hv.1 h

/-- Facts are in every database satisfying the left-hand side. -/
theorem facts_sub {D : Database} {σ : ℕ → ℕ} (h : LhsHolds (inst M m0 gOK N) D σ) :
    Dfacts M m0 gOK N ⊆ D := by
  intro g hg
  obtain ⟨a, c, hv, hf, rfl⟩ := (mem_Dfacts M m0 gOK N).mp hg
  rw [← fact_subst m0 N hf c σ]
  exact h _ ((mem_inst_lhs M m0 gOK N _).mpr ⟨a, c, hv, rhs_false_of_fact hf, rfl⟩)

theorem lhsHolds_iff {D : Database} {σ : ℕ → ℕ} :
    LhsHolds (inst M m0 gOK N) D σ ↔ Dfacts M m0 gOK N ⊆ D ∧ BodyHolds M m0 N σ D := by
  constructor
  · intro hl
    have H : ∀ a c, ValidAtom M m0 gOK a c → a.rhs = false → (atomOf m0 N a c).subst σ ∈ D :=
      fun a c hv hr => hl _ ((mem_inst_lhs M m0 gOK N _).mpr ⟨a, c, hv, hr, rfl⟩)
    refine ⟨facts_sub M m0 gOK N hl, ?_⟩
    have v0 : ∀ a, rowP M m0 gOK a (zc m0) → ValidAtom M m0 gOK a (zc m0) := valid_zc M m0 gOK
    constructor
    · simpa [atomOf_bS, Atom.subst, Term.subst, wAtom, pN, vz, v1, List.map_ofFn,
        Function.comp_def, zc] using H .bS _ (v0 _ trivial) rfl
    · intro τ q s hok
      simpa [atomOf_bWi, Atom.subst, Term.subst, wAtom, pN, v3, v4, List.map_ofFn,
        Function.comp_def, zc] using H .bWi _ (valid_c3 M m0 gOK _ (by decide) τ q s hok) rfl
    · simpa [atomOf_bCase, Atom.subst, Term.subst, pN, vz, zc] using H .bCase _ (v0 _ trivial) rfl
    · simpa [atomOf_bKF, Atom.subst, Term.subst, pN, vz, zc] using H .bKF _ (v0 _ trivial) rfl
    · intro p
      simpa [atomOf_bEq, Atom.subst, Term.subst, pN, vz, v1, cE, zc] using
        H .bEq _ (valid_c1 M m0 gOK _ (by decide) p trivial) rfl
    · intro p
      simpa [atomOf_bRd, Atom.subst, Term.subst, pN, vz, v1, cB, cS, zc] using
        H .bRd _ (valid_c1 M m0 gOK _ (by decide) p trivial) rfl
    · intro p
      simpa [atomOf_bNx, Atom.subst, Term.subst, pN, vz, v1, cB, cS, zc] using
        H .bNx _ (valid_c1 M m0 gOK _ (by decide) p trivial) rfl
    · simpa [atomOf_bSVq, Atom.subst, Term.subst, pN, vz, cE, zc] using H .bSVq _ (v0 _ trivial) rfl
    · simpa [atomOf_bSVh, Atom.subst, Term.subst, pN, vz, cE, zc] using H .bSVh _ (v0 _ trivial) rfl
    · intro p
      simpa [atomOf_bSVc, Atom.subst, Term.subst, pN, vz, v1, cE, zc] using
        H .bSVc _ (valid_c1 M m0 gOK _ (by decide) p trivial) rfl
    · simpa [atomOf_bAIx, Atom.subst, Term.subst, pN, vz, zc] using H .bAIx _ (v0 _ trivial) rfl
    · simpa [atomOf_bStOK, Atom.subst, Term.subst, pN, vz, zc] using H .bStOK _ (v0 _ trivial) rfl
    · simpa [atomOf_bMBx, Atom.subst, Term.subst, pN, vz, zc] using H .bMBx _ (v0 _ trivial) rfl
    · simpa [atomOf_bA2x, Atom.subst, Term.subst, pN, vz, zc] using H .bA2x _ (v0 _ trivial) rfl
    · intro τ q s hok
      simpa [atomOf_bAIi, Atom.subst, Term.subst, pN, vz, v3, cE, zc] using
        H .bAIi _ (valid_c3 M m0 gOK _ (by decide) τ q s hok) rfl
    · intro τ q s hok
      simpa [atomOf_bMBi, Atom.subst, Term.subst, pN, vz, v3, cE, zc] using
        H .bMBi _ (valid_c3 M m0 gOK _ (by decide) τ q s hok) rfl
    · intro τ q s hok
      simpa [atomOf_bA2i, Atom.subst, Term.subst, pN, v3, zc] using
        H .bA2i _ (valid_c3 M m0 gOK _ (by decide) τ q s hok) rfl
    · intro τ q s hok
      simpa [atomOf_bMIi, Atom.subst, Term.subst, pN, v3, zc] using
        H .bMIi _ (valid_c3 M m0 gOK _ (by decide) τ q s hok) rfl
    · intro τ q s hok
      simpa [atomOf_bUQi, Atom.subst, Term.subst, pN, v3, cE, cB, cS, zc] using
        H .bUQi _ (valid_c3 M m0 gOK _ (by decide) τ q s hok) rfl
    · intro τ q s hok
      simpa [atomOf_bUHi, Atom.subst, Term.subst, pN, v3, cB, cS, zc] using
        H .bUHi _ (valid_c3 M m0 gOK _ (by decide) τ q s hok) rfl
    · intro τ q s hok p
      simpa [atomOf_bUCi, Atom.subst, Term.subst, pN, v1, v3, v4, cE, zc] using
        H .bUCi _ (valid_c4 M m0 gOK _ τ q s p hok (by decide)) rfl
  · rintro ⟨hF, hB⟩ t ht
    obtain ⟨a, c, hv, hr, rfl⟩ := (mem_inst_lhs M m0 gOK N t).mp ht
    by_cases hf : a.isFact = true
    · rw [fact_subst m0 N hf c σ]
      exact hF ((mem_Dfacts M m0 gOK N).mpr ⟨a, c, hv, hf, rfl⟩)
    have hk := hv.2
    cases a <;> simp [AT.isFact] at hf <;> simp [AT.rhs] at hr <;> simp only [AT.k] at hk
    · rw [canon0 m0 hk]
      simpa [atomOf_bS, Atom.subst, Term.subst, wAtom, pN, vz, v1, List.map_ofFn,
        Function.comp_def, zc] using hB.hS
    · rw [canon3 m0 hk]
      simpa [atomOf_bWi, Atom.subst, Term.subst, wAtom, pN, v3, v4, List.map_ofFn,
        Function.comp_def, zc] using hB.hWi _ _ _ hv.1
    · rw [canon0 m0 hk]
      simpa [atomOf_bCase, Atom.subst, Term.subst, pN, vz, zc] using hB.hCase
    · rw [canon0 m0 hk]
      simpa [atomOf_bKF, Atom.subst, Term.subst, pN, vz, zc] using hB.hKF
    · rw [canon1 m0 hk]
      simpa [atomOf_bEq, Atom.subst, Term.subst, pN, vz, v1, cE, zc] using hB.hEq (c 0)
    · rw [canon1 m0 hk]
      simpa [atomOf_bRd, Atom.subst, Term.subst, pN, vz, v1, cB, cS, zc] using hB.hRd (c 0)
    · rw [canon1 m0 hk]
      simpa [atomOf_bNx, Atom.subst, Term.subst, pN, vz, v1, cB, cS, zc] using hB.hNx (c 0)
    · rw [canon0 m0 hk]
      simpa [atomOf_bSVq, Atom.subst, Term.subst, pN, vz, cE, zc] using hB.hSVq
    · rw [canon0 m0 hk]
      simpa [atomOf_bSVh, Atom.subst, Term.subst, pN, vz, cE, zc] using hB.hSVh
    · rw [canon1 m0 hk]
      simpa [atomOf_bSVc, Atom.subst, Term.subst, pN, vz, v1, cE, zc] using hB.hSVc (c 0)
    · rw [canon0 m0 hk]
      simpa [atomOf_bAIx, Atom.subst, Term.subst, pN, vz, zc] using hB.hAIx
    · rw [canon0 m0 hk]
      simpa [atomOf_bStOK, Atom.subst, Term.subst, pN, vz, zc] using hB.hStOK
    · rw [canon0 m0 hk]
      simpa [atomOf_bMBx, Atom.subst, Term.subst, pN, vz, zc] using hB.hMBx
    · rw [canon0 m0 hk]
      simpa [atomOf_bA2x, Atom.subst, Term.subst, pN, vz, zc] using hB.hA2x
    · rw [canon3 m0 hk]
      simpa [atomOf_bAIi, Atom.subst, Term.subst, pN, vz, v3, cE, zc] using hB.hAIi _ _ _ hv.1
    · rw [canon3 m0 hk]
      simpa [atomOf_bMBi, Atom.subst, Term.subst, pN, vz, v3, cE, zc] using hB.hMBi _ _ _ hv.1
    · rw [canon3 m0 hk]
      simpa [atomOf_bA2i, Atom.subst, Term.subst, pN, v3, zc] using hB.hA2i _ _ _ hv.1
    · rw [canon3 m0 hk]
      simpa [atomOf_bMIi, Atom.subst, Term.subst, pN, v3, zc] using hB.hMIi _ _ _ hv.1
    · rw [canon3 m0 hk]
      simpa [atomOf_bUQi, Atom.subst, Term.subst, pN, v3, cE, cB, cS, zc] using hB.hUQi _ _ _ hv.1
    · rw [canon3 m0 hk]
      simpa [atomOf_bUHi, Atom.subst, Term.subst, pN, v3, cB, cS, zc] using hB.hUHi _ _ _ hv.1
    · rw [canon4 c]
      simpa [atomOf_bUCi, Atom.subst, Term.subst, pN, v1, v3, v4, cE, zc] using
        hB.hUCi _ _ _ hv.1 (c 3)

end Body

end Proof
