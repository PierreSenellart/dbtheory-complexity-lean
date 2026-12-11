import Proof.SemBody

/-!
# Semantics of the built instance: the rows of the tables

For an injective naming `N`, the ground facts of each predicate are described.
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

section Rows

variable {A : Type} [LinearOrder A] [Fintype A]
variable (M : ATMData A) (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ)
variable (hN : ∀ b c b' c', N b c = N b' c' → b = b' ∧ c = c')
include hN

theorem N_iff {b b' : BT} {c c' : Fin 4 → A} : N b c = N b' c' ↔ b = b' ∧ c = c' :=
  ⟨hN b c b' c', fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

@[simp] theorem cE_inj {a b : A} : cE m0 N a = cE m0 N b ↔ a = b := by
  simp [cE, N_iff N hN]
@[simp] theorem cS_inj {s s' : Spc} : cS m0 N s = cS m0 N s' ↔ s = s' := by
  simp [cS, N_iff N hN]
@[simp] theorem cB_inj {b b' : Bool} : cB m0 N b = cB m0 N b' ↔ b = b' := by
  simp [cB, cS_inj m0 N hN]
@[simp] theorem cM_inj {b b' : Mode} : cM m0 N b = cM m0 N b' ↔ b = b' := by
  simp [cM, cS_inj m0 N hN]
@[simp] theorem cK_inj {b b' : Kase} : cK m0 N b = cK m0 N b' ↔ b = b' := by
  simp [cK, cS_inj m0 N hN]
@[simp] theorem cE_ne_cS {a : A} {s : Spc} : cE m0 N a ≠ cS m0 N s := by
  simp [cE, cS, N_iff N hN]
@[simp] theorem cS_ne_cE {a : A} {s : Spc} : cS m0 N s ≠ cE m0 N a := fun h =>
  cE_ne_cS m0 N hN h.symm
@[simp] theorem pN_inj {P P' : PredT} : pN m0 N P = pN m0 N P' ↔ P = P' := by
  simp [pN, N_iff N hN]

/-- The `TOP` atom. -/
noncomputable def topG : GAtom :=
  wAtom m0 N (cM m0 N .top) (cE m0 N m0) (cE m0 N m0) (fun _ => cE m0 N m0)

omit hN in
theorem topG_mem : topG m0 N ∈ Dfacts M m0 gOK N := by
  rw [mem_Dfacts]
  refine ⟨.fW, zc m0, valid_zc M m0 gOK _ trivial, rfl, ?_⟩
  simp [atomOf_fW, Atom.subst, Term.subst, topG, wAtom, pN, cM, cS, cE, List.map_ofFn,
    Function.comp_def]

theorem mem_Dfacts_W {g : GAtom} (hg : g ∈ Dfacts M m0 gOK N) (hp : g.pred = pN m0 N .W) :
    g = topG m0 N := by
  obtain ⟨a, c, hv, hf, rfl⟩ := (mem_Dfacts M m0 gOK N).mp hg
  cases a <;> simp [AT.isFact] at hf <;>
    simp [atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV, atomOf_fAI,
      atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, pN, N_iff N hN] at hp
  simp [atomOf_fW, Atom.subst, Term.subst, topG, wAtom, pN, cM, cS, cE, List.map_ofFn,
    Function.comp_def]

theorem not_mem_Dfacts_of_pred {g : GAtom} (hp : g.pred = pN m0 N .W) (hne : g ≠ topG m0 N) :
    g ∉ Dfacts M m0 gOK N := fun h => hne (mem_Dfacts_W M m0 gOK N hN h hp)

/-- The facts of the other predicates. -/
theorem mem_Dfacts_caseT {k m q : ℕ} :
    (⟨pN m0 N .caseT, [k, m, q]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ kk mm qq, k = cK m0 N kk ∧ m = cM m0 N mm ∧ q = cE m0 N qq ∧ caseRow M kk mm qq := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl, hv.1⟩
  · rintro ⟨kk, mm, qq, rfl, rfl, rfl, hr⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fCase kk mm, c1 m0 qq,
      valid_c1 M m0 gOK _ (by simp [AT.k]) qq hr, rfl, ?_⟩
    simp [atomOf_fCase, Atom.subst, Term.subst, pN, cK, cM, cS, cE]

theorem mem_Dfacts_kf {k m g gu : ℕ} :
    (⟨pN m0 N .kf, [k, m, g, gu]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ kk mm bg bu, k = cK m0 N kk ∧ m = cM m0 N mm ∧ g = cB m0 N bg ∧ gu = cB m0 N bu ∧
        kfRow kk mm bg bu := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, hv.1⟩
  · rintro ⟨kk, mm, bg, bu, rfl, rfl, rfl, rfl, hr⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fKF kk mm bg bu, zc m0, valid_zc M m0 gOK _ hr, rfl, ?_⟩
    simp [atomOf_fKF, Atom.subst, Term.subst, pN, cK, cM, cB, cS]

theorem mem_Dfacts_eq {x y z : ℕ} :
    (⟨pN m0 N .eq, [x, y, z]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ a b, x = cE m0 N a ∧ y = cE m0 N b ∧ z = cB m0 N (decide (a = b)) := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, _, rfl, rfl, ?_⟩
    have hr : _ = true ↔ c 0 = c 1 := hv.1
    simp only [cB, cS]
    congr
    cases h' : decide (c 0 = c 1) <;> simp_all
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fEq (decide (a = b)), c3 m0 a b m0,
      ⟨?_, fun d hd => ?_⟩, rfl, ?_⟩
    · show decide (a = b) = true ↔ a = b
      simp
    · fin_cases d <;> simp [AT.k] at hd ⊢ <;> rfl
    · simp [atomOf_fEq, Atom.subst, Term.subst, pN, cB, cS, cE]

theorem mem_Dfacts_upd {f e x s z : ℕ} :
    (⟨pN m0 N .upd, [f, e, x, s, z]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ bf be a b, f = cB m0 N bf ∧ e = cB m0 N be ∧ x = cE m0 N a ∧ s = cE m0 N b ∧
        z = cE m0 N (if bf then (if be then b else a) else m0) := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    have hr : c 2 = _ := hv.1
    refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
    simp only [cE]; rw [hr]
  · rintro ⟨bf, be, a, b, rfl, rfl, rfl, rfl, rfl⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fUpd bf be,
      c3 m0 a b (if bf then (if be then b else a) else m0),
      valid_c3 M m0 gOK _ (by simp [AT.k]) _ _ _ rfl, rfl, ?_⟩
    simp [atomOf_fUpd, Atom.subst, Term.subst, pN, cB, cS, cE]

theorem mem_Dfacts_sv {sel : Sel3} {k p x z : ℕ} :
    (⟨pN m0 N (.sv sel), [k, p, x, z]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ kk a b w, k = cK m0 N kk ∧ p = cE m0 N a ∧ x = cE m0 N b ∧ z = cE m0 N w ∧
        svRow M m0 sel kk a b w := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, hv.1⟩
  · rintro ⟨kk, a, b, w, rfl, rfl, rfl, rfl, hr⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fSV sel kk, c3 m0 a b w,
      valid_c3 M m0 gOK _ (by simp [AT.k]) _ _ _ hr, rfl, ?_⟩
    simp [atomOf_fSV, Atom.subst, Term.subst, pN, cK, cS, cE]

theorem mem_Dfacts_ai {g t q s b : ℕ} :
    (⟨pN m0 N .ai, [g, t, q, s, b]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ bg bb x y w, g = cB m0 N bg ∧ t = cE m0 N x ∧ q = cE m0 N y ∧ s = cE m0 N w ∧
        b = cB m0 N bb ∧ (bb = true ↔ (bg = true ∧ M.Src x y ∧ M.Read x w)) := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, hv.1⟩
  · rintro ⟨bg, bb, x, y, w, rfl, rfl, rfl, rfl, rfl, hr⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fAI bg bb, c3 m0 x y w,
      valid_c3 M m0 gOK _ (by simp [AT.k]) _ _ _ hr, rfl, ?_⟩
    simp [atomOf_fAI, Atom.subst, Term.subst, pN, cB, cS, cE]

theorem mem_Dfacts_stok {g t q s : ℕ} :
    (⟨pN m0 N .stok, [g, t, q, s]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ bg x y w, g = cB m0 N bg ∧ t = cE m0 N x ∧ q = cE m0 N y ∧ s = cE m0 N w ∧
        (bg = true → Ok3 M x y w) := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, hv.1⟩
  · rintro ⟨bg, x, y, w, rfl, rfl, rfl, rfl, hr⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fStOK bg, c3 m0 x y w,
      valid_c3 M m0 gOK _ (by simp [AT.k]) _ _ _ hr, rfl, ?_⟩
    simp [atomOf_fStOK, Atom.subst, Term.subst, pN, cB, cS, cE]

theorem mem_Dfacts_mb {t h h' b : ℕ} :
    (⟨pN m0 N .mb, [t, h, h', b]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ x y w bb, t = cE m0 N x ∧ h = cE m0 N y ∧ h' = cE m0 N w ∧ b = cB m0 N bb ∧
        (if bb then Move M x y w else ¬∃ w', Move M x y w') := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, he⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, hv.1⟩
  · rintro ⟨x, y, w, bb, rfl, rfl, rfl, rfl, hr⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fMB bb, c3 m0 x y w,
      valid_c3 M m0 gOK _ (by simp [AT.k]) _ _ _ hr, rfl, ?_⟩
    simp [atomOf_fMB, Atom.subst, Term.subst, pN, cB, cS, cE]

theorem mem_Dfacts_a2 {x y z : ℕ} :
    (⟨pN m0 N .a2, [x, y, z]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ bx by_, x = cB m0 N bx ∧ y = cB m0 N by_ ∧ z = cB m0 N (bx && by_) := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hr : _ = _ := hv.1
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [hr]; rfl
  · rintro ⟨bx, by_, rfl, rfl, rfl⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fA2 bx by_ (bx && by_), zc m0,
      valid_zc M m0 gOK _ rfl, rfl, ?_⟩
    simp [atomOf_fA2, Atom.subst, Term.subst, pN, cB, cS]

theorem mem_Dfacts_mi {f m : ℕ} :
    (⟨pN m0 N .mi, [f, m]⟩ : GAtom) ∈ Dfacts M m0 gOK N ↔
      ∃ bf mm, f = cB m0 N bf ∧ m = cM m0 N mm ∧
        ((bf = true ∧ mm = .cfg) ∨ (bf = false ∧ mm = .top)) := by
  constructor
  · intro hg
    obtain ⟨a, c, hv, hf, h⟩ := (mem_Dfacts M m0 gOK N).mp hg
    cases a <;> simp [AT.isFact] at hf <;>
      simp [atomOf_fW, atomOf_fCase, atomOf_fKF, atomOf_fEq, atomOf_fUpd, atomOf_fSV,
        atomOf_fAI, atomOf_fStOK, atomOf_fMB, atomOf_fA2, atomOf_fMI, Atom.subst, Term.subst,
        pN, N_iff N hN] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, rfl, rfl, hv.1⟩
  · rintro ⟨bf, mm, rfl, rfl, hr⟩
    refine (mem_Dfacts M m0 gOK N).mpr ⟨.fMI bf mm, zc m0, valid_zc M m0 gOK _ hr, rfl, ?_⟩
    simp [atomOf_fMI, Atom.subst, Term.subst, pN, cB, cM, cS]

end Rows

end Proof
