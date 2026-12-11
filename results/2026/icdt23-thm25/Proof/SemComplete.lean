import Proof.SemMach

/-!
# Semantics of the built instance: completeness

Every database containing the facts and closed under the rule contains every good atom
(`goodSet_sub`): the encodings of the winning configurations, the gadget atoms, and the
goal when the machine accepts.
-/

namespace Proof

open DescriptiveComplexity Problem

set_option linter.unusedSectionVars false

section Complete

variable {A : Type} [LinearOrder A] [Fintype A]
variable (M : ATMData A) (m0 : A) (gOK : Prop) (N : BT → (Fin 4 → A) → ℕ)

open Classical in
/-- The applicability bit of the triple whose transition is `τ`. -/
noncomputable def aiT (gu : Bool) (q h : A) (t : A → A) (τ : A) : Bool :=
  gu && decide (M.Src τ q ∧ M.Read τ (t h))

/-- The bit of the triple whose transition is `τ`: it gives a successor. -/
noncomputable def fiT (gu : Bool) (q h : A) (t : A → A) (τ : A) : Bool :=
  aiT M gu q h t τ && mbB M τ h

/-- Equality bit. -/
def eqB (h p : A) : Bool := decide (h = p)
/-- Selection. -/
def selF (h p s x : A) : A := if h = p then s else x
/-- Conditional mode. -/
def condM (b : Bool) : Mode := cond b .cfg .top
/-- Conditional element. -/
def condA (b : Bool) (x y : A) : A := cond b x y

/-- The valuation of the variables. -/
noncomputable def asg (k : Kase) (mu : Mode) (q h : A) (t : A → A) (sm : Mode) (sq sh : A)
    (sc : A → A) (τ0 qd sw hd : A) (bx gx gu : Bool) : VN → (Fin 4 → A) → ℕ
  | .uM, _ => cM m0 N mu
  | .uQ, _ => cE m0 N q
  | .uH, _ => cE m0 N h
  | .uC, c => cE m0 N (t (c 0))
  | .sM, _ => cM m0 N sm
  | .sQ, _ => cE m0 N sq
  | .sH, _ => cE m0 N sh
  | .sC, c => cE m0 N (sc (c 0))
  | .kK, _ => cK m0 N k
  | .gX, _ => cB m0 N gx
  | .gU, _ => cB m0 N gu
  | .Sr, _ => cE m0 N (t h)
  | .Sw, _ => cE m0 N sw
  | .Qd, _ => cE m0 N qd
  | .Hd, _ => cE m0 N hd
  | .T, _ => cE m0 N τ0
  | .bX, _ => cB m0 N bx
  | .E, c => cB m0 N (eqB h (c 0))
  | .Nx, c => cE m0 N (selF h (c 0) sw (t (c 0)))
  | .ai, c => cB m0 N (aiT M gu q h t (c 0))
  | .bm, c => cB m0 N (mbB M (c 0) h)
  | .Hi, c => cE m0 N (mbW M (c 0) h)
  | .fi, c => cB m0 N (fiT M gu q h t (c 0))
  | .wM, c => cM m0 N (condM (fiT M gu q h t (c 0)))
  | .wQ, c => cE m0 N (condA (fiT M gu q h t (c 0)) (c 1) m0)
  | .wH, c => cE m0 N (condA (fiT M gu q h t (c 0)) (mbW M (c 0) h) m0)
  | .wC, c => cE m0 N (condA (fiT M gu q h t (c 0)) (selF h (c 3) (c 2) (t (c 3))) m0)

variable (hN : ∀ b c b' c', N b c = N b' c' → b = b' ∧ c = c')
include hN

theorem bodyHolds_of {D : Database} (hF : Dfacts M m0 gOK N ⊆ D)
    (k : Kase) (mu : Mode) (q h : A) (t : A → A) (sm : Mode) (sq sh : A) (sc : A → A)
    (τ0 qd sw hd : A) (bx gx gu : Bool)
    (hcase : caseRow M k mu q) (hkf : kfRow k sm gx gu)
    (hsvq : svRow M m0 .q k m0 qd sq) (hsvh : svRow M m0 .h k m0 hd sh)
    (hsvc : ∀ p, svRow M m0 .c k p (if h = p then sw else t p) (sc p))
    (hai : gx = true → M.Src τ0 q ∧ M.Read τ0 (t h))
    (hst : gx = true → Ok3 M τ0 qd sw)
    (hmb : if bx then Move M τ0 h hd else ¬∃ w, Move M τ0 h w)
    (ha2 : gx = true → bx = true)
    (hS : gAtom m0 N (sm, sq, sh, sc) ∈ D)
    (hW : ∀ τ q' s', Ok3 M τ q' s' → fiT M gu q h t τ = true →
      gAtom m0 N (.cfg, q', mbW M τ h, fun p => if h = p then s' else t p) ∈ D) :
    BodyHolds M m0 N (mkσ N (asg M m0 N k mu q h t sm sq sh sc τ0 qd sw hd bx gx gu)) D := by
  have htop : topG m0 N ∈ D := hF (topG_mem M m0 gOK N)
  have hsimp := vz_mk m0 N hN
  constructor
  · (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, gAtom, vz_mk m0 N hN, v1_mk m0 N hN]; simpa [eqB, selF, condM, condA, gAtom, vz_mk m0 N hN, v1_mk m0 N hN] using hS)
  · intro τ q' s' hok
    by_cases hf : fiT M gu q h t τ = true
    · (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, gAtom, hf, v3_mk m0 N hN, v4_mk N hN]; simpa [eqB, selF, condM, condA, gAtom, hf, v3_mk m0 N hN, v4_mk N hN] using hW τ q' s' hok hf)
    · simp only [Bool.not_eq_true] at hf
      (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, hf, topG, v3_mk m0 N hN, v4_mk N hN]; simpa [eqB, selF, condM, condA, hf, topG, v3_mk m0 N hN, v4_mk N hN] using htop)
  · exact hF ((mem_Dfacts_caseT M m0 gOK N hN).mpr
      ⟨k, mu, q, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), hcase⟩)
  · exact hF ((mem_Dfacts_kf M m0 gOK N hN).mpr
      ⟨k, sm, gx, gu, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), hkf⟩)
  · intro p
    exact hF ((mem_Dfacts_eq M m0 gOK N hN).mpr
      ⟨h, p, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), rfl, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN])⟩)
  · intro p
    refine hF ((mem_Dfacts_upd M m0 gOK N hN).mpr
      ⟨true, decide (h = p), t h, t p, rfl, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]), ?_⟩)
    by_cases hp : h = p
    · subst hp; simp [asg, eqB, selF, condM, condA, vz_mk m0 N hN]
    · simp [asg, eqB, selF, condM, condA, vz_mk m0 N hN, hp]
  · intro p
    refine hF ((mem_Dfacts_upd M m0 gOK N hN).mpr
      ⟨true, decide (h = p), t p, sw, rfl, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), ?_⟩)
    by_cases hp : h = p <;> simp [asg, eqB, selF, condM, condA, v1_mk m0 N hN, hp]
  · exact hF ((mem_Dfacts_sv M m0 gOK N hN).mpr
      ⟨k, m0, qd, sq, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), rfl, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), hsvq⟩)
  · exact hF ((mem_Dfacts_sv M m0 gOK N hN).mpr
      ⟨k, m0, hd, sh, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), rfl, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), hsvh⟩)
  · intro p
    exact hF ((mem_Dfacts_sv M m0 gOK N hN).mpr
      ⟨k, p, _, sc p, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), rfl, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]), hsvc p⟩)
  · refine hF ((mem_Dfacts_ai M m0 gOK N hN).mpr
      ⟨gx, gx, τ0, q, t h, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), ?_⟩)
    exact ⟨fun hg => ⟨hg, hai hg⟩, fun hg => hg.1⟩
  · exact hF ((mem_Dfacts_stok M m0 gOK N hN).mpr
      ⟨gx, τ0, qd, sw, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), hst⟩)
  · exact hF ((mem_Dfacts_mb M m0 gOK N hN).mpr
      ⟨τ0, h, hd, bx, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), hmb⟩)
  · refine hF ((mem_Dfacts_a2 M m0 gOK N hN).mpr
      ⟨gx, bx, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), ?_⟩)
    cases gx
    · simp [asg, eqB, selF, condM, condA, vz_mk m0 N hN]
    · simp [asg, eqB, selF, condM, condA, vz_mk m0 N hN, ha2 rfl]
  · intro τ q' s' _
    refine hF ((mem_Dfacts_ai M m0 gOK N hN).mpr
      ⟨gu, aiT M gu q h t τ, τ, q, t h, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), rfl,
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), ?_⟩)
    simp [aiT]
  · intro τ q' s' _
    exact hF ((mem_Dfacts_mb M m0 gOK N hN).mpr
      ⟨τ, h, mbW M τ h, mbB M τ h, rfl, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, vz_mk m0 N hN] <;> simp [eqB, selF, condM, condA, vz_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), mb_spec M τ h⟩)
  · intro τ q' s' _
    exact hF ((mem_Dfacts_a2 M m0 gOK N hN).mpr
      ⟨aiT M gu q h t τ, mbB M τ h, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN, fiT] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN, fiT])⟩)
  · intro τ q' s' _
    refine hF ((mem_Dfacts_mi M m0 gOK N hN).mpr
      ⟨fiT M gu q h t τ, if fiT M gu q h t τ then .cfg else .top, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), ?_⟩)
    cases fiT M gu q h t τ <;> simp
  · intro τ q' s' _
    exact hF ((mem_Dfacts_upd M m0 gOK N hN).mpr
      ⟨fiT M gu q h t τ, false, q', q', by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), rfl, rfl, rfl,
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN])⟩)
  · intro τ q' s' _
    exact hF ((mem_Dfacts_upd M m0 gOK N hN).mpr
      ⟨fiT M gu q h t τ, false, mbW M τ h, mbW M τ h, by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), rfl,
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN])⟩)
  · intro τ q' s' _ p
    exact hF ((mem_Dfacts_upd M m0 gOK N hN).mpr
      ⟨fiT M gu q h t τ, decide (h = p), t p, s', by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v3_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v3_mk m0 N hN]),
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]), by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v1_mk m0 N hN] <;> simp [eqB, selF, condM, condA, v1_mk m0 N hN]), rfl,
        by (simp only [asg, c1_apply_zero, c3_apply_zero, c3_apply_one, c3_apply_two, c4_apply_zero, c4_apply_one, c4_apply_two, c4_apply_three, v4_mk N hN] <;> simp [eqB, selF, condM, condA, v4_mk N hN])⟩)

theorem hd_mk (k : Kase) (mu : Mode) (q h : A) (t : A → A) (sm : Mode) (sq sh : A)
    (sc : A → A) (τ0 qd sw hd : A) (bx gx gu : Bool) :
    hdAtom m0 N (mkσ N (asg M m0 N k mu q h t sm sq sh sc τ0 qd sw hd bx gx gu)) =
      gAtom m0 N (mu, q, h, t) := by
  simp only [hdAtom, gAtom, vz_mk m0 N hN, v1_mk m0 N hN, asg, c1_apply_zero]

variable {D : Database} (hF : Dfacts M m0 gOK N ⊆ D)
  (hcl : Closed (inst M m0 gOK N) (atomOf m0 N .hU (zc m0)) D)
include hF hcl

theorem derive (k : Kase) (mu : Mode) (q h : A) (t : A → A) (sm : Mode) (sq sh : A) (sc : A → A)
    (τ0 qd sw hd : A) (bx gx gu : Bool)
    (hcase : caseRow M k mu q) (hkf : kfRow k sm gx gu)
    (hsvq : svRow M m0 .q k m0 qd sq) (hsvh : svRow M m0 .h k m0 hd sh)
    (hsvc : ∀ p, svRow M m0 .c k p (if h = p then sw else t p) (sc p))
    (hai : gx = true → M.Src τ0 q ∧ M.Read τ0 (t h))
    (hst : gx = true → Ok3 M τ0 qd sw)
    (hmb : if bx then Move M τ0 h hd else ¬∃ w, Move M τ0 h w)
    (ha2 : gx = true → bx = true)
    (hS : gAtom m0 N (sm, sq, sh, sc) ∈ D)
    (hW : ∀ τ q' s', Ok3 M τ q' s' → fiT M gu q h t τ = true →
      gAtom m0 N (.cfg, q', mbW M τ h, fun p => if h = p then s' else t p) ∈ D) :
    gAtom m0 N (mu, q, h, t) ∈ D := by
  have hB := bodyHolds_of M m0 gOK N hN hF k mu q h t sm sq sh sc τ0 qd sw hd bx gx gu
    hcase hkf hsvq hsvh hsvc hai hst hmb ha2 hS hW
  have := hcl _ ((lhsHolds_iff M m0 gOK N).mpr ⟨hF, hB⟩)
  rwa [subst_hU, hd_mk M m0 N hN] at this

theorem g1_mem (q h : A) (t : A → A) : gAtom m0 N (.g1, q, h, t) ∈ D :=
  derive M m0 gOK N hN hF hcl .g1 .g1 q h t .top m0 m0 (fun _ => m0) m0 m0 m0 (mbW M m0 h)
    (mbB M m0 h) false false trivial (by simp [kfRow]) rfl rfl (fun _ => rfl)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (mb_spec M m0 h)
    (fun h => absurd h (by decide)) (hF (topG_mem M m0 gOK N))
    (fun _ _ _ _ hf => absurd hf (by simp [fiT, aiT]))

theorem g2_mem (q h : A) (t : A → A) : gAtom m0 N (.g2, q, h, t) ∈ D :=
  derive M m0 gOK N hN hF hcl .g2 .g2 q h t .g1 m0 m0 (fun _ => m0) m0 m0 m0 (mbW M m0 h)
    (mbB M m0 h) false false trivial (by simp [kfRow]) trivial trivial (fun _ => trivial)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (mb_spec M m0 h)
    (fun h => absurd h (by decide)) (g1_mem M m0 gOK N hN hF hcl m0 m0 _)
    (fun _ _ _ _ hf => absurd hf (by simp [fiT, aiT]))

theorem cfg_mem (hlin : IsLinOrd M.Le) (hsp : M.BlocksSplit) {c : Config A}
    (hw : M.AltWin true c) : gAtom m0 N (.cfg, c.state, c.head, c.tape) ∈ D := by
  induction hw with
  | @acc c ha =>
    exact derive M m0 gOK N hN hF hcl .acc .cfg c.state c.head c.tape .top m0 m0 (fun _ => m0)
      m0 m0 m0 (mbW M m0 c.head) (mbB M m0 c.head) false false ha (by simp [kfRow]) rfl rfl
      (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (mb_spec M m0 c.head) (fun h => absurd h (by decide)) (hF (topG_mem M m0 gOK N))
      (fun _ _ _ _ hf => absurd hf (by simp [fiT, aiT]))
  | @ex c c' hu hstep _ ih =>
    obtain ⟨τ, htr, hsrc, hrd, hdst, hwr, hsame, hmv⟩ := hstep
    have hb0 : M.Blk 0 c.state := by
      obtain ⟨j, hj, hbj, -⟩ := hsp c.state
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact hbj
      · exact absurd ((ATMData.isUniv_true_iff_blk_one hsp _).mpr hbj) hu
    refine derive M m0 gOK N hN hF hcl .exi .cfg c.state c.head c.tape .cfg c'.state c'.head
      c'.tape τ c'.state (c'.tape c.head) c'.head true true false hb0 (by simp [kfRow]) rfl rfl
      (fun p => ?_) (fun _ => ⟨hsrc, hrd⟩) (fun _ => ⟨htr, hdst, hwr⟩) hmv (fun _ => rfl) ih
      (fun _ _ _ _ hf => absurd hf (by simp [fiT, aiT]))
    show c'.tape p = if c.head = p then c'.tape c.head else c.tape p
    by_cases hp : c.head = p
    · subst hp; simp
    · rw [if_neg hp]; exact hsame p (Ne.symm hp)
  | @all c hu hex _ ih =>
    have hb1 : M.Blk 1 c.state := (ATMData.isUniv_true_iff_blk_one hsp _).mp hu
    obtain ⟨c₁, hs1⟩ := hex
    obtain ⟨τ, htr, hsrc, hrd, hdst, hwr, hsame, hmv⟩ := hs1
    refine derive M m0 gOK N hN hF hcl .uni .cfg c.state c.head c.tape .cfg c₁.state c₁.head
      c₁.tape τ c₁.state (c₁.tape c.head) c₁.head true true true hb1 (by simp [kfRow]) rfl rfl
      (fun p => ?_) (fun _ => ⟨hsrc, hrd⟩) (fun _ => ⟨htr, hdst, hwr⟩) hmv (fun _ => rfl)
      (ih c₁ ⟨τ, htr, hsrc, hrd, hdst, hwr, hsame, hmv⟩) (fun τ' q' s' hok hf => ?_)
    · show c₁.tape p = if c.head = p then c₁.tape c.head else c.tape p
      by_cases hp : c.head = p
      · subst hp; simp
      · rw [if_neg hp]; exact hsame p (Ne.symm hp)
    · simp only [fiT, aiT, Bool.and_eq_true, Bool.true_and, decide_eq_true_eq] at hf
      obtain ⟨⟨hs', hr'⟩, hmb⟩ := hf
      have hmv' := mb_spec M τ' c.head
      rw [hmb] at hmv'
      exact ih ⟨q', mbW M τ' c.head, fun p => if c.head = p then s' else c.tape p⟩
        ⟨τ', hok.1, hs', hr', hok.2.1, by simpa using hok.2.2,
          fun p hp => by simp [Ne.symm hp], hmv'⟩

theorem ini_mem (hlin : IsLinOrd M.Le) (hsp : M.BlocksSplit) (hacc : M.AltAcceptsSpace true)
    (q h : A) (t : A → A) : gAtom m0 N (.ini, q, h, t) ∈ D := by
  obtain ⟨c₀, ⟨hst, hmin, hinit⟩, hw⟩ := hacc
  exact derive M m0 gOK N hN hF hcl .ini .ini q h t .cfg c₀.state c₀.head c₀.tape m0 m0 m0
    (mbW M m0 h) (mbB M m0 h) false false trivial (by simp [kfRow]) hst hmin (fun p => hinit p)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (mb_spec M m0 h)
    (fun h => absurd h (by decide)) (cfg_mem M m0 gOK N hN hF hcl hlin hsp hw)
    (fun _ _ _ _ hf => absurd hf (by simp [fiT, aiT]))

theorem goodSet_sub (hlin : IsLinOrd M.Le) (hsp : M.BlocksSplit) : goodSet M m0 N ⊆ D := by
  classical
  intro g hg
  unfold goodSet at hg
  obtain ⟨⟨m, q, h, t⟩, hx, rfl⟩ := Finset.mem_image.mp hg
  have hx := (Finset.mem_filter.mp hx).2
  cases m with
  | top =>
    obtain ⟨h1, h2, h3⟩ := hx
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]
    exact hF (topG_mem M m0 gOK N)
  | cfg => exact cfg_mem M m0 gOK N hN hF hcl hlin hsp (c := ⟨q, h, t⟩) hx
  | ini => exact ini_mem M m0 gOK N hN hF hcl hlin hsp hx q h t
  | g1 => exact g1_mem M m0 gOK N hN hF hcl q h t
  | g2 => exact g2_mem M m0 gOK N hN hF hcl q h t

end Complete

end Proof
