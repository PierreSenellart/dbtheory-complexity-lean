import Proof.Frame

/-!
# Semantics of the interpreted structure

Lean-level characterizations of the relations of the structure
`G.interp.MapRel A`.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace PF

namespace Gadget

variable {VK AK LK : Type} [DecidableEq VK] [DecidableEq AK] [DecidableEq LK]
  [Fintype VK] [Fintype AK] [Fintype LK] (G : Gadget VK AK LK)
  (A : Type) [(Language.qbf 2).Structure A] [LinearOrder A]

/-- The interpreted structure. -/
abbrev M := G.interp.MapRel A

variable {G A}

/-- The tag of an element. -/
abbrev tag (x : G.M A) : Tag VK AK LK := x.1.1
/-- The coordinates of an element. -/
abbrev co (x : G.M A) : Fin 3 → A := x.1.2

/-- Coordinates from the `r`-th on are the minimum. -/
def Canon (r : ℕ) (w : Fin 3 → A) : Prop := ∀ i : Fin 3, r ≤ i.val → ∀ y, w i ≤ y

theorem realize_canonF {r : ℕ} {w : Fin 3 → A} : (canonF r).Realize w ↔ Canon r w := by
  simp [canonF, Canon, Formula.realize_iInf]

omit [(Language.qbf 2).Structure A] in
theorem canon_eq {r : ℕ} {w w' : Fin 3 → A} (h : Canon r w) (h' : Canon r w')
    (hlt : ∀ i : Fin 3, i.val < r → w i = w' i) : w = w' := by
  funext i
  by_cases hi : i.val < r
  · exact hlt i hi
  · exact le_antisymm (h i (by omega) _) (h' i (by omega) _)

/-- Lexicographic order. -/
def Lex3 (w w' : Fin 3 → A) : Prop :=
  w 0 < w' 0 ∨ (w 0 = w' 0 ∧ (w 1 < w' 1 ∨ (w 1 = w' 1 ∧ w 2 < w' 2)))

/-- Ownership, at the Lean level. -/
def OwnP : Tag VK AK LK → Tag VK AK LK → (Fin 3 → A) → (Fin 3 → A) → Prop
  | .var _, .disj, _, _ => True
  | .atom _, .disj, _, _ => True
  | .fac a, .atom a', w, w' => a = a' ∧ w = w'
  | .occ a _, .fac a', w, w' => a = a' ∧ w = w'
  | _, _, _, _ => False

variable (G) in
/-- Sources, at the Lean level. -/
def SrcP : Tag VK AK LK → Tag VK AK LK → (Fin 3 → A) → (Fin 3 → A) → Prop
  | .atom a, .var v, w, w' => (G.aSrc a).1 = v ∧ ∀ i : Fin 3, i.val < G.var_ar v → w' i = w ((G.aSrc a).2 i)
  | _, _, _, _ => False

variable (G) in
/-- Targets, at the Lean level. -/
def TgtP : Tag VK AK LK → Tag VK AK LK → (Fin 3 → A) → (Fin 3 → A) → Prop
  | .atom a, .var v, w, w' => (G.aTgt a).1 = v ∧ ∀ i : Fin 3, i.val < G.var_ar v → w' i = w ((G.aTgt a).2 i)
  | _, _, _, _ => False

variable (G) in
/-- Letters, at the Lean level. -/
def LabP : Tag VK AK LK → Tag VK AK LK → (Fin 3 → A) → (Fin 3 → A) → Prop
  | .occ a b, .letter l, w, w' => ∃ σ, G.aLet a b = some (l, σ) ∧ ∀ i : Fin 3, i.val < G.lar l → w' i = w (σ i)
  | _, _, _, _ => False

theorem realize_selF {σ : Sel} {r : ℕ} {v : Fin 2 × Fin 3 → A} :
    (selF σ r).Realize v ↔ ∀ i : Fin 3, i.val < r → v (1, i) = v (0, σ i) := by
  simp [selF, Formula.realize_iInf]

theorem realize_eqAllF {v : Fin 2 × Fin 3 → A} :
    eqAllF.Realize v ↔ (fun i => v (0, i)) = fun i => v (1, i) := by
  simp [eqAllF, Formula.realize_iInf, funext_iff]

theorem realize_lexF {v : Fin 2 × Fin 3 → A} :
    lexF.Realize v ↔ Lex3 (fun i => v (0, i)) (fun i => v (1, i)) := by
  simp [lexF, Lex3]

variable (x y : G.M A)

theorem relMap_two {R : Language.crpqMin.Relations 2} :
    RelMap R ![x, y] ↔ (G.interp.relFormula R ![tag x, tag y]).Realize
      (fun p : Fin 2 × Fin 3 => (![x, y] p.1).1.2 p.2) := by
  rw [RelFOInterpretation.relMap_mapRel]
  have : (fun i => (![x, y] i).1.1) = ![tag x, tag y] := by
    funext i; fin_cases i <;> rfl
  rw [this]

section Formulas

variable (t₁ t₂ : Tag VK AK LK) (v : Fin 2 × Fin 3 → A)

theorem realize_ordF : (ordF t₁ t₂).Realize v ↔
    rank t₁ < rank t₂ ∨ (t₁ = t₂ ∧ Lex3 (fun i => v (0, i)) (fun i => v (1, i))) := by
  unfold ordF
  split_ifs with h1 h2
  · simp [h1]
  · rw [realize_lexF]
    constructor
    · intro h; exact Or.inr ⟨h2, h⟩
    · rintro (h | ⟨-, h⟩)
      · rw [h2] at h; exact absurd h (lt_irrefl _)
      · exact h
  · simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨h1, fun h => absurd h h2⟩

theorem realize_ownF : (ownF t₁ t₂).Realize v ↔
    OwnP t₁ t₂ (fun i => v (0, i)) (fun i => v (1, i)) := by
  cases t₁ <;> cases t₂ <;> simp only [ownF, OwnP, Formula.realize_top, Formula.realize_bot] <;>
    (try split_ifs) <;> simp_all [realize_eqAllF]

theorem realize_srcF : (G.srcF t₁ t₂).Realize v ↔
    G.SrcP t₁ t₂ (fun i => v (0, i)) (fun i => v (1, i)) := by
  cases t₁ <;> cases t₂ <;> simp only [srcF, SrcP, Formula.realize_bot] <;>
    (try split_ifs) <;> simp_all [realize_selF]

theorem realize_tgtF : (G.tgtF t₁ t₂).Realize v ↔
    G.TgtP t₁ t₂ (fun i => v (0, i)) (fun i => v (1, i)) := by
  cases t₁ <;> cases t₂ <;> simp only [tgtF, TgtP, Formula.realize_bot] <;>
    (try split_ifs) <;> simp_all [realize_selF]

theorem realize_labF : (G.labF t₁ t₂).Realize v ↔
    G.LabP t₁ t₂ (fun i => v (0, i)) (fun i => v (1, i)) := by
  cases t₁ <;> cases t₂ <;> simp only [labF, LabP, Formula.realize_bot]
  rename_i a b l
  rcases h : G.aLet a b with _ | ⟨l', σ⟩
  · simp
  · simp only
    split_ifs with hl
    · subst hl; simp [realize_selF]
    · simp only [Formula.realize_bot, false_iff, not_exists, not_and, Option.some.injEq,
        Prod.mk.injEq]
      intro σ' h'
      exact absurd h'.1 hl

end Formulas

theorem lt_iff : CMLt x y ↔ rank (tag x) < rank (tag y) ∨ (tag x = tag y ∧ Lex3 (co x) (co y)) := by
  unfold CMLt; rw [relMap_two]; exact realize_ordF _ _ _

theorem own_iff : CMOwn x y ↔ OwnP (tag x) (tag y) (co x) (co y) := by
  unfold CMOwn; rw [relMap_two]; exact realize_ownF _ _ _

theorem src_iff : CMSrc x y ↔ G.SrcP (tag x) (tag y) (co x) (co y) := by
  unfold CMSrc; rw [relMap_two]; exact realize_srcF _ _ _

theorem tgt_iff : CMTgt x y ↔ G.TgtP (tag x) (tag y) (co x) (co y) := by
  unfold CMTgt; rw [relMap_two]; exact realize_tgtF _ _ _

theorem lab_iff : CMLab x y ↔ G.LabP (tag x) (tag y) (co x) (co y) := by
  unfold CMLab; rw [relMap_two]; exact realize_labF _ _ _

theorem ptr_iff : ¬CMPtr x y := by
  unfold CMPtr; rw [relMap_two]; simp [interp]

theorem relMap_one {R : Language.crpqMin.Relations 1} :
    RelMap R ![x] ↔ (G.interp.relFormula R ![tag x]).Realize
      (fun p : Fin 1 × Fin 3 => (![x] p.1).1.2 p.2) := by
  rw [RelFOInterpretation.relMap_mapRel]
  have : (fun i => (![x] i).1.1) = ![tag x] := by
    funext i; fin_cases i; rfl
  rw [this]

theorem srt_iff (i : Fin 9) : Srt i x ↔ (tag x).sort = i := by
  unfold Srt
  rw [relMap_one]
  fin_cases i <;> simp [sortSym, interp, sortF]

theorem letter_iff : CMLetter x ↔ (tag x).sort = 0 := srt_iff x 0
theorem kunit_iff : CMKunit x ↔ (tag x).sort = 1 := srt_iff x 1
theorem disj_iff : CMDisj x ↔ (tag x).sort = 2 := srt_iff x 2
theorem var_iff : CMVar x ↔ (tag x).sort = 3 := srt_iff x 3
theorem out_iff : CMOut x ↔ (tag x).sort = 4 := srt_iff x 4
theorem atom_iff : CMAtom x ↔ (tag x).sort = 5 := srt_iff x 5
theorem fac_iff : CMFac x ↔ (tag x).sort = 6 := srt_iff x 6
theorem occ_iff : CMOcc x ↔ (tag x).sort = 7 := srt_iff x 7
theorem digit_iff : CMDigit x ↔ (tag x).sort = 8 := srt_iff x 8

theorem plus_iff : ¬CMPlus x := by
  unfold CMPlus; rw [relMap_one]; simp [interp]

theorem one_iff : ¬CMOne x := by
  unfold CMOne; rw [relMap_one]; simp [interp]

theorem dom (x : G.M A) : (G.domF (tag x)).Realize (co x) := x.2

end Gadget

end PF
