import Proof.SemMain
import DescriptiveComplexity.Problems.MachineAltSpace.Guards
import DescriptiveComplexity.OrderWalk
import DescriptiveComplexity.Relativized

/-!
# The first-order layer: tags, intended relations, and formula builders

The output universe consists of tagged 4-tuples: `atm a` (an atom), `pos a j` (an argument
position of an atom: a fixed column `fix k` or a cell `cell`), `bp b` (a bit position, i.e.
a name). The intended relations are stated on (tag, coordinates) as Lean predicates
(`DomS`, `ArgS`, `BitS`, `LtS`, …), and the formula builders realize them.
-/

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure ATMSpace

set_option linter.unusedSectionVars false

/-- Argument positions within an atom. -/
inductive PJ | fix (k : Fin 5) | cell
  deriving DecidableEq, Fintype

/-- Output tags. -/
inductive OT | atm (a : AT) | pos (a : AT) (j : PJ) | bp (b : BT)
  deriving DecidableEq, Fintype

/-- The term spec of an argument position. -/
def colOf (a : AT) : PJ → TS
  | .fix k => if h : k.val < a.pred.nFix then a.col ⟨k, h⟩ else tel s0
  | .cell => a.cellCol

/-- A code of name kinds, the `W` predicate name being the largest. -/
noncomputable def code (b : BT) : ℕ :=
  (Fintype.equivFin BT b : ℕ) + if b = .pred .W then Fintype.card BT else 0

theorem code_inj {b b' : BT} (h : code b = code b') : b = b' := by
  unfold code at h
  have h1 := (Fintype.equivFin BT b).isLt
  have h2 := (Fintype.equivFin BT b').isLt
  by_cases hb : b = .pred .W <;> by_cases hb' : b' = .pred .W
  · rw [hb, hb']
  · simp only [hb, hb', if_true, if_false] at h; omega
  · simp only [hb, hb', if_true, if_false] at h; omega
  · simp only [hb, hb', if_false, add_zero] at h
    exact (Fintype.equivFin BT).injective (Fin.ext h)

theorem code_lt_W {b : BT} (hb : b ≠ .pred .W) : code b < code (.pred .W) := by
  unfold code
  have h1 := (Fintype.equivFin BT b).isLt
  simp only [hb, if_false, add_zero, if_true]
  omega

section Sem

variable {A : Type} [LinearOrder A]

/-- The lexicographic key of a tuple. -/
def lexKey (c : Fin 4 → A) : A ×ₗ (A ×ₗ (A ×ₗ A)) := toLex (c 0, toLex (c 1, toLex (c 2, c 3)))

theorem lexKey_inj {c c' : Fin 4 → A} (h : lexKey c = lexKey c') : c = c' := by
  simp only [lexKey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  funext d; fin_cases d <;> assumption

/-- Agreement on the first `k` coordinates. -/
def AgreeK (k : ℕ) (c c' : Fin 4 → A) : Prop := ∀ d : Fin 4, d.val < k → c d = c' d

variable (M : ATMData A) (m0 : A) (gOK : Prop)

/-- The domain of a tag. -/
def DomS : OT → (Fin 4 → A) → Prop
  | .atm a, c => ValidAtom M m0 gOK a c
  | .pos a (.fix k), c => k.val < a.pred.nFix ∧ ValidAtom M m0 gOK a c
  | .pos a .cell, c => a.pred = .W ∧ rowP M m0 gOK a c ∧ ∀ d : Fin 4, a.k + 1 ≤ d.val → c d = m0
  | .bp b, c => ValidName M m0 b c

/-- Left-hand side atoms. -/
def LhsS : OT → Prop
  | .atm a => a.rhs = false
  | _ => False

/-- Right-hand side atoms. -/
def RhsS : OT → Prop
  | .atm a => a.rhs = true
  | _ => False

/-- Argument positions. -/
def ArgS : OT → (Fin 4 → A) → OT → (Fin 4 → A) → Prop
  | .atm a, c, .pos a' _, c' => a = a' ∧ AgreeK a.k c c'
  | _, _, _, _ => False

/-- Variables. -/
def IsVarS : OT → Prop
  | .pos a j => (colOf a j).isVar = true
  | _ => False

/-- Bit positions. -/
def BitPosS : OT → Prop
  | .bp _ => True
  | _ => False

/-- Bits. -/
def BitS : OT → (Fin 4 → A) → OT → (Fin 4 → A) → Prop
  | .atm a, _, .bp b, c' => b = .pred a.pred ∧ c' = zc m0
  | .pos a j, c, .bp b, c' => b = (colOf a j).b ∧ c' = mkName m0 (colOf a j).src c
  | _, _, _, _ => False

/-- The order of the argument positions of an atom. -/
def PosLt (a : AT) : PJ → (Fin 4 → A) → PJ → (Fin 4 → A) → Prop
  | .fix k, _, .fix k', _ => k < k'
  | .fix _, _, .cell, _ => True
  | .cell, _, .fix _, _ => False
  | .cell, c, .cell, c' => c a.cellIdx < c' a.cellIdx

/-- The order. -/
def LtS : OT → (Fin 4 → A) → OT → (Fin 4 → A) → Prop
  | .bp b, c, .bp b', c' => code b < code b' ∨ (b = b' ∧ lexKey c < lexKey c')
  | .pos a j, c, .pos a' j', c' => a = a' ∧ AgreeK a.k c c' ∧ PosLt a j c j' c'
  | _, _, _, _ => False

end Sem

/-! ### Formula builders -/

section Builders

variable {α : Type}

/-- Agreement on the first `k` coordinates. -/
noncomputable def agreeF (k : ℕ) (u v : Fin 4 → α) : tmaOrd.Formula α :=
  (if 0 < k then eqG (u 0) (v 0) else ⊤) ⊓ (if 1 < k then eqG (u 1) (v 1) else ⊤) ⊓
    (if 2 < k then eqG (u 2) (v 2) else ⊤) ⊓ (if 3 < k then eqG (u 3) (v 3) else ⊤)

/-- Coordinates from `k` on are minimal. -/
noncomputable def canonF (k : ℕ) (u : Fin 4 → α) : tmaOrd.Formula α :=
  (if k ≤ 0 then minF (u 0) else ⊤) ⊓ (if k ≤ 1 then minF (u 1) else ⊤) ⊓
    (if k ≤ 2 then minF (u 2) else ⊤) ⊓ (if k ≤ 3 then minF (u 3) else ⊤)

/-- One coordinate of a name. -/
noncomputable def srcF (s : CS) (u : Fin 4 → α) (x : α) : tmaOrd.Formula α :=
  match s with
  | .co e => eqG x (u e)
  | .mn => minF x

/-- The coordinates `v` of a name are those given by `s` from `u`. -/
noncomputable def nameF (s : Fin 4 → CS) (u v : Fin 4 → α) : tmaOrd.Formula α :=
  srcF (s 0) u (v 0) ⊓ srcF (s 1) u (v 1) ⊓ srcF (s 2) u (v 2) ⊓ srcF (s 3) u (v 3)

/-- Lexicographic order. -/
noncomputable def lexF (u v : Fin 4 → α) : tmaOrd.Formula α :=
  DescriptiveComplexity.ltF (u 0) (v 0) ⊔ (eqG (u 0) (v 0) ⊓
    (DescriptiveComplexity.ltF (u 1) (v 1) ⊔ (eqG (u 1) (v 1) ⊓
      (DescriptiveComplexity.ltF (u 2) (v 2) ⊔ (eqG (u 2) (v 2) ⊓
        DescriptiveComplexity.ltF (u 3) (v 3))))))

/-- A triple that may give a successor. -/
noncomputable def ok3F (u : Fin 4 → α) : tmaOrd.Formula α :=
  trG (u 0) ⊓ dstG (u 0) (u 1) ⊓ writeG (u 0) (u 2)

/-- A move. -/
noncomputable def moveF (τ h h' : α) : tmaOrd.Formula α :=
  (rightG τ ⊓ succPosG h h') ⊔ (∼(rightG τ) ⊓ succPosG h' h)

/-- No move. -/
noncomputable def noMoveF (τ h : α) : tmaOrd.Formula α :=
  Formula.iAlls (Fin 1)
    (∼(moveF (Sum.inl τ) (Sum.inl h) (Sum.inr (0 : Fin 1))) : tmaOrd.Formula (α ⊕ Fin 1))

/-- The `CaseT` rows. -/
noncomputable def caseF (k : Kase) (m : Mode) (x : α) : tmaOrd.Formula α :=
  match k, m with
  | .acc, .cfg => accG x
  | .exi, .cfg => blkG 0 x
  | .uni, .cfg => blkG 1 x
  | .ini, .ini => ⊤
  | .g1, .g1 => ⊤
  | .g2, .g2 => ⊤
  | _, _ => ⊥

/-- The initial conditions. -/
noncomputable def initF (s : Sel3) (p z : α) : tmaOrd.Formula α :=
  match s with
  | .q => startG z
  | .h => minPosG z
  | .c => initTapeG p z

/-- The `SV` rows. -/
noncomputable def svF (s : Sel3) (k : Kase) (p x z : α) : tmaOrd.Formula α :=
  match k with
  | .acc => minF z
  | .g1 => minF z
  | .exi => eqG z x
  | .uni => eqG z x
  | .ini => initF s p z
  | .g2 => ⊤

/-- A truth value as a formula. -/
noncomputable def propF (P : Prop) : tmaOrd.Formula α := by
  classical exact if P then ⊤ else ⊥

/-- The condition on the coordinates of an atom. -/
noncomputable def rowF (gS : tmaOrd.Sentence) (a : AT) (u : Fin 4 → α) : tmaOrd.Formula α :=
  match a with
  | .fCase k m => caseF k m (u 0)
  | .fKF k m g gu => propF (kfRow k m g gu)
  | .fEq e => if e then eqG (u 0) (u 1) else ∼(eqG (u 0) (u 1))
  | .fUpd f e => if f then (if e then eqG (u 2) (u 1) else eqG (u 2) (u 0)) else minF (u 2)
  | .fSV s k => svF s k (u 0) (u 1) (u 2)
  | .fAI g b =>
      if b then (if g then srcG (u 0) (u 1) ⊓ readG (u 0) (u 2) else ⊥)
      else (if g then ∼(srcG (u 0) (u 1) ⊓ readG (u 0) (u 2)) else ⊤)
  | .fStOK g => if g then ok3F u else ⊤
  | .fMB b => if b then moveF (u 0) (u 1) (u 2) else noMoveF (u 0) (u 1)
  | .fA2 x y z => propF (z = (x && y))
  | .fMI f m => propF ((f = true ∧ m = .cfg) ∨ (f = false ∧ m = .top))
  | .bWi | .bAIi | .bMBi | .bA2i | .bMIi | .bUQi | .bUHi | .bUCi => ok3F u
  | .hG => gS.relabel Empty.elim
  | _ => ⊤

/-- The condition on the coordinates of a name. -/
noncomputable def nameRowF (b : BT) (u : Fin 4 → α) : tmaOrd.Formula α :=
  match b with
  | .var v => if v.tri then ok3F u else ⊤
  | _ => ⊤

end Builders

/-! ### Realization of the builders -/

section Realize

variable {A : Type} [(Language.turingAlt 2).Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable {α : Type} {v : α → A}

/-- The minimum. -/
noncomputable def mn (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.min' Finset.univ_nonempty

theorem isMin_iff (x : A) : (∀ a : A, x ≤ a) ↔ x = mn A := by
  constructor
  · intro h
    exact le_antisymm (h _) (Finset.min'_le _ _ (Finset.mem_univ _))
  · rintro rfl a
    exact Finset.min'_le _ _ (Finset.mem_univ _)

@[simp] theorem realize_minF' (x : α) :
    (DescriptiveComplexity.minF (L := Language.turingAlt 2) x).Realize v ↔ v x = mn A := by
  rw [realize_minF, isMin_iff]

theorem realize_agreeF (k : ℕ) (u w : Fin 4 → α) :
    (agreeF k u w).Realize v ↔ AgreeK k (v ∘ u) (v ∘ w) := by
  unfold agreeF AgreeK
  constructor
  · intro h d hd
    simp only [Formula.realize_inf] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    fin_cases d
    · simpa [hd] using h0
    · simp at hd; simpa [hd] using h1
    · simp at hd; simpa [hd] using h2
    · simp at hd; simpa [hd] using h3
  · intro h
    simp only [Formula.realize_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> split_ifs with hk <;>
      first | (rw [realize_eqG]; exact h _ hk) | simp

theorem realize_canonF (k : ℕ) (u : Fin 4 → α) :
    (canonF k u).Realize v ↔ ∀ d : Fin 4, k ≤ d.val → v (u d) = mn A := by
  unfold canonF
  constructor
  · intro h d hd
    simp only [Formula.realize_inf] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    fin_cases d
    · simp at hd; simpa [hd, isMin_iff] using h0
    · simp at hd; simpa [hd, isMin_iff] using h1
    · simp at hd; simpa [hd, isMin_iff] using h2
    · simp at hd; simpa [hd, isMin_iff] using h3
  · intro h
    simp only [Formula.realize_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> split_ifs with hk <;>
      first | (rw [realize_minF']; exact h _ hk) | simp

theorem realize_srcF (s : CS) (u : Fin 4 → α) (x : α) :
    (srcF s u x).Realize v ↔ v x = csV (mn A) s (v ∘ u) := by
  cases s <;> simp [srcF, csV, isMin_iff]

theorem realize_nameF (s : Fin 4 → CS) (u w : Fin 4 → α) :
    (nameF s u w).Realize v ↔ v ∘ w = mkName (mn A) s (v ∘ u) := by
  unfold nameF
  simp only [Formula.realize_inf, realize_srcF]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    funext d
    fin_cases d
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    have e : ∀ d, v (w d) = csV (mn A) (s d) (v ∘ u) := fun d => congrFun h d
    exact ⟨⟨⟨e 0, e 1⟩, e 2⟩, e 3⟩

theorem realize_lexF (u w : Fin 4 → α) :
    (lexF u w).Realize v ↔ lexKey (v ∘ u) < lexKey (v ∘ w) := by
  simp [lexF, lexKey, Prod.Lex.toLex_lt_toLex]

theorem realize_ok3F (u : Fin 4 → α) :
    (ok3F u).Realize v ↔ Ok3 (atmData 2 A) (v (u 0)) (v (u 1)) (v (u 2)) := by
  simp only [ok3F, Formula.realize_inf, realize_trG, realize_dstG, realize_writeG, Ok3, and_assoc]
  rfl

theorem realize_moveF (τ h h' : α) :
    (moveF τ h h').Realize v ↔ Move (atmData 2 A) (v τ) (v h) (v h') := by
  simp only [moveF, Formula.realize_sup, Formula.realize_inf, Formula.realize_not, realize_rightG,
    realize_succPosG, Move]
  rfl

theorem realize_noMoveF (τ h : α) :
    (noMoveF τ h).Realize v ↔ ¬∃ w, Move (atmData 2 A) (v τ) (v h) w := by
  unfold noMoveF
  rw [Formula.realize_iAlls]
  simp only [Formula.realize_not, realize_moveF, Sum.elim_inl, Sum.elim_inr, not_exists]
  exact ⟨fun H w => H fun _ => w, fun H f => H (f 0)⟩

theorem blk_iff (j : Fin 2) (x : A) :
    RelMap (atmBlk j) ![x] ↔ (atmData 2 A).Blk j x :=
  ⟨fun h => ⟨j.isLt, h⟩, fun ⟨_, h⟩ => h⟩

theorem realize_caseF (k : Kase) (m : Mode) (x : α) :
    (caseF k m x).Realize v ↔ caseRow (atmData 2 A) k m (v x) := by
  cases k <;> cases m <;> simp [caseF, caseRow, blk_iff] <;> first | rfl | exact (blk_iff 0 _) |
    exact (blk_iff 1 _)

theorem realize_svF (s : Sel3) (k : Kase) (p x z : α) :
    (svF s k p x z).Realize v ↔ svRow (atmData 2 A) (mn A) s k (v p) (v x) (v z) := by
  cases k <;> cases s <;> simp [svF, svRow, initF, initRow, isMin_iff] <;> rfl

theorem realize_propF (P : Prop) : (propF (α := α) P).Realize v ↔ P := by
  unfold propF
  split_ifs with h <;> simp [h]

theorem realize_rowF (gS : tmaOrd.Sentence) (a : AT) (u : Fin 4 → α) :
    (rowF gS a u).Realize v ↔ rowP (atmData 2 A) (mn A) (A ⊨ gS) a (v ∘ u) := by
  cases a <;> simp only [rowF, rowP, realize_caseF, realize_propF, realize_svF, realize_ok3F,
    realize_moveF, realize_noMoveF, Function.comp_apply, Formula.realize_top]
  · rename_i e; cases e <;> simp [realize_eqG]
  · rename_i f e; cases f <;> cases e <;> simp [realize_eqG, isMin_iff]
  · rename_i g b; cases g <;> cases b <;> simp [realize_srcG, realize_readG] <;> rfl
  · rename_i g; cases g <;> simp [realize_ok3F]
  · rename_i b; cases b <;> simp [realize_moveF, realize_noMoveF]
  · rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

theorem realize_nameRowF (b : BT) (u : Fin 4 → α) :
    (nameRowF b u).Realize v ↔ nameRow (atmData 2 A) b (v ∘ u) := by
  cases b with
  | var w => cases h : w.tri <;> simp [nameRowF, nameRow, h, realize_ok3F]
  | _ => simp [nameRowF, nameRow]

end Realize

end Proof
