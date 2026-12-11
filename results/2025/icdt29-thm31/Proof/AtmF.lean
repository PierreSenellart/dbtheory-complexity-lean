import Proof.Tmpl
import DescriptiveComplexity.Exponential.GameInterp

/-!
# First-order conditions on alternating machines
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity

abbrev LT2 : FirstOrder.Language.{0, 0} := Language.turingAlt 2
abbrev LT2O : FirstOrder.Language.{0, 0} := LT2.sum Language.order

abbrev inl1 (r : LT2.Relations 1) : LT2O.Relations 1 := Sum.inl r
abbrev inl2 (r : LT2.Relations 2) : LT2O.Relations 2 := Sum.inl r

section Builders

variable {α : Type}

noncomputable def tR1 (r : LT2.Relations 1) (x : α) : LT2O.Formula α :=
  Relations.formula₁ (inl1 r) (Term.var x)
noncomputable def tR2 (r : LT2.Relations 2) (x y : α) : LT2O.Formula α :=
  Relations.formula₂ (inl2 r) (Term.var x) (Term.var y)
noncomputable def tEq (x y : α) : LT2O.Formula α := Term.equal (Term.var x) (Term.var y)

variable {A : Type} [LT2.Structure A] [LinearOrder A] (v : α → A)

@[simp, fo_rw] theorem realize_tR1 (r : LT2.Relations 1) (x : α) :
    (tR1 r x).Realize v ↔ RelMap r ![v x] := by
  unfold tR1; rw [Formula.realize_rel₁]; rfl
@[simp, fo_rw] theorem realize_tR2 (r : LT2.Relations 2) (x y : α) :
    (tR2 r x y).Realize v ↔ RelMap r ![v x, v y] := by
  unfold tR2; rw [Formula.realize_rel₂]; rfl
@[simp, fo_rw] theorem realize_tEq (x y : α) : (tEq x y).Realize v ↔ v x = v y := by
  unfold tEq; rw [Formula.realize_equal]; rfl

end Builders

section Conds

variable {α : Type}

noncomputable def succPosF (h h' : α) : LT2O.Formula α :=
  fo%[h, h'] (tR1 atmPosn)⟨h⟩ ∧ (tR1 atmPosn)⟨h'⟩ ∧ (tR2 atmLe)⟨h, h'⟩ ∧ ¬ tEq⟨h, h'⟩ ∧
    ∀ r, (tR1 atmPosn)⟨r⟩ → (tR2 atmLe)⟨h, r⟩ → (tR2 atmLe)⟨r, h'⟩ → tEq⟨r, h⟩ ∨ tEq⟨r, h'⟩

noncomputable def succF (q h a q' h' a' : α) : LT2O.Formula α :=
  fo%[q, h, a, q', h', a'] ∃ τ, (tR1 atmTr)⟨τ⟩ ∧ (tR2 atmSrc)⟨τ, q⟩ ∧ (tR2 atmRead)⟨τ, a⟩ ∧
    (tR2 atmDst)⟨τ, q'⟩ ∧ (tR2 atmWrite)⟨τ, a'⟩ ∧
    (((tR1 atmRight)⟨τ⟩ ∧ succPosF⟨h, h'⟩) ∨ (¬ (tR1 atmRight)⟨τ⟩ ∧ succPosF⟨h', h⟩))

noncomputable def blk1F (q : α) : LT2O.Formula α := tR1 (atmBlk (k := 2) 1) q
noncomputable def blk0F (q : α) : LT2O.Formula α := tR1 (atmBlk (k := 2) 0) q

noncomputable def univF (q h a : α) : LT2O.Formula α :=
  fo%[q, h, a] blk1F⟨q⟩ ∧ ∃ q' h' a', succF⟨q, h, a, q', h', a'⟩

noncomputable def minPosF (x : α) : LT2O.Formula α :=
  fo%[x] (tR1 atmPosn)⟨x⟩ ∧ ∀ p, (tR1 atmPosn)⟨p⟩ → (tR2 atmLe)⟨x, p⟩

noncomputable def initF (p a : α) : LT2O.Formula α :=
  fo%[p, a] (tR2 atmInp)⟨p, a⟩ ∨ ((∀ b, ¬ (tR2 atmInp)⟨p, b⟩) ∧ (tR1 atmBlank)⟨a⟩)

noncomputable def wfF : LT2O.Formula α :=
  fo% ((∀ a, (tR2 atmLe)⟨a, a⟩) ∧ (∀ a b c, (tR2 atmLe)⟨a, b⟩ → (tR2 atmLe)⟨b, c⟩ → (tR2 atmLe)⟨a, c⟩) ∧
    (∀ a b, (tR2 atmLe)⟨a, b⟩ → (tR2 atmLe)⟨b, a⟩ → tEq⟨a, b⟩) ∧
    (∀ a b, (tR2 atmLe)⟨a, b⟩ ∨ (tR2 atmLe)⟨b, a⟩)) ∧
    (∃ p, (tR1 atmPosn)⟨p⟩) ∧
    (∀ p a b, (tR2 atmInp)⟨p, a⟩ → (tR2 atmInp)⟨p, b⟩ → tEq⟨a, b⟩) ∧
    (∃ b, (tR1 atmBlank)⟨b⟩) ∧
    (∀ a b, (tR1 atmBlank)⟨a⟩ → (tR1 atmBlank)⟨b⟩ → tEq⟨a, b⟩)

noncomputable def splitF : LT2O.Formula α :=
  fo% ∀ q, (blk0F⟨q⟩ ∧ ¬ blk1F⟨q⟩) ∨ (blk1F⟨q⟩ ∧ ¬ blk0F⟨q⟩)

noncomputable def startF (q : α) : LT2O.Formula α :=
  fo%[q] (tR1 atmStart)⟨q⟩ ∧ !wfF ∧ !splitF

end Conds

section Sem

variable {A : Type} [LT2.Structure A] [LinearOrder A]

local notation "M" => atmData 2 A

theorem realize_succPosF {α : Type} (v : α → A) (h h' : α) :
    (succPosF h h').Realize v ↔ SuccPos (M).Le (M).Posn (v h) (v h') := by
  unfold succPosF SuccPos
  fo_simp
  rfl

theorem realize_succF {α : Type} (v : α → A) (q h a q' h' a' : α) :
    (succF q h a q' h' a').Realize v ↔ ∃ τ, (M).Tr τ ∧ (M).Src τ (v q) ∧ (M).Read τ (v a) ∧
      (M).Dst τ (v q') ∧ (M).Write τ (v a') ∧
      (((M).Right τ ∧ SuccPos (M).Le (M).Posn (v h) (v h')) ∨
        (¬ (M).Right τ ∧ SuccPos (M).Le (M).Posn (v h') (v h))) := by
  unfold succF
  fo_simp
  simp only [realize_succPosF]
  rfl

theorem blk_iff (j : ℕ) (q : A) : (M).Blk j q ↔ (j = 0 ∧ RelMap (atmBlk (k := 2) 0) ![q]) ∨
    (j = 1 ∧ RelMap (atmBlk (k := 2) 1) ![q]) := by
  show (∃ h : j < 2, RelMap (atmBlk (k := 2) ⟨j, h⟩) ![q]) ↔ _
  constructor
  · rintro ⟨h, hr⟩
    interval_cases j
    · exact Or.inl ⟨rfl, hr⟩
    · exact Or.inr ⟨rfl, hr⟩
  · rintro (⟨rfl, hr⟩ | ⟨rfl, hr⟩)
    · exact ⟨by norm_num, hr⟩
    · exact ⟨by norm_num, hr⟩

theorem isUniv_iff (q : A) : (M).IsUniv true q ↔ RelMap (atmBlk (k := 2) 1) ![q] := by
  unfold ATMData.IsUniv
  constructor
  · rintro ⟨j, hj, hp⟩
    rcases (blk_iff j q).mp hj with ⟨rfl, -⟩ | ⟨rfl, h⟩
    · simp [blockPol] at hp
    · exact h
  · intro h
    exact ⟨1, (blk_iff 1 q).mpr (Or.inr ⟨rfl, h⟩), by simp [blockPol]⟩

theorem realize_wfF {α : Type} (v : α → A) :
    (wfF (α := α)).Realize v ↔ (M).toTMData.WellFormed := by
  unfold wfF TMData.WellFormed IsLinOrd
  fo_simp
  rfl

theorem realize_splitF {α : Type} (v : α → A) :
    (splitF (α := α)).Realize v ↔ (M).BlocksSplit := by
  unfold splitF ATMData.BlocksSplit
  fo_simp
  simp only [blk0F, blk1F, realize_tR1]
  constructor
  · intro h q
    rcases h q with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · refine ⟨0, by norm_num, (blk_iff 0 q).mpr (Or.inl ⟨rfl, h0⟩), fun j' hj' => ?_⟩
      rcases (blk_iff j' q).mp hj' with ⟨rfl, -⟩ | ⟨rfl, h⟩
      · rfl
      · exact absurd h h1
    · refine ⟨1, by norm_num, (blk_iff 1 q).mpr (Or.inr ⟨rfl, h1⟩), fun j' hj' => ?_⟩
      rcases (blk_iff j' q).mp hj' with ⟨rfl, h⟩ | ⟨rfl, -⟩
      · exact absurd h h0
      · rfl
  · intro h q
    obtain ⟨j, hj, hb, huniq⟩ := h q
    rcases (blk_iff j q).mp hb with ⟨rfl, h0⟩ | ⟨rfl, h1⟩
    · left
      refine ⟨h0, fun h1 => ?_⟩
      have := huniq 1 ((blk_iff 1 q).mpr (Or.inr ⟨rfl, h1⟩))
      omega
    · right
      refine ⟨h1, fun h0 => ?_⟩
      have := huniq 0 ((blk_iff 0 q).mpr (Or.inl ⟨rfl, h0⟩))
      omega

end Sem

end FCD
