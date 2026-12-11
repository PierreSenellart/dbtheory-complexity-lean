import Proof.FOInterp

/-!
# Ranks of the bit positions, and the naming

The bit positions are strictly totally ordered by `lt` (through the key `bkey`), so their
ranks are injective; the naming `N₀` gives to a valid name `2 ^ rank` of its bit position and
large distinct numbers to the other pairs, and is injective.
-/

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure ATMSpace

set_option linter.unusedSectionVars false

section Rank

variable {A : Type} [(Language.turingAlt 2).Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable (gS : tmaOrd.Sentence)

instance : Finite (B A gS) := (interp gS).mapRel_finite A

/-- The key of a bit position. -/
noncomputable def bkey (x : OT × (Fin 4 → A)) : ℕ ×ₗ (A ×ₗ (A ×ₗ (A ×ₗ A))) :=
  match x.1 with
  | .bp b => toLex (code b, lexKey x.2)
  | _ => toLex (0, lexKey x.2)

theorem bitPos_tag {x : B A gS} (h : Spec.BitPos x) : ∃ b, x.1.1 = .bp b := by
  rw [bitPos_iff] at h
  obtain ⟨⟨t, c⟩, _⟩ := x
  cases t <;> simp [BitPosS] at h ⊢

theorem lt_bp_iff {x y : B A gS} (hx : Spec.BitPos x) (hy : Spec.BitPos y) :
    Spec.Lt x y ↔ bkey x.1 < bkey y.1 := by
  obtain ⟨b, hb⟩ := bitPos_tag gS hx
  obtain ⟨b', hb'⟩ := bitPos_tag gS hy
  rw [lt_iff]
  obtain ⟨⟨t, c⟩, _⟩ := x
  obtain ⟨⟨t', c'⟩, _⟩ := y
  simp only at hb hb'
  subst hb hb'
  simp only [LtS, bkey, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨code_inj h, h'⟩

theorem bkey_inj {x y : B A gS} (hx : Spec.BitPos x) (hy : Spec.BitPos y)
    (h : bkey x.1 = bkey y.1) : x = y := by
  obtain ⟨b, hb⟩ := bitPos_tag gS hx
  obtain ⟨b', hb'⟩ := bitPos_tag gS hy
  obtain ⟨⟨t, c⟩, _⟩ := x
  obtain ⟨⟨t', c'⟩, _⟩ := y
  simp only at hb hb'
  subst hb hb'
  simp only [bkey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have := code_inj h1
  subst this
  have := lexKey_inj h2
  subst this
  rfl

theorem bitRank_lt {x y : B A gS} (hx : Spec.BitPos x) (hy : Spec.BitPos y)
    (h : Spec.Lt x y) : Spec.BitRank x < Spec.BitRank y := by
  classical
  have := Fintype.ofFinite (B A gS)
  unfold Spec.BitRank
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx, h⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro _ h'
      rw [lt_bp_iff gS hx hx] at h'
      exact lt_irrefl _ h'
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [lt_bp_iff gS hz.1 hy]
    rw [lt_bp_iff gS hz.1 hx] at hz
    rw [lt_bp_iff gS hx hy] at h
    exact hz.2.trans h

theorem bitRank_inj {x y : B A gS} (hx : Spec.BitPos x) (hy : Spec.BitPos y)
    (h : Spec.BitRank x = Spec.BitRank y) : x = y := by
  rcases lt_trichotomy (bkey x.1) (bkey y.1) with h' | h' | h'
  · exact absurd h (bitRank_lt gS hx hy ((lt_bp_iff gS hx hy).mpr h')).ne
  · exact bkey_inj gS hx hy h'
  · exact absurd h (bitRank_lt gS hy hx ((lt_bp_iff gS hy hx).mpr h')).ne'

theorem bitRank_le (x : B A gS) : Spec.BitRank x ≤ Nat.card (B A gS) := by
  unfold Spec.BitRank
  exact Finite.card_subtype_le _

/-- An injective code of pairs. -/
noncomputable def pcode (p : BT × (Fin 4 → A)) : ℕ := (Fintype.equivFin _ p : ℕ)

theorem pcode_inj {p q : BT × (Fin 4 → A)} (h : pcode p = pcode q) : p = q :=
  (Fintype.equivFin _).injective (Fin.ext h)

/-- The bit position of a valid name. -/
def bpEl (b : BT) (c : Fin 4 → A) (h : ValidName (Mc A) (mn A) b c) : B A gS :=
  mkB gS (.bp b) c h

/-- The naming. -/
noncomputable def N0 (b : BT) (c : Fin 4 → A) : ℕ := by
  classical
  exact if h : ValidName (Mc A) (mn A) b c then 2 ^ Spec.BitRank (bpEl gS b c h)
    else 2 ^ (Nat.card (B A gS) + 1 + pcode (b, c))

theorem N0_valid {b : BT} {c : Fin 4 → A} (h : ValidName (Mc A) (mn A) b c) :
    N0 gS b c = 2 ^ Spec.BitRank (bpEl gS b c h) := by
  unfold N0; rw [dif_pos h]

theorem bitPos_bpEl (b : BT) (c : Fin 4 → A) (h : ValidName (Mc A) (mn A) b c) :
    Spec.BitPos (bpEl gS b c h) := by
  rw [bitPos_iff]; trivial

theorem N0_inj : ∀ b c b' c', N0 gS (A := A) b c = N0 gS b' c' → b = b' ∧ c = c' := by
  classical
  intro b c b' c' h
  have hpow : ∀ {m n : ℕ}, 2 ^ m = 2 ^ n → m = n := fun e =>
    Nat.pow_right_injective (le_refl 2) e
  unfold N0 at h
  by_cases hv : ValidName (Mc A) (mn A) b c <;> by_cases hv' : ValidName (Mc A) (mn A) b' c' <;>
    simp only [hv, hv', dif_pos, dif_neg, not_false_eq_true] at h
  · have e := bitRank_inj gS (bitPos_bpEl gS b c hv) (bitPos_bpEl gS b' c' hv') (hpow h)
    have e' := congrArg (fun z : B A gS => z.1) e
    simp only [bpEl, mkB, Prod.mk.injEq, OT.bp.injEq] at e'
    exact e'
  · have := hpow h
    have := bitRank_le gS (bpEl gS b c hv)
    omega
  · have := hpow h
    have := bitRank_le gS (bpEl gS b' c' hv')
    omega
  · have e := pcode_inj (by have := hpow h; omega : pcode (b, c) = pcode (b', c'))
    simp only [Prod.mk.injEq] at e
    exact e

/-- A one-hot name. -/
theorem numVal_onehot {x b0 : B A gS} (hb0 : Spec.BitPos b0)
    (hbit : ∀ b, Spec.BitPos b → (Spec.Bit x b ↔ b = b0)) :
    Spec.NumVal x (2 ^ Spec.BitRank b0) := by
  intro k
  rw [Nat.testBit_two_pow]
  constructor
  · intro h
    simp only [decide_eq_true_eq] at h
    exact ⟨b0, hb0, (hbit b0 hb0).mpr rfl, h⟩
  · rintro ⟨b, hb, hbx, rfl⟩
    rw [(hbit b hb).mp hbx]
    simp

end Rank

end Proof
