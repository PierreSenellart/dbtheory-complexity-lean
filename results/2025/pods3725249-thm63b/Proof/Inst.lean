import Proof.Acyclic
import Spec

set_option linter.unusedSectionVars false

namespace ProofHam
open Problem

section Rank

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The order isomorphism of a finite linear order with `Fin`. -/
noncomputable def eA (A : Type) [LinearOrder A] [Fintype A] : Fin (Fintype.card A) ≃o A :=
  Fintype.orderIsoFinOfCardEq A rfl

/-- The rank of an element. -/
noncomputable def rk (a : A) : ℕ := ((eA A).symm a).1

theorem rk_lt (a : A) : rk a < Fintype.card A := ((eA A).symm a).2

theorem rk_eq_rk {a b : A} : rk a = rk b ↔ a = b := by
  rw [rk, rk, ← Fin.ext_iff, (eA A).symm.injective.eq_iff]

theorem rk_lt_rk {a b : A} : rk a < rk b ↔ a < b := by
  rw [rk, rk, ← Fin.lt_def, (eA A).symm.lt_iff_lt]

theorem rk_le_rk {a b : A} : rk a ≤ rk b ↔ a ≤ b := by
  rw [rk, rk, ← Fin.le_iff_val_le_val, (eA A).symm.le_iff_le]

theorem exists_rk {i : ℕ} (hi : i < Fintype.card A) : ∃ a : A, rk a = i :=
  ⟨eA A ⟨i, hi⟩, by simp [rk]⟩

theorem rk_eq_zero {a : A} : (∀ b, a ≤ b) ↔ rk a = 0 := by
  constructor
  · intro h
    have hpos : 0 < Fintype.card A := lt_of_le_of_lt (Nat.zero_le _) (rk_lt a)
    obtain ⟨b, hb⟩ := exists_rk hpos
    have := rk_le_rk.2 (h b)
    omega
  · intro h b
    rw [← rk_le_rk, h]
    exact Nat.zero_le _

theorem rk_succ {a b : A} : (a < b ∧ ∀ z, ¬(a < z ∧ z < b)) ↔ rk b = rk a + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := rk_lt_rk.2 h1
    by_contra hne
    obtain ⟨z, hz⟩ := exists_rk (A := A) (i := rk a + 1) (by have := rk_lt b; omega)
    exact h2 z ⟨rk_lt_rk.1 (by omega), rk_lt_rk.1 (by omega)⟩
  · intro h
    refine ⟨rk_lt_rk.1 (by omega), fun z ⟨h1, h2⟩ => ?_⟩
    have := rk_lt_rk.2 h1
    have := rk_lt_rk.2 h2
    omega

theorem rk_succ' {a b : A} : (a < b ∧ ∀ z, a < z → b ≤ z) ↔ rk b = rk a + 1 := by
  rw [← rk_succ]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  constructor
  · intro h ⟨h1, h2⟩; exact absurd (h h1) (not_le.2 h2)
  · intro h h1; exact le_of_not_gt fun h2 => h ⟨h1, h2⟩

end Rank

section Inst

open DescriptiveComplexity FirstOrder Language

variable (A : Type) [Language.digraph.Structure A] [LinearOrder A] [Fintype A]

/-- The constant of a vertex. -/
noncomputable def cst (a : A) : ℕ := 2 ^ (rk a + 1)

theorem cst_injective : Function.Injective (cst A) := by
  intro a b h
  have := Nat.pow_right_injective (le_refl 2) h
  exact rk_eq_rk.1 (by omega)

open Classical in
/-- The instance of `eval-#^fms_ACQ` built from a digraph. -/
noncomputable def inst : Instance :=
  ⟨qry (Fintype.card A), Fintype.card A, dbOf (cst A) fun a b => DGArc a b⟩

open Classical in
theorem count_inst [Nonempty A] : Problem.count (inst A) = SharpDirHamCircuit A := by
  have hn : 0 < Fintype.card A := Fintype.card_pos
  unfold Problem.count
  have h1 : IsAcyclic (inst A).query := isAcyclic_qry hn
  have h2 : OverCommonSchema (inst A).query (inst A).db := overCommonSchema_qry _ _ _
  simp only [h1, h2, and_self, ite_true]
  refine (count_eq (cst_injective A) _).trans ?_
  show _ = Nat.card {N : A → A → Prop // DirCircuit A N}
  exact Nat.card_congr (Equiv.subtypeEquivRight fun N =>
    (and_iff_right (Finite.of_fintype A)).symm)

end Inst

end ProofHam
