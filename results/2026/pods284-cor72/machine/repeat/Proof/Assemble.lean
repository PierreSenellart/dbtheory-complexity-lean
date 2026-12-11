import Proof.Cover

/-!
# `#SAT` from Shapley values

`(#SAT φ : ℚ) = ∑_{r ≤ N} κ_r (Shapley(D'_r) - Shapley(D_r)) + [φ = []]`
(`modelCount_eq_sum`), where `D_r` is the database built from `φ` with `r` blocking facts and
`D'_r` its shift (`shiftInst`). The value `count` determines the Shapley value through
`decodeRat` (`decodeRat_count`).
-/

namespace Problem

open Finset Cslib.Logic.PL

/-- The shifted instance. -/
def shiftInst (P : Param) (I : Instance) : Instance :=
  ⟨I.endo.map P.shiftFact, I.exo.map P.shiftFact, P.shiftFact I.fact⟩

/-- The Shapley value of an instance. -/
def shapleyOf (P : Param) (I : Instance) : ℚ :=
  P.shapley I.endo.toFinset I.exo.toFinset I.fact

theorem shiftFact_rel (P : Param) (F : Fact) : (P.shiftFact F).rel = F.rel := rfl

theorem shiftFact_length (P : Param) (F : Fact) :
    (P.shiftFact F).args.length = F.args.length := by
  simp [Param.shiftFact, shiftArgs]

theorem shiftInst_valid (P : Param) {I : Instance} (hI : I.Valid P) : (shiftInst P I).Valid P := by
  obtain ⟨h1, h2, h3⟩ := hI
  refine ⟨fun F hF => ?_, fun F hF hF' => ?_, List.mem_map_of_mem h3⟩
  · simp only [shiftInst, List.mem_append, List.mem_map, List.mem_singleton] at hF
    have key : ∀ G ∈ I.endo ++ I.exo ++ [I.fact], (P.shiftFact G).Over P.schema := by
      intro G hG
      have := h1 G hG
      simpa [Fact.Over, shiftFact_rel, shiftFact_length] using this
    rcases hF with (⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩) | rfl
    · exact key G (by simp [hG])
    · exact key G (by simp [hG])
    · exact key _ (by simp)
  · simp only [shiftInst, List.mem_map] at hF hF'
    obtain ⟨G, hG, rfl⟩ := hF
    obtain ⟨G', hG', he⟩ := hF'
    rw [P.shiftFact_injective he] at hG'
    exact h2 G hG hG'

theorem shapleyOf_shift_sub (P : Param) (I : Instance) :
    shapleyOf P (shiftInst P I) - shapleyOf P I =
      P.boolShapley I.endo.toFinset I.exo.toFinset I.fact := by
  have hm : ∀ l : List Fact, (l.map P.shiftFact).toFinset = l.toFinset.image P.shiftFact := by
    intro l; ext; simp
  simp only [shapleyOf, shiftInst, hm]
  exact P.shapley_shift_sub _ _ _

/-- The queried instances: the database with `r` blocking facts, shifted when `s` holds. -/
def qInst {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) (r : ℕ) (s : Bool) : Instance :=
  if s then shiftInst P ((cnfInput φ r).inst pt) else (cnfInput φ r).inst pt

theorem qInst_valid {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) (r : ℕ) (s : Bool) :
    (qInst pt φ r s).Valid P := by
  unfold qInst
  split_ifs
  · exact shiftInst_valid P (cnfInput_valid pt φ r)
  · exact cnfInput_valid pt φ r

/-- **`#SAT` as a combination of Shapley values.** -/
theorem modelCount_eq_sum {P : Param} (pt : Pattern P.query) (φ : CNF ℕ) :
    (φ.modelCount : ℚ) =
      ∑ r ∈ range ((baseSet pt φ).card + 1), kappa (baseSet pt φ).card r *
          (shapleyOf P (qInst pt φ r true) - shapleyOf P (qInst pt φ r false)) +
        if φ = [] then 1 else 0 := by
  classical
  have h := sum_kappa_boolShapley pt φ
  rw [sum_piv'_eq, sum_nonempty_covers] at h
  simp only [qInst, if_true, Bool.false_eq_true, if_false, shapleyOf_shift_sub]
  rw [h]
  ring

/-! ### Decoding the count -/

/-- Inverse of `encodeInt`. -/
def decodeInt (a : ℕ) : ℤ := if a % 2 = 0 then ((a / 2 : ℕ) : ℤ) else -(((a + 1) / 2 : ℕ) : ℤ)

theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  unfold encodeInt decodeInt
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · omega

/-- Inverse of `encodeRat`. -/
def decodeRat (n : ℕ) : ℚ := (decodeInt n.unpair.1 : ℚ) / (n.unpair.2 : ℚ)

theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := by
  simp only [decodeRat, encodeRat, Nat.unpair_pair, decodeInt_encodeInt]
  exact Rat.num_div_den q

theorem decodeRat_count {P : Param} {I : Instance} (hI : I.Valid P) :
    decodeRat (count P I) = shapleyOf P I := by
  simp only [count, if_pos hI, decodeRat_encodeRat, shapleyOf]

end Problem
