import Proof.Dist

/-!
# The vertex-cover side of the correctness argument

`Cond Z` says that, for the point `zOf Z`, every positive vector is at most as
far as every negative one. With `C` the complement of `Z` (the vertices whose
component is `0`), this is the paper's property (2): `C` is a vertex cover, and
`|C| ≤ q`, or `|C| = q + 1` and every edge has both endpoints in `C`.
-/

namespace VCRed

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Finite A]

omit [Finite A] in
theorem ncard_eq_sum [Fintype A] (P : A → Prop) [DecidablePred P] :
    {x | P x}.ncard = ∑ x, if P x then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]

open Classical in
/-- Toggling the two endpoints of an edge in `Z`. -/
theorem ncard_toggle (Z : A → Prop) {u v : A} (huv : u ≠ v) :
    {x | ¬(Z x ↔ (x = u ∨ x = v))}.ncard +
        2 * ((if Z u then 1 else 0) + (if Z v then 1 else 0)) =
      {x | Z x}.ncard + 2 := by
  have := Fintype.ofFinite A
  rw [ncard_eq_sum, ncard_eq_sum]
  have key : ∀ x, ((if ¬(Z x ↔ (x = u ∨ x = v)) then 1 else 0) +
      2 * (if x = u then (if Z u then 1 else 0) else 0) +
      2 * (if x = v then (if Z v then 1 else 0) else 0) : ℕ) =
      (if Z x then 1 else 0) + (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
    intro x
    by_cases hu : x = u
    · subst hu
      by_cases hz : Z x <;> simp [hz, huv]
    · by_cases hv : x = v
      · subst hv
        by_cases hz : Z x <;> simp [hz, hu]
      · by_cases hz : Z x <;> simp [hz, hu, hv]
  have hsum := Finset.sum_congr rfl (fun x (_ : x ∈ Finset.univ) => key x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hsum
  omega

variable [Language.markedGraph.Structure A]

/-- For the point `zOf Z`, positives are no farther than negatives (given the
distances computed in `Proof.Dist`). -/
def Cond (Z : A → Prop) : Prop :=
  ∀ u v, u ≠ v → MGAdj u v →
    {x | Z x}.ncard ≤ {x | ¬(Z x ↔ (x = u ∨ x = v))}.ncard ∧
      {x | ¬Z x}.ncard + Nat.card A ≤ {x | ¬(Z x ↔ (x = u ∨ x = v))}.ncard + 2 * qq A

open Classical in
theorem cond_edge_iff (Z : A → Prop) {u v : A} (huv : u ≠ v) :
    ({x | Z x}.ncard ≤ {x | ¬(Z x ↔ (x = u ∨ x = v))}.ncard ∧
      {x | ¬Z x}.ncard + Nat.card A ≤ {x | ¬(Z x ↔ (x = u ∨ x = v))}.ncard + 2 * qq A) ↔
    ¬(Z u ∧ Z v) ∧
      {x | ¬Z x}.ncard + (if Z u then 1 else 0) + (if Z v then 1 else 0) ≤ qq A + 1 := by
  have ht := ncard_toggle Z huv
  have hn : {x | Z x}.ncard + {x | ¬Z x}.ncard = Nat.card A := by
    have := Set.ncard_add_ncard_compl {x | Z x}
    rwa [Set.compl_ofPred] at this
  by_cases hu : Z u <;> by_cases hv : Z v <;> simp only [hu, hv, ite_true, ite_false] at ht ⊢ <;>
    simp <;> omega

theorem exists_cond_iff (hE : ∃ u v : A, u ≠ v ∧ MGAdj u v) :
    (∃ Z : A → Prop, Cond Z) ↔ CoverOn (MGAdj (A := A)) (MGMarked (A := A)) := by
  constructor
  · rintro ⟨Z, hZ⟩
    have hZ' := fun u v huv hadj => (cond_edge_iff Z huv).mp (hZ u v huv hadj)
    have hcov : ∀ x y, x ≠ y → MGAdj x y → ¬Z x ∨ ¬Z y := fun x y hxy hadj => by
      have := (hZ' x y hxy hadj).1
      tauto
    by_cases hc : {x | ¬Z x}.ncard ≤ qq A
    · exact ⟨fun x => ¬Z x, hcov, hc⟩
    · obtain ⟨u0, v0, huv0, hadj0⟩ := hE
      have h0 := (hZ' u0 v0 huv0 hadj0).2
      have hceq : {x | ¬Z x}.ncard = qq A + 1 := by
        split_ifs at h0 <;> omega
      have hboth : ∀ x y, x ≠ y → MGAdj x y → ¬Z x ∧ ¬Z y := fun x y hxy hadj => by
        have := (hZ' x y hxy hadj).2
        constructor
        · intro hx
          simp only [hx, ite_true] at this
          omega
        · intro hy
          simp only [hy, ite_true] at this
          omega
      obtain ⟨x0, hx0⟩ : {x | ¬Z x}.Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      refine ⟨fun x => ¬Z x ∧ x ≠ x0, fun x y hxy hadj => ?_, ?_⟩
      · obtain ⟨hx, hy⟩ := hboth x y hxy hadj
        by_cases hx' : x = x0
        · subst hx'
          exact Or.inr ⟨hy, fun h => hxy h.symm⟩
        · exact Or.inl ⟨hx, hx'⟩
      · have : {x | ¬Z x ∧ x ≠ x0} = {x | ¬Z x} \ {x0} := by
          ext x
          simp
        rw [this, Set.ncard_sdiff_singleton_of_mem hx0]
        simp only [qq] at hceq
        omega
  · rintro ⟨C, hcov, hc⟩
    refine ⟨fun x => ¬C x, fun u v huv hadj => (cond_edge_iff _ huv).mpr ?_⟩
    have h := hcov u v huv hadj
    simp only [not_not]
    refine ⟨by tauto, ?_⟩
    have : {x | ¬¬C x}.ncard = {x | C x}.ncard := by simp
    simp only [qq] at *
    rcases h with h | h <;> simp only [h, not_true, ite_false] <;> split_ifs <;> simp_all <;>
      omega

end VCRed
