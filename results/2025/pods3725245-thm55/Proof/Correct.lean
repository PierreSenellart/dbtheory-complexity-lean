import Proof.Lower
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# Correctness of the gadget construction

For a finite graph with adjacency `Adj` and marked set `Mk`, a vertex cover at most as
large as the marked set exists iff the database `GE` has resilience at most the number of
`GM`-marked nodes.
-/

namespace Proof

open Problem Spec Classical DescriptiveComplexity

variable {n : ℕ} {L : Set (List (Fin n))} (lg : Legs L)
variable {A : Type} (Ed : A → A → Prop)

theorem ncard_setOf_eq [Fintype A] (P : A → Prop) :
    {x | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]; congr; ext; simp

theorem GM_card [Fintype A] (Mk : A → Prop) :
    {u : Nd lg A | GM lg Ed Mk u}.ncard = (Finset.univ.filter Mk).card +
      4 * (Finset.univ.filter fun z : Fin 2 → A => Ed (z 0) (z 1)).card := by
  let f1 : A → Nd lg A := fun u => (.vtx (i0 lg), ![u, u])
  let f2 : Fin 4 × (Fin 2 → A) → Nd lg A := fun p => (.hd p.1, p.2)
  have hf1 : Function.Injective f1 := by
    intro u v h
    simp only [f1, Prod.mk.injEq] at h
    have := congrFun h.2 0
    simpa using this
  have hf2 : Function.Injective f2 := by
    rintro ⟨h, z⟩ ⟨h', z'⟩ hh
    simp only [f2, Prod.mk.injEq, Tag.hd.injEq] at hh
    rw [hh.1, hh.2]
  have hset : {u : Nd lg A | GM lg Ed Mk u} =
      ↑((Finset.univ.filter Mk).image f1 ∪
        (Finset.univ ×ˢ (Finset.univ.filter fun z : Fin 2 → A => Ed (z 0) (z 1))).image f2) := by
    ext ⟨t, z⟩
    simp only [GM, Set.mem_setOf_eq, Finset.coe_union, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Finset.coe_product, Finset.coe_univ, Set.mem_union,
      Set.mem_image, Set.mem_prod, Set.mem_univ, Prod.exists, f1, f2, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, hz, hMk⟩ | ⟨h, rfl, hEd⟩)
      · refine Or.inl ⟨z 0, hMk, rfl, ?_⟩
        funext j; fin_cases j <;> simp [hz]
      · exact Or.inr ⟨h, z, hEd, rfl, rfl⟩
    · rintro (⟨u, hMk, rfl, rfl⟩ | ⟨h, z', hEd, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, by simp, by simpa using hMk⟩
      · exact Or.inr ⟨h, rfl, hEd⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hf1,
    Finset.card_image_of_injective _ hf2, Finset.card_product]
  · simp
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨h, z⟩, -, hh⟩ := Finset.mem_image.mp hx'
    simp [f1, f2] at hh

/-- The reduction is correct on the generic level. -/
theorem gadget_correct (hL : Reduced L) [Fintype A] (Adj : A → A → Prop) (Mk : A → Prop) :
    CoverOn Adj Mk ↔
      ResAtMostIn L (GE lg fun x y => x ≠ y ∧ (Adj x y ∨ Adj y x))
        {u : Nd lg A | GM lg (fun x y => x ≠ y ∧ (Adj x y ∨ Adj y x)) Mk u}.ncard := by
  rw [GM_card]
  constructor
  · rintro ⟨C, hC, hcard⟩
    refine upper lg _ C hL ?_ _ ?_
    · rintro x y ⟨hxy, h | h⟩
      · exact hC x y hxy h
      · exact (hC y x (Ne.symm hxy) h).symm
    · rw [ncard_setOf_eq, ncard_setOf_eq] at hcard
      exact hcard
  · rintro ⟨C, -, hcard, hsat⟩
    obtain ⟨Cv, hcov, hcv⟩ := lower lg _ C _ hcard hsat
    refine ⟨Cv, fun x y hxy h => hcov x y ⟨hxy, Or.inl h⟩, ?_⟩
    rw [ncard_setOf_eq, ncard_setOf_eq]
    exact hcv

end Proof
