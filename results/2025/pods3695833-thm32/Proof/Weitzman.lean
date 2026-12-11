import Spec

/-!
# Bounds on the Weitzman diversity when all distances lie in `{4, 5}`

If any two distinct elements are at distance at least `4` and every distance is at most `5`,
then `δ_W(T) = 4 (|T| - 1) + (α - 1)`, where `α` is the largest size of a subset of `T`
whose elements are pairwise at distance `5`. This is the counting argument of the proofs of
Theorems 3.1 and 3.2 of the paper (Appendix A): we prove the two inequalities separately,
in the additive form `4 |T| + |I| ≤ δ_W(T) + 5` (for every such subset `I`) and
`δ_W(T) + 5 ≤ 4 |T| + |I|` (for some such subset `I`).
-/

namespace Proof

open Spec

variable {α : Type*} [DecidableEq α]

set_option linter.deprecated false
set_option linter.unusedSectionVars false

theorem le_distTo (d : α → α → ℕ) (a : α) (T : Finset α) (hT : T.Nonempty) (k : ℕ)
    (h : ∀ b ∈ T, k ≤ d a b) : k ≤ distTo d a T := by
  unfold distTo
  rw [dif_pos hT]
  exact (Finset.le_inf'_iff hT _).mpr h

theorem distTo_le (d : α → α → ℕ) (a : α) (T : Finset α) {b : α} (hb : b ∈ T) :
    distTo d a T ≤ d a b := by
  unfold distTo
  rw [dif_pos ⟨b, hb⟩]
  exact Finset.inf'_le _ hb

theorem weitzmanOn_ge_step (d : α → α → ℕ) (T : Finset α) (hT : 2 ≤ T.card) {a : α}
    (ha : a ∈ T) :
    weitzmanOn d (T.erase a) + distTo d a (T.erase a) ≤ weitzmanOn d T := by
  rw [weitzmanOn_eq d T, if_neg (by omega)]
  exact Finset.le_sup (f := fun a => weitzmanOn d (T.erase a) + distTo d a (T.erase a)) ha

theorem weitzmanOn_exists_step (d : α → α → ℕ) (T : Finset α) (hT : 2 ≤ T.card) :
    ∃ a ∈ T, weitzmanOn d T = weitzmanOn d (T.erase a) + distTo d a (T.erase a) := by
  rw [weitzmanOn_eq d T, if_neg (by omega)]
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup T hne
    (fun a => weitzmanOn d (T.erase a) + distTo d a (T.erase a))
  exact ⟨a, ha, h⟩

/-- Lower bound: enumerate first a set `I` of elements pairwise at distance `≥ 5`, then the
other elements, each at distance `≥ 4` from all the others. -/
theorem weitzmanOn_lower (d : α → α → ℕ) :
    ∀ (T I : Finset α), (∀ a ∈ T, ∀ b ∈ T, a ≠ b → 4 ≤ d a b) → I ⊆ T → I.Nonempty →
      (∀ a ∈ I, ∀ b ∈ I, a ≠ b → 5 ≤ d a b) →
      4 * T.card + I.card ≤ weitzmanOn d T + 5 := by
  intro T
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  intro I h4 hIT hIne h5
  have h4' : ∀ a ∈ T, ∀ b ∈ T.erase a, ∀ c ∈ T.erase a, b ≠ c → 4 ≤ d b c :=
    fun a _ b hb c hc => h4 b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc)
  by_cases hn : n ≤ 1
  · have hI1 : I.card ≤ T.card := Finset.card_le_card hIT
    have := hIne.card_pos
    omega
  · have hT2 : 2 ≤ T.card := by omega
    by_cases hex : ∃ a ∈ T, a ∉ I
    · obtain ⟨a, haT, haI⟩ := hex
      have hsub : I ⊆ T.erase a := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => haI (h ▸ hx), hIT hx⟩
      have hlt : (T.erase a).card < n := h ▸ Finset.card_erase_lt_of_mem haT
      have ih' := ih _ hlt (T.erase a) rfl I (h4' a haT) hsub hIne h5
      have hstep := weitzmanOn_ge_step d T hT2 haT
      have hne : (T.erase a).Nonempty := hIne.mono hsub
      have hd : 4 ≤ distTo d a (T.erase a) :=
        le_distTo d a _ hne 4 fun b hb =>
          h4 a haT b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
      rw [Finset.card_erase_of_mem haT] at ih'
      omega
    · push Not at hex
      have hTI : T = I := Finset.Subset.antisymm hex hIT
      subst hTI
      obtain ⟨a, haT⟩ := hIne
      have hlt : (T.erase a).card < n := h ▸ Finset.card_erase_lt_of_mem haT
      have hne : (T.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem haT]; omega
      have ih' := ih _ hlt (T.erase a) rfl (T.erase a) (h4' a haT) (Finset.Subset.refl _) hne
        fun x hx y hy hxy => h5 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have hstep := weitzmanOn_ge_step d T hT2 haT
      have hd : 5 ≤ distTo d a (T.erase a) :=
        le_distTo d a _ hne 5 fun b hb =>
          h5 a haT b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
      rw [Finset.card_erase_of_mem haT] at ih'
      omega

/-- Upper bound: along an enumeration realizing `δ_W(T)`, the elements at distance `5` from
all the elements before them form a set of elements pairwise at distance `5`; every other
element contributes at most `4`. -/
theorem weitzmanOn_upper (d : α → α → ℕ) (hsymm : ∀ a b, d a b = d b a)
    (h5 : ∀ a b, d a b ≤ 5) :
    ∀ (T : Finset α), T.Nonempty → ∃ I ⊆ T, I.Nonempty ∧
      (∀ a ∈ I, ∀ b ∈ I, a ≠ b → 5 ≤ d a b) ∧ weitzmanOn d T + 5 ≤ 4 * T.card + I.card := by
  intro T
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
  intro hTne
  by_cases hn : n ≤ 1
  · refine ⟨T, Finset.Subset.refl _, hTne, ?_, ?_⟩
    · intro a ha b hb hab
      exact absurd (Finset.card_le_one.mp (h ▸ hn) a ha b hb) hab
    · rw [weitzmanOn_eq, if_pos (h ▸ hn)]
      have := hTne.card_pos
      omega
  · have hT2 : 2 ≤ T.card := by omega
    obtain ⟨a, haT, heq⟩ := weitzmanOn_exists_step d T hT2
    have hlt : (T.erase a).card < n := h ▸ Finset.card_erase_lt_of_mem haT
    have hne : (T.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem haT]; omega
    obtain ⟨I, hIT, hIne, hI5, hW⟩ := ih _ hlt (T.erase a) rfl hne
    rw [Finset.card_erase_of_mem haT] at hW
    by_cases hfar : ∀ b ∈ T.erase a, 5 ≤ d a b
    · have haI : a ∉ I := fun hm => (Finset.notMem_erase a T) (hIT hm)
      refine ⟨insert a I, ?_, Finset.insert_nonempty _ _, ?_, ?_⟩
      · exact Finset.insert_subset haT (hIT.trans (Finset.erase_subset _ _))
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with hxa | hx' <;>
          rcases Finset.mem_insert.mp hy with hya | hy'
        · exact absurd (hxa.trans hya.symm) hxy
        · rw [hxa]; exact hfar y (hIT hy')
        · rw [hya, hsymm]; exact hfar x (hIT hx')
        · exact hI5 x hx' y hy' hxy
      · rw [Finset.card_insert_of_notMem haI]
        have hd : distTo d a (T.erase a) ≤ 5 := by
          obtain ⟨b, hb⟩ := hne
          exact (distTo_le d a _ hb).trans (h5 a b)
        omega
    · push Not at hfar
      obtain ⟨b, hb, hab⟩ := hfar
      refine ⟨I, hIT.trans (Finset.erase_subset _ _), hIne, hI5, ?_⟩
      have hd : distTo d a (T.erase a) ≤ 4 := by
        have := distTo_le d a _ hb
        omega
      omega

end Proof
