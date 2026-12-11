import Problem

/-!
# The Weitzman diversity of a set whose distances are all `4` or `5`

If any two distinct elements of a non-empty set `S` are at distance `4` or `5`, then
`δ_W(S) = 4 (|S| - 1) + (α - 1)`, where `α` is the largest size of a subset whose elements are
pairwise at distance `5`. This is the counting argument of the paper's proof of Theorem 3.2
(Appendix A.2, following A.1), stated here as: for `k ≥ 1`, a subset of `k` elements pairwise at
distance `5` exists iff `4 |S| + k ≤ δ_W(S) + 5`, i.e. iff `δ_W(S) ≥ 4 (|S| - k) + 5 (k - 1)`.
-/

namespace Proof

open Problem

theorem weitzman_eq (S : Finset Tuple) :
    weitzman S = if S.card ≤ 1 then 0
      else S.attach.sup fun a => weitzman (S.erase a.1) + distToSet a.1 (S.erase a.1) := by
  rw [weitzman]

theorem weitzman_of_card_le_one {S : Finset Tuple} (h : S.card ≤ 1) : weitzman S = 0 := by
  rw [weitzman_eq, ite_eq_left h]

theorem le_weitzman {S : Finset Tuple} (h : 2 ≤ S.card) {a : Tuple} (ha : a ∈ S) :
    weitzman (S.erase a) + distToSet a (S.erase a) ≤ weitzman S := by
  rw [weitzman_eq S, ite_eq_right (by omega)]
  exact Finset.le_sup (f := fun a : S => weitzman (S.erase a.1) + distToSet a.1 (S.erase a.1))
    (Finset.mem_attach _ ⟨a, ha⟩)

theorem exists_weitzman_eq {S : Finset Tuple} (h : 2 ≤ S.card) :
    ∃ a ∈ S, weitzman S = weitzman (S.erase a) + distToSet a (S.erase a) := by
  rw [weitzman_eq S, ite_eq_right (by omega)]
  have hne : S.attach.Nonempty := by
    rw [Finset.attach_nonempty_iff, ← Finset.card_pos]; omega
  obtain ⟨⟨a, ha⟩, -, he⟩ := Finset.exists_mem_eq_sup S.attach hne
    (fun a : S => weitzman (S.erase a.1) + distToSet a.1 (S.erase a.1))
  exact ⟨a, ha, he⟩

theorem le_distToSet {a : Tuple} {T : Finset Tuple} (hT : T.Nonempty) {c : ℕ}
    (h : ∀ b ∈ T, c ≤ Problem.dist a b) : c ≤ distToSet a T := by
  rw [distToSet, dite_eq_left hT]
  exact Finset.le_inf' hT _ h

theorem distToSet_le {a b : Tuple} {T : Finset Tuple} (hb : b ∈ T) :
    distToSet a T ≤ Problem.dist a b := by
  rw [distToSet, dite_eq_left ⟨b, hb⟩]
  exact Finset.inf'_le _ hb

theorem dist_comm (a b : Tuple) : Problem.dist a b = Problem.dist b a := hammingDist_comm a b

/-- Distances between distinct elements are `4` or `5`. -/
def Good (S : Finset Tuple) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 4 ≤ Problem.dist a b ∧ Problem.dist a b ≤ 5

/-- Elements pairwise at distance `5`. -/
def Far (T : Finset Tuple) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Problem.dist a b = 5

theorem Good.mono {S S' : Finset Tuple} (h : Good S) (hS : S' ⊆ S) : Good S' :=
  fun a ha b hb hab => h a (hS ha) b (hS hb) hab

theorem lower_aux (n : ℕ) : ∀ (S T : Finset Tuple) (k : ℕ), S.card = n → Good S → T ⊆ S →
    T.card = k → 1 ≤ k → Far T → 4 * n + k ≤ weitzman S + 5 := by
  induction n with
  | zero =>
    intro S T k hn _ hTS hk hk1 _
    have := Finset.card_le_card hTS
    omega
  | succ n ih =>
    intro S T k hn hG hTS hk hk1 hF
    by_cases hn0 : n = 0
    · subst hn0
      have := Finset.card_le_card hTS
      omega
    by_cases hTeq : T = S
    · subst hTeq
      obtain ⟨a, ha⟩ : T.Nonempty := by rw [← Finset.card_pos]; omega
      have h1 := ih (T.erase a) (T.erase a) (k - 1)
        (by rw [Finset.card_erase_of_mem ha]; omega) (hG.mono (Finset.erase_subset _ _))
        le_rfl (by rw [Finset.card_erase_of_mem ha]; omega) (by omega)
        (fun x hx y hy hxy => hF x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
      have hne : (T.erase a).Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
      have h2 : 5 ≤ distToSet a (T.erase a) := le_distToSet hne fun b hb =>
        (hF a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm).ge
      have h3 := le_weitzman (S := T) (by omega) ha
      omega
    · obtain ⟨a, haS, haT⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hTS, hTeq⟩)
      have hTS' : T ⊆ S.erase a := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => haT (h ▸ hx), hTS hx⟩
      have h1 := ih (S.erase a) T k (by rw [Finset.card_erase_of_mem haS]; omega)
        (hG.mono (Finset.erase_subset _ _)) hTS' hk hk1 hF
      have hne : (S.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem haS]; omega
      have h2 : 4 ≤ distToSet a (S.erase a) := le_distToSet hne fun b hb =>
        (hG a haS b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm).1
      have h3 := le_weitzman (S := S) (by omega) haS
      omega

theorem upper_aux (n : ℕ) : ∀ (S : Finset Tuple) (k : ℕ), S.card = n → 1 ≤ n → Good S →
    1 ≤ k → 4 * n + k ≤ weitzman S + 5 → ∃ T ⊆ S, T.card = k ∧ Far T := by
  induction n with
  | zero => intro S k _ h; omega
  | succ n ih =>
    intro S k hn _ hG hk1 hW
    by_cases hn0 : n = 0
    · subst hn0
      rw [weitzman_of_card_le_one (by omega)] at hW
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hn
      refine ⟨{x}, le_rfl, by simp; omega, ?_⟩
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    obtain ⟨a, haS, hWa⟩ := exists_weitzman_eq (S := S) (by omega)
    have hcard : (S.erase a).card = n := by rw [Finset.card_erase_of_mem haS]; omega
    have hne : (S.erase a).Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨b, hb⟩ := hne
    have hd5 : distToSet a (S.erase a) ≤ 5 := (distToSet_le hb).trans
      (hG a haS b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm).2
    have hG' := hG.mono (Finset.erase_subset a S)
    by_cases hd : distToSet a (S.erase a) ≤ 4
    · obtain ⟨T, hT, hTk, hF⟩ := ih (S.erase a) k hcard (by omega) hG' hk1 (by omega)
      exact ⟨T, hT.trans (Finset.erase_subset _ _), hTk, hF⟩
    · have hfar : ∀ c ∈ S.erase a, Problem.dist a c = 5 := fun c hc => by
        have := distToSet_le (a := a) hc
        have := (hG a haS c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc).symm).2
        omega
      by_cases hk : k = 1
      · subst hk
        refine ⟨{a}, by simpa using haS, by simp, ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      obtain ⟨T, hT, hTk, hF⟩ := ih (S.erase a) (k - 1) hcard (by omega) hG' (by omega)
        (by omega)
      have haT : a ∉ T := fun h => by simpa using hT h
      refine ⟨insert a T, Finset.insert_subset haS (hT.trans (Finset.erase_subset _ _)),
        by rw [Finset.card_insert_of_notMem haT]; omega, ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with hx' | hx' <;>
        rcases Finset.mem_insert.1 hy with hy' | hy'
      · exact absurd (hx'.trans hy'.symm) hxy
      · subst hx'; exact hfar y (hT hy')
      · subst hy'; rw [dist_comm]; exact hfar x (hT hx')
      · exact hF x hx' y hy' hxy

/-- **The counting argument of Theorems 3.1/3.2.** If distinct elements of a non-empty set `S` are
at distance `4` or `5`, then for `k ≥ 1`, `S` has `k` elements pairwise at distance `5` iff
`4 |S| + k ≤ δ_W(S) + 5`. -/
theorem exists_far_iff {S : Finset Tuple} (hS : S.Nonempty) (hG : Good S) {k : ℕ} (hk : 1 ≤ k) :
    (∃ T ⊆ S, T.card = k ∧ Far T) ↔ 4 * S.card + k ≤ weitzman S + 5 := by
  constructor
  · rintro ⟨T, hT, hTk, hF⟩
    exact lower_aux _ S T k rfl hG hT hTk hk hF
  · intro h
    exact upper_aux _ S k rfl (Finset.card_pos.2 hS) hG hk h

end Proof
