import Proof.Member
import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# coNP-hardness for inputs with one example

A graph `G` is not 3-colorable iff the Boolean CQ whose atoms are the edges of `G` has a
⪯^cod-generalization for the single negative example `K₃`: with no positive examples, the
product is the canonical example of the query itself, and it fits `K₃` as a negative example
iff `G` has no homomorphism to `K₃`.
-/

namespace ProofQR

open Problem Turing.MultiTapeTM Cslib.Complexity

/-- The triangle, as a database over a binary symbol `0`. -/
def K3db : DB := {(0, [0, 1]), (0, [1, 0]), (0, [0, 2]), (0, [2, 0]), (0, [1, 2]), (0, [2, 1])}

theorem mem_K3db (i j : ℕ) : ((0 : ℕ), [i, j]) ∈ K3db ↔ i < 3 ∧ j < 3 ∧ i ≠ j := by
  simp only [K3db, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, List.cons.injEq,
    and_true, true_and]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
  · rintro ⟨hi, hj, hij⟩
    interval_cases i <;> interval_cases j <;> simp_all

theorem K3db_sig : ∀ f ∈ K3db, f.1 = 0 ∧ f.2.length = 2 := by
  intro f hf
  simp only [K3db, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The atoms of the query: the edges between distinct declared vertices. -/
def edgesQ (G : Graph) : List Fact :=
  (G.edges.filter fun e => decide (e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)).map
    fun e => ((0 : ℕ), [e.1, e.2])

/-- The reduction. -/
def red (G : Graph) : Instance := ⟨⟨[], edgesQ G⟩, ∅, {(K3db, [])}⟩

theorem sortedElems_empty {α : Type} [Nonempty α] (e : α ↪ List Bool) :
    sortedElems e ∅ = [] := by
  simp [sortedElems]

theorem sortedElems_singleton {α : Type} [Nonempty α] (e : α ↪ List Bool) (a : α) :
    sortedElems e {a} = [a] := by
  simp [sortedElems, Function.leftInverse_invFun e.injective a]

/-- The list view of the reduced instance. -/
noncomputable def redView (G : Graph) : View := (([], edgesQ G), ([], [exView (K3db, [])]))

theorem view_red (G : Graph) : view (red G) = redView G := by
  simp [view, red, redView, sortedElems_empty, sortedElems_singleton]

theorem transport {α β γ : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encG : γ ↪ List Bool} {f : α → β} {g : α → γ} (hg : ComputableInPolyTime g encIn encG)
    (h : ∀ a, encOut (f a) = encG (g a)) : ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun a => by rw [h a]; exact htm a⟩

theorem red_poly : ComputableInPolyTime red encGraph Spec.enc := by
  refine transport (encG := encView) (g := redView) ?_ fun G => by rw [← encView_view, view_red]
  unfold redView edgesQ
  fun_prop

theorem red_wf (G : Graph) : (red G).WellFormed := by
  have hsch : ∀ p ∈ (red G).schema, p = (0, 2) := by
    rintro p (⟨α, hα, rfl⟩ | ⟨e, he, f, hf, rfl⟩)
    · simp only [red, edgesQ, List.mem_map] at hα
      obtain ⟨e, -, rfl⟩ := hα
      rfl
    · simp only [red, Finset.empty_union, Finset.mem_singleton] at he
      subst he
      obtain ⟨h1, h2⟩ := K3db_sig f hf
      rw [h1, h2]
  refine ⟨fun p hp p' hp' _ => by rw [hsch p hp, hsch p' hp'], ⟨rfl, ?_, ?_⟩, ?_⟩
  · intro α hα
    exact Or.inl ⟨α, hα, rfl⟩
  · intro y hy
    simp [red] at hy
  · intro e he
    simp only [red, Finset.empty_union, Finset.mem_singleton] at he
    subst he
    rfl

theorem red_correct (G : Graph) : G ∈ ThreeColoringᶜ ↔ red G ∈ {i | IsYes 1 i} := by
  show G ∉ ThreeColoring ↔ IsYes 1 (red G)
  unfold IsYes
  have hcard : (red G).pos.card + (red G).neg.card ≤ 1 := by simp [red]
  rw [gen_iff (posL := []) (red_wf G) (by simp) (by simp [red])]
  simp only [hcard, red_wf G, true_and]
  have hsafe : Safe (prodP (red G) []) := by
    intro a ha
    simp [prodP, red] at ha
  simp only [hsafe, true_and]
  simp only [red, Finset.mem_singleton, forall_eq]
  rw [mem_KColoring_iff]
  apply not_congr
  constructor
  · rintro ⟨c, hc, hadj⟩
    refine ⟨c, rfl, fun α hα => ?_⟩
    simp only [prodQ, prodP, List.foldl_nil, edgesQ, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hα
    obtain ⟨e, ⟨he, hne, h1, h2⟩, rfl⟩ := hα
    rw [List.map_cons, List.map_cons, List.map_nil, mem_K3db]
    have hadj' : G.toSimpleGraph.Adj e.1 e.2 := by
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]; exact ⟨hne, Or.inl he⟩
    exact ⟨hc _ h1, hc _ h2, hadj _ h1 _ h2 hadj'⟩
  · rintro ⟨h, -, hb⟩
    refine ⟨fun v => h v % 3, fun v _ => Nat.mod_lt _ (by norm_num), fun u hu v hv huv => ?_⟩
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
    obtain ⟨hne, hedge⟩ := huv
    have key : ∀ a b, (a, b) ∈ G.edges → a ≠ b → a ∈ G.vertices → b ∈ G.vertices →
        h a < 3 ∧ h b < 3 ∧ h a ≠ h b := by
      intro a b hab hne' ha' hb'
      have := hb ((0 : ℕ), [a, b]) (by
        simp only [prodQ, prodP, List.foldl_nil, edgesQ, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨(a, b), ⟨hab, hne', ha', hb'⟩, rfl⟩)
      rw [List.map_cons, List.map_cons, List.map_nil, mem_K3db] at this
      exact this
    rcases hedge with he | he
    · obtain ⟨h1, h2, h3⟩ := key u v he hne hu hv
      show h u % 3 ≠ h v % 3
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      exact h3
    · obtain ⟨h1, h2, h3⟩ := key v u he (Ne.symm hne) hv hu
      show h u % 3 ≠ h v % 3
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
      exact Ne.symm h3

theorem hard : coNPHard Spec.enc {i | IsYes 1 i} :=
  coNPHard.trans (NPHard.compl ThreeColoring_npComplete.2) ⟨red, red_poly, red_correct⟩

end ProofQR
