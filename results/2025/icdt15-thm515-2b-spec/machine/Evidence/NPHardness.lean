import Problem

/-!
# Evidence for REPORT.md: the formalized problem is NP-hard

Checked with `lake env lean Evidence/NPHardness.lean`.

* `exists_coreOf`: every CQ has a core (in the sense of `Problem.IsCoreOf`).
* `isYes_iff_of_neg_nil`: if there are no negative examples, `(q, E)` is a yes-instance
  iff it is well formed and `q` fits `E⁺`.
* `isYes_threeCol_iff`: for the fixed part `(arity 0, at most 1 example)`, the
  instance `threeCol edges` (the Boolean CQ of a graph, with the triangle `K₃` as single
  positive example) is a yes-instance iff the graph is 3-colourable.
-/

namespace Evidence

open Problem

lemma Fact.map_id' (f : Fact) : f.map id = f := by
  cases f; simp [Fact.map]

lemma Fact.map_comp (g h : ℕ → ℕ) (f : Fact) : f.map (h ∘ g) = (f.map g).map h := by
  cases f; simp [Fact.map, List.map_map]

/-- Every CQ has a core. -/
theorem exists_coreOf (q : CQ) : ∃ C, IsCoreOf q C := by
  classical
  let S := canonical q
  let a := q.head
  let P : ℕ → Prop := fun n => ∃ C ⊆ S, C.card = n ∧ ∃ h, IsHom S a C a h
  have hP : ∃ n, P n := ⟨S.card, S, subset_rfl, rfl, id, by
    refine ⟨fun f hf => by rw [Fact.map_id']; exact hf, by simp [a]⟩⟩
  obtain ⟨C, hCS, hcard, g, hg⟩ := Nat.find_spec hP
  refine ⟨C, hCS, ?_, ⟨g, hg⟩, ⟨id, fun f hf => by rw [Fact.map_id']; exact hCS hf,
    by simp⟩⟩
  intro h hh v hv
  by_contra hno
  push Not at hno
  let C' := C.image (Fact.map h)
  have hsub : C' ⊆ C := by
    intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
    exact hh.1 f₀ hf₀
  have hne : C' ≠ C := by
    intro heq
    obtain ⟨f, hf, hvf⟩ := hv
    rw [← heq] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.mp hf
    simp only [Fact.map, List.mem_map] at hvf
    obtain ⟨u, hu, rfl⟩ := hvf
    exact hno u ⟨f₀, hf₀, hu⟩ rfl
  have hlt : C'.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hP' : P C'.card := ⟨C', hsub.trans hCS, rfl, h ∘ g, fun f hf => by
      rw [Fact.map_comp]; exact Finset.mem_image_of_mem _ (hg.1 f hf),
    by rw [← List.map_map, hg.2, hh.2]⟩
  have := Nat.find_min' hP hP'
  omega

theorem editDistLE_self (q : CQ) (n : ℕ) : EditDistLE q q n := by
  obtain ⟨C, hC⟩ := exists_coreOf q
  refine ⟨C, C, hC, hC, 1, by simp, ?_⟩
  have : rename 1 C = C := by
    simp only [rename, Equiv.Perm.coe_one]
    have : Fact.map id = id := funext Fact.map_id'
    rw [this, Finset.image_id]
  rw [this]; simp

/-- Without negative examples, `(q, E)` has a ⪯^edit-dist-specialization iff `q` fits `E⁺`
(for well-formed inputs). -/
theorem isYes_iff_of_neg_nil (p : Param) (x : Instance) (hneg : x.examples.neg = []) :
    IsYes p x ↔ WellFormed p x ∧ ∀ e ∈ x.examples.pos, Answer x.query e.facts e.tuple := by
  constructor
  · rintro ⟨hwf, q', _, ⟨hfit, hcont⟩, _⟩
    exact ⟨hwf, fun e he => hcont _ _ (hfit.1 e he)⟩
  · rintro ⟨hwf, hpos⟩
    refine ⟨hwf, x.query, ⟨rfl, hwf.2.1, hwf.2.2.1, fun f hf => ?_⟩,
      ⟨⟨hpos, by simp [hneg]⟩, fun _ _ h => h⟩, ?_⟩
    · simp only [symbols, allFacts, List.mem_map]
      exact ⟨f, by simp [hf], rfl⟩
    · rintro ⟨q'', _, _, _, hnot⟩
      exact hnot fun n _ => editDistLE_self _ n

/-! ## The reduction from 3-colourability -/

/-- The triangle `K₃` as a set of `E`-facts (relation symbol `0`). -/
def triangle : List Fact :=
  [⟨0, [0, 1]⟩, ⟨0, [1, 0]⟩, ⟨0, [0, 2]⟩, ⟨0, [2, 0]⟩, ⟨0, [1, 2]⟩, ⟨0, [2, 1]⟩]

/-- The Boolean CQ of a graph given by its edge list, with `K₃` as single positive example. -/
def threeCol (edges : List (ℕ × ℕ)) : Instance :=
  ⟨⟨[], edges.map fun e => ⟨0, [e.1, e.2]⟩⟩, ⟨[⟨triangle, []⟩], []⟩⟩

lemma mem_triangle (a b : ℕ) : (⟨0, [a, b]⟩ : Fact) ∈ triangle ↔ a < 3 ∧ b < 3 ∧ a ≠ b := by
  simp only [triangle, List.mem_cons, Fact.mk.injEq, List.cons.injEq, true_and,
    List.not_mem_nil, or_false, and_true]
  omega

theorem wellFormed_threeCol (edges : List (ℕ × ℕ)) : WellFormed ⟨0, 1⟩ (threeCol edges) := by
  refine ⟨rfl, List.nodup_nil, fun x hx => by simp [threeCol] at hx, ?_, ?_, by simp [threeCol]⟩
  · have key : ∀ f ∈ allFacts (threeCol edges), f.args.length = 2 := by
      intro f hf
      simp only [allFacts, threeCol, triangle, List.mem_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf; rfl
      all_goals rfl
    intro f hf g hg _
    rw [key f hf, key g hg]
  · intro e he; simp [threeCol] at he; simp [he]

/-- For the fixed part `(arity 0, at most 1 example)`, the problem contains 3-colourability. -/
theorem isYes_threeCol_iff (edges : List (ℕ × ℕ)) :
    IsYes ⟨0, 1⟩ (threeCol edges) ↔ ∃ c : ℕ → Fin 3, ∀ e ∈ edges, c e.1 ≠ c e.2 := by
  rw [isYes_iff_of_neg_nil _ _ rfl, and_iff_right (wellFormed_threeCol edges)]
  simp only [threeCol, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq, Answer, List.map_nil, and_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Fact.map, List.map_cons, mem_triangle]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun v => ⟨h v % 3, Nat.mod_lt _ (by norm_num)⟩, fun e he => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hh e he
    simp only [ne_eq, Fin.mk.injEq]
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; exact h3
  · rintro ⟨c, hc⟩
    refine ⟨fun v => (c v : ℕ), fun e he => ⟨(c e.1).isLt, (c e.2).isLt, ?_⟩⟩
    exact fun h => hc e he (Fin.ext h)

end Evidence
