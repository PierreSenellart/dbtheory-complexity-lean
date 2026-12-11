import Problem

/-!
Supporting check for `REPORT.md`: on inputs with a single positive example and no
negative example, `Problem.IsYes` is exactly CQ evaluation, and in particular graph
3-colorability reduces to it for the fixed part `⟨0, 1⟩` (Boolean queries, at most one
example).
-/

open Problem

namespace Report

theorem editDistLE_mono {q₁ q₂ : CQ} {n m : ℕ} (h : EditDistLE q₁ q₂ n) (hnm : n ≤ m) :
    EditDistLE q₁ q₂ m := by
  obtain ⟨C₁, C₂, h1, h2, ρ, hρ, hc⟩ := h
  exact ⟨C₁, C₂, h1, h2, ρ, hρ, hc.trans hnm⟩

/-- If some candidate satisfies condition (i), a ⪯^edit-dist-specialization exists. -/
theorem exists_spec_of (x : Instance) (h : ∃ q', Candidate x q' ∧ SpecCond x q') :
    ∃ q', IsEditDistSpecialization x q' := by
  classical
  by_cases hd : ∃ q' n, Candidate x q' ∧ SpecCond x q' ∧ EditDistLE x.query q' n
  · have hP : ∃ n, ∃ q', Candidate x q' ∧ SpecCond x q' ∧ EditDistLE x.query q' n := by
      obtain ⟨q', n, h⟩ := hd; exact ⟨n, q', h⟩
    obtain ⟨q', hc, hs, hq'⟩ := Nat.find_spec hP
    refine ⟨q', hc, hs, ?_⟩
    rintro ⟨q'', hc'', hs'', -, hnot⟩
    exact hnot fun n hn => editDistLE_mono hq' (Nat.find_min' hP ⟨q'', hc'', hs'', hn⟩)
  · push Not at hd
    obtain ⟨q', hc, hs⟩ := h
    refine ⟨q', hc, hs, ?_⟩
    rintro ⟨q'', hc'', hs'', -, hnot⟩
    exact hnot fun n hn => absurd hn (hd q'' n hc'' hs'')

/-- With one positive example `e` and no negative example, `IsYes` is well-formedness
plus `e.tuple ∈ q(e.facts)`: CQ evaluation, with `q` part of the input. -/
theorem isYes_single_pos (p : Param) (q : CQ) (e : DataExample) :
    IsYes p ⟨q, ⟨[e], []⟩⟩ ↔ WellFormed p ⟨q, ⟨[e], []⟩⟩ ∧ Answer q e.facts e.tuple := by
  constructor
  · rintro ⟨hw, q', -, ⟨⟨hpos, -⟩, hcont⟩, -⟩
    exact ⟨hw, hcont _ _ (hpos e (by simp))⟩
  · rintro ⟨hw, ha⟩
    refine ⟨hw, exists_spec_of _ ⟨q, ⟨rfl, hw.2.1, hw.2.2.1, fun f hf => ?_⟩,
      ⟨⟨fun e' he' => ?_, fun e' he' => ?_⟩, fun _ _ h => h⟩⟩⟩
    · exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hf))
    · simp at he'; subst he'; exact ha
    · simp at he'

/-- The Boolean CQ of a graph given by its edge list: one atom `0(u, v)` per edge. -/
def graphCQ (G : List (ℕ × ℕ)) : CQ := ⟨[], G.map fun uv => ⟨0, [uv.1, uv.2]⟩⟩

/-- The triangle `K₃` as a database instance over the binary symbol `0`. -/
def triangle : List Fact :=
  [⟨0, [0, 1]⟩, ⟨0, [1, 0]⟩, ⟨0, [0, 2]⟩, ⟨0, [2, 0]⟩, ⟨0, [1, 2]⟩, ⟨0, [2, 1]⟩]

/-- The instance `(q_G, ({(K₃, ())}, ∅))`. -/
def colInst (G : List (ℕ × ℕ)) : Instance := ⟨graphCQ G, ⟨[⟨triangle, []⟩], []⟩⟩

theorem mem_triangle (a b : ℕ) : (⟨0, [a, b]⟩ : Fact) ∈ triangle ↔ a < 3 ∧ b < 3 ∧ a ≠ b := by
  simp only [triangle, List.mem_cons, Fact.mk.injEq, List.cons.injEq, true_and,
    List.not_mem_nil, and_true, or_false]
  omega

#print axioms isYes_single_pos

/-- 3-colorability reduces to the problem with fixed part `⟨0, 1⟩`. -/
theorem isYes_colInst (G : List (ℕ × ℕ)) :
    IsYes ⟨0, 1⟩ (colInst G) ↔ ∃ c : ℕ → ℕ, ∀ uv ∈ G, c uv.1 < 3 ∧ c uv.2 < 3 ∧ c uv.1 ≠ c uv.2 := by
  rw [colInst, isYes_single_pos]
  have hw : WellFormed ⟨0, 1⟩ ⟨graphCQ G, ⟨[⟨triangle, []⟩], []⟩⟩ := by
    refine ⟨rfl, List.nodup_nil, fun x hx => by simp [graphCQ] at hx, ?_, ?_, by simp⟩
    · intro f hf g hg _
      have key : ∀ f ∈ allFacts ⟨graphCQ G, ⟨[⟨triangle, []⟩], []⟩⟩, f.args.length = 2 := by
        intro f hf
        simp only [allFacts, graphCQ, List.mem_append, List.mem_map, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] at hf
        rcases hf with ⟨uv, -, h⟩ | hf
        · subst h; rfl
        · simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with h | h | h | h | h | h <;> subst h <;> rfl
      rw [key f hf, key g hg]
    · intro e he; simp at he; subst he; rfl
  rw [and_iff_right hw]
  simp only [Answer, graphCQ, List.map_nil, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Fact.map, List.map_cons, List.map_nil, and_true]
  simp only [mem_triangle]

#print axioms isYes_colInst

end Report
