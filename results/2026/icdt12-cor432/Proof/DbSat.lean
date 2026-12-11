import Problem

/-!
# Theorems 4.1 and 4.2 of Comer–Tannen, at the level of `Problem`

`MA_dec` is the satisfiability problem `dbSAT` with the tuple fixed: a repair exists iff some
finite instance over `Σ` puts `a` in the answer. This is the content of the paper's
Theorems 4.1 and 4.2 (the weak selection / projection maps are not needed once the tuple is
part of the input). Not imported by `Proof.lean`; checked with `lake env lean`.
-/

namespace Problem

theorem isYes_iff_sat (q : Param) (x : Instance) :
    IsYes q x ↔ x.query.WellFormed q.lang q.schema ∧ (∀ f ∈ x.inst, FactWellFormed q.schema f) ∧
      x.tuple.length = x.query.ans.arity ∧
      ∃ J : Finset Fact, (∀ f ∈ J, FactWellFormed q.schema f) ∧
        InAnswer x.query (↑J : Set Fact) x.tuple := by
  constructor
  · rintro ⟨h1, h2, h3, U, ⟨hins, -⟩, hans⟩
    refine ⟨h1, h2, h3, U.apply x.inst.toFinset, fun f hf => ?_, hans⟩
    simp only [Update.apply, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset] at hf
    rcases hf.1 with h | h
    · exact h2 f h
    · exact (hins f h).1
  · rintro ⟨h1, h2, h3, J, hJ, hans⟩
    refine ⟨h1, h2, h3, ⟨J \ x.inst.toFinset, x.inst.toFinset \ J⟩, ⟨fun f hf => ?_, ?_⟩, ?_⟩
    · rw [Finset.mem_sdiff] at hf
      exact ⟨hJ f hf.1, hf.2⟩
    · exact Finset.sdiff_subset
    · have : Update.apply x.inst.toFinset ⟨J \ x.inst.toFinset, x.inst.toFinset \ J⟩ = J := by
        ext f
        simp only [Update.apply, Finset.mem_sdiff, Finset.mem_union]
        by_cases hf : f ∈ J <;> by_cases hI : f ∈ x.inst.toFinset <;> simp [hf, hI]
      rw [this]
      exact hans

/-- With the empty EDB schema, safe Datalog programs still exist (equality atoms are positive
literals and cover variables), contrary to the remark in the proof of Theorem A.3: here
`ans(x) :- x = 0` with `a = (0)` is a yes-instance. -/
theorem empty_schema_yes :
    IsYes ⟨.datalog, []⟩
      ⟨⟨[⟨⟨0, 1⟩, [0], [.eq (.var 0) (.const 0)]⟩], ⟨0, 1⟩⟩, [], [0]⟩ := by
  refine ⟨?_, by simp, rfl, ⟨∅, ∅⟩, ⟨by simp, by simp⟩, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro l hl; simp only [List.mem_singleton] at hl; subst hl
      exact ⟨trivial, trivial⟩
    · intro v hv; simp only [List.mem_singleton] at hv; subst hv
      exact ⟨_, List.mem_singleton_self _, by simp [Literal.vars, Term.vars]⟩
    · intro v hv
      simp [Rule.vars, Literal.vars, Term.vars] at hv
      subst hv
      exact ⟨_, List.mem_singleton_self _, trivial, by simp [Literal.vars, Term.vars]⟩
    · intro l hl S hS; simp only [List.mem_singleton] at hl; subst hl
      simp [Literal.idbSyms] at hS
  · have := Derives.rule (P := ⟨[⟨⟨0, 1⟩, [0], [.eq (.var 0) (.const 0)]⟩], ⟨0, 1⟩⟩)
      (J := ↑(Update.apply ([] : List Fact).toFinset ⟨∅, ∅⟩))
      ⟨⟨0, 1⟩, [0], [.eq (.var 0) (.const 0)]⟩ (List.mem_singleton_self _) (fun _ => 0)
      (by intro S ts h; simp at h)
      (by intro l hl; simp only [List.mem_singleton] at hl; subst hl; rfl)
    exact this

end Problem
