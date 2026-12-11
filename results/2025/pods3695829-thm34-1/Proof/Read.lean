import Proof.Der

/-!
# Reading instances off finite structures

Helpers shared by the membership and the hardness proofs: on a finite structure, an instance
can always be read off through any injective `ι`, it is over `edb(Σ)`, and on well-formed
structures the problem is `IsYes` of that instance.
-/

namespace WhyMin
open Problem Spec FirstOrder Language Structure

variable {q : Param} {A : Type} [(L q).Structure A]

theorem factsOf_finite [Finite A] (k : Part) (ι : A → ℕ) : (factsOf q k ι).Finite := by
  let g : (Σ p : {p // p ∈ edbF q.program}, Fin p.1.arity → A) → Fact :=
    fun z => ⟨z.1.1, List.ofFn (ι ∘ z.2)⟩
  refine (Set.finite_range g).subset ?_
  rintro a ⟨p, hp, args, -, rfl⟩
  exact ⟨⟨⟨p, hp⟩, args⟩, rfl⟩

theorem exists_reads [Finite A] (ι : A → ℕ) (t : Fin q.answer.arity → A)
    (ht : RelMap (tupRel q) t) : ∃ x, Reads q ι x ∧ x.tuple = List.ofFn (ι ∘ t) := by
  refine ⟨⟨(factsOf_finite (q := q) .db ι).toFinset, List.ofFn (ι ∘ t), (factsOf_finite (q := q) .sub ι).toFinset⟩,
    ⟨fun k => ?_, t, ht, rfl⟩, rfl⟩
  cases k <;> simp [partOf]

theorem databaseOver_of_reads {ι : A → ℕ} {x : Instance} (hx : Reads q ι x) (k : Part) :
    ∀ a ∈ partOf x k, a.pred ∈ edb q.program ∧ a.WellFormed := by
  intro a ha
  have : a ∈ factsOf q k ι := by rw [← hx.1 k]; exact ha
  obtain ⟨p, hp, args, -, rfl⟩ := this
  exact ⟨mem_edbF.mp hp, by simp [Fact.WellFormed]⟩

theorem tuple_length_of_reads {ι : A → ℕ} {x : Instance} (hx : Reads q ι x) :
    x.tuple.length = q.answer.arity := by
  obtain ⟨t, -, ht⟩ := hx.2
  rw [ht, List.length_ofFn]

theorem exists_injective_nat [Finite A] : ∃ ι : A → ℕ, Function.Injective ι := by
  have := Fintype.ofFinite A
  exact ⟨fun a => (Fintype.equivFin A a).val,
    fun a b h => (Fintype.equivFin A).injective (Fin.ext h)⟩

/-- On a well-formed structure, the problem is `IsYes` of any instance read off it. -/
theorem inf_iff_of_reads {ι : A → ℕ} (hι : Function.Injective ι) {x : Instance}
    (hx : Reads q ι x) (hwf : wellFormed q A) :
    (wellFormed q ⊓ problem q) A ↔ IsYes q x := by
  rw [DescriptiveComplexity.DecisionProblem.min_holds]
  have hwf' := wellFormed_iff.mp hwf
  refine ⟨fun h => (problem_iff_of_reads hι hx ?_).mp h.2,
    fun h => ⟨hwf, (problem_iff_of_reads hι hx ?_).mpr h⟩⟩ <;>
  · intro t t' ht ht'
    obtain ⟨u, -, hu⟩ := hwf'.2
    rw [hu t ht, hu t' ht']

end WhyMin
