import Proof.Der

/-!
# The question asked of a structure, through derivability
-/

open Problem Spec Spec.Gen FirstOrder Language Structure

namespace WhyMin

variable {q : Param} {A : Type} [(L q).Structure A]

theorem factsOf_over : GDatabaseOver (factsOf (q := q) A) (edb q.program) := by
  rintro _ ⟨P, hP, x, -, rfl⟩
  exact ⟨hP, by simp [Atom.WellFormed]⟩

/-- `Spec.Holds`, through derivability (Proposition 4.1 and Lemma 4.3 of the paper). -/
theorem holds_iff [Nonempty A] : Holds q A ↔
    ∃ x : Fin q.answer.arity → A, (∀ i, TupAt i (x i)) ∧ candOf (q := q) A ⊆ factsOf (q := q) A ∧
      Der q.program (candOf (q := q) A) ⟨q.answer, List.ofFn x⟩ ∧
      ∀ β ∈ candOf (q := q) A, ¬ Der q.program (candOf (q := q) A \ {β}) ⟨q.answer, List.ofFn x⟩ := by
  unfold Holds
  refine exists_congr fun x => and_congr Iff.rfl ?_
  rw [isYes_iff q.case q.wellFormed]
  simp only [List.length_ofFn, true_and, factsOf_over]

/-! ### Transport along isomorphisms -/

variable {B : Type} [(L q).Structure B]

theorem atomsOf_equiv' (e : A ≃[L q] B)
    (r : (P : Pred) → P ∈ edb q.program → Rel q P.arity) :
    atomsOf B r = renameAtom e '' atomsOf A r := by
  ext a
  simp only [atomsOf, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨P, hP, y, hy, rfl⟩
    refine ⟨⟨P, List.ofFn (e.symm ∘ y)⟩, ⟨P, hP, e.symm ∘ y, ?_, rfl⟩, ?_⟩
    · rw [← e.map_rel (r P hP : (L q).Relations P.arity)]
      convert hy using 1
      funext j
      simp
    · simp [renameAtom, List.map_ofFn, Function.comp_def]
  · rintro ⟨_, ⟨P, hP, x, hx, rfl⟩, rfl⟩
    refine ⟨P, hP, e ∘ x, (e.map_rel (r P hP : (L q).Relations P.arity) x).mpr hx, ?_⟩
    simp [renameAtom, List.map_ofFn]

theorem tupAt_equiv (e : A ≃[L q] B) (i : Fin q.answer.arity) (a : A) :
    TupAt (q := q) i (e a) ↔ TupAt (q := q) i a := by
  have := e.map_rel (Rel.tup i : (L q).Relations 1) ![a]
  unfold TupAt
  rw [← this]
  apply iff_of_eq
  congr 1
  funext j
  fin_cases j
  rfl

end WhyMin
