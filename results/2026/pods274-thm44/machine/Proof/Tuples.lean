import Spec

/-!
# Tuples given by functions, and finiteness of the satisfying assignments
-/

namespace Proof

open Problem

/-- The graph of the function `f` on the variable set `X`. -/
def graphOf (X : Finset ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) := X.image (fun v => (v, f v))

theorem mem_graphOf {X : Finset ℕ} {f : ℕ → ℕ} {p : ℕ × ℕ} :
    p ∈ graphOf X f ↔ p.1 ∈ X ∧ p.2 = f p.1 := by
  obtain ⟨a, b⟩ := p
  simp only [graphOf, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩; exact ⟨hv, rfl⟩
  · rintro ⟨hv, rfl⟩; exact ⟨a, hv, rfl, rfl⟩

theorem isTupleOver_graphOf (X : Finset ℕ) (f : ℕ → ℕ) : IsTupleOver (graphOf X f) X := by
  refine ⟨?_, fun p hp q hq h => ?_⟩
  · ext v; simp [graphOf]
  · rw [mem_graphOf] at hp hq
    obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
    simp only at h hp hq; subst h
    rw [hp.2, hq.2]

theorem restrict_graphOf {X Y : Finset ℕ} (f : ℕ → ℕ) (h : Y ⊆ X) :
    restrict (graphOf X f) Y = graphOf Y f := by
  ext p
  simp only [restrict, Finset.mem_filter, mem_graphOf]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h h1, h2⟩, h1⟩

theorem graphOf_congr {X : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ v ∈ X, f v = g v) :
    graphOf X f = graphOf X g := by
  ext p; simp only [mem_graphOf]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (h _ h1)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.trans (h _ h1).symm⟩

theorem apply_eq_of_graphOf_eq {X : Finset ℕ} {f g : ℕ → ℕ} (h : graphOf X f = graphOf X g)
    {v : ℕ} (hv : v ∈ X) : f v = g v := by
  have : (v, f v) ∈ graphOf X g := h ▸ mem_graphOf.2 ⟨hv, rfl⟩
  exact (mem_graphOf.1 this).2

theorem eq_of_subset_of_isTupleOver {t t' : Finset (ℕ × ℕ)} {X : Finset ℕ}
    (ht : IsTupleOver t X) (ht' : IsTupleOver t' X) (h : t ⊆ t') : t = t' := by
  refine Finset.Subset.antisymm h fun p hp => ?_
  have : p.1 ∈ t.image Prod.fst := by rw [ht.1, ← ht'.1]; exact Finset.mem_image_of_mem _ hp
  obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 this
  rw [ht'.2 q (h hq) p hp hqp] at hq
  exact hq

theorem mem_vars {Q : Query} {v : ℕ} : v ∈ Q.vars ↔ ∃ i, v ∈ Q.atomVars i := by
  simp [Query.vars]

theorem atomVars_subset_vars {Q : Query} (i : Q.Atom) : Q.atomVars i ⊆ Q.vars :=
  fun _ hv => mem_vars.2 ⟨i, hv⟩

/-- A satisfying assignment is made of pairs of the tuples of the facts. -/
theorem subset_of_isSatisfyingAssignment {Q : Query} {D : Database} {w : Finset (ℕ × ℕ)}
    (h : IsSatisfyingAssignment Q D w) : w ⊆ D.biUnion Prod.snd := by
  intro p hp
  have : p.1 ∈ Q.vars := by rw [← h.1.1]; exact Finset.mem_image_of_mem _ hp
  obtain ⟨i, hi⟩ := mem_vars.1 this
  exact Finset.mem_biUnion.2 ⟨_, h.2 i, Finset.mem_filter.2 ⟨hp, hi⟩⟩

theorem finite_satisfying (Q : Query) (D : Database) :
    {w : Finset (ℕ × ℕ) | IsSatisfyingAssignment Q D w}.Finite := by
  refine ((D.biUnion Prod.snd).powerset.finite_toSet).subset fun w hw => ?_
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 (subset_of_isSatisfyingAssignment hw))

end Proof
