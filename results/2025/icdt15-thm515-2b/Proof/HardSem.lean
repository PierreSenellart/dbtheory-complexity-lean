import Proof.Basic

/-!
# Semantics of the hardness instances

Boolean queries, one positive example and one negative example: a fitting candidate
exists iff the positive example does not map to the negative one.
-/

namespace Problem

/-- The canonical Boolean CQ of a set of facts. -/
noncomputable def boolCQ (I : Finset Atom) : CQ := ⟨[], I.toList⟩

theorem fits_boolean_iff (I J : Finset Atom) :
    (∃ q', (⟨⟨[], []⟩, {⟨I, []⟩}, {⟨J, []⟩}⟩ : Instance).Candidate q' ∧
        q'.Fits {⟨I, []⟩} {⟨J, []⟩}) ↔ ¬ HomTo I [] J [] := by
  constructor
  · rintro ⟨q', ⟨_, _, hlen, _⟩, hpos, hneg⟩ ⟨g, hg1, _⟩
    simp only [List.length_nil, List.length_eq_zero_iff] at hlen
    obtain ⟨h, hh, _⟩ := hpos _ (Finset.mem_singleton_self _)
    apply hneg _ (Finset.mem_singleton_self _)
    refine ⟨g ∘ h, fun α hα => ?_, by simp [hlen]⟩
    have := hg1 _ (hh α hα)
    simpa [Atom.map, List.map_map] using this
  · intro hn
    refine ⟨boolCQ I, ⟨fun x hx => by simp [boolCQ] at hx, List.nodup_nil, rfl, ?_⟩, ?_, ?_⟩
    · intro α hα
      refine ⟨α, ?_, rfl, rfl⟩
      simp only [boolCQ, Finset.mem_toList] at hα
      exact Or.inr (Or.inl ⟨_, Finset.mem_singleton_self _, hα⟩)
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      refine ⟨id, fun α hα => ?_, rfl⟩
      simp only [boolCQ, Finset.mem_toList] at hα
      simpa [Atom.map] using hα
    · intro e he ⟨h, hh, _⟩
      rw [Finset.mem_singleton] at he
      subst he
      exact hn ⟨h, fun α hα => hh α (by simpa [boolCQ] using hα), rfl⟩

/-- Well-formedness of a Boolean instance whose atoms all have relation `0` and two
arguments. -/
theorem wellFormed_boolean (I J : Finset Atom) (hI : ∀ α ∈ I, α.rel = 0 ∧ α.args.length = 2)
    (hJ : ∀ α ∈ J, α.rel = 0 ∧ α.args.length = 2) :
    (⟨⟨[], []⟩, {⟨I, []⟩}, {⟨J, []⟩}⟩ : Instance).WellFormed := by
  refine ⟨fun x hx => by simp at hx, List.nodup_nil, ?_, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton] at he
    subst he
    rfl
  · intro e he
    rw [Finset.mem_singleton] at he
    subst he
    rfl
  · have key : ∀ α ∈ (⟨⟨[], []⟩, {⟨I, []⟩}, {⟨J, []⟩}⟩ : Instance).Atoms,
        α.rel = 0 ∧ α.args.length = 2 := by
      rintro α (h | ⟨e, he, h⟩ | ⟨e, he, h⟩)
      · simp at h
      · rw [Finset.mem_singleton] at he
        subst he
        exact hI α h
      · rw [Finset.mem_singleton] at he
        subst he
        exact hJ α h
    intro α hα β hβ _
    rw [(key α hα).2, (key β hβ).2]

/-- The facts of the triangle `K₃` on the values `0, 1, 2`. -/
def triangle : Finset Atom :=
  {⟨0, [0, 1]⟩, ⟨0, [0, 2]⟩, ⟨0, [1, 0]⟩, ⟨0, [1, 2]⟩, ⟨0, [2, 0]⟩, ⟨0, [2, 1]⟩}

theorem mem_triangle (a b : ℕ) : (⟨0, [a, b]⟩ : Atom) ∈ triangle ↔ a < 3 ∧ b < 3 ∧ a ≠ b := by
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton, Atom.mk.injEq, true_and,
    List.cons.injEq, and_true]
  omega

theorem triangle_shape : ∀ α ∈ triangle, α.rel = 0 ∧ α.args.length = 2 := by
  intro α hα
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The facts of the edges of a graph whose vertices are numbered by `id`. -/
def edgeFacts {V : Type} (E : List (V × V)) (id : V → ℕ) : Finset Atom :=
  (E.map fun e => (⟨0, [id e.1, id e.2]⟩ : Atom)).toFinset

theorem edgeFacts_shape {V : Type} (E : List (V × V)) (id : V → ℕ) :
    ∀ α ∈ edgeFacts E id, α.rel = 0 ∧ α.args.length = 2 := by
  intro α hα
  simp only [edgeFacts, List.mem_toFinset, List.mem_map] at hα
  obtain ⟨e, _, rfl⟩ := hα
  exact ⟨rfl, rfl⟩

/-- The instance of the reduction from a graph with edge list `E`. -/
def graphInstance {V : Type} (E : List (V × V)) (id : V → ℕ) : Instance :=
  ⟨⟨[], []⟩, {⟨edgeFacts E id, []⟩}, {⟨triangle, []⟩}⟩

theorem homTo_edgeFacts_iff {V : Type} (E : List (V × V)) (id : V → ℕ)
    (hid : Function.Injective id) :
    HomTo (edgeFacts E id) [] triangle [] ↔ ∃ c : V → Fin 3, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  classical
  constructor
  · rintro ⟨h, hh, _⟩
    refine ⟨fun v => ⟨h (id v) % 3, Nat.mod_lt _ (by norm_num)⟩, fun e he => ?_⟩
    have := hh ⟨0, [id e.1, id e.2]⟩ (by
      simp only [edgeFacts, List.mem_toFinset, List.mem_map]
      exact ⟨e, he, rfl⟩)
    simp only [Atom.map, List.map_cons, List.map_nil, mem_triangle] at this
    intro hc
    simp only [Fin.mk.injEq] at hc
    rw [Nat.mod_eq_of_lt this.1, Nat.mod_eq_of_lt this.2.1] at hc
    exact this.2.2 hc
  · rintro ⟨c, hc⟩
    refine ⟨fun n => if h : ∃ v, id v = n then (c h.choose : ℕ) else 0, fun α hα => ?_, rfl⟩
    simp only [edgeFacts, List.mem_toFinset, List.mem_map] at hα
    obtain ⟨e, he, rfl⟩ := hα
    have h1 : ∃ v, id v = id e.1 := ⟨_, rfl⟩
    have h2 : ∃ v, id v = id e.2 := ⟨_, rfl⟩
    have e1 : h1.choose = e.1 := hid h1.choose_spec
    have e2 : h2.choose = e.2 := hid h2.choose_spec
    simp only [Atom.map, List.map_cons, List.map_nil, dite_eq_left h1, dite_eq_left h2, e1, e2,
      mem_triangle]
    refine ⟨(c e.1).isLt, (c e.2).isLt, fun h => hc e he (Fin.ext h)⟩

/-- The bound `2` on the number of examples. -/
def bTwo : Param := (2 : ℕ)

theorem isYes_graphInstance_iff {V : Type} (E : List (V × V)) (id : V → ℕ)
    (hid : Function.Injective id) :
    IsYes bTwo (graphInstance E id) ↔ ¬ ∃ c : V → Fin 3, ∀ e ∈ E, c e.1 ≠ c e.2 := by
  rw [isYes_iff, graphInstance, fits_boolean_iff, homTo_edgeFacts_iff E id hid]
  refine ⟨fun h => h.2.2, fun h => ⟨wellFormed_boolean _ _ (edgeFacts_shape E id)
    triangle_shape, ?_, h⟩⟩
  show _ ≤ (2 : ℕ)
  simp [Instance.numExamples]

end Problem
