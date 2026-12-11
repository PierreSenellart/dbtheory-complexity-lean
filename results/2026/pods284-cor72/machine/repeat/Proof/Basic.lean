import Problem

/-!
# Generic facts about the definitions of `Problem`

The main result is `mem_answers_iff`: a tuple is an answer of a safe CQ exactly when it is the
image of the head under some assignment `h : ℕ → ℚ` mapping every atom into the database.
-/

namespace Problem

open Finset

theorem mem_valueLists_iff (A : Finset Const) :
    ∀ (xs : List ℕ) (vs : List Const),
      vs ∈ valueLists A xs ↔ vs.length = xs.length ∧ ∀ v ∈ vs, v ∈ A
  | [], vs => by
    simp only [valueLists, Finset.mem_singleton, List.length_nil, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, -⟩; rfl
  | _ :: xs, vs => by
    simp only [valueLists, Finset.mem_image, Finset.mem_product, List.length_cons]
    constructor
    · rintro ⟨⟨a, l⟩, ⟨ha, hl⟩, rfl⟩
      rw [mem_valueLists_iff A xs l] at hl
      refine ⟨by simp [hl.1], ?_⟩
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ha
      · exact hl.2 v hv
    · rintro ⟨hlen, hmem⟩
      cases vs with
      | nil => simp at hlen
      | cons a l =>
        refine ⟨(a, l), ⟨hmem a (by simp), ?_⟩, rfl⟩
        rw [mem_valueLists_iff A xs l]
        exact ⟨by simpa using hlen, fun v hv => hmem v (by simp [hv])⟩

theorem lookup_zip_map {xs : List ℕ} (hxs : xs.Nodup) (h : ℕ → Const) {y : ℕ} (hy : y ∈ xs) :
    (xs.zip (xs.map h)).lookup y = some (h y) := by
  induction xs with
  | nil => simp at hy
  | cons a xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hya : y = a
    · subst hya; simp
    · have hb : (y == a) = false := by simpa using hya
      rw [hb]
      exact ih hxs.of_cons (by simpa [hya] using hy)

theorem toAssignment_map {xs : List ℕ} (hxs : xs.Nodup) (h : ℕ → Const) {y : ℕ} (hy : y ∈ xs) :
    toAssignment xs (xs.map h) y = h y := by
  simp [toAssignment, lookup_zip_map hxs h hy]

theorem Term.eval_congr {h h' : ℕ → Const} {t : Term} (ht : ∀ x, t = .var x → h x = h' x) :
    t.eval h = t.eval h' := by
  cases t with
  | var x => exact ht x rfl
  | const c => rfl

theorem Atom.ground_congr {h h' : ℕ → Const} {a : Atom}
    (hh : ∀ x, Term.var x ∈ a.args → h x = h' x) : a.ground h = a.ground h' := by
  simp only [Atom.ground, Fact.mk.injEq, true_and]
  refine List.map_congr_left fun t ht => Term.eval_congr fun x hx => hh x (hx ▸ ht)

theorem mem_bodyVars_iff {Q : CQ} {x : ℕ} :
    x ∈ Q.bodyVars ↔ ∃ a ∈ Q.body, Term.var x ∈ a.args := by
  simp only [CQ.bodyVars, List.mem_dedup, List.mem_flatMap, Atom.vars, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, t, ht, htx⟩
    refine ⟨a, ha, ?_⟩
    cases t with
    | var y => simp only [Option.some.injEq] at htx; subst htx; exact ht
    | const c => simp at htx
  · rintro ⟨a, ha, hx⟩
    exact ⟨a, ha, .var x, hx, rfl⟩

theorem mem_adom_of_ground {D : Finset Fact} {a : Atom} {h : ℕ → Const} (hD : a.ground h ∈ D)
    {x : ℕ} (hx : Term.var x ∈ a.args) : h x ∈ adom D := by
  simp only [adom, Finset.mem_biUnion, List.mem_toFinset]
  refine ⟨_, hD, ?_⟩
  simp only [Atom.ground, List.mem_map]
  exact ⟨.var x, hx, rfl⟩

/-- **Answers of a safe CQ.** -/
theorem mem_answers_iff {Q : CQ} (hQ : Q.Safe) (D : Finset Fact) (t : List Const) :
    t ∈ Q.answers D ↔ ∃ h : ℕ → Const, (∀ a ∈ Q.body, a.ground h ∈ D) ∧ t = Q.head.map h := by
  simp only [CQ.answers, CQ.homs, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨vs, ⟨-, hvs⟩, rfl⟩
    exact ⟨_, hvs, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    have hnd : Q.bodyVars.Nodup := List.nodup_dedup _
    have hagree : ∀ y ∈ Q.bodyVars, toAssignment Q.bodyVars (Q.bodyVars.map h) y = h y :=
      fun y hy => toAssignment_map hnd h hy
    refine ⟨Q.bodyVars.map h, ⟨?_, fun a ha => ?_⟩, ?_⟩
    · rw [mem_valueLists_iff]
      refine ⟨by simp, fun v hv => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      obtain ⟨a, ha, hya⟩ := mem_bodyVars_iff.1 hy
      exact mem_adom_of_ground (hh a ha) hya
    · rw [Atom.ground_congr (h' := h)]
      · exact hh a ha
      · intro x hx
        exact hagree x (mem_bodyVars_iff.2 ⟨a, ha, hx⟩)
    · refine List.map_congr_left fun y hy => hagree y ?_
      exact mem_bodyVars_iff.2 (hQ y hy)

end Problem
