import Spec

/-!
# Auxiliary lemmas on lists and on reading trees
-/

namespace Spec

open FirstOrder Language Structure

section
variable {M : Type} [Lang.Structure M]

/-- Reading a node from the listing of its children. -/
theorem readTree_of_list {a : M} {k : Kind} {b : Bool} {l : List M} {cs : List T}
    (hl : HasLabel a k b) (hc : ∀ c, ChildR c a ↔ c ∈ l) (hs : l.Pairwise LtR)
    (hasym : ∀ c ∈ l, ∀ d ∈ l, LtR c d → ¬ LtR d c)
    (hf : List.Forall₂ ReadTree l cs) : ReadTree a (.node k b cs) := by
  have hlen := hf.length_eq
  refine ReadTree.mk (fun i => l[i.1]'(by rw [hlen]; exact i.2)) hl (fun c => ?_) (fun i j => ?_) (fun i => ?_)
  · rw [hc, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by rw [← hlen]; exact hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, _, rfl⟩
  · constructor
    · intro h
      exact List.pairwise_iff_getElem.mp hs _ _ _ _ h
    · intro h
      by_contra hij
      rcases (not_lt.mp hij).lt_or_eq with h' | h'
      · exact hasym _ (List.getElem_mem _) _ (List.getElem_mem _) h
          (List.pairwise_iff_getElem.mp hs _ _ _ _ h')
      · have : j = i := Fin.ext (by simpa using congrArg Fin.val h')
        subst this
        exact hasym _ (List.getElem_mem _) _ (List.getElem_mem _) h h
  · have := hf.get (by rw [hlen]; exact i.2) i.2
    simpa using this

/-- A leaf. -/
theorem readTree_leaf {a : M} {k : Kind} {b : Bool} (hl : HasLabel a k b)
    (hc : ∀ c, ¬ ChildR c a) : ReadTree a (.node k b []) :=
  readTree_of_list (l := []) hl (fun c => by simp [hc c]) List.Pairwise.nil (by simp)
    List.Forall₂.nil

end

theorem forall₂_filterMap {β γ δ : Type*} {R : γ → δ → Prop} (f : β → Option γ) (p : β → Bool)
    (g : β → δ) : ∀ (l : List β), (∀ b ∈ l, (f b).isSome ↔ p b = true) →
      (∀ b ∈ l, ∀ e ∈ f b, R e (g b)) →
      List.Forall₂ R (l.filterMap f) ((l.filter p).map g)
  | [], _, _ => by simp
  | b :: l, h1, h2 => by
    have ih := forall₂_filterMap f p g l (fun b hb => h1 b (List.mem_cons_of_mem _ hb))
      (fun b hb => h2 b (List.mem_cons_of_mem _ hb))
    have hb1 := h1 b List.mem_cons_self
    rw [List.filterMap_cons, List.filter_cons]
    rcases hfb : f b with _ | e
    · have : p b = false := by
        rw [hfb] at hb1; simpa using hb1
      simpa [this] using ih
    · have : p b = true := by
        rw [hfb] at hb1; simpa using hb1
      simp only [this, ite_true, List.map_cons]
      exact List.Forall₂.cons (h2 b List.mem_cons_self e (by simp [hfb])) ih

/-- The prefix up to `t` of a strictly sorted list. -/
theorem filter_le_map_eq {α : Type*} [LinearOrder α] [DecidableEq α] (l : List α)
    (hl : l.Pairwise (· < ·)) {t : α} (ht : t ∈ l) :
    (l.filter fun v => decide (v ≤ t)).map (fun v => decide (v = t)) =
      List.replicate (l.idxOf t) false ++ [true] := by
  obtain ⟨s, s', rfl⟩ := List.append_of_mem ht
  rw [List.pairwise_append, List.pairwise_cons] at hl
  obtain ⟨_, ⟨h2, _⟩, h3⟩ := hl
  have hs : ∀ v ∈ s, v < t := fun v hv => h3 v hv t List.mem_cons_self
  have hs' : ∀ v ∈ s', t < v := h2
  have hnot : t ∉ s := fun h => lt_irrefl _ (hs t h)
  have e1 : s.filter (fun v => decide (v ≤ t)) = s :=
    List.filter_eq_self.mpr fun v hv => by simpa using (hs v hv).le
  have e2 : s'.filter (fun v => decide (v ≤ t)) = [] :=
    List.filter_eq_nil_iff.mpr fun v hv => by simpa using hs' v hv
  rw [List.filter_append, List.filter_cons, e1, e2]
  simp only [le_refl, decide_true, ite_true, List.map_append, List.map_cons,
    List.map_nil]
  have e3 : s.map (fun v => decide (v = t)) = List.replicate s.length false := by
    rw [List.map_eq_replicate_iff]
    intro v hv
    simpa using (hs v hv).ne
  rw [e3, List.idxOf_append_of_notMem hnot]
  simp

end Spec
