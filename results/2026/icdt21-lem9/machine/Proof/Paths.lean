import Proof.Canonical

namespace Proof
open Problem Spec

variable {q : Instance}

/-- The graph of the equalities of `Φ₁`. -/
def eqGraph (q : Instance) : SimpleGraph Term := SimpleGraph.fromRel (fun x y => (x, y) ∈ q.eqs)

theorem reachable_of_eqv {s t : Term} (h : Eqv q s t) : (eqGraph q).Reachable s t := by
  induction h with
  | rel x y hxy =>
    by_cases hne : x = y
    · subst hne; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl hxy⟩)
  | refl => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem chain_tail_mem {R : Term → Term → Prop} {S : Term → Prop}
    (hR : ∀ x y, R x y → S x ∧ S y) :
    ∀ (a : Term) (l : List Term), List.IsChain R (a :: l) → ∀ x ∈ l, S x
  | _, [], _, x, hx => by simp at hx
  | a, b :: l, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hR _ _ h.1).2
    · exact chain_tail_mem hR b l h.2 x hx

/-- A short path between equivalent terms. -/
theorem short_path {s t : Term} (h : Eqv q s t) :
    ∃ P : List Term, validPath q P = true ∧ P.head? = some s ∧ P.reverse.head? = some t ∧
      P.Nodup ∧ ∀ x ∈ P, x = s ∨ x ∈ posTerms q := by
  obtain ⟨p⟩ := reachable_of_eqv h
  let P := p.toPath
  have hchain : List.IsChain (fun x y => (x, y) ∈ q.eqs ∨ (y, x) ∈ q.eqs) P.1.support :=
    (SimpleGraph.Walk.isChain_adj_support P.1).imp fun a b hab =>
      ((SimpleGraph.fromRel_adj _ _ _).1 hab).2
  have hhead : P.1.support.head? = some s := by
    rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.head_support]
  refine ⟨P.1.support, validPath_iff.2 hchain, hhead, ?_, P.2.support_nodup, ?_⟩
  · rw [List.head?_reverse, List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]
  · intro x hx
    obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.1 hhead
    rw [htl] at hx hchain
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl rfl
    · right
      refine chain_tail_mem (S := fun x => x ∈ posTerms q) (fun x y hxy => ?_) _ _ hchain x hx
      rcases hxy with hxy | hxy
      · exact ⟨mem_posTerms.2 (Or.inr ⟨_, hxy, Or.inl rfl⟩),
          mem_posTerms.2 (Or.inr ⟨_, hxy, Or.inr rfl⟩)⟩
      · exact ⟨mem_posTerms.2 (Or.inr ⟨_, hxy, Or.inr rfl⟩),
          mem_posTerms.2 (Or.inr ⟨_, hxy, Or.inl rfl⟩)⟩

open Classical in
/-- A chosen path: a short path if the terms are equivalent, `[s]` otherwise. -/
noncomputable def pathOf (q : Instance) (s t : Term) : List Term :=
  if h : Eqv q s t then Classical.choose (short_path h) else [s]

theorem pathOf_valid (s t : Term) : validPath q (pathOf q s t) = true := by
  unfold pathOf; split_ifs with h
  · exact (Classical.choose_spec (short_path h)).1
  · simp [validPath]

theorem pathOf_conn {s t : Term} (h : Eqv q s t) :
    (pathOf q s t).head? = some s ∧ (pathOf q s t).reverse.head? = some t := by
  unfold pathOf; rw [dite_eq_left h]
  exact ⟨(Classical.choose_spec (short_path h)).2.1, (Classical.choose_spec (short_path h)).2.2.1⟩

theorem pathOf_nodup (s t : Term) : (pathOf q s t).Nodup := by
  unfold pathOf; split_ifs with h
  · exact (Classical.choose_spec (short_path h)).2.2.2.1
  · simp

theorem pathOf_mem (s t : Term) : ∀ x ∈ pathOf q s t, x = s ∨ x ∈ posTerms q := by
  unfold pathOf; split_ifs with h
  · exact (Classical.choose_spec (short_path h)).2.2.2.2
  · simp

theorem lookupG_map (f : Term → Term) :
    ∀ (L : List Term) (t : Term), t ∈ L → lookupG (L.map (fun u => (u, f u))) t = f t
  | [], _, ht => by simp at ht
  | u :: L, t, ht => by
    by_cases hu : u = t
    · subst hu; simp [lookupG]
    · have ht' : t ∈ L := by
        rcases List.mem_cons.1 ht with h | h
        · exact (hu h.symm).elim
        · exact h
      have := lookupG_map f L t ht'
      simp only [lookupG, List.map_cons, List.find?_cons, hu] at this ⊢
      exact this

theorem conn_of_mem {paths : List (List Term)} {s t : Term} (h : Eqv q s t)
    (hm : pathOf q s t ∈ paths) : conn paths s t = true := by
  simp only [conn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨_, hm, pathOf_conn h⟩

end Proof
