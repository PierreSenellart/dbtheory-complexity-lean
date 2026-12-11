import Proof.Paths

/-!
# Trees with holes
-/

open Problem Spec

namespace Proof

/-- Trees with holes. -/
inductive HTree where
  | hole
  | node (l : Lbl) (v : ℕ) (cs : List HTree)

namespace HTree

/-- A tree without holes. -/
def lift : RTree → HTree
  | .node l v cs => .node l v (cs.map lift)

/-- Fill the holes with `s`. -/
def fill (s : RTree) : HTree → RTree
  | hole => s
  | node l v cs => .node l v (cs.map (fill s))

/-- The default tree with holes. -/
def dfltH : HTree := .node .root 0 []

/-- The subtree at a path. -/
def hsub : HTree → List ℕ → Option HTree
  | t, [] => some t
  | hole, _ :: _ => none
  | node _ _ cs, k :: p => if k < cs.length then hsub (cs.getD k dfltH) p else none

theorem fill_lift (s : RTree) : ∀ t : RTree, fill s (lift t) = t := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    simp only [lift, fill, List.map_map, RTree.node.injEq, true_and]
    conv_rhs => rw [← List.map_id cs]
    exact List.map_congr_left fun c hc => ih c hc

theorem hsub_lift : ∀ (p : List ℕ) (t : RTree), Valid t p →
    hsub (lift t) p = some (lift (sub t p))
  | [], t, _ => rfl
  | k :: p, .node l v cs, ⟨hk, hv⟩ => by
    simp only [lift, hsub, List.length_map, hk, ite_true, sub]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hk] at hv ⊢
    exact hsub_lift p _ hv

theorem hsub_lift_none : ∀ (p : List ℕ) (t : RTree), ¬Valid t p → hsub (lift t) p = none
  | [], t, h => absurd trivial h
  | k :: p, .node l v cs, h => by
    simp only [lift, hsub, List.length_map]
    split_ifs with hk
    · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
      apply hsub_lift_none
      intro hv
      exact h ⟨hk, by rwa [List.getD_eq_getElem _ _ hk]⟩
    · rfl

theorem lift_ne_hole (t : RTree) : lift t ≠ hole := by cases t; simp [lift]

/-- The path leads to a node. -/
def NodeAt (C : HTree) (p : List ℕ) : Prop := ∃ l v cs, hsub C p = some (node l v cs)
/-- The path leads to a hole. -/
def HoleAt (C : HTree) (p : List ℕ) : Prop := hsub C p = some hole

theorem hsub_hole_ext {C : HTree} {h : List ℕ} (hh : HoleAt C h) :
    ∀ r : List ℕ, r ≠ [] → hsub C (h ++ r) = none := by
  induction h generalizing C with
  | nil =>
    intro r hr
    simp only [HoleAt, hsub, Option.some.injEq] at hh
    subst hh
    obtain ⟨k, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    rfl
  | cons a h ih =>
    intro r hr
    cases C with
    | hole => rfl
    | node l v cs =>
      simp only [HoleAt, hsub] at hh
      simp only [List.cons_append, hsub]
      split_ifs at hh ⊢ with hk
      exact ih hh r hr

theorem hsub_append (C : HTree) : ∀ (p q : List ℕ),
    hsub C (p ++ q) = (hsub C p).bind (fun D => hsub D q) := by
  intro p
  induction p generalizing C with
  | nil => intro q; rfl
  | cons a p ih =>
    intro q
    cases C with
    | hole => rfl
    | node l v cs =>
      simp only [List.cons_append, hsub]
      split_ifs
      · exact ih _ q
      · rfl

/-- Holes are not prefixes of other nodes or holes. -/
theorem hole_prefix {C : HTree} {h p : List ℕ} (hh : HoleAt C h) (hp : (hsub C p).isSome)
    (hpre : h <+: p) : p = h := by
  obtain ⟨r, rfl⟩ := hpre
  by_cases hr : r = []
  · simp [hr]
  · rw [hsub_hole_ext hh r hr] at hp; simp at hp

/-- Valid paths of a filled tree. -/
theorem valid_fill (s : RTree) : ∀ (p : List ℕ) (C : HTree),
    Valid (fill s C) p ↔ NodeAt C p ∨ ∃ h q, HoleAt C h ∧ p = h ++ q ∧ Valid s q
  | [], C => by
    cases C with
    | hole => simp [NodeAt, HoleAt, hsub, Valid]
    | node l v cs => simp [NodeAt, hsub, Valid]
  | k :: p, hole => by
    simp only [fill, NodeAt, HoleAt]
    constructor
    · intro h
      exact Or.inr ⟨[], k :: p, rfl, rfl, h⟩
    · rintro (⟨_, _, _, h⟩ | ⟨h, q, hh, e, hq⟩)
      · simp [hsub] at h
      · cases h with
        | nil => simp at e; rw [e]; exact hq
        | cons a h => simp [hsub] at hh
  | k :: p, node l v cs => by
    simp only [fill, Valid, List.length_map]
    by_cases hk : k < cs.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, valid_fill s p cs[k]]
      simp only [hk, true_and, NodeAt, HoleAt, hsub, ite_true, List.getD_eq_getElem _ _ hk]
      constructor
      · rintro (h | ⟨h, q, hh, rfl, hq⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k :: h, q, by simp [hsub, hk, List.getD_eq_getElem _ _ hk, hh], rfl, hq⟩
      · rintro (h | ⟨h, q, hh, e, hq⟩)
        · exact Or.inl h
        · cases h with
          | nil =>
            simp [hsub] at hh
          | cons a h =>
            simp only [List.cons_append, List.cons.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            simp only [hsub, hk, ite_true, List.getD_eq_getElem _ _ hk] at hh
            exact Or.inr ⟨h, q, hh, rfl, hq⟩
    · simp only [hk, false_and, false_iff, not_or, not_exists, NodeAt, HoleAt, hsub, ite_false]
      refine ⟨by simp, ?_⟩
      rintro h q ⟨hh, e, -⟩
      cases h with
      | nil => simp [hsub] at hh
      | cons a h =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp [hsub, hk] at hh

theorem sub_fill_node (s : RTree) : ∀ (p : List ℕ) (C : HTree) (l : Lbl) (v : ℕ) (cs : List HTree),
    hsub C p = some (node l v cs) → sub (fill s C) p = .node l v (cs.map (fill s))
  | [], C, l, v, cs, h => by
    simp only [hsub, Option.some.injEq] at h; subst h; simp [sub, fill]
  | k :: p, hole, _, _, _, h => by simp [hsub] at h
  | k :: p, node l' v' cs', l, v, cs, h => by
    simp only [hsub] at h
    split_ifs at h with hk
    simp only [fill, sub]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hk] at h
    exact sub_fill_node s p _ l v cs h

theorem sub_fill_hole (s : RTree) : ∀ (h q : List ℕ) (C : HTree),
    HoleAt C h → sub (fill s C) (h ++ q) = sub s q
  | [], q, C, hh => by
    simp only [HoleAt, hsub, Option.some.injEq] at hh; subst hh; simp [sub, fill]
  | k :: h, q, hole, hh => by simp [HoleAt, hsub] at hh
  | k :: h, q, node l v cs, hh => by
    simp only [HoleAt, hsub] at hh
    split_ifs at hh with hk
    simp only [fill, List.cons_append, sub]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hk] at hh
    exact sub_fill_hole s h q _ hh

/-- All paths of nodes. -/
def nodePaths : HTree → List (List ℕ)
  | hole => []
  | node _ _ cs => [] :: (List.range cs.length).attach.flatMap fun ⟨k, hk⟩ =>
      (nodePaths (cs.getD k dfltH)).map (k :: ·)
  decreasing_by
    rw [List.mem_range] at hk
    rw [List.getD_eq_getElem _ _ hk]
    have := List.sizeOf_lt_of_mem (List.getElem_mem hk)
    simp only [node.sizeOf_spec]
    omega

theorem mem_nodePaths : ∀ (C : HTree) (p : List ℕ), p ∈ nodePaths C ↔ NodeAt C p
  | hole, p => by
    rw [nodePaths]
    simp only [List.not_mem_nil, false_iff, NodeAt]
    cases p <;> simp [hsub]
  | node l v cs, [] => by rw [nodePaths]; simp [NodeAt, hsub]
  | node l v cs, k :: p => by
    rw [nodePaths]
    simp only [List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_attach,
      true_and, Subtype.exists, List.mem_range, List.mem_map, List.cons.injEq]
    constructor
    · rintro ⟨k', hk', q, hq, rfl, rfl⟩
      have := (mem_nodePaths (cs.getD k' dfltH) q).mp hq
      obtain ⟨l', v', cs', h⟩ := this
      rw [List.getD_eq_getElem _ _ hk'] at h
      exact ⟨l', v', cs', by simp [hsub, hk', h]⟩
    · rintro ⟨l', v', cs', h⟩
      simp only [hsub] at h
      split_ifs at h with hk
      exact ⟨k, hk, p, (mem_nodePaths _ p).mpr ⟨l', v', cs', h⟩, rfl, rfl⟩
  termination_by C => sizeOf C
  decreasing_by
    all_goals
      first
      | (rw [List.getD_eq_getElem _ _ (by assumption)]
         have := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption : _ < cs.length))
         simp only [node.sizeOf_spec]; omega)
      | (simp only [node.sizeOf_spec]
         rw [List.getD_eq_getElem _ _ (by assumption)]
         have := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption : _ < cs.length))
         omega)

/-- All paths of holes. -/
def holePaths : HTree → List (List ℕ)
  | hole => [[]]
  | node _ _ cs => (List.range cs.length).attach.flatMap fun ⟨k, hk⟩ =>
      (holePaths (cs.getD k dfltH)).map (k :: ·)
  decreasing_by
    rw [List.mem_range] at hk
    rw [List.getD_eq_getElem _ _ hk]
    have := List.sizeOf_lt_of_mem (List.getElem_mem hk)
    simp only [node.sizeOf_spec]
    omega

end HTree

end Proof
