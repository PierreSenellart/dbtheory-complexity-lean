import Problem

namespace Proof
open Problem

theorem flatMap_attach_val {α β : Type*} (l : List α) (f : α → List β) :
    l.attach.flatMap (fun x => f x.1) = l.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  simp

namespace PTree
open Problem.PTree

theorem leaves_node_nil (a : Fact) : (PTree.node a []).leaves = [a] := by
  simp [PTree.leaves]

theorem leaves_node_cons (a : Fact) (c : PTree) (cs : List PTree) :
    (PTree.node a (c :: cs)).leaves = (c :: cs).flatMap PTree.leaves := by
  rw [PTree.leaves]
  exact flatMap_attach_val (c :: cs) PTree.leaves

end PTree
end Proof

namespace Proof.PTree
open Problem Problem.PTree

theorem if_neg' {c : Prop} [Decidable c] (h : ¬c) {α : Sort*} {t e : α} :
    (if c then t else e) = e := by simp [h]

/-- Number of nodes. -/
def size : Problem.PTree → ℕ
  | .node _ cs => 1 + (cs.attach.map fun c => size c.1).sum
decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega

theorem size_node (a : Fact) (cs : List Problem.PTree) :
    size (.node a cs) = 1 + (cs.map size).sum := by
  rw [size]
  congr 2
  simp

theorem size_pos (t : Problem.PTree) : 0 < size t := by
  cases t; rw [size_node]; omega

theorem size_lt_of_mem {a : Fact} {cs : List Problem.PTree} {c : Problem.PTree} (h : c ∈ cs) :
    size c < size (.node a cs) := by
  rw [size_node]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := size) h)
  omega

theorem Iso.refl : ∀ t : Problem.PTree, Iso t t
  | .node a cs => Iso.node a cs cs cs (List.Perm.refl _) (go cs)
where go : ∀ cs : List Problem.PTree, List.Forall₂ Iso cs cs
  | [] => .nil
  | c :: cs => .cons (Iso.refl c) (go cs)

theorem isSubtree_trans {t s u : Problem.PTree} (h1 : IsSubtree t s) (h2 : IsSubtree s u) :
    IsSubtree t u := by
  induction h1 with
  | refl => exact h2
  | child a cs c t hc _ ih => exact IsSubtree.child a cs c u hc (ih h2)

theorem size_le_of_isSubtree {t s : Problem.PTree} (h : IsSubtree t s) : size s ≤ size t := by
  induction h with
  | refl => exact le_rfl
  | child a cs c t hc _ ih => exact ih.trans (size_lt_of_mem hc).le

theorem isSubtree_of_mem {a : Fact} {cs : List Problem.PTree} {c s : Problem.PTree}
    (hc : c ∈ cs) (h : IsSubtree c s) : IsSubtree (.node a cs) s :=
  IsSubtree.child a cs c s hc h

theorem size_lt_of_isSubtree_child {a : Fact} {cs : List Problem.PTree} {c s : Problem.PTree}
    (hc : c ∈ cs) (h : IsSubtree c s) : size s < size (.node a cs) :=
  lt_of_le_of_lt (size_le_of_isSubtree h) (size_lt_of_mem hc)

theorem label_node (a : Fact) (cs : List Problem.PTree) : (PTree.node a cs).label = a := rfl
theorem children_node (a : Fact) (cs : List Problem.PTree) : (PTree.node a cs).children = cs := rfl

theorem leaves_node (a : Fact) (cs : List Problem.PTree) :
    (PTree.node a cs).leaves = if cs = [] then [a] else cs.flatMap PTree.leaves := by
  cases cs with
  | nil => simp [Proof.PTree.leaves_node_nil]
  | cons c cs => simp [Proof.PTree.leaves_node_cons]

theorem leafCount_node_nil (a α : Fact) :
    (PTree.node a []).leafCount α = if α = a then 1 else 0 := by
  simp [leafCount, Proof.PTree.leaves_node_nil, List.count_singleton]
  split_ifs <;> simp_all [eq_comm]

theorem leafCount_node_of_ne {a α : Fact} {cs : List Problem.PTree} (h : cs ≠ []) :
    (PTree.node a cs).leafCount α = (cs.map fun c => c.leafCount α).sum := by
  rw [leafCount, leaves_node, if_neg' h, List.count_flatMap]
  rfl

/-- Iso preserves size and the multiset of leaves. -/
theorem Iso.size_eq_and_perm : ∀ (n : ℕ) (t u : Problem.PTree), size t ≤ n → Iso t u →
    size t = size u ∧ t.leaves.Perm u.leaves
  | 0, t, _, h, _ => absurd h (by have := size_pos t; omega)
  | n + 1, .node a cs, .node b ds, hs, hiso => by
    cases hiso with
    | node _ _ _ ds' hperm hf =>
    have key : ∀ (cs ds' : List Problem.PTree), (∀ c ∈ cs, size c ≤ n) →
        List.Forall₂ Iso cs ds' →
        (cs.map size).sum = (ds'.map size).sum ∧
          (cs.flatMap PTree.leaves).Perm (ds'.flatMap PTree.leaves) ∧ (cs = [] ↔ ds' = []) := by
      intro cs ds' hcs hf
      induction hf with
      | nil => simp
      | @cons c d cs ds' hcd _ ih =>
        obtain ⟨h1, h2⟩ := Iso.size_eq_and_perm n c d (hcs c (by simp)) hcd
        obtain ⟨h3, h4, -⟩ := ih (fun c hc => hcs c (by simp [hc]))
        refine ⟨by simp [h1, h3], ?_, by simp⟩
        simp only [List.flatMap_cons]
        exact h2.append h4
    have hcs : ∀ c ∈ cs, size c ≤ n := fun c hc => by
      have := size_lt_of_mem (a := a) hc; omega
    obtain ⟨k1, k2, k3⟩ := key cs ds' hcs hf
    refine ⟨?_, ?_⟩
    · rw [size_node, size_node, k1, hperm.symm.map size |>.sum_eq]
    · rw [leaves_node, leaves_node]
      by_cases hc : cs = []
      · have : ds' = [] := k3.1 hc
        have : ds = [] := by subst this; exact List.Perm.nil_eq hperm.symm |>.symm
        simp [hc, this]
      · have hd' : ds' ≠ [] := fun h => hc (k3.2 h)
        have hd : ds ≠ [] := fun h => hd' (by subst h; exact List.Perm.nil_eq hperm |>.symm)
        rw [if_neg' hc, if_neg' hd]
        exact k2.trans (hperm.symm.flatMap_right _)

theorem Iso.size_eq {t u : Problem.PTree} (h : Iso t u) : size t = size u :=
  (Iso.size_eq_and_perm _ t u le_rfl h).1

theorem Iso.leaves_perm {t u : Problem.PTree} (h : Iso t u) : t.leaves.Perm u.leaves :=
  (Iso.size_eq_and_perm _ t u le_rfl h).2

theorem Iso.leafCount_eq {t u : Problem.PTree} (h : Iso t u) (α : Fact) :
    t.leafCount α = u.leafCount α :=
  (Iso.leaves_perm h).count_eq α

theorem Iso.label_eq {t u : Problem.PTree} (h : Iso t u) : t.label = u.label := by
  cases h; rfl

/-- All subtrees. -/
def subtrees : Problem.PTree → List Problem.PTree
  | .node a cs => .node a cs :: (cs.attach.flatMap fun c => subtrees c.1)
decreasing_by have := List.sizeOf_lt_of_mem c.2; simp_wf; omega

theorem subtrees_node (a : Fact) (cs : List Problem.PTree) :
    subtrees (.node a cs) = .node a cs :: cs.flatMap subtrees := by
  rw [subtrees]; congr 1; exact flatMap_attach_val cs subtrees

theorem mem_subtrees_iff : ∀ (t s : Problem.PTree), s ∈ subtrees t ↔ IsSubtree t s
  | .node a cs, s => by
    rw [subtrees_node, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨c, hc, hs⟩)
      · exact IsSubtree.refl _
      · exact IsSubtree.child a cs c s hc ((mem_subtrees_iff c s).1 hs)
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | child _ _ c _ hc hs => exact Or.inr ⟨c, hc, (mem_subtrees_iff c s).2 hs⟩
termination_by t => size t
decreasing_by all_goals exact size_lt_of_mem hc

theorem leaves_subset_of_isSubtree {t s : Problem.PTree} (h : IsSubtree t s) :
    ∀ α ∈ s.leaves, α ∈ t.leaves := by
  induction h with
  | refl => exact fun _ h => h
  | child a cs c t hc _ ih =>
    intro α hα
    have hne : cs ≠ [] := List.ne_nil_of_mem hc
    rw [leaves_node, if_neg' hne, List.mem_flatMap]
    exact ⟨c, hc, ih α hα⟩

end Proof.PTree
