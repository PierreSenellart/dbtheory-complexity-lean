import Problem

/-!
# Generic lemmas on proof trees
-/

namespace Problem

@[simp] theorem PTree.leaves_nil (a : Fact) : (PTree.node a []).leaves = [a] := by
  simp [PTree.leaves]

@[simp] theorem PTree.leaves_cons (a : Fact) (c : PTree) (cs : List PTree) :
    (PTree.node a (c :: cs)).leaves = c.leaves ++ PTree.leavesList cs := by
  simp [PTree.leaves]

@[simp] theorem PTree.leavesList_nil : PTree.leavesList [] = [] := by
  simp [PTree.leavesList]

@[simp] theorem PTree.leavesList_cons (c : PTree) (cs : List PTree) :
    PTree.leavesList (c :: cs) = c.leaves ++ PTree.leavesList cs := by
  simp [PTree.leavesList]

theorem PTree.leavesList_eq : ∀ cs : List PTree, PTree.leavesList cs = (cs.map PTree.leaves).flatten
  | [] => by simp [PTree.leavesList]
  | c :: cs => by simp [PTree.leavesList, PTree.leavesList_eq cs]

theorem PTree.leaves_node {a : Fact} {cs : List PTree} (h : cs ≠ []) :
    (PTree.node a cs).leaves = (cs.map PTree.leaves).flatten := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => rw [PTree.leaves_cons, PTree.leavesList_eq]; simp

@[simp] theorem PTree.label_node (a : Fact) (cs : List PTree) : (PTree.node a cs).label = a := rfl

/-- `T` is non-recursive and no node of `T` is labeled with a fact of `P`. -/
def Avoid (P : List Fact) (T : PTree) : Prop := NonRecursive T ∧ ∀ q ∈ P, ¬ Occurs q T

theorem Avoid.root {P : List Fact} {a : Fact} {cs : List PTree} (h : Avoid P (.node a cs)) :
    a ∉ P := fun ha => h.2 a ha (Occurs.root a cs)

theorem Avoid.label_notMem {P : List Fact} {T : PTree} (h : Avoid P T) : T.label ∉ P := by
  obtain ⟨a, cs⟩ := T
  exact h.root

theorem Avoid.child {P : List Fact} {a : Fact} {cs : List PTree} (h : Avoid P (.node a cs))
    {c : PTree} (hc : c ∈ cs) : Avoid (a :: P) c := by
  obtain ⟨hnr, hocc⟩ := h
  cases hnr with
  | node _ _ hna hnr =>
    refine ⟨hnr c hc, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hna c hc
    · exact fun hocc' => hocc q hq (Occurs.child q a cs c hc hocc')

theorem Avoid.of_children {P : List Fact} {a : Fact} {cs : List PTree} (ha : a ∉ P)
    (h : ∀ c ∈ cs, Avoid (a :: P) c) : Avoid P (.node a cs) := by
  refine ⟨NonRecursive.node a cs (fun c hc hocc => (h c hc).2 a (by simp) hocc)
    (fun c hc => (h c hc).1), fun q hq hocc => ?_⟩
  cases hocc with
  | root => exact ha hq
  | child _ _ c hc hocc => exact (h c hc).2 q (List.mem_cons_of_mem _ hq) hocc

theorem avoid_nil_iff {T : PTree} : Avoid [] T ↔ NonRecursive T := by
  simp [Avoid]

theorem IsProofTree.inv {Q : Param} {D : Finset Fact} {a : Fact} {cs : List PTree}
    (h : IsProofTree Q D (.node a cs)) :
    (cs = [] ∧ a ∈ D ∧ InBase Q D a) ∨
      (cs ≠ [] ∧ InBase Q D a ∧ ∃ σ ∈ Q.program, ∃ g : ℕ → ℕ, a = σ.head.inst g ∧
        cs.map PTree.label = σ.body.map (RAtom.inst g) ∧ ∀ c ∈ cs, IsProofTree Q D c) := by
  cases h with
  | leaf _ hb hD => exact Or.inl ⟨rfl, hD, hb⟩
  | step _ _ σ g hb hne hσ ha hcs hc => exact Or.inr ⟨hne, hb, σ, hσ, g, ha, hcs, hc⟩

theorem IsProofTree.children {Q : Param} {D : Finset Fact} {a : Fact} {cs : List PTree}
    (h : IsProofTree Q D (.node a cs)) : ∀ c ∈ cs, IsProofTree Q D c := by
  rcases h.inv with ⟨rfl, -⟩ | ⟨-, -, -, -, -, -, -, h⟩
  · simp
  · exact h

theorem IsProofTree.inBase {Q : Param} {D : Finset Fact} {T : PTree}
    (h : IsProofTree Q D T) : InBase Q D T.label := by
  cases h with
  | leaf _ hb _ => exact hb
  | step _ _ _ _ hb => exact hb

theorem IsProofTree.leaves_mem {Q : Param} {D : Finset Fact} {T : PTree}
    (h : IsProofTree Q D T) : ∀ f ∈ T.leaves, f ∈ D := by
  induction h with
  | leaf a _ hD => intro f hf; simp at hf; subst hf; exact hD
  | step a cs σ g _ hne _ _ _ _ ih =>
    intro f hf
    rw [PTree.leaves_node hne] at hf
    obtain ⟨l, hl, hfl⟩ := List.mem_flatten.1 hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
    exact ih c hc f hfl

end Problem
