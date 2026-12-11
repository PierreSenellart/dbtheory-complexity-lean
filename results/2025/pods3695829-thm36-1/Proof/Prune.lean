import Proof.Datalog

/-!
# Pruning proof trees

A node with a single child which is internal adds no leaf. If the label of such a node
occurs again further down the chain of such nodes, the part of the chain in between can be
cut off without changing the root label, the leaves, or being a proof tree. In a tree with no
such repetition (`Proof.Pruned`), every label occurs at most `4 L` times on internal nodes,
where `L` is the number of leaves (`Proof.cntI_le_of_pruned`): this bounds the multiplicities
of the ground hyperedges used by some proof tree, as in Lemma 5.2 of the paper.
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem

/-- A tree is internal if its root has children. -/
def internal : PTree → Bool
  | .node _ [] => false
  | .node _ (_ :: _) => true

/-- The labels along the chain of single-internal-child nodes starting at the root. -/
def chain : PTree → List Fact
  | .node α [c] => if internal c then α :: chain c else [α]
  | .node α _ => [α]

/-- Descending along the chain to a node labeled `v`. -/
def cut (v : Fact) : PTree → PTree
  | .node α [c] => if α = v then .node α [c] else if internal c then cut v c else .node α [c]
  | t => t

/-- The node with label `α` over already pruned children. -/
def pruneNode (α : Fact) : List PTree → PTree
  | [c] => if internal c ∧ α ∈ chain c then cut α c else .node α [c]
  | cs => .node α cs

/-- Pruning a tree. -/
def prune : PTree → PTree
  | .node α cs => pruneNode α (cs.map prune)

/-- A tree with no repeated label on a chain of single-internal-child nodes. -/
inductive Pruned : PTree → Prop
  | mk (α : Fact) (cs : List PTree) : (∀ c ∈ cs, Pruned c) →
      (∀ c, cs = [c] → internal c = true → α ∉ chain c) → Pruned (.node α cs)

theorem chain_eq_single {α : Fact} {cs : List PTree} (h : ∀ c, cs = [c] → internal c = false) :
    chain (.node α cs) = [α] := by
  match cs, h with
  | [], _ => rfl
  | [c], h => simp [chain, h c rfl]
  | _ :: _ :: _, _ => rfl

theorem chain_unary {α : Fact} {c : PTree} (h : internal c = true) :
    chain (.node α [c]) = α :: chain c := by
  simp [chain, h]

theorem mem_chain_self (t : PTree) : t.label ∈ chain t := by
  match t with
  | .node α [c] =>
    by_cases h : internal c
    · simp [chain, h, PTree.label]
    · simp [chain, h, PTree.label]
  | .node α [] => simp [chain, PTree.label]
  | .node α (_ :: _ :: _) => simp [chain, PTree.label]

theorem leaves_unary (α : Fact) (c : PTree) : (PTree.node α [c]).leaves = c.leaves := by
  simp [PTree.leaves, PTree.leavesList]

theorem internal_iff (t : PTree) : internal t = true ↔ ∃ α c cs, t = .node α (c :: cs) := by
  match t with
  | .node α [] => simp [internal]
  | .node α (c :: cs) => simp [internal]

/-! ### Cutting -/

theorem cut_spec (v : Fact) : ∀ t : PTree, v ∈ chain t →
    (cut v t).label = v ∧ (cut v t).leaves = t.leaves ∧
      (∀ {P : Program} {D : List Fact}, IsProofTree P D t → IsProofTree P D (cut v t)) ∧
      (Pruned t → Pruned (cut v t))
  | .node α [c], hv => by
    by_cases hαv : α = v
    · subst hαv
      rw [cut, if_pos rfl]
      exact ⟨rfl, rfl, fun h => h, fun h => h⟩
    · by_cases hc : internal c
      · rw [chain_unary hc] at hv
        have hv' : v ∈ chain c := by
          rcases List.mem_cons.mp hv with h | h
          · exact absurd h.symm hαv
          · exact h
        obtain ⟨h1, h2, h3, h4⟩ := cut_spec v c hv'
        simp only [cut, hαv, hc, if_true, if_false]
        refine ⟨h1, by rw [h2, leaves_unary], fun hT => h3 ?_, fun hp => h4 ?_⟩
        · cases hT with
          | step _ _ _ _ _ _ _ _ _ hk => exact hk c List.mem_cons_self
        · cases hp with
          | mk _ _ hk _ => exact hk c List.mem_cons_self
      · simp [chain, hc] at hv
        exact absurd hv.symm hαv
  | .node α [], hv => by
    simp [chain] at hv
    subst hv
    exact ⟨rfl, rfl, fun h => h, fun h => h⟩
  | .node α (c₁ :: c₂ :: cs), hv => by
    simp [chain] at hv
    subst hv
    exact ⟨rfl, rfl, fun h => h, fun h => h⟩

/-! ### Pruning -/

theorem prune_node (α : Fact) (cs : List PTree) :
    prune (.node α cs) = pruneNode α (cs.map prune) := by
  rw [prune]

theorem prune_spec : ∀ t : PTree,
    (prune t).label = t.label ∧ (prune t).leaves = t.leaves ∧ Pruned (prune t) ∧
      (∀ {P : Program} {D : List Fact}, IsProofTree P D t → IsProofTree P D (prune t))
  | .node α cs => by
    have ih : ∀ c ∈ cs, (prune c).label = c.label ∧ (prune c).leaves = c.leaves ∧
        Pruned (prune c) ∧
        (∀ {P : Program} {D : List Fact}, IsProofTree P D c → IsProofTree P D (prune c)) :=
      fun c hc => prune_spec c
    rw [prune_node]
    -- the generic node over the pruned children
    have hgen : (PTree.node α (cs.map prune)).label = α ∧
        (PTree.node α (cs.map prune)).leaves = (PTree.node α cs).leaves ∧
        (∀ {P : Program} {D : List Fact}, IsProofTree P D (.node α cs) →
          IsProofTree P D (.node α (cs.map prune))) := by
      refine ⟨rfl, ?_, ?_⟩
      · by_cases hne : cs = []
        · subst hne; rfl
        · rw [leaves_node_of_ne hne, leaves_node_of_ne (by simpa using hne), List.flatMap_map]
          exact List.flatMap_congr fun c hc => (ih c hc).2.1
      · intro P D hT
        cases hT with
        | leaf _ hb hα => exact .leaf _ hb hα
        | step _ _ σ h hb hne hσ hhead hbody hk =>
          refine .step _ _ σ h hb (by simpa using hne) hσ hhead ?_ ?_
          · rw [hbody, List.map_map]
            exact List.map_congr_left fun c hc => ((ih c hc).1).symm
          · intro c hc
            obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
            exact (ih c₀ hc₀).2.2.2 (hk c₀ hc₀)
    have hprunedKids : ∀ c ∈ cs.map prune, Pruned c := by
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (ih c₀ hc₀).2.2.1
    match hcs : cs.map prune, hgen, hprunedKids with
    | [c], hgen, hpk =>
      simp only [pruneNode]
      by_cases hcut : internal c = true ∧ α ∈ chain c
      · rw [if_pos hcut]
        obtain ⟨h1, h2, h3, h4⟩ := cut_spec α c hcut.2
        refine ⟨h1, ?_, h4 (hpk c List.mem_cons_self), fun hT => h3 ?_⟩
        · rw [h2, ← leaves_unary α c]; exact hgen.2.1
        · have := hgen.2.2 hT
          cases this with
          | step _ _ _ _ _ _ _ _ _ hk => exact hk c List.mem_cons_self
      · rw [if_neg hcut]
        refine ⟨hgen.1, hgen.2.1, .mk _ _ hpk ?_, hgen.2.2⟩
        intro c' hc' hint hmem
        cases hc'
        exact hcut ⟨hint, hmem⟩
    | [], hgen, hpk =>
      simp only [pruneNode]
      exact ⟨hgen.1, hgen.2.1, .mk _ _ hpk (by simp), hgen.2.2⟩
    | c₁ :: c₂ :: cs', hgen, hpk =>
      simp only [pruneNode]
      exact ⟨hgen.1, hgen.2.1, .mk _ _ hpk (by simp), hgen.2.2⟩

/-! ### Counting -/

/-- `cs` is the list of children of a node with a single internal child. -/
def unaryList : List PTree → Bool
  | [c] => internal c
  | _ => false

/-- The number of internal nodes that do not have a single internal child. -/
def NU : PTree → ℕ
  | .node _ cs => (if cs ≠ [] ∧ unaryList cs = false then 1 else 0) + (cs.map NU).sum

theorem NU_node (α : Fact) (cs : List PTree) :
    NU (.node α cs) = (if cs ≠ [] ∧ unaryList cs = false then 1 else 0) + (cs.map NU).sum := by
  rw [NU]

theorem leaves_ne_nil : ∀ t : PTree, t.leaves ≠ []
  | .node α [] => by simp [PTree.leaves]
  | .node α (c :: cs) => by
    rw [leaves_node_of_ne (by simp), List.flatMap_cons]
    have := leaves_ne_nil c
    simp [this]

theorem NU_le : ∀ t : PTree, NU t + 1 ≤ 2 * t.leaves.length
  | .node α cs => by
    have ih : ∀ c ∈ cs, NU c + 1 ≤ 2 * c.leaves.length := fun c hc => NU_le c
    rw [NU_node]
    by_cases hne : cs = []
    · subst hne; simp [PTree.leaves]
    rw [leaves_node_of_ne hne, List.length_flatMap]
    have hsum : (cs.map NU).sum + cs.length ≤ 2 * (cs.map (fun c => c.leaves.length)).sum := by
      have : (cs.map NU).sum + cs.length = (cs.map (fun c => NU c + 1)).sum := by
        simp [List.sum_map_add]
      rw [this, ← List.sum_map_mul_left]
      exact List.sum_le_sum fun c hc => ih c hc
    match cs, hne, hsum, ih with
    | [c], _, hsum, ih =>
      by_cases hc : internal c
      · simp [unaryList, hc]
        simpa using ih c List.mem_cons_self
      · have hcl : c.leaves.length = 1 ∧ NU c = 0 := by
          match c, hc with
          | .node β [], _ => simp [PTree.leaves, NU]
        simp [unaryList, hc, hcl.1, hcl.2]
    | c₁ :: c₂ :: cs', _, hsum, _ =>
      simp only [unaryList, ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true]
      simp only [List.length_cons] at hsum
      omega

theorem cntI_pruned : ∀ t : PTree, Pruned t → ∀ v : Fact,
    cntI v t + (if internal t = true ∧ v ∉ chain t then 1 else 0) ≤ 2 * NU t
  | .node α cs, hp, v => by
    have ih : ∀ c ∈ cs, Pruned c → cntI v c + (if internal c = true ∧ v ∉ chain c then 1 else 0)
        ≤ 2 * NU c := fun c hc hpc => cntI_pruned c hpc v
    obtain ⟨_, _, hkids, hun⟩ := hp
    by_cases hne : cs = []
    · subst hne; simp [cntI_leaf, internal, NU_node]
    rw [cntI_node hne, NU_node]
    have hint : internal (.node α cs) = true := by
      obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne; rfl
    have e0 : (if internal (.node α cs) = true ∧ v ∉ chain (.node α cs) then 1 else 0) =
        (if v ∉ chain (.node α cs) then 1 else 0) := by
      rw [hint]; simp
    rw [e0]
    match cs, hne, ih, hkids, hun with
    | [c], _, ih, hkids, hun =>
      have ihc := ih c List.mem_cons_self (hkids c List.mem_cons_self)
      have hs1 : ([c].map (cntI v)).sum = cntI v c := by simp
      have hs2 : ([c].map NU).sum = NU c := by simp
      rw [hs1, hs2]
      by_cases hc : internal c = true
      · -- a single internal child
        have hα : α ∉ chain c := hun c rfl hc
        rw [chain_unary hc]
        have e3 : (if [c] ≠ [] ∧ unaryList [c] = false then 1 else 0) = 0 :=
          if_neg (by simp [unaryList, hc])
        rw [e3]
        by_cases hv : α = v
        · subst hv
          have e1 : (if α = α then 1 else 0) = 1 := if_pos rfl
          have e2 : (if α ∉ α :: chain c then 1 else 0) = 0 := if_neg (by simp)
          have e4 : (if internal c = true ∧ α ∉ chain c then 1 else 0) = 1 := if_pos ⟨hc, hα⟩
          rw [e1, e2]
          rw [e4] at ihc
          omega
        · have e1 : (if α = v then 1 else 0) = 0 := if_neg hv
          have e2 : (if v ∉ α :: chain c then 1 else 0) =
              (if internal c = true ∧ v ∉ chain c then 1 else 0) := by
            by_cases hvc : v ∈ chain c
            · rw [if_neg (by simp [hvc]), if_neg (by simp [hvc])]
            · rw [if_pos (by simp [hvc, Ne.symm hv]), if_pos ⟨hc, hvc⟩]
          rw [e1, e2]
          omega
      · -- a single child which is a leaf
        have hc' : internal c = false := by simpa using hc
        rw [chain_eq_single (by intro c' h; cases h; exact hc')]
        have e3 : (if [c] ≠ [] ∧ unaryList [c] = false then 1 else 0) = 1 :=
          if_pos (by simp [unaryList, hc'])
        rw [e3]
        have e4 : (if internal c = true ∧ v ∉ chain c then 1 else 0) = 0 := if_neg (by simp [hc'])
        rw [e4] at ihc
        by_cases hv : α = v
        · rw [if_pos hv, if_neg (by simp [hv])]; omega
        · rw [if_neg hv, if_pos (by simp [Ne.symm hv])]; omega
    | c₁ :: c₂ :: cs', _, ih, hkids, _ =>
      rw [chain_eq_single (by intro c' h; simp at h)]
      have hle : ((c₁ :: c₂ :: cs').map (cntI v)).sum ≤
          ((c₁ :: c₂ :: cs').map (fun c => 2 * NU c)).sum := by
        apply List.sum_le_sum
        intro c hc
        have := ih c hc (hkids c hc)
        omega
      rw [List.sum_map_mul_left] at hle
      have e3 : (if c₁ :: c₂ :: cs' ≠ [] ∧ unaryList (c₁ :: c₂ :: cs') = false then 1 else 0)
          = 1 := if_pos ⟨by simp, rfl⟩
      rw [e3]
      by_cases hv : α = v
      · rw [if_pos hv, if_neg (by simp [hv])]; omega
      · rw [if_neg hv, if_pos (by simp [Ne.symm hv])]; omega

/-- **The bound on the number of occurrences of a label in a pruned tree.** -/
theorem cntI_le_of_pruned {t : PTree} (hp : Pruned t) (v : Fact) :
    cntI v t + 2 ≤ 4 * t.leaves.length := by
  have h1 := cntI_pruned t hp v
  have h2 := NU_le t
  omega

end Proof
