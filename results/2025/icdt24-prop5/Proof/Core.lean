import Problem

/-!
# The combinatorial core of the reduction (Proposition 5)

The trees of the reduction from VERTEX COVER, following the binary-alphabet version of the
paper's construction (Appendix A.1), with *combs* instead of full binary trees (a comb is
first-order definable along a linear order, a full binary tree of logarithmic depth is not).

The vertices are `0, …, K`. For an edge `(a, b)`:

* the *code* `T a b` of the edge is a comb (spine labelled `true`) whose `i`-th leaf is labelled
  `true` iff `i ∈ {a, b}`; it is the target tree;
* the source tree `S a b` is a comb (spine labelled `false`) whose `i`-th tooth is a copy of
  `T a b` if `i ∈ {a, b}` and a leaf labelled `false` otherwise.

The transformation selecting the vertex `c` has as body the comb whose teeth are the tree
variables `0, …, K`, and as head the tree variable `c`.

The key lemma `common_vertex` states that all the edges explained (at the root) by one
transformation share a vertex.
-/

namespace Prop5

open Problem OTree

/-! ## Subtrees at paths -/

/-- The subtree at a (forward) path: `i :: p` goes to the `i`-th child, then follows `p`. -/
def sub {α : Type} : OTree α → List ℕ → Option (OTree α)
  | t, [] => some t
  | t, i :: p => (t.children[i]?).bind fun c => sub c p

section Sub

variable {α : Type}

@[simp] theorem sub_nil (t : OTree α) : sub t [] = some t := rfl

theorem sub_cons (t : OTree α) (i : ℕ) (p : List ℕ) :
    sub t (i :: p) = (t.children[i]?).bind fun c => sub c p := rfl

theorem sub_append (t : OTree α) (p q : List ℕ) :
    sub t (p ++ q) = (sub t p).bind fun u => sub u q := by
  induction p generalizing t with
  | nil => simp
  | cons i p ih =>
    simp only [List.cons_append, sub_cons]
    cases t.children[i]? <;> simp [ih]

theorem sub_prefix {t u : OTree α} {p q : List ℕ} (h : sub t (p ++ q) = some u) :
    ∃ v, sub t p = some v ∧ sub v q = some u := by
  rw [sub_append] at h
  cases hp : sub t p with
  | none => simp [hp] at h
  | some v => exact ⟨v, rfl, by simpa [hp] using h⟩

theorem sub_leaf {a : α} {p : List ℕ} {u : OTree α} (h : sub (.node a []) p = some u) :
    p = [] ∧ u = .node a [] := by
  cases p with
  | nil => simp at h; exact ⟨rfl, h.symm⟩
  | cons i p => simp [sub_cons, OTree.children] at h

mutual
theorem mem_subtrees_iff : ∀ (t u : OTree α), u ∈ subtrees t ↔ ∃ p, sub t p = some u
  | .node a cs, u => by
    rw [subtrees, List.mem_cons, mem_subtreesList_iff cs u]
    constructor
    · rintro (rfl | ⟨i, c, p, hc, hp⟩)
      · exact ⟨[], rfl⟩
      · exact ⟨i :: p, by simp [sub_cons, OTree.children, hc, hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => left; simp at hp; exact hp.symm
      | cons i p =>
        right
        rw [sub_cons] at hp
        cases hc : (OTree.node a cs).children[i]? with
        | none => simp [hc] at hp
        | some c =>
          simp only [hc, Option.bind_some] at hp
          exact ⟨i, c, p, hc, hp⟩

theorem mem_subtreesList_iff : ∀ (cs : List (OTree α)) (u : OTree α),
    u ∈ subtreesList cs ↔ ∃ (i : ℕ) (c : OTree α) (p : List ℕ), cs[i]? = some c ∧ sub c p = some u
  | [], u => by simp [subtreesList]
  | c :: cs, u => by
    rw [subtreesList, List.mem_append, mem_subtrees_iff c u, mem_subtreesList_iff cs u]
    constructor
    · rintro (⟨p, hp⟩ | ⟨i, c', p, hc, hp⟩)
      · exact ⟨0, c, p, rfl, hp⟩
      · exact ⟨i + 1, c', p, by simpa using hc, hp⟩
    · rintro ⟨i, c', p, hc, hp⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
        subst hc
        exact Or.inl ⟨p, hp⟩
      | succ i => exact Or.inr ⟨i, c', p, by simpa using hc, hp⟩
end

theorem numNodes_le_list {c : OTree α} {cs : List (OTree α)} (h : c ∈ cs) :
    numNodes c ≤ numNodesList cs := by
  induction cs with
  | nil => simp at h
  | cons d ds ih =>
    rw [numNodesList]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem numNodes_child_lt {t c : OTree α} {i : ℕ} (h : t.children[i]? = some c) :
    numNodes c < numNodes t := by
  obtain ⟨a, cs⟩ := t
  have hm : c ∈ cs := List.mem_of_getElem? h
  have := numNodes_le_list hm
  rw [numNodes]
  omega

theorem numNodes_sub_le {t u : OTree α} {p : List ℕ} (h : sub t p = some u) :
    numNodes u ≤ numNodes t := by
  induction p generalizing t with
  | nil => simp at h; rw [h]
  | cons i p ih =>
    rw [sub_cons] at h
    cases hc : t.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      exact (ih h).trans (numNodes_child_lt hc).le

theorem numNodes_sub_lt {t u : OTree α} {p : List ℕ} (h : sub t p = some u) (hp : p ≠ []) :
    numNodes u < numNodes t := by
  cases p with
  | nil => exact absurd rfl hp
  | cons i p =>
    rw [sub_cons] at h
    cases hc : t.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      exact lt_of_le_of_lt (numNodes_sub_le h) (numNodes_child_lt hc)

theorem sub_self_eq_nil {t : OTree α} {p : List ℕ} (h : sub t p = some t) : p = [] := by
  by_contra hp
  exact lt_irrefl _ (numNodes_sub_lt h hp)

end Sub

/-! ## Combs -/

section Comb

variable {α : Type}

/-- A comb: the spine node `i` is labelled `s` and has as children the tooth `f i` and, unless
it is the last one (`k = 0`), the spine node `i + 1`. `k` is the number of spine nodes after
the first one. -/
def combK (s : α) (f : ℕ → OTree α) : ℕ → ℕ → OTree α
  | 0, i => .node s [f i]
  | k + 1, i => .node s [f i, combK s f k (i + 1)]

theorem combK_label (s : α) (f : ℕ → OTree α) (k i : ℕ) : (combK s f k i).label = s := by
  cases k <;> rfl

theorem combK_children (s : α) (f : ℕ → OTree α) (k i : ℕ) :
    (combK s f k i).children = f i :: (if k = 0 then [] else [combK s f (k - 1) (i + 1)]) := by
  cases k <;> rfl

/-- The path to the spine node `j`. -/
def spine (j : ℕ) : List ℕ := List.replicate j 1

/-- The path to the tooth `j`. -/
def pos (j : ℕ) : List ℕ := spine j ++ [0]

theorem sub_combK_spine (s : α) (f : ℕ → OTree α) :
    ∀ (k i j : ℕ), j ≤ k → sub (combK s f k i) (spine j) = some (combK s f (k - j) (i + j))
  | k, i, 0, _ => by simp [spine]
  | 0, i, j + 1, h => by omega
  | k + 1, i, j + 1, h => by
    rw [spine, List.replicate_succ, sub_cons]
    simp only [combK, OTree.children, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some]
    rw [← spine, sub_combK_spine s f k (i + 1) j (by omega)]
    congr 2 <;> omega

theorem sub_combK_tooth (s : α) (f : ℕ → OTree α) (k i j : ℕ) (h : j ≤ k) (r : List ℕ) :
    sub (combK s f k i) (spine j ++ 0 :: r) = sub (f (i + j)) r := by
  rw [sub_append, sub_combK_spine s f k i j h]
  simp only [Option.bind_some, sub_cons, combK_children, List.getElem?_cons_zero]

theorem sub_combK_pos (s : α) (f : ℕ → OTree α) (k i j : ℕ) (h : j ≤ k) :
    sub (combK s f k i) (pos j) = some (f (i + j)) := by
  rw [pos, sub_combK_tooth s f k i j h]
  rfl

/-- Every node of a comb is a spine node or lies in a tooth. -/
theorem sub_combK_cases (s : α) (f : ℕ → OTree α) :
    ∀ (k i : ℕ) (q : List ℕ) (u : OTree α), sub (combK s f k i) q = some u →
      (∃ j ≤ k, q = spine j ∧ u = combK s f (k - j) (i + j)) ∨
      (∃ j ≤ k, ∃ r, q = spine j ++ 0 :: r ∧ sub (f (i + j)) r = some u)
  | k, i, [], u, h => by
    left
    simp at h
    exact ⟨0, by omega, rfl, by simp [h]⟩
  | k, i, 0 :: r, u, h => by
    right
    refine ⟨0, by omega, r, rfl, ?_⟩
    rw [sub_cons, combK_children] at h
    simpa using h
  | 0, i, (m + 1) :: r, u, h => by
    rw [sub_cons, combK_children] at h
    simp at h
  | k + 1, i, 1 :: r, u, h => by
    rw [sub_cons, combK_children] at h
    simp only [Nat.add_one_ne_zero, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some, Nat.add_sub_cancel] at h
    rcases sub_combK_cases s f k (i + 1) r u h with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, r', rfl, hr⟩
    · left
      exact ⟨j + 1, by omega, rfl, by congr 1 <;> omega⟩
    · right
      refine ⟨j + 1, by omega, r', rfl, ?_⟩
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact hr
  | k + 1, i, (m + 2) :: r, u, h => by
    rw [sub_cons, combK_children] at h
    simp at h

end Comb

/-! ## Instantiation of patterns along paths -/

section Inst

/-- A pattern node that is not labelled by a tree variable. -/
def NonT (s : Pattern) : Prop := ∀ X, s.label ≠ .tvar X

theorem instantiateList_eq_map (θ : Valuation) (cs : List Pattern) :
    instantiateList θ cs = cs.map (instantiate θ) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [instantiateList, ih, List.map_cons]

theorem isTreePattern_iff (σ : Pattern) :
    IsTreePattern σ ↔ ∀ p u, sub σ p = some u → ∀ X, u.label = .tvar X → u.children = [] := by
  constructor
  · intro h p u hu X hX
    exact h u ((mem_subtrees_iff σ u).mpr ⟨p, hu⟩) X hX
  · intro h u hu X hX
    obtain ⟨p, hp⟩ := (mem_subtrees_iff σ u).mp hu
    exact h p u hp X hX

theorem nonT_of_child {σ : Pattern} (hσ : IsTreePattern σ) {p : List ℕ} {s : Pattern}
    (hs : sub σ p = some s) {i : ℕ} {c : Pattern} (hc : s.children[i]? = some c) : NonT s := by
  intro X hX
  have := (isTreePattern_iff σ).mp hσ p s hs X hX
  rw [this] at hc
  simp at hc

theorem nonT_of_sub_ne_nil {σ : Pattern} (hσ : IsTreePattern σ) {p r : List ℕ} {s u : Pattern}
    (hs : sub σ p = some s) (hu : sub s r = some u) (hr : r ≠ []) : NonT s := by
  cases r with
  | nil => exact absurd rfl hr
  | cons i r =>
    rw [sub_cons] at hu
    cases hc : s.children[i]? with
    | none => simp [hc] at hu
    | some c => exact nonT_of_child hσ hs hc

theorem instantiate_nonT_node (θ : Valuation) {l : PLabel} {cs : List Pattern}
    (h : ∀ X, l ≠ .tvar X) :
    instantiate θ (.node l cs) =
      .node (match l with | .sym a => a | .nvar x => θ.nv x | .tvar _ => false)
        (cs.map (instantiate θ)) := by
  cases l with
  | sym a => rw [instantiate, instantiateList_eq_map]
  | nvar x => rw [instantiate, instantiateList_eq_map]
  | tvar X => exact absurd rfl (h X)

theorem children_instantiate_nonT (θ : Valuation) {s : Pattern} (h : NonT s) :
    (instantiate θ s).children = s.children.map (instantiate θ) := by
  obtain ⟨l, cs⟩ := s
  rw [instantiate_nonT_node θ (l := l) (cs := cs) h]
  rfl

/-- Instantiation commutes with taking subtrees at paths of the pattern. -/
theorem sub_instantiate (θ : Valuation) :
    ∀ (p : List ℕ) (σ : Pattern) (s : Pattern), IsTreePattern σ → sub σ p = some s →
      sub (instantiate θ σ) p = some (instantiate θ s)
  | [], σ, s, _, h => by simp at h; simp [h]
  | i :: p, σ, s, hσ, h => by
    rw [sub_cons] at h
    cases hc : σ.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      have hn : NonT σ := nonT_of_child hσ (p := []) rfl hc
      have hcσ : IsTreePattern c := by
        rw [isTreePattern_iff] at hσ ⊢
        intro q u hu X hX
        exact hσ (i :: q) u (by rw [sub_cons, hc]; simpa using hu) X hX
      rw [sub_cons, children_instantiate_nonT θ hn, List.getElem?_map, hc]
      simpa using sub_instantiate θ p c s hcσ h

/-- Tracing a node of an instantiated pattern back to the pattern: either the path stays in
the non-tree-variable part of the pattern, or it enters the value of a tree variable. -/
theorem sub_instantiate_cases (θ : Valuation) :
    ∀ (p : List ℕ) (σ : Pattern) (t : STree), sub (instantiate θ σ) p = some t →
      (∃ s, sub σ p = some s ∧ NonT s) ∨
      (∃ h r Y cs, p = h ++ r ∧ sub σ h = some (.node (.tvar Y) cs) ∧
        sub (θ.tv Y) r = some t)
  | p, .node (.tvar Y) cs, t, h => by
    right
    exact ⟨[], p, Y, cs, rfl, rfl, by simpa [instantiate] using h⟩
  | [], .node (.sym a) cs, t, h => Or.inl ⟨_, rfl, fun X hX => by cases hX⟩
  | [], .node (.nvar x) cs, t, h => Or.inl ⟨_, rfl, fun X hX => by cases hX⟩
  | i :: p, .node (.sym a) cs, t, h => by
    rw [sub_cons, children_instantiate_nonT θ (s := .node (.sym a) cs) (fun X hX => by cases hX),
      List.getElem?_map] at h
    cases hc : cs[i]? with
    | none => simp [OTree.children, hc] at h
    | some c =>
      simp only [OTree.children, hc, Option.map_some, Option.bind_some] at h
      rcases sub_instantiate_cases θ p c t h with ⟨s, hs, hn⟩ | ⟨h', r, Y, cs', hp, hY, hr⟩
      · exact Or.inl ⟨s, by rw [sub_cons]; simpa [OTree.children, hc] using hs, hn⟩
      · exact Or.inr ⟨i :: h', r, Y, cs', by simp [hp],
          by rw [sub_cons]; simpa [OTree.children, hc] using hY, hr⟩
  | i :: p, .node (.nvar x) cs, t, h => by
    rw [sub_cons, children_instantiate_nonT θ (s := .node (.nvar x) cs) (fun X hX => by cases hX),
      List.getElem?_map] at h
    cases hc : cs[i]? with
    | none => simp [OTree.children, hc] at h
    | some c =>
      simp only [OTree.children, hc, Option.map_some, Option.bind_some] at h
      rcases sub_instantiate_cases θ p c t h with ⟨s, hs, hn⟩ | ⟨h', r, Y, cs', hp, hY, hr⟩
      · exact Or.inl ⟨s, by rw [sub_cons]; simpa [OTree.children, hc] using hs, hn⟩
      · exact Or.inr ⟨i :: h', r, Y, cs', by simp [hp],
          by rw [sub_cons]; simpa [OTree.children, hc] using hY, hr⟩

theorem mem_labels_iff {α : Type} (t : OTree α) (l : α) :
    l ∈ labels t ↔ ∃ p u, sub t p = some u ∧ u.label = l := by
  rw [labels, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨p, hp⟩ := (mem_subtrees_iff t u).mp hu
    exact ⟨p, u, hp, rfl⟩
  · rintro ⟨p, u, hp, rfl⟩
    exact ⟨u, (mem_subtrees_iff t u).mpr ⟨p, hp⟩, rfl⟩

end Inst

/-! ## Contexts -/

theorem sameContext_root {t t' u u' : STree} (h : SameContext t t' u u')
    (hl : t.label ≠ t'.label) : u = t ∧ u' = t' := by
  cases h with
  | here => exact ⟨rfl, rfl⟩
  | child a ls rs c c' u u' _ => exact absurd rfl hl

/-! ## The trees of the reduction -/

section Trees

variable (K : ℕ)

/-- A leaf. -/
def leaf (b : Bool) : STree := .node b []

/-- The teeth of the code of the edge `(a, b)`. -/
def lf (a b : ℕ) (i : ℕ) : STree := leaf (decide (i = a ∨ i = b))

/-- The code of the edge `(a, b)`, also the target tree of its example pair. -/
def T (a b : ℕ) : STree := combK true (lf a b) K 0

/-- The teeth of the source tree of the edge `(a, b)`. -/
def g (a b : ℕ) (i : ℕ) : STree := if i = a ∨ i = b then T K a b else leaf false

/-- The source tree of the example pair of the edge `(a, b)`. -/
def S (a b : ℕ) : STree := combK false (g K a b) K 0

/-- The transformation `ρ` explains the pair of the edge `(a, b)` at the root. -/
def Expl (ρ : Transformation) (a b : ℕ) : Prop :=
  ∃ θ : Valuation, instantiate θ ρ.body = S K a b ∧ instantiate θ ρ.head = T K a b

/-- `t` has a node labelled `true`. -/
def HasTrue (t : STree) : Prop := ∃ p u, sub t p = some u ∧ u.label = true

theorem not_hasTrue_leaf : ¬ HasTrue (leaf false) := by
  rintro ⟨p, u, hp, hu⟩
  obtain ⟨-, rfl⟩ := sub_leaf hp
  simp [OTree.label] at hu

theorem hasTrue_combK_false {f : ℕ → STree} {k i : ℕ} (h : HasTrue (combK false f k i)) :
    ∃ j ≤ k, HasTrue (f (i + j)) := by
  obtain ⟨p, u, hp, hu⟩ := h
  rcases sub_combK_cases false f k i p u hp with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, r, rfl, hr⟩
  · simp [combK_label] at hu
  · exact ⟨j, hj, r, u, hr, hu⟩

theorem T_label (a b : ℕ) : (T K a b).label = true := combK_label _ _ _ _

theorem S_label (a b : ℕ) : (S K a b).label = false := combK_label _ _ _ _

theorem T_ne_leaf (a b : ℕ) : T K a b ≠ leaf false := by
  intro h
  have := T_label K a b
  rw [h] at this
  simp [leaf, OTree.label] at this

theorem sub_S_pos {a b i : ℕ} (hi : i ≤ K) : sub (S K a b) (pos i) = some (g K a b i) := by
  rw [S, sub_combK_pos _ _ _ _ _ hi, Nat.zero_add]

theorem sub_T_pos {a b i : ℕ} (hi : i ≤ K) : sub (T K a b) (pos i) = some (lf a b i) := by
  rw [T, sub_combK_pos _ _ _ _ _ hi, Nat.zero_add]

theorem g_of_mem {a b i : ℕ} (h : i = a ∨ i = b) : g K a b i = T K a b := by
  simp [g, h]

theorem g_of_not_mem {a b i : ℕ} (h : ¬ (i = a ∨ i = b)) : g K a b i = leaf false := by
  simp only [g, ite_eq_right_iff]
  exact fun h' => absurd h' h

/-- If the body has a non-tree-variable node at the tooth `i` and explains an edge containing
`i`, then every edge it explains contains `i`. -/
theorem lemA {ρ : Transformation} (hv : ρ.Valid) {i a0 b0 : ℕ} (hi : i = a0 ∨ i = b0)
    (hiK : i ≤ K) (h0 : Expl K ρ a0 b0) {s : Pattern} (hs : sub ρ.body (pos i) = some s)
    (hn : NonT s) : ∀ a b, Expl K ρ a b → i = a ∨ i = b := by
  obtain ⟨θ0, hb0, -⟩ := h0
  have h1 := sub_instantiate θ0 _ _ _ hv.1 hs
  rw [hb0, sub_S_pos K hiK, g_of_mem K hi, Option.some.injEq] at h1
  have hlen : 1 ≤ s.children.length := by
    have := congrArg (fun t : STree => t.children.length) h1
    simp only [T, combK_children, children_instantiate_nonT θ0 hn, List.length_map] at this
    split at this <;> simp at this <;> omega
  rintro a b ⟨θ, hb, -⟩
  by_contra hab
  have h2 := sub_instantiate θ _ _ _ hv.1 hs
  rw [hb, sub_S_pos K hiK, g_of_not_mem K hab, Option.some.injEq] at h2
  have : s.children.length = 0 := by
    rw [← List.length_map (f := instantiate θ), ← children_instantiate_nonT θ hn, ← h2]
    rfl
  omega

/-- **All the edges explained by one transformation share a vertex.** -/
theorem common_vertex {ρ : Transformation} (hv : ρ.Valid) {a0 b0 : ℕ} (ha0 : a0 ≤ K)
    (_hb0 : b0 ≤ K) (h0 : Expl K ρ a0 b0) : ∃ w, ∀ a b, Expl K ρ a b → w = a ∨ w = b := by
  obtain ⟨θ0, hbody, hhead⟩ := h0
  have h0 : Expl K ρ a0 b0 := ⟨θ0, hbody, hhead⟩
  -- the body has a non-tree-variable node at a tooth `j` of an edge containing `j`
  have viaA : ∀ j r u, j ≤ K → (j = a0 ∨ j = b0) → sub ρ.body (pos j ++ r) = some u →
      (r ≠ [] ∨ NonT u) → ∃ w, ∀ a b, Expl K ρ a b → w = a ∨ w = b := by
    intro j r u hjK hj hu hr
    obtain ⟨s, hs, hsu⟩ := sub_prefix hu
    have hn : NonT s := by
      rcases hr with hr | hr
      · exact nonT_of_sub_ne_nil hv.1 hs hsu hr
      · cases r with
        | nil => simp at hsu; rw [hsu]; exact hr
        | cons => exact nonT_of_sub_ne_nil hv.1 hs hsu (by simp)
    exact ⟨j, lemA K hv hj hjK h0 hs hn⟩
  have hT : sub (T K a0 b0) (pos a0) = some (leaf true) := by
    rw [sub_T_pos K ha0]; simp [lf, leaf]
  rw [← hhead] at hT
  rcases sub_instantiate_cases θ0 _ _ _ hT with ⟨s, hs, hn⟩ | ⟨h, r, Y, cs, hp, hY, hr⟩
  · have hs' := sub_instantiate θ0 _ _ _ hv.2.1 hs
    rw [hT, Option.some.injEq] at hs'
    obtain ⟨l, scs⟩ := s
    rw [instantiate_nonT_node θ0 (l := l) (cs := scs) hn, leaf, OTree.node.injEq] at hs'
    cases l with
    | tvar X => exact absurd rfl (hn X)
    | sym c =>
      -- a constant `true` in the head at the tooth `a0`
      refine ⟨a0, fun a b hab => ?_⟩
      obtain ⟨θ, -, hh⟩ := hab
      have h2 := sub_instantiate θ _ _ _ hv.2.1 hs
      rw [hh, sub_T_pos K ha0, Option.some.injEq, instantiate_nonT_node θ (l := .sym c) (cs := scs) hn, lf, leaf,
        OTree.node.injEq] at h2
      exact of_decide_eq_true (h2.1.trans hs'.1.symm)
    | nvar x =>
      -- a node variable in the head, bound to a `true` node of the source tree
      have hx : PLabel.nvar x ∈ labels ρ.head :=
        (mem_labels_iff _ _).mpr ⟨_, _, hs, rfl⟩
      obtain ⟨q, u, hq, hu⟩ := (mem_labels_iff _ _).mp (hv.2.2.1 x hx)
      have hq' := sub_instantiate θ0 _ _ _ hv.1 hq
      rw [hbody] at hq'
      have hnu : NonT u := fun X hX => by rw [hu] at hX; cases hX
      have hlab : (instantiate θ0 u).label = true := by
        obtain ⟨ul, ucs⟩ := u
        rw [instantiate_nonT_node θ0 (l := ul) (cs := ucs) hnu]
        simp only [OTree.label] at hu ⊢
        subst hu
        exact hs'.1.symm
      rcases sub_combK_cases false (g K a0 b0) K 0 q _ hq' with
        ⟨j, hj, rfl, he⟩ | ⟨j, hj, r, rfl, hr⟩
      · rw [he, combK_label] at hlab; cases hlab
      · rw [Nat.zero_add] at hr
        by_cases hjm : j = a0 ∨ j = b0
        · exact viaA j (0 :: r).tail u hj hjm (by simpa [pos] using hq)
            (by cases r <;> simp [hnu])
        · rw [g_of_not_mem K hjm] at hr
          obtain ⟨-, he⟩ := sub_leaf hr
          rw [he] at hlab; cases hlab
  · -- a tree variable of the head, whose value contains the `true` leaf
    have hYl : PLabel.tvar Y ∈ labels ρ.head :=
      (mem_labels_iff _ _).mpr ⟨_, _, hY, rfl⟩
    obtain ⟨q, u, hq, hu⟩ := (mem_labels_iff _ _).mp (hv.2.2.2 Y hYl)
    have hu0 : u = .node (.tvar Y) [] := by
      have := (isTreePattern_iff _).mp hv.1 q u hq Y hu
      obtain ⟨ul, ucs⟩ := u
      simp only [OTree.label, OTree.children] at hu this
      rw [hu, this]
    subst hu0
    have hq' := sub_instantiate θ0 _ _ _ hv.1 hq
    rw [hbody] at hq'
    simp only [instantiate] at hq'
    have hh' := sub_instantiate θ0 _ _ _ hv.2.1 hY
    rw [hhead] at hh'
    simp only [instantiate] at hh'
    have hsize : numNodes (θ0.tv Y) ≤ numNodes (T K a0 b0) := numNodes_sub_le hh'
    have htrue : HasTrue (θ0.tv Y) := ⟨r, _, hr, rfl⟩
    rcases sub_combK_cases false (g K a0 b0) K 0 q _ hq' with
      ⟨j, hj, rfl, he⟩ | ⟨j, hj, r', rfl, hr'⟩
    · rw [he] at htrue hsize
      obtain ⟨j', hj', ht'⟩ := hasTrue_combK_false htrue
      by_cases hm : 0 + j + j' = a0 ∨ 0 + j + j' = b0
      · have hlt := numNodes_sub_lt
          (sub_combK_pos false (g K a0 b0) (K - j) (0 + j) j' hj') (by simp [pos])
        rw [g_of_mem K hm] at hlt
        omega
      · rw [g_of_not_mem K hm] at ht'
        exact absurd ht' not_hasTrue_leaf
    · rw [Nat.zero_add] at hr'
      by_cases hjm : j = a0 ∨ j = b0
      · cases r' with
        | cons m r'' => exact viaA j (m :: r'') _ hj hjm (by simpa [pos] using hq) (by simp)
        | nil =>
          simp only [sub_nil, Option.some.injEq] at hr'
          rw [g_of_mem K hjm] at hr'
          rw [← hr'] at hh'
          have hh0 : h = [] := sub_self_eq_nil hh'
          subst hh0
          simp only [sub_nil, Option.some.injEq] at hY
          refine ⟨j, fun a b hab => ?_⟩
          obtain ⟨θ, hb, hh⟩ := hab
          rw [hY] at hh
          simp only [instantiate] at hh
          have h2 := sub_instantiate θ _ _ _ hv.1 hq
          rw [hb, show spine j ++ [0] = pos j from rfl, sub_S_pos K hj] at h2
          simp only [instantiate, hh, Option.some.injEq] at h2
          by_contra hab
          rw [g_of_not_mem K hab] at h2
          exact T_ne_leaf K a b h2.symm
      · rw [g_of_not_mem K hjm] at hr'
        obtain ⟨-, he⟩ := sub_leaf hr'
        rw [he] at htrue
        exact absurd htrue not_hasTrue_leaf

/-! ### The transformations selecting a vertex -/

/-- The tree variable `j`, as a leaf of a pattern. -/
def tvLeaf (j : ℕ) : Pattern := .node (.tvar j) []

/-- The body of the transformations: the comb whose teeth are the tree variables `0, …, K`. -/
def bodyPat : Pattern := combK (.sym false) tvLeaf K 0

/-- The transformation selecting the vertex `c`: the body `bodyPat`, the head the tree
variable `c`. -/
def rhoOf (c : ℕ) : Transformation := ⟨bodyPat K, tvLeaf c⟩

theorem instantiate_combK_tv (θ : Valuation) :
    ∀ k i, instantiate θ (combK (.sym false) tvLeaf k i) = combK false θ.tv k i
  | 0, i => by simp [combK, instantiate, instantiateList, tvLeaf]
  | k + 1, i => by
    simp only [combK, instantiate, instantiateList, tvLeaf]
    rw [instantiate_combK_tv θ k (i + 1)]

theorem isTreePattern_bodyPat : IsTreePattern (bodyPat K) := by
  rw [isTreePattern_iff]
  intro p u hp X hX
  rcases sub_combK_cases _ _ K 0 p u hp with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, r, rfl, hr⟩
  · rw [combK_label] at hX; cases hX
  · obtain ⟨-, rfl⟩ := sub_leaf hr
    rfl

theorem valid_rhoOf {c : ℕ} (hc : c ≤ K) : (rhoOf K c).Valid := by
  refine ⟨isTreePattern_bodyPat K, ?_, ?_, ?_⟩
  · rw [isTreePattern_iff]
    intro p u hp X hX
    obtain ⟨-, rfl⟩ := sub_leaf hp
    rfl
  · intro x hx
    obtain ⟨p, u, hp, hu⟩ := (mem_labels_iff _ _).mp hx
    obtain ⟨-, rfl⟩ := sub_leaf hp
    cases hu
  · intro X hX
    obtain ⟨p, u, hp, hu⟩ := (mem_labels_iff _ _).mp hX
    obtain ⟨-, rfl⟩ := sub_leaf hp
    cases hu
    exact (mem_labels_iff _ _).mpr ⟨pos c, _, sub_combK_pos _ _ K 0 c hc, by simp [tvLeaf]; rfl⟩

theorem expl_rhoOf {a b c : ℕ} (h : c = a ∨ c = b) : Expl K (rhoOf K c) a b :=
  ⟨⟨fun _ => false, g K a b⟩, instantiate_combK_tv _ K 0,
    by simp [rhoOf, tvLeaf, instantiate, g_of_mem K h]⟩

theorem explainsIn_iff (Γ : Set Transformation) (a b : ℕ) :
    ExplainsIn Γ 1 (S K a b) (T K a b) ↔ ∃ ρ ∈ Γ, Expl K ρ a b := by
  constructor
  · rintro (h | ⟨ρ, hρ, t'', ⟨θ, hθ⟩, ht⟩)
    · have := congrArg OTree.label h
      rw [S_label, T_label] at this
      cases this
    · change t'' = T K a b at ht
      subst ht
      obtain ⟨h1, h2⟩ := sameContext_root hθ (by rw [S_label, T_label]; decide)
      exact ⟨ρ, hρ, θ, h1, h2⟩
  · rintro ⟨ρ, hρ, θ, h1, h2⟩
    refine Or.inr ⟨ρ, hρ, T K a b, ⟨θ, ?_⟩, rfl⟩
    rw [h1, h2]
    exact SameContext.here _ _

/-! ### Binary trees -/

theorem isBinary_iff {α : Type} (t : OTree α) :
    IsBinary t ↔ ∀ p u, sub t p = some u → u.children.length ≤ 2 := by
  constructor
  · intro h p u hp
    exact h u ((mem_subtrees_iff t u).mpr ⟨p, hp⟩)
  · intro h u hu
    obtain ⟨p, hp⟩ := (mem_subtrees_iff t u).mp hu
    exact h p u hp

theorem isBinary_combK {α : Type} (s : α) (f : ℕ → OTree α) (hf : ∀ j, IsBinary (f j))
    (k i : ℕ) : IsBinary (combK s f k i) := by
  rw [isBinary_iff]
  intro p u hp
  rcases sub_combK_cases s f k i p u hp with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, r, rfl, hr⟩
  · rw [combK_children]
    split <;> simp
  · exact (isBinary_iff _).mp (hf _) r u hr

theorem isBinary_leaf (b : Bool) : IsBinary (leaf b) := by
  rw [isBinary_iff]
  intro p u hp
  obtain ⟨-, rfl⟩ := sub_leaf hp
  simp [OTree.children]

theorem isBinary_T (a b : ℕ) : IsBinary (T K a b) :=
  isBinary_combK _ _ (fun _ => isBinary_leaf _) _ _

theorem isBinary_S (a b : ℕ) : IsBinary (S K a b) := by
  refine isBinary_combK _ _ (fun j => ?_) _ _
  unfold g
  split
  · exact isBinary_T K a b
  · exact isBinary_leaf _

end Trees

end Prop5
