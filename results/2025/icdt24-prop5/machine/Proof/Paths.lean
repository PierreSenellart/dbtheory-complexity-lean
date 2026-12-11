import Problem

/-!
# Positions in trees, subtrees and instantiation
-/

namespace Proof

open Problem Problem.OTree

variable {α : Type}

/-- The subtree at a position (a list of child indices). -/
def get? : OTree α → List ℕ → Option (OTree α)
  | t, [] => some t
  | .node _ cs, i :: p => match cs[i]? with
    | some c => get? c p
    | none => none

@[simp] theorem get?_nil (t : OTree α) : get? t [] = some t := by
  cases t; rfl

theorem get?_cons (a : α) (cs : List (OTree α)) (i : ℕ) (p : List ℕ) :
    get? (.node a cs) (i :: p) = (cs[i]?).bind (fun c => get? c p) := by
  simp only [get?]
  cases cs[i]? <;> rfl

theorem get?_append : ∀ (t : OTree α) (p q : List ℕ),
    get? t (p ++ q) = (get? t p).bind (fun u => get? u q)
  | t, [], q => by simp
  | .node a cs, i :: p, q => by
    rw [List.cons_append, get?_cons, get?_cons]
    cases h : cs[i]? with
    | none => rfl
    | some c => simp [get?_append c p q]

theorem get?_leaf {a : α} {p : List ℕ} {T : OTree α} (h : get? (.node a []) p = some T) :
    p = [] ∧ T = .node a [] := by
  cases p with
  | nil => simp at h; exact ⟨rfl, h.symm⟩
  | cons i p => simp [get?_cons] at h

theorem mem_subtreesList {u : OTree α} : ∀ {cs : List (OTree α)},
    u ∈ subtreesList cs ↔ ∃ c ∈ cs, u ∈ subtrees c
  | [] => by simp [subtreesList]
  | c :: cs => by
    simp only [subtreesList, List.mem_append, List.mem_cons, exists_eq_or_imp]
    rw [mem_subtreesList]

theorem mem_subtrees_node {u : OTree α} {a : α} {cs : List (OTree α)} :
    u ∈ subtrees (.node a cs) ↔ u = .node a cs ∨ ∃ c ∈ cs, u ∈ subtrees c := by
  simp only [subtrees, List.mem_cons]
  rw [mem_subtreesList]

theorem self_mem_subtrees (t : OTree α) : t ∈ subtrees t := by
  cases t; exact mem_subtrees_node.2 (Or.inl rfl)

theorem get?_mem_subtrees : ∀ (t : OTree α) (p : List ℕ) (u : OTree α),
    get? t p = some u → u ∈ subtrees t
  | t, [], u, h => by simp at h; subst h; exact self_mem_subtrees t
  | .node a cs, i :: p, u, h => by
    rw [get?_cons] at h
    cases hc : cs[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      exact mem_subtrees_node.2 (Or.inr ⟨c, List.mem_of_getElem? hc, get?_mem_subtrees c p u h⟩)

theorem mem_subtrees_get? : ∀ (t : OTree α) (u : OTree α), u ∈ subtrees t → ∃ p, get? t p = some u
  | .node a cs, u, h => by
    rcases mem_subtrees_node.1 h with rfl | ⟨c, hc, hu⟩
    · exact ⟨[], rfl⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
      have := List.sizeOf_lt_of_mem hc
      obtain ⟨p, hp⟩ := mem_subtrees_get? c u hu
      exact ⟨i :: p, by rw [get?_cons, hi]; exact hp⟩
termination_by t => sizeOf t
decreasing_by simp_wf; omega

theorem mem_labels {l : α} {t : OTree α} :
    l ∈ labels t ↔ ∃ u ∈ subtrees t, u.label = l := by
  simp [labels]

/-- A label occurring in a tree occurs at some position. -/
theorem exists_get?_of_mem_labels {l : α} {t : OTree α} (h : l ∈ labels t) :
    ∃ p cs, get? t p = some (.node l cs) := by
  obtain ⟨u, hu, hl⟩ := mem_labels.1 h
  obtain ⟨p, hp⟩ := mem_subtrees_get? t u hu
  obtain ⟨b, cs⟩ := u
  simp only [label] at hl
  subst hl
  exact ⟨p, cs, hp⟩

theorem mem_labels_of_get? {t u : OTree α} {p : List ℕ} (h : get? t p = some u) :
    u.label ∈ labels t :=
  mem_labels.2 ⟨u, get?_mem_subtrees t p u h, rfl⟩

/-! ## Patterns -/

theorem isTreePattern_child {l : PLabel} {cs : List Pattern} {c : Pattern}
    (h : IsTreePattern (.node l cs)) (hc : c ∈ cs) : IsTreePattern c := fun u hu =>
  h u (mem_subtrees_node.2 (Or.inr ⟨c, hc, hu⟩))

theorem isTreePattern_tvar {X : ℕ} {cs : List Pattern}
    (h : IsTreePattern (.node (.tvar X) cs)) : cs = [] :=
  h _ (self_mem_subtrees _) X rfl

theorem isTreePattern_get? : ∀ {σ τ : Pattern} {p : List ℕ}, IsTreePattern σ →
    get? σ p = some τ → IsTreePattern τ
  | σ, τ, [], h, hp => by simp at hp; exact hp ▸ h
  | .node l cs, τ, i :: p, h, hp => by
    rw [get?_cons] at hp
    cases hc : cs[i]? with
    | none => simp [hc] at hp
    | some c =>
      simp only [hc, Option.bind_some] at hp
      exact isTreePattern_get? (isTreePattern_child h (List.mem_of_getElem? hc)) hp

theorem instantiateList_eq_map (θ : Valuation) :
    ∀ cs : List Pattern, instantiateList θ cs = cs.map (instantiate θ)
  | [] => by simp [instantiateList]
  | c :: cs => by simp [instantiateList, instantiateList_eq_map θ cs]

@[simp] theorem instantiate_sym (θ : Valuation) (a : Sigma2) (cs : List Pattern) :
    instantiate θ (.node (.sym a) cs) = .node a (cs.map (instantiate θ)) := by
  simp [instantiate, instantiateList_eq_map]

@[simp] theorem instantiate_nvar (θ : Valuation) (x : ℕ) (cs : List Pattern) :
    instantiate θ (.node (.nvar x) cs) = .node (θ.nv x) (cs.map (instantiate θ)) := by
  simp [instantiate, instantiateList_eq_map]

@[simp] theorem instantiate_tvar (θ : Valuation) (X : ℕ) (cs : List Pattern) :
    instantiate θ (.node (.tvar X) cs) = θ.tv X := by
  simp [instantiate]

/-- Positions of a pattern are positions of its instantiation. -/
theorem get?_instantiate (θ : Valuation) : ∀ (p : List ℕ) (σ τ : Pattern),
    IsTreePattern σ → get? σ p = some τ → get? (instantiate θ σ) p = some (instantiate θ τ)
  | [], σ, τ, _, h => by simp at h; subst h; simp
  | i :: p, .node l cs, τ, hσ, h => by
    rw [get?_cons] at h
    cases hc : cs[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      have hmem := List.mem_of_getElem? hc
      have ih := get?_instantiate θ p c τ (isTreePattern_child hσ hmem) h
      cases l with
      | sym a => simp [get?_cons, hc, ih]
      | nvar x => simp [get?_cons, hc, ih]
      | tvar X => rw [isTreePattern_tvar hσ] at hmem; simp at hmem

/-- Where a position of an instantiation comes from. -/
theorem get?_instantiate_inv (θ : Valuation) : ∀ (π : List ℕ) (σ : Pattern) (T : STree),
    get? (instantiate θ σ) π = some T →
    (∃ τ, get? σ π = some τ ∧ (∀ X, τ.label ≠ .tvar X) ∧ T = instantiate θ τ) ∨
    (∃ p r Y cs, π = p ++ r ∧ get? σ p = some (.node (.tvar Y) cs) ∧ get? (θ.tv Y) r = some T)
  | π, .node (.tvar Y) cs, T, h => by
    right
    exact ⟨[], π, Y, cs, rfl, rfl, by simpa using h⟩
  | [], .node (.sym a) cs, T, h => by
    left; simp at h; exact ⟨_, rfl, by simp [label], by simpa using h.symm⟩
  | [], .node (.nvar x) cs, T, h => by
    left; simp at h; exact ⟨_, rfl, by simp [label], by simpa using h.symm⟩
  | i :: π, .node (.sym a) cs, T, h => by
    rw [instantiate_sym, get?_cons, List.getElem?_map] at h
    cases hc : cs[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.map_some, Option.bind_some] at h
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hc)
      rcases get?_instantiate_inv θ π c T h with ⟨τ, h1, h2, h3⟩ | ⟨p, r, Y, cs', h1, h2, h3⟩
      · left; exact ⟨τ, by rw [get?_cons, hc]; exact h1, h2, h3⟩
      · right; exact ⟨i :: p, r, Y, cs', by simp [h1], by rw [get?_cons, hc]; exact h2, h3⟩
  | i :: π, .node (.nvar x) cs, T, h => by
    rw [instantiate_nvar, get?_cons, List.getElem?_map] at h
    cases hc : cs[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.map_some, Option.bind_some] at h
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hc)
      rcases get?_instantiate_inv θ π c T h with ⟨τ, h1, h2, h3⟩ | ⟨p, r, Y, cs', h1, h2, h3⟩
      · left; exact ⟨τ, by rw [get?_cons, hc]; exact h1, h2, h3⟩
      · right; exact ⟨i :: p, r, Y, cs', by simp [h1], by rw [get?_cons, hc]; exact h2, h3⟩
termination_by _ σ => sizeOf σ
decreasing_by all_goals (simp_wf; omega)

end Proof
