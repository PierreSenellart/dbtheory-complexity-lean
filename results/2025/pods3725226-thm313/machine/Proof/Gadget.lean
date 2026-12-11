import Proof.Defs

/-!
# Correctness of the graph construction (Lemma 3.16 of the paper)
-/

open Cslib.Logic.PL

namespace Proof

/-- Clause `j` of `ψ` (empty if `j` is out of range). -/
abbrev cl (ψ : CNF ℕ) (j : ℕ) : Clause ℕ := ψ.getD j []

/-- Some edge entry joins node `a` of `V₁` and node `b` of `V₂`. -/
def Adj (N : ℕ) (ψ : CNF ℕ) (a b : ℕ) : Prop := ∃ w, (a, b, w) ∈ gadgetEdges N ψ

theorem mem_clauseEdges {N M j : ℕ} {c : Clause ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ clauseEdges N M c j ↔
      (∃ l ∈ c, t = if l.2 then (l.1, N + j, 1) else (N + j, l.1, 1)) ∨
      ((∃ l ∈ c, l.2 = true) ∧ t = (N + j, N + M + j, 1)) ∨
      ((∃ l ∈ c, l.2 = false) ∧ t = (N + M + j, N + j, 1)) := by
  unfold clauseEdges
  simp only [List.mem_append, List.mem_map, List.any_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  constructor
  · rintro (⟨l, hl, rfl⟩ | h | h)
    · exact Or.inl ⟨l, hl, rfl⟩
    · split_ifs at h with h1
      · simp only [List.mem_singleton] at h
        exact Or.inr (Or.inl ⟨h1, h⟩)
      · simp at h
    · split_ifs at h with h1
      · simp only [List.mem_singleton] at h
        exact Or.inr (Or.inr ⟨h1, h⟩)
      · simp at h
  · rintro (⟨l, hl, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact Or.inl ⟨l, hl, rfl⟩
    · exact Or.inr (Or.inl (by simp [h1]))
    · exact Or.inr (Or.inr (by simp [h1]))

theorem mem_gadgetEdges {N : ℕ} {ψ : CNF ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ gadgetEdges N ψ ↔
      (∃ k < N, t = heavy k) ∨ (∃ j < ψ.length, t = heavy (N + ψ.length + j)) ∨
      ∃ j < ψ.length, t ∈ clauseEdges N ψ.length (cl ψ j) j := by
  unfold gadgetEdges
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨⟨c, j⟩, hcj, ht⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · rw [List.mem_zipIdx_iff_getElem?] at hcj
      have hj : j < ψ.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hcj
        simp at hcj
      refine Or.inr (Or.inr ⟨j, hj, ?_⟩)
      have : cl ψ j = c := by
        simp only [cl, List.getD_eq_getElem?_getD, hcj, Option.getD_some]
      rw [this]; exact ht
  · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, ht⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
    · refine Or.inr (Or.inr ⟨(cl ψ j, j), ?_, ht⟩)
      rw [List.mem_zipIdx_iff_getElem?]
      simp [cl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- All literals of `ψ` are on variables below `N`. -/
def VarsLt (N : ℕ) (ψ : CNF ℕ) : Prop := ∀ j, ∀ l ∈ cl ψ j, l.1 < N

theorem cl_eq_nil {ψ : CNF ℕ} {j : ℕ} (h : ψ.length ≤ j) : cl ψ j = [] := by
  simp [cl, List.getElem?_eq_none h]

theorem adj_iff {N : ℕ} {ψ : CNF ℕ} {a b : ℕ} :
    Adj N ψ a b ↔
      (a = b ∧ (a < N ∨ (N + ψ.length ≤ a ∧ a < N + 2 * ψ.length))) ∨
      (∃ j < ψ.length, b = N + j ∧ (a, true) ∈ cl ψ j) ∨
      (∃ j < ψ.length, a = N + j ∧ (b, false) ∈ cl ψ j) ∨
      (∃ j < ψ.length, a = N + j ∧ b = N + ψ.length + j ∧ ∃ l ∈ cl ψ j, l.2 = true) ∨
      (∃ j < ψ.length, a = N + ψ.length + j ∧ b = N + j ∧ ∃ l ∈ cl ψ j, l.2 = false) := by
  unfold Adj
  simp only [mem_gadgetEdges, mem_clauseEdges, heavy]
  constructor
  · rintro ⟨w, ⟨k, hk, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, ⟨l, hl, h⟩ | ⟨hl, h⟩ | ⟨hl, h⟩⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    · simp only [Prod.mk.injEq] at h
      exact Or.inl ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
    · obtain ⟨v, s⟩ := l
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, hl⟩))
      · simp only [↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr (Or.inl ⟨j, hj, rfl, hl⟩)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl, hl⟩)))
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl, hl⟩)))
  · rintro (⟨rfl, ha | ha⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, rfl, rfl, hl⟩ |
      ⟨j, hj, rfl, rfl, hl⟩)
    · exact ⟨2, Or.inl ⟨a, ha, rfl⟩⟩
    · exact ⟨2, Or.inr (Or.inl ⟨a - N - ψ.length, by omega, by
        simp only [Prod.mk.injEq, and_true]; constructor <;> omega⟩)⟩
    · exact ⟨1, Or.inr (Or.inr ⟨j, hj, Or.inl ⟨(a, true), hl, by simp⟩⟩)⟩
    · exact ⟨1, Or.inr (Or.inr ⟨j, hj, Or.inl ⟨(b, false), hl, by simp⟩⟩)⟩
    · exact ⟨1, Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inl ⟨hl, rfl⟩)⟩)⟩
    · exact ⟨1, Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inr ⟨hl, rfl⟩)⟩)⟩

/-- Every edge entry has weight `2` if it is a loop-like pair `(k, k)` and `1` otherwise. -/
theorem weight_of_mem_gadgetEdges {N : ℕ} {ψ : CNF ℕ} (hR : VarsLt N ψ) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ gadgetEdges N ψ) : t.2.2 = if t.1 = t.2.1 then 2 else 1 := by
  rw [mem_gadgetEdges] at ht
  rcases ht with ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, ht⟩
  · simp [heavy]
  · simp [heavy]
  · rw [mem_clauseEdges] at ht
    rcases ht with ⟨l, hl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have := hR j l hl
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
    · simp; exact List.ne_nil_of_length_pos (by omega)
    · simp; exact List.ne_nil_of_length_pos (by omega)


section Instance

variable {N : ℕ} {ψ : CNF ℕ}

theorem mem_edges_gadget {t : ℕ × ℕ × ℕ} (ht : t ∈ (gadget (N, ψ)).edges) :
    t ∈ gadgetEdges N ψ :=
  (List.eraseDupsBy_sublist _).subset ht

theorem exists_mem_edges_gadget {a b : ℕ} (h : Adj N ψ a b) :
    ∃ t ∈ (gadget (N, ψ)).edges, t.1 = a ∧ t.2.1 = b := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨t, ht, h | h⟩ := List.exists_mem_eraseDupsBy (r := sameEnds) hw
  · exact ⟨t, ht, by rw [← h], by rw [← h]⟩
  · simp only [sameEnds, decide_eq_true_eq, Prod.mk.injEq] at h
    exact ⟨t, ht, h.1.symm, h.2.symm⟩

theorem mem_edgeSet_gadget {p : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂} :
    p ∈ Problem.edgeSet (gadget (N, ψ)) ↔ Adj N ψ p.1.val p.2.val := by
  unfold Problem.edgeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨t.2.2, by rw [← h1, ← h2]; exact mem_edges_gadget ht⟩
  · exact exists_mem_edges_gadget

theorem weight_gadget (hR : VarsLt N ψ) {p : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂}
    (hp : p ∈ Problem.edgeSet (gadget (N, ψ))) :
    Problem.weight (gadget (N, ψ)) p = if p.1.val = p.2.val then 1 else 1 / 2 := by
  rw [mem_edgeSet_gadget] at hp
  obtain ⟨t, ht, h1, h2⟩ := exists_mem_edges_gadget hp
  unfold Problem.weight
  cases hf : (gadget (N, ψ)).edges.find? (fun t => t.1 == p.1.val && t.2.1 == p.2.val) with
  | none =>
    rw [List.find?_eq_none] at hf
    have := hf t ht
    simp [h1, h2] at this
  | some s =>
    have hs := List.find?_some hf
    have hsm := mem_edges_gadget (List.mem_of_find?_eq_some hf)
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    have hw := weight_of_mem_gadgetEdges hR hsm
    simp only
    rw [hw, hs.1, hs.2]
    show _ / ((2 : ℕ) : ℚ) = _
    split_ifs <;> norm_num

end Instance

section Avg

theorem q_le_of (N M h ℓ : ℕ) (hN : 1 ≤ N) (hh : h = N + M) (hl : ℓ ≤ 2 * M) :
    ((N + 2 * M : ℕ) : ℚ) / ((N + 3 * M : ℕ) : ℚ) ≤ ((h : ℚ) + (ℓ : ℚ) / 2) / ((h : ℚ) + ℓ) := by
  subst hh
  have h1 : (0 : ℚ) < ((N + 3 * M : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < N + 3 * M)
  have h2 : (0 : ℚ) < ((N + M : ℕ) : ℚ) + ℓ := by
    have : (0 : ℚ) < ((N + M : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < N + M)
    positivity
  rw [div_le_div_iff₀ h1 h2]
  have hl' : (ℓ : ℚ) ≤ 2 * M := by exact_mod_cast hl
  push_cast
  nlinarith [hl', (by positivity : (0 : ℚ) ≤ N), (by positivity : (0 : ℚ) ≤ M),
    (by positivity : (0 : ℚ) ≤ ℓ)]

theorem le_of_q_le (N M h ℓ : ℕ) (hM : 1 ≤ M) (hl : 2 * M ≤ ℓ)
    (hq : ((N + 2 * M : ℕ) : ℚ) / ((N + 3 * M : ℕ) : ℚ) ≤ ((h : ℚ) + (ℓ : ℚ) / 2) / ((h : ℚ) + ℓ)) :
    N + M ≤ h := by
  have h1 : (0 : ℚ) < ((N + 3 * M : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < N + 3 * M)
  have h2 : (0 : ℚ) < (h : ℚ) + ℓ := by
    have : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
    positivity
  rw [div_le_div_iff₀ h1 h2] at hq
  have hl' : (2 * M : ℚ) ≤ ℓ := by exact_mod_cast hl
  have hM' : (1 : ℚ) ≤ M := by exact_mod_cast hM
  push_cast at hq
  -- `hq` simplifies to `ℓ * (N + M) ≤ 2 * h * M`
  have key : (ℓ : ℚ) * (N + M) ≤ 2 * h * M := by nlinarith
  have key2 : (2 * M : ℚ) * (N + M) ≤ 2 * h * M := by
    nlinarith [(by positivity : (0 : ℚ) ≤ N + M)]
  have : ((N + M : ℕ) : ℚ) ≤ h := by
    push_cast
    nlinarith
  exact_mod_cast this

variable {N : ℕ} {ψ : CNF ℕ}

/-- The heavy pairs `(k, k)`. -/
def IsHeavy {n₁ n₂ : ℕ} (p : Fin n₁ × Fin n₂) : Prop := p.1.val = p.2.val

instance {n₁ n₂ : ℕ} : DecidablePred (IsHeavy (n₁ := n₁) (n₂ := n₂)) :=
  fun p => inferInstanceAs (Decidable (p.1.val = p.2.val))

theorem avgWeight_gadget (hR : VarsLt N ψ)
    {F : Finset (Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂)}
    (hF : F ⊆ Problem.edgeSet (gadget (N, ψ))) (hne : F.Nonempty) :
    Problem.avgWeight (gadget (N, ψ)) F =
      (((F.filter IsHeavy).card : ℚ) + ((F.filter (¬ IsHeavy ·)).card : ℚ) / 2) /
        (((F.filter IsHeavy).card : ℚ) + ((F.filter (¬ IsHeavy ·)).card : ℚ)) := by
  unfold Problem.avgWeight
  simp only [hne.ne_empty, if_false]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not F IsHeavy]
    congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ))]
      · simp
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [weight_gadget hR (hF hp.1)]; simp only [IsHeavy] at hp; simp [hp.2]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℚ))]
      · simp [div_eq_mul_inv]
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [weight_gadget hR (hF hp.1)]; simp only [IsHeavy] at hp; simp [hp.2]
  · rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]

theorem inducedEdges_subset (I : Problem.Instance) (Q : Finset (Finset (Problem.Vertex I))) :
    Problem.inducedEdges I Q ⊆ Problem.edgeSet I :=
  Finset.filter_subset _ _

end Avg

section Adj

variable {N : ℕ} {ψ : CNF ℕ}

theorem adj_self (hR : VarsLt N ψ) {k : ℕ} :
    Adj N ψ k k ↔ k < N ∨ (N + ψ.length ≤ k ∧ k < N + 2 * ψ.length) := by
  rw [adj_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, h, hl⟩ | ⟨j, hj, h1, h2, -⟩ |
      ⟨j, hj, h1, h2, -⟩)
    · exact h
    · have := hR j _ hl; simp at this
    · have := hR j _ hl; simp at this; omega
    · omega
    · omega
  · exact fun h => Or.inl ⟨rfl, h⟩

theorem adj_c1 (hR : VarsLt N ψ) {j b : ℕ} (hj : j < ψ.length) (h : Adj N ψ (N + j) b) :
    (b < N ∧ (b, false) ∈ cl ψ j) ∨ b = N + ψ.length + j := by
  rw [adj_iff] at h
  rcases h with ⟨rfl, h⟩ | ⟨j', hj', rfl, hl⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h1, h2, -⟩ |
      ⟨j', hj', h1, h2, -⟩
  · omega
  · have := hR j' _ hl; simp at this
  · obtain rfl : j = j' := by omega
    exact Or.inl ⟨by have := hR j _ hl; simpa using this, hl⟩
  · obtain rfl : j = j' := by omega
    exact Or.inr h2
  · omega

theorem adj_c2 (hR : VarsLt N ψ) {j a : ℕ} (hj : j < ψ.length) (h : Adj N ψ a (N + j)) :
    (a < N ∧ (a, true) ∈ cl ψ j) ∨ a = N + ψ.length + j := by
  rw [adj_iff] at h
  rcases h with ⟨rfl, h⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h1, h2, -⟩ |
      ⟨j', hj', h1, h2, -⟩
  · omega
  · obtain rfl : j = j' := by omega
    exact Or.inl ⟨by have := hR j _ hl; simpa using this, hl⟩
  · have := hR j' _ hl; simp at this
  · omega
  · obtain rfl : j = j' := by omega
    exact Or.inr h1

end Adj

section Card

variable {N : ℕ} {ψ : CNF ℕ}

theorem card_filter_fin_Ico {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter (fun x : Fin n => a ≤ x.val ∧ x.val < b)).card = b - a := by
  have : (Finset.univ.filter (fun x : Fin n => a ≤ x.val ∧ x.val < b)).image Fin.val =
      Finset.Ico a b := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Nat.card_Ico]

theorem card_heavy (hR : VarsLt N ψ) :
    ((Problem.edgeSet (gadget (N, ψ))).filter IsHeavy).card = N + ψ.length := by
  have himg : ((Problem.edgeSet (gadget (N, ψ))).filter IsHeavy).image (fun p => p.1.val) =
      Finset.range N ∪ Finset.Ico (N + ψ.length) (N + 2 * ψ.length) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, mem_edgeSet_gadget, IsHeavy,
      Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨p, ⟨hp, hh⟩, rfl⟩
      rw [← hh] at hp
      exact (adj_self hR).1 hp
    · intro hk
      have hk' : k < N + 2 * ψ.length := by omega
      exact ⟨(⟨k, hk'⟩, ⟨k, hk'⟩), ⟨(adj_self hR).2 hk, rfl⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (f := fun p : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂ => p.1.val), himg, Finset.card_union_of_disjoint]
  · simp only [Finset.card_range, Nat.card_Ico]; omega
  · rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, IsHeavy] at hp hq
    exact Prod.ext (Fin.ext hpq) (Fin.ext (by rw [← hp.2, ← hq.2]; exact hpq))

end Card

section Forward

variable {N : ℕ} {ψ : CNF ℕ}

theorem cl_mem {j : ℕ} (hj : j < ψ.length) : cl ψ j ∈ ψ := by
  show ψ.getD j [] ∈ ψ
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem exists_cl_of_mem {c : Clause ℕ} (hc : c ∈ ψ) : ∃ j < ψ.length, cl ψ j = c := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
  exact ⟨j, hj, by simp [cl, List.getElem?_eq_getElem hj]⟩

/-- A formula is satisfied by `σ` when each clause `j` has a true literal. -/
theorem eval_of_forall {σ : ℕ → Bool} (h : ∀ j < ψ.length, ∃ l ∈ cl ψ j, σ l.1 = l.2) :
    ψ.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := exists_cl_of_mem hc
  rw [Clause.eval_eq_true_iff]
  exact h j hj

theorem sat_of_isYes (hR : VarsLt N ψ) (hY : Problem.IsYes (gadget (N, ψ))) :
    ψ.Satisfiable := by
  classical
  obtain ⟨-, P, hP, hq⟩ := hY
  by_cases hM0 : ψ.length = 0
  · rw [List.length_eq_zero_iff] at hM0; subst hM0; exact ⟨fun _ => true, rfl⟩
  have hM : 1 ≤ ψ.length := by omega
  -- basic facts about the partition
  have hpart : ∀ x, P.part x ∈ P.parts := fun x => P.part_mem.2 (Finset.mem_univ x)
  have hself : ∀ x, x ∈ P.part x := fun x => P.mem_part_self.2 (Finset.mem_univ x)
  have hsame : ∀ x y, y ∈ P.part x → P.part y = P.part x :=
    fun x y h => P.part_eq_of_mem (hpart x) h
  have hcomp : ∀ x a b, Sum.inl a ∈ P.part x → Sum.inr b ∈ P.part x →
      Adj N ψ a.val b.val := by
    intro x a b ha hb
    have := (hP _ (hpart x)).1.1 a b ha hb
    exact mem_edgeSet_gadget.1 this
  have hside1 : ∀ x, ∃ a, Sum.inl a ∈ P.part x := fun x => (hP _ (hpart x)).1.2.1
  have hside2 : ∀ x, ∃ b, Sum.inr b ∈ P.part x := fun x => (hP _ (hpart x)).1.2.2
  set E := Problem.inducedEdges (gadget (N, ψ)) P.parts with hE
  have memE : ∀ (p : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂) x,
      Adj N ψ p.1.val p.2.val → Sum.inl p.1 ∈ P.part x → Sum.inr p.2 ∈ P.part x → p ∈ E := by
    intro p x hp h1 h2
    simp only [hE, Problem.inducedEdges, Finset.mem_filter]
    exact ⟨mem_edgeSet_gadget.2 hp, P.part x, hpart x, h1, h2⟩
  -- the light edges: at least `2M`
  set S := Finset.univ.filter
    (fun a : Fin (N + 2 * ψ.length) => N ≤ a.val ∧ a.val < N + ψ.length) with hS
  have hScard : S.card = ψ.length := by
    rw [hS, card_filter_fin_Ico (by omega)]; omega
  let cnode : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂ → Problem.Vertex (gadget (N, ψ)) :=
    fun p => if N ≤ p.1.val ∧ p.1.val < N + ψ.length then Sum.inl p.1 else Sum.inr p.2
  have hC : S.disjSum S ⊆ (E.filter (¬ IsHeavy ·)).image cnode := by
    intro x hx
    rcases x with a | b
    · rw [Finset.inl_mem_disjSum, hS, Finset.mem_filter] at hx
      obtain ⟨b, hb⟩ := hside2 (Sum.inl a)
      have hab := hcomp _ a b (hself _) hb
      have hj : a.val - N < ψ.length := by omega
      have ha' : a.val = N + (a.val - N) := by omega
      rw [ha'] at hab
      have := adj_c1 hR hj hab
      rw [← ha'] at hab
      refine Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨memE _ _ hab (hself _) hb, ?_⟩, ?_⟩
      · simp only [IsHeavy]; omega
      · simp only [cnode, if_pos hx.2]; rfl
    · rw [Finset.inr_mem_disjSum, hS, Finset.mem_filter] at hx
      obtain ⟨a, ha⟩ := hside1 (Sum.inr b)
      have hab := hcomp _ a b ha (hself _)
      have hj : b.val - N < ψ.length := by omega
      have hb' : b.val = N + (b.val - N) := by omega
      rw [hb'] at hab
      have := adj_c2 hR hj hab
      rw [← hb'] at hab
      refine Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨memE _ _ hab ha (hself _), ?_⟩, ?_⟩
      · simp only [IsHeavy]; omega
      · simp only [cnode]; rw [if_neg (by omega)]; rfl
  have hℓ : 2 * ψ.length ≤ (E.filter (¬ IsHeavy ·)).card := by
    have := (Finset.card_le_card hC).trans Finset.card_image_le
    rw [Finset.card_disjSum, hScard] at this
    omega
  have hne : E.Nonempty := by
    have : (E.filter (¬ IsHeavy ·)).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, hp⟩ := this
    exact ⟨p, (Finset.mem_filter.1 hp).1⟩
  have hsub : E.filter IsHeavy ⊆ (Problem.edgeSet (gadget (N, ψ))).filter IsHeavy :=
    Finset.filter_subset_filter _ (inducedEdges_subset _ _)
  have hh : (E.filter IsHeavy).card ≤ N + ψ.length :=
    (Finset.card_le_card hsub).trans (card_heavy hR).le
  rw [avgWeight_gadget hR (inducedEdges_subset _ _) hne] at hq
  have hh' := le_of_q_le N ψ.length _ _ hM hℓ hq
  have hall : E.filter IsHeavy = (Problem.edgeSet (gadget (N, ψ))).filter IsHeavy :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_heavy hR]; exact hh')
  -- the two endpoints of a heavy edge are in the same block
  have heavySame : ∀ k (hk : k < N + 2 * ψ.length), (k < N ∨ N + ψ.length ≤ k) →
      P.part (Sum.inr ⟨k, hk⟩) = P.part (Sum.inl ⟨k, hk⟩) := by
    intro k hk hk'
    have hp : ((⟨k, hk⟩, ⟨k, hk⟩) : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂) ∈
        (Problem.edgeSet (gadget (N, ψ))).filter IsHeavy := by
      rw [Finset.mem_filter, mem_edgeSet_gadget]
      exact ⟨show Adj N ψ k k from (adj_self hR).2 (by omega), rfl⟩
    rw [← hall, Finset.mem_filter, hE, Problem.inducedEdges, Finset.mem_filter] at hp
    obtain ⟨Y, hY, h1, h2⟩ := hp.1.2
    rw [P.part_eq_of_mem hY h1, P.part_eq_of_mem hY h2]
  -- the assignment
  let σ : ℕ → Bool := fun k => decide (∃ (hk : k < N + 2 * ψ.length)
    (b : Fin (N + 2 * ψ.length)), N ≤ b.val ∧ b.val < N + ψ.length ∧
      (Sum.inr b : Problem.Vertex (gadget (N, ψ))) ∈ P.part (Sum.inl ⟨k, hk⟩))
  refine ⟨σ, eval_of_forall fun j hj => ?_⟩
  have hjn : N + j < N + 2 * ψ.length := by omega
  let a1 : Fin (gadget (N, ψ)).n₁ := ⟨N + j, hjn⟩
  let b2 : Fin (gadget (N, ψ)).n₂ := ⟨N + j, hjn⟩
  obtain ⟨y, hy⟩ := hside2 (Sum.inl a1)
  obtain ⟨x, hx⟩ := hside1 (Sum.inr b2)
  have hy' := adj_c1 hR hj (hcomp _ a1 y (hself _) hy)
  have hx' := adj_c2 hR hj (hcomp _ x b2 hx (hself _))
  rcases hx' with ⟨hxN, hxl⟩ | hxd
  · refine ⟨_, hxl, ?_⟩
    simp only [σ, decide_eq_true_eq]
    refine ⟨x.isLt, b2, by simp [b2], by simp [b2]; omega, ?_⟩
    have : P.part (Sum.inl x) = P.part (Sum.inr b2) := hsame _ _ hx
    rw [show (⟨x.val, x.isLt⟩ : Fin (gadget (N, ψ)).n₁) = x from rfl, this]
    exact hself _
  rcases hy' with ⟨hyN, hyl⟩ | hyd
  · refine ⟨_, hyl, ?_⟩
    simp only [σ, decide_eq_false_iff_not]
    rintro ⟨hk, b, hb1, hb2, hb⟩
    have e1 := heavySame y.val hk (Or.inl hyN)
    have e2 : P.part (Sum.inr y) = P.part (Sum.inl a1) := hsame _ _ hy
    rw [show (⟨y.val, hk⟩ : Fin (gadget (N, ψ)).n₂) = y from rfl, e2] at e1
    rw [← e1] at hb
    have := adj_c1 hR hj (hcomp _ a1 b (hself _) hb)
    omega
  · exfalso
    have e1 := heavySame x.val x.isLt (Or.inr (by omega))
    have e2 : P.part (Sum.inl x) = P.part (Sum.inr b2) := hsame _ _ hx
    have e3 : P.part (Sum.inr y) = P.part (Sum.inl a1) := hsame _ _ hy
    have hxy : x.val = y.val := by omega
    have : (⟨x.val, x.isLt⟩ : Fin (gadget (N, ψ)).n₂) = y := Fin.ext hxy
    rw [this, e3, show (⟨x.val, x.isLt⟩ : Fin (gadget (N, ψ)).n₁) = x from rfl, e2] at e1
    have hb2 : Sum.inr b2 ∈ P.part (Sum.inl a1) := by rw [e1]; exact hself _
    have := (adj_self hR).1 (hcomp _ a1 b2 (hself _) hb2)
    simp [a1] at this
    omega

end Forward

section Valid

variable {N : ℕ} {ψ : CNF ℕ}

theorem adj_lt (hR : VarsLt N ψ) {a b : ℕ} (h : Adj N ψ a b) :
    a < N + 2 * ψ.length ∧ b < N + 2 * ψ.length := by
  rw [adj_iff] at h
  rcases h with ⟨rfl, h⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, rfl, rfl, -⟩ |
      ⟨j, hj, rfl, rfl, -⟩
  · omega
  · have := hR j _ hl; simp at this; omega
  · have := hR j _ hl; simp at this; omega
  · omega
  · omega

theorem adj_light (hR : VarsLt N ψ) {a b : ℕ} (h : Adj N ψ a b) (hab : a ≠ b) :
    (N ≤ a ∧ a < N + ψ.length) ∨ (N ≤ b ∧ b < N + ψ.length) := by
  rw [adj_iff] at h
  rcases h with ⟨rfl, h⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, rfl, rfl, -⟩ |
      ⟨j, hj, rfl, rfl, -⟩
  · exact absurd rfl hab
  · omega
  · omega
  · omega
  · omega

/-- A bound on the degree of a node of `V₁` from a set containing its neighbours. -/
theorem deg1_le (i : Fin (gadget (N, ψ)).n₁) (T : Finset ℕ)
    (hT : ∀ b, Adj N ψ i.val b → b ∈ T) :
    ((Problem.edgeSet (gadget (N, ψ))).filter fun p => p.1 = i).card ≤ T.card := by
  apply Finset.card_le_card_of_injOn (fun p => p.2.val)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_edgeSet_gadget] at hp
    apply hT
    rw [← hp.2]; exact hp.1
  · intro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) (Fin.ext h)

/-- A bound on the degree of a node of `V₂` from a set containing its neighbours. -/
theorem deg2_le (i : Fin (gadget (N, ψ)).n₂) (T : Finset ℕ)
    (hT : ∀ a, Adj N ψ a i.val → a ∈ T) :
    ((Problem.edgeSet (gadget (N, ψ))).filter fun p => p.2 = i).card ≤ T.card := by
  apply Finset.card_le_card_of_injOn (fun p => p.1.val)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_edgeSet_gadget] at hp
    apply hT
    rw [← hp.2]; exact hp.1
  · intro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_filter] at hp hq
    exact Prod.ext (Fin.ext h) (hp.2.trans hq.2.symm)

/-- The number of clauses containing the literal `(k, b)`. -/
def LitDeg (ψ : CNF ℕ) : Prop :=
  ∀ k b, ((Finset.range ψ.length).filter fun j => (k, b) ∈ cl ψ j).card ≤ 2

theorem card_toFinset_map_filter_add (c : Clause ℕ) (s : Bool) :
    ((c.filter fun l => l.2 = s).map Prod.fst).toFinset.card +
      (if ∃ l ∈ c, l.2 = !s then 1 else 0) ≤ c.length := by
  have h1 := List.toFinset_card_le ((c.filter fun l => l.2 = s).map Prod.fst)
  rw [List.length_map] at h1
  have h2 := List.length_eq_length_filter_add (fun l : Literal ℕ => decide (l.2 = s)) (l := c)
  split_ifs with h
  · obtain ⟨l, hl, hls⟩ := h
    have : 0 < (c.filter fun l => !decide (l.2 = s)).length := by
      apply List.length_pos_of_mem (a := l)
      rw [List.mem_filter]
      refine ⟨hl, ?_⟩
      cases s <;> simp_all
    omega
  · omega

theorem deg_le_three (hR : VarsLt N ψ) (hW : ∀ j, (cl ψ j).length ≤ 3) (hD : LitDeg ψ) :
    (∀ i : Fin (gadget (N, ψ)).n₁,
      ((Problem.edgeSet (gadget (N, ψ))).filter fun p => p.1 = i).card ≤ 3) ∧
    (∀ i : Fin (gadget (N, ψ)).n₂,
      ((Problem.edgeSet (gadget (N, ψ))).filter fun p => p.2 = i).card ≤ 3) := by
  constructor
  · intro i
    have hi : i.val < N + 2 * ψ.length := i.isLt
    by_cases h1 : i.val < N
    · refine (deg1_le i (insert i.val (((Finset.range ψ.length).filter
        fun j => (i.val, true) ∈ cl ψ j).image (N + ·))) ?_).trans ?_
      · intro b hb
        rw [adj_iff] at hb
        rw [Finset.mem_insert, Finset.mem_image]
        rcases hb with ⟨rfl, -⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, h, hl⟩ | ⟨j, hj, h, -⟩ |
          ⟨j, hj, h, -⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hl⟩, rfl⟩
        · omega
        · omega
        · omega
      · refine (Finset.card_insert_le _ _).trans ?_
        have := (Finset.card_image_le (f := (N + ·)) (s := (Finset.range ψ.length).filter
          fun j => (i.val, true) ∈ cl ψ j)).trans (hD i.val true)
        omega
    by_cases h2 : i.val < N + ψ.length
    · set j := i.val - N with hj
      have hjM : j < ψ.length := by omega
      refine (deg1_le i ((((cl ψ j).filter fun l => l.2 = false).map Prod.fst).toFinset ∪
        (if ∃ l ∈ cl ψ j, l.2 = true then {N + ψ.length + j} else ∅)) ?_).trans ?_
      · intro b hb
        have hb' := adj_c1 hR hjM (by rw [show N + j = i.val by omega]; exact hb)
        rw [Finset.mem_union]
        rcases hb' with ⟨-, hl⟩ | rfl
        · left
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨(b, false), List.mem_filter.2 ⟨hl, by simp⟩, rfl⟩
        · right
          rw [adj_iff] at hb
          rcases hb with ⟨h, -⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, -, hl⟩ |
            ⟨j', hj', h, -⟩
          · omega
          · omega
          · have := hR j' _ hl; simp at this; omega
          · obtain rfl : j' = j := by omega
            rw [if_pos hl]; exact Finset.mem_singleton_self _
          · omega
      · refine (Finset.card_union_le _ _).trans ?_
        have := card_toFinset_map_filter_add (cl ψ j) false
        have := hW j
        simp only [Bool.not_false] at *
        split_ifs at * <;> simp_all <;> omega
    · refine (deg1_le i {i.val, i.val - ψ.length} ?_).trans (Finset.card_le_two.trans (by norm_num))
      intro b hb
      rw [adj_iff] at hb
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hb with ⟨rfl, -⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, -, hl⟩ |
          ⟨j', hj', h, h', -⟩
      · exact Or.inl rfl
      · have := hR j' _ hl; simp at this; omega
      · omega
      · omega
      · omega
  · intro i
    have hi : i.val < N + 2 * ψ.length := i.isLt
    by_cases h1 : i.val < N
    · refine (deg2_le i (insert i.val (((Finset.range ψ.length).filter
        fun j => (i.val, false) ∈ cl ψ j).image (N + ·))) ?_).trans ?_
      · intro a ha
        rw [adj_iff] at ha
        rw [Finset.mem_insert, Finset.mem_image]
        rcases ha with ⟨rfl, -⟩ | ⟨j, hj, h, hl⟩ | ⟨j, hj, rfl, hl⟩ | ⟨j, hj, -, h, -⟩ |
          ⟨j, hj, -, h, -⟩
        · exact Or.inl rfl
        · omega
        · exact Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hl⟩, rfl⟩
        · omega
        · omega
      · refine (Finset.card_insert_le _ _).trans ?_
        have := (Finset.card_image_le (f := (N + ·)) (s := (Finset.range ψ.length).filter
          fun j => (i.val, false) ∈ cl ψ j)).trans (hD i.val false)
        omega
    by_cases h2 : i.val < N + ψ.length
    · set j := i.val - N with hj
      have hjM : j < ψ.length := by omega
      refine (deg2_le i ((((cl ψ j).filter fun l => l.2 = true).map Prod.fst).toFinset ∪
        (if ∃ l ∈ cl ψ j, l.2 = false then {N + ψ.length + j} else ∅)) ?_).trans ?_
      · intro a ha
        have ha' := adj_c2 hR hjM (by rw [show N + j = i.val by omega]; exact ha)
        rw [Finset.mem_union]
        rcases ha' with ⟨-, hl⟩ | rfl
        · left
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨(a, true), List.mem_filter.2 ⟨hl, by simp⟩, rfl⟩
        · right
          rw [adj_iff] at ha
          rcases ha with ⟨h, -⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, -, hl⟩ |
            ⟨j', hj', -, h, hl⟩
          · omega
          · have := hR j' _ hl; simp at this; omega
          · omega
          · omega
          · obtain rfl : j' = j := by omega
            rw [if_pos hl]; exact Finset.mem_singleton_self _
      · refine (Finset.card_union_le _ _).trans ?_
        have := card_toFinset_map_filter_add (cl ψ j) true
        have := hW j
        simp only [Bool.not_true] at *
        split_ifs at * <;> simp_all <;> omega
    · refine (deg2_le i {i.val, i.val - ψ.length} ?_).trans (Finset.card_le_two.trans (by norm_num))
      intro a ha
      rw [adj_iff] at ha
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases ha with ⟨rfl, -⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, hl⟩ | ⟨j', hj', h, h', -⟩ |
          ⟨j', hj', h, h', -⟩
      · exact Or.inl rfl
      · omega
      · have := hR j' _ hl; simp at this; omega
      · omega
      · omega

end Valid

section Labels

/-- The block label of node `a` of `V₁` in the partition of Claim 3.19, for a choice `lit j` of
a true literal of each clause `j`: `inl k` is the block of variable `k`, `inr j` the block of
the fallback nodes of clause `j`. -/
def lab1 (N M : ℕ) (lit : ℕ → ℕ × Bool) (a : ℕ) : ℕ ⊕ ℕ :=
  if a < N then Sum.inl a
  else if a < N + M then (if (lit (a - N)).2 then Sum.inr (a - N) else Sum.inl (lit (a - N)).1)
  else Sum.inr (a - N - M)

/-- The block label of node `b` of `V₂`. -/
def lab2 (N M : ℕ) (lit : ℕ → ℕ × Bool) (b : ℕ) : ℕ ⊕ ℕ :=
  if b < N then Sum.inl b
  else if b < N + M then (if (lit (b - N)).2 then Sum.inl (lit (b - N)).1 else Sum.inr (b - N))
  else Sum.inr (b - N - M)

variable {N : ℕ} {ψ : CNF ℕ} {σ : ℕ → Bool} {lit : ℕ → ℕ × Bool}

/-- The hypotheses on the choice of literals. -/
def GoodLit (ψ : CNF ℕ) (σ : ℕ → Bool) (lit : ℕ → ℕ × Bool) : Prop :=
  ∀ j < ψ.length, lit j ∈ cl ψ j ∧ σ (lit j).1 = (lit j).2

theorem lab_complete (hR : VarsLt N ψ) (hL : GoodLit ψ σ lit) {a b : ℕ}
    (ha : a < N + 2 * ψ.length) (hb : b < N + 2 * ψ.length)
    (h : lab1 N ψ.length lit a = lab2 N ψ.length lit b) : Adj N ψ a b := by
  rw [adj_iff]
  unfold lab1 lab2 at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  all_goals first
    | (left; constructor <;> omega)
    | skip
  · right; left
    refine ⟨b - N, by omega, by omega, ?_⟩
    have e : lit (b - N) = (a, true) := Prod.ext h.symm h4
    rw [← e]; exact (hL _ (by omega)).1
  · rw [h] at h6; exact absurd h6 h9
  · right; right; right; left
    exact ⟨a - N, by omega, by omega, by omega, lit (a - N), (hL _ (by omega)).1, h6⟩
  · right; right; left
    refine ⟨a - N, by omega, by omega, ?_⟩
    have e : lit (a - N) = (b, false) := Prod.ext h (by simpa using h6)
    rw [← e]; exact (hL _ (by omega)).1
  · exfalso
    have e1 := (hL (a - N) (by omega)).2
    have e2 := (hL (b - N) (by omega)).2
    rw [h] at e1
    exact h6 (e1.symm.trans (e2.trans h12))
  · right; right; right; right
    exact ⟨b - N, by omega, by omega, by omega, lit (b - N), (hL _ (by omega)).1,
      by simpa using h15⟩

theorem lab1_inl (hR : VarsLt N ψ) (hL : GoodLit ψ σ lit) {a k : ℕ}
    (h : lab1 N ψ.length lit a = Sum.inl k) : k < N ∧ (σ k = true → a = k) := by
  unfold lab1 at h
  split_ifs at h with h1 h2 h3 <;> simp only [Sum.inl.injEq, reduceCtorEq] at h
  · subst h; exact ⟨h1, fun _ => rfl⟩
  · subst h
    have hl := hL (a - N) (by omega)
    refine ⟨hR _ _ hl.1, fun hk => ?_⟩
    rw [hl.2] at hk; exact absurd hk h3

theorem lab2_inl (hR : VarsLt N ψ) (hL : GoodLit ψ σ lit) {b k : ℕ}
    (h : lab2 N ψ.length lit b = Sum.inl k) : k < N ∧ (σ k = false → b = k) := by
  unfold lab2 at h
  split_ifs at h with h1 h2 h3 <;> simp only [Sum.inl.injEq, reduceCtorEq] at h
  · subst h; exact ⟨h1, fun _ => rfl⟩
  · subst h
    have hl := hL (b - N) (by omega)
    refine ⟨hR _ _ hl.1, fun hk => ?_⟩
    rw [hl.2, h3] at hk; exact absurd hk (by decide)

theorem lab1_inr {a j : ℕ} (ha : a < N + 2 * ψ.length)
    (h : lab1 N ψ.length lit a = Sum.inr j) :
    j < ψ.length ∧ ((lit j).2 = false → a = N + ψ.length + j) := by
  unfold lab1 at h
  split_ifs at h with h1 h2 h3 <;> simp only [Sum.inr.injEq, reduceCtorEq] at h
  · subst h
    refine ⟨by omega, fun hk => ?_⟩
    rw [h3] at hk; exact absurd hk (by decide)
  · subst h; exact ⟨by omega, fun _ => by omega⟩

theorem lab2_inr {b j : ℕ} (hb : b < N + 2 * ψ.length)
    (h : lab2 N ψ.length lit b = Sum.inr j) :
    j < ψ.length ∧ ((lit j).2 = true → b = N + ψ.length + j) := by
  unfold lab2 at h
  split_ifs at h with h1 h2 h3 <;> simp only [Sum.inr.injEq, reduceCtorEq] at h
  · subst h
    refine ⟨by omega, fun hk => absurd hk h3⟩
  · subst h; exact ⟨by omega, fun _ => by omega⟩

theorem lab1_heavy {k : ℕ} (hk : k < N ∨ N + ψ.length ≤ k) :
    lab1 N ψ.length lit k = lab2 N ψ.length lit k := by
  unfold lab1 lab2
  split_ifs <;> first | rfl | omega

theorem c1_uniq (hR : VarsLt N ψ) (hL : GoodLit ψ σ lit) {a b b' : ℕ}
    (ha : N ≤ a ∧ a < N + ψ.length) (hb : b < N + 2 * ψ.length) (hb' : b' < N + 2 * ψ.length)
    (h : lab2 N ψ.length lit b = lab1 N ψ.length lit a)
    (h' : lab2 N ψ.length lit b' = lab1 N ψ.length lit a) : b = b' := by
  have hl := hL (a - N) (by omega)
  have e : lab1 N ψ.length lit a =
      if (lit (a - N)).2 then Sum.inr (a - N) else Sum.inl (lit (a - N)).1 := by
    unfold lab1; rw [if_neg (by omega), if_pos (by omega)]
  rw [e] at h h'
  split_ifs at h h' with hs
  · rw [(lab2_inr hb h).2 hs, (lab2_inr hb' h').2 hs]
  · have hk : σ (lit (a - N)).1 = false := by rw [hl.2]; simpa using hs
    rw [(lab2_inl hR hL h).2 hk, (lab2_inl hR hL h').2 hk]

theorem c2_uniq (hR : VarsLt N ψ) (hL : GoodLit ψ σ lit) {b a a' : ℕ}
    (hb : N ≤ b ∧ b < N + ψ.length) (ha : a < N + 2 * ψ.length) (ha' : a' < N + 2 * ψ.length)
    (h : lab1 N ψ.length lit a = lab2 N ψ.length lit b)
    (h' : lab1 N ψ.length lit a' = lab2 N ψ.length lit b) : a = a' := by
  have hl := hL (b - N) (by omega)
  have e : lab2 N ψ.length lit b =
      if (lit (b - N)).2 then Sum.inl (lit (b - N)).1 else Sum.inr (b - N) := by
    unfold lab2; rw [if_neg (by omega), if_pos (by omega)]
  rw [e] at h h'
  split_ifs at h h' with hs
  · have hk : σ (lit (b - N)).1 = true := by rw [hl.2, hs]
    rw [(lab1_inl hR hL h).2 hk, (lab1_inl hR hL h').2 hk]
  · have hs' : (lit (b - N)).2 = false := by simpa using hs
    rw [(lab1_inr ha h).2 hs', (lab1_inr ha' h').2 hs']

end Labels

section Backward

variable {N : ℕ} {ψ : CNF ℕ}

/-- Claim 3.19 together with the validity of the constructed input. -/
theorem isYes_of_sat (hN : 1 ≤ N) (hR : VarsLt N ψ) (hW : ∀ j, (cl ψ j).length ≤ 3)
    (hD : LitDeg ψ) (hs : ψ.Satisfiable) : Problem.IsYes (gadget (N, ψ)) := by
  classical
  obtain ⟨σ, hσ⟩ := hs
  have hcl : ∀ j < ψ.length, ∃ l ∈ cl ψ j, σ l.1 = l.2 := by
    intro j hj
    have := (CNF.eval_eq_true_iff σ ψ).1 hσ _ (cl_mem hj)
    exact (Clause.eval_eq_true_iff σ _).1 this
  let lit : ℕ → ℕ × Bool := fun j => if h : j < ψ.length then Classical.choose (hcl j h) else (0, true)
  have hL : GoodLit ψ σ lit := by
    intro j hj
    simp only [lit, dif_pos hj]
    exact Classical.choose_spec (hcl j hj)
  set M := ψ.length with hM
  -- validity
  have hvalid : Problem.IsValidInput (gadget (N, ψ)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (deg_le_three hR hW hD).1, (deg_le_three hR hW hD).2, ?_, ?_⟩
    · intro t ht
      exact adj_lt hR (a := t.1) (b := t.2.1) ⟨t.2.2, mem_edges_gadget ht⟩
    · exact List.nodup_map_eraseDupsBy (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) _
    · show 0 < 2; norm_num
    · intro t ht
      have := weight_of_mem_gadgetEdges hR (mem_edges_gadget ht)
      show 0 < t.2.2 ∧ t.2.2 ≤ 2
      split_ifs at this <;> omega
    · intro i
      have hi : i.val < N + 2 * M := i.isLt
      by_cases hc : N ≤ i.val ∧ i.val < N + M
      · have hl := hL (i.val - N) (by omega)
        cases hs : (lit (i.val - N)).2
        · have hv := hR _ _ hl.1
          refine ⟨⟨(lit (i.val - N)).1, by show _ < N + 2 * M; omega⟩, ?_⟩
          rw [mem_edgeSet_gadget, adj_iff]
          refine Or.inr (Or.inr (Or.inl ⟨i.val - N, by omega, by simp; omega, ?_⟩))
          have e : lit (i.val - N) = ((lit (i.val - N)).1, false) := Prod.ext rfl hs
          simp only
          rw [← e]; exact hl.1
        · refine ⟨⟨N + M + (i.val - N), by show _ < N + 2 * M; omega⟩, ?_⟩
          rw [mem_edgeSet_gadget, adj_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val - N, by omega, by simp; omega, rfl,
            _, hl.1, hs⟩)))
      · refine ⟨⟨i.val, i.isLt⟩, ?_⟩
        rw [mem_edgeSet_gadget]
        exact (adj_self hR).2 (by simp only; omega)
    · intro i
      have hi : i.val < N + 2 * M := i.isLt
      by_cases hc : N ≤ i.val ∧ i.val < N + M
      · have hl := hL (i.val - N) (by omega)
        cases hs : (lit (i.val - N)).2
        · refine ⟨⟨N + M + (i.val - N), by show _ < N + 2 * M; omega⟩, ?_⟩
          rw [mem_edgeSet_gadget, adj_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i.val - N, by omega, rfl, by simp; omega,
            _, hl.1, hs⟩)))
        · have hv := hR _ _ hl.1
          refine ⟨⟨(lit (i.val - N)).1, by show _ < N + 2 * M; omega⟩, ?_⟩
          rw [mem_edgeSet_gadget, adj_iff]
          refine Or.inr (Or.inl ⟨i.val - N, by omega, by simp; omega, ?_⟩)
          have e : lit (i.val - N) = ((lit (i.val - N)).1, true) := Prod.ext rfl hs
          simp only
          rw [← e]; exact hl.1
      · refine ⟨⟨i.val, i.isLt⟩, ?_⟩
        rw [mem_edgeSet_gadget]
        exact (adj_self hR).2 (by simp only; omega)
    · show 0 < N + 2 * M; omega
    · show 0 < N + 3 * M; omega
  refine ⟨hvalid, ?_⟩
  -- the partition
  let lab : Problem.Vertex (gadget (N, ψ)) → ℕ ⊕ ℕ :=
    Sum.elim (fun a => lab1 N M lit a.val) (fun b => lab2 N M lit b.val)
  let P : Finpartition (Finset.univ : Finset (Problem.Vertex (gadget (N, ψ)))) :=
    Finpartition.ofSetoid (Setoid.ker lab)
  have hmem : ∀ x y, y ∈ P.part x ↔ lab x = lab y := fun x y => by
    rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  have hpart : ∀ x, P.part x ∈ P.parts := fun x => P.part_mem.2 (Finset.mem_univ x)
  have hparts : ∀ X ∈ P.parts, ∃ x, X = P.part x := fun X hX => by
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hX
    exact ⟨x, (P.part_eq_of_mem hX hx).symm⟩
  have hrange : ∀ x, (∃ k, lab x = Sum.inl k ∧ k < N) ∨ (∃ j, lab x = Sum.inr j ∧ j < M) := by
    intro x
    cases hx : lab x with
    | inl k =>
      refine Or.inl ⟨k, rfl, ?_⟩
      rcases x with a | b
      · exact (lab1_inl hR hL hx).1
      · exact (lab2_inl hR hL hx).1
    | inr j =>
      refine Or.inr ⟨j, rfl, ?_⟩
      rcases x with a | b
      · exact (lab1_inr a.isLt hx).1
      · exact (lab2_inr b.isLt hx).1
  have hlabk : ∀ k, k < N → lab1 N M lit k = Sum.inl k ∧ lab2 N M lit k = Sum.inl k := by
    intro k hk
    unfold lab1 lab2; simp [hk]
  have hlabj : ∀ j, j < M → lab1 N M lit (N + M + j) = Sum.inr j ∧
      lab2 N M lit (N + M + j) = Sum.inr j := by
    intro j hj
    unfold lab1 lab2
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨by congr 1; omega, by congr 1; omega⟩
  refine ⟨P, ?_, ?_⟩
  · intro X hX
    obtain ⟨x, rfl⟩ := hparts X hX
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b ha hb
      rw [hmem] at ha hb
      rw [mem_edgeSet_gadget]
      exact lab_complete hR hL a.isLt b.isLt (ha.symm.trans hb)
    · rcases hrange x with ⟨k, hk, hkN⟩ | ⟨j, hj, hjM⟩
      · refine ⟨⟨k, by show k < N + 2 * M; omega⟩, ?_⟩
        rw [hmem, hk]; exact ((hlabk k hkN).1).symm
      · refine ⟨⟨N + M + j, by show _ < N + 2 * M; omega⟩, ?_⟩
        rw [hmem, hj]; exact ((hlabj j hjM).1).symm
    · rcases hrange x with ⟨k, hk, hkN⟩ | ⟨j, hj, hjM⟩
      · refine ⟨⟨k, by show k < N + 2 * M; omega⟩, ?_⟩
        rw [hmem, hk]; exact ((hlabk k hkN).2).symm
      · refine ⟨⟨N + M + j, by show _ < N + 2 * M; omega⟩, ?_⟩
        rw [hmem, hj]; exact ((hlabj j hjM).2).symm
    · rintro ⟨Q, hQ2, -, hQY⟩
      have huniq : (∀ a a' : Fin (gadget (N, ψ)).n₁, Sum.inl a ∈ P.part x →
          Sum.inl a' ∈ P.part x → a = a') ∨
          (∀ b b' : Fin (gadget (N, ψ)).n₂, Sum.inr b ∈ P.part x →
          Sum.inr b' ∈ P.part x → b = b') := by
        simp only [hmem]
        cases hx : lab x with
        | inl k =>
          cases hk : σ k
          · right
            intro b b' hb hb'
            exact Fin.ext (((lab2_inl hR hL hb.symm).2 hk).trans
              ((lab2_inl hR hL hb'.symm).2 hk).symm)
          · left
            intro a a' ha ha'
            exact Fin.ext (((lab1_inl hR hL ha.symm).2 hk).trans
              ((lab1_inl hR hL ha'.symm).2 hk).symm)
        | inr j =>
          cases hj : (lit j).2
          · left
            intro a a' ha ha'
            exact Fin.ext (((lab1_inr a.isLt ha.symm).2 hj).trans
              ((lab1_inr a'.isLt ha'.symm).2 hj).symm)
          · right
            intro b b' hb hb'
            exact Fin.ext (((lab2_inr b.isLt hb.symm).2 hj).trans
              ((lab2_inr b'.isLt hb'.symm).2 hj).symm)
      obtain ⟨Y₁, hY₁, Y₂, hY₂, hne⟩ := Finset.one_lt_card.1 hQ2
      apply hne
      rcases huniq with hu | hu
      · obtain ⟨a₁, ha₁⟩ := (hQY Y₁ hY₁).2.1
        obtain ⟨a₂, ha₂⟩ := (hQY Y₂ hY₂).2.1
        have e := hu a₁ a₂ (Q.le hY₁ ha₁) (Q.le hY₂ ha₂)
        subst e
        exact Q.eq_of_mem_parts hY₁ hY₂ ha₁ ha₂
      · obtain ⟨b₁, hb₁⟩ := (hQY Y₁ hY₁).2.2
        obtain ⟨b₂, hb₂⟩ := (hQY Y₂ hY₂).2.2
        have e := hu b₁ b₂ (Q.le hY₁ hb₁) (Q.le hY₂ hb₂)
        subst e
        exact Q.eq_of_mem_parts hY₁ hY₂ hb₁ hb₂
  · -- the average weight
    set E := Problem.inducedEdges (gadget (N, ψ)) P.parts with hE
    have memE : ∀ p, p ∈ E ↔ p ∈ Problem.edgeSet (gadget (N, ψ)) ∧
        lab (Sum.inl p.1) = lab (Sum.inr p.2) := by
      intro p
      simp only [hE, Problem.inducedEdges, Finset.mem_filter]
      constructor
      · rintro ⟨hp, Y, hY, h1, h2⟩
        obtain ⟨x, rfl⟩ := hparts Y hY
        rw [hmem] at h1 h2
        exact ⟨hp, h1.symm.trans h2⟩
      · rintro ⟨hp, h⟩
        exact ⟨hp, P.part (Sum.inl p.1), hpart _, (hmem _ _).2 rfl, (hmem _ _).2 h⟩
    have hheavy : E.filter IsHeavy = (Problem.edgeSet (gadget (N, ψ))).filter IsHeavy := by
      ext p
      simp only [Finset.mem_filter, memE]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        have hadj := mem_edgeSet_gadget.1 h1
        simp only [IsHeavy] at h2
        rw [← h2] at hadj
        have := (adj_self hR).1 hadj
        show lab1 N M lit p.1.val = lab2 N M lit p.2.val
        rw [← h2]
        exact lab1_heavy (by omega)
    have hh : (E.filter IsHeavy).card = N + M := by rw [hheavy, card_heavy hR]
    -- the light edges
    set S := Finset.univ.filter
      (fun a : Fin (N + 2 * M) => N ≤ a.val ∧ a.val < N + M) with hS
    have hScard : S.card = M := by rw [hS, card_filter_fin_Ico (by omega)]; omega
    let cnode : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂ →
        Fin (N + 2 * M) ⊕ Fin (N + 2 * M) :=
      fun p => if N ≤ p.1.val ∧ p.1.val < N + M then Sum.inl p.1 else Sum.inr p.2
    have hl : (E.filter (¬ IsHeavy ·)).card ≤ 2 * M := by
      have := Finset.card_le_card_of_injOn cnode (s := E.filter (¬ IsHeavy ·))
        (t := S.disjSum S) ?_ ?_
      · rw [Finset.card_disjSum, hScard] at this; omega
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_filter, memE] at hp
        have hadj := mem_edgeSet_gadget.1 hp.1.1
        have hlt := adj_light hR hadj hp.2
        simp only [cnode]
        split_ifs with hc
        · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
        · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
      · intro p hp q hq hpq
        rw [Finset.mem_coe, Finset.mem_filter, memE] at hp hq
        have hpa := mem_edgeSet_gadget.1 hp.1.1
        have hqa := mem_edgeSet_gadget.1 hq.1.1
        have hpl := adj_light hR hpa hp.2
        have hql := adj_light hR hqa hq.2
        have hpe : lab1 N M lit p.1.val = lab2 N M lit p.2.val := hp.1.2
        have hqe : lab1 N M lit q.1.val = lab2 N M lit q.2.val := hq.1.2
        simp only [cnode] at hpq
        split_ifs at hpq with hp1 hq1 hq1
        all_goals first
          | exact absurd hpq Sum.inl_ne_inr
          | exact absurd hpq Sum.inr_ne_inl
          | skip
        · have e1 : p.1 = q.1 := Sum.inl_injective hpq
          refine Prod.ext e1 (Fin.ext ?_)
          rw [e1] at hpe
          exact c1_uniq hR hL hq1 p.2.isLt q.2.isLt hpe.symm hqe.symm
        · have e2 : p.2 = q.2 := Sum.inr_injective hpq
          refine Prod.ext (Fin.ext ?_) e2
          rw [e2] at hpe
          exact c2_uniq hR hL (by omega) p.1.isLt q.1.isLt hpe hqe
    have hne : E.Nonempty := by
      have h0 : 0 < N + 2 * M := by omega
      have : ((⟨0, h0⟩, ⟨0, h0⟩) : Fin (gadget (N, ψ)).n₁ × Fin (gadget (N, ψ)).n₂) ∈
          (Problem.edgeSet (gadget (N, ψ))).filter IsHeavy := by
        rw [Finset.mem_filter, mem_edgeSet_gadget]
        exact ⟨(adj_self hR).2 (Or.inl (by simp only; omega)), rfl⟩
      rw [← hheavy] at this
      exact ⟨_, (Finset.mem_filter.1 this).1⟩
    rw [avgWeight_gadget hR (inducedEdges_subset _ _) hne]
    exact q_le_of N M _ _ hN hh hl

end Backward

end Proof
