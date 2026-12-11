import Proof.Defs

/-!
# Correctness of the reduction

`G` has a vertex cover of at most `k` declared vertices iff `RES_set(abcd|bef, Ξ) ≤ k + 2 m`,
where `Ξ = db G` and `m` is the number of gadget copies (Proposition 4.2 with `ℓ = 5`,
Claim 4.12, and the gadget of Figure 16).
-/

namespace Proof

open Problem Cslib.Complexity

variable (G : Graph)

/-- The `j`-th gadget edge. -/
def edge (j : ℕ) : ℕ × ℕ := (goodEdges G).getD j (0, 0)

theorem mem_goodEdges {e : ℕ × ℕ} :
    e ∈ goodEdges G ↔ e ∈ G.edges ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 := by
  simp [goodEdges, isGoodEdge, and_assoc]

theorem edge_mem {j : ℕ} (hj : j < (goodEdges G).length) : edge G j ∈ goodEdges G := by
  rw [edge, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem exists_edge_eq {e : ℕ × ℕ} (he : e ∈ goodEdges G) :
    ∃ j < (goodEdges G).length, edge G j = e := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
  exact ⟨j, hj, by rw [edge, List.getD_eq_getElem _ _ hj]⟩

theorem mem_db {t : Fact} :
    t ∈ db G ↔ (∃ u ∈ G.vertices, t = vFact u) ∨
      ∃ j < (goodEdges G).length, t ∈ gadget j (edge G j).1 (edge G j).2 := by
  simp only [db, rawFacts, List.mem_toFinset, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_zipIdx_iff_getElem?, Prod.exists]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨e₁, e₂, j, hj, ht⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · right
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 hj
      refine ⟨j, hlt, ?_⟩
      rw [edge, List.getD_eq_getElem _ _ hlt, heq]
      exact ht
  · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, ht⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · right
      refine ⟨(edge G j).1, (edge G j).2, j, ?_, ht⟩
      rw [edge, List.getD_eq_getElem _ _ hj]
      simp [hj]

/-! ### Facts of each label -/

section Labels

variable {G}

theorem a_fact {v w : ℕ} (h : (v, .a, w) ∈ db G) :
    (∃ u ∈ G.vertices, v = sN u ∧ w = tN u) ∨
      ∃ j < (goodEdges G).length, v = gN j 6 ∧ w = gN j 7 := by
  rcases (mem_db G).1 h with ⟨u, hu, ht⟩ | ⟨j, hj, ht⟩
  · simp only [vFact, Prod.mk.injEq] at ht
    exact Or.inl ⟨u, hu, ht.1, ht.2.2⟩
  · simp [gadget] at ht
    exact Or.inr ⟨j, hj, ht⟩

theorem b_fact {v w : ℕ} (h : (v, .b, w) ∈ db G) :
    ∃ j < (goodEdges G).length, (v = tN (edge G j).1 ∧ w = gN j 1) ∨
      (v = gN j 7 ∧ w = gN j 8) ∨ (v = tN (edge G j).2 ∧ w = gN j 11) := by
  rcases (mem_db G).1 h with ⟨u, hu, ht⟩ | ⟨j, hj, ht⟩
  · simp [vFact] at ht
  · simp [gadget] at ht
    exact ⟨j, hj, ht⟩

theorem c_fact {v w : ℕ} (h : (v, .c, w) ∈ db G) :
    ∃ j < (goodEdges G).length, (v = gN j 1 ∧ w = gN j 2) ∨
      (v = gN j 8 ∧ w = gN j 9) ∨ (v = gN j 11 ∧ w = gN j 9) := by
  rcases (mem_db G).1 h with ⟨u, hu, ht⟩ | ⟨j, hj, ht⟩
  · simp [vFact] at ht
  · simp [gadget] at ht
    exact ⟨j, hj, ht⟩

theorem d_fact {v w : ℕ} (h : (v, .d, w) ∈ db G) :
    ∃ j < (goodEdges G).length, (v = gN j 2 ∧ w = gN j 3) ∨ (v = gN j 9 ∧ w = gN j 10) := by
  rcases (mem_db G).1 h with ⟨u, hu, ht⟩ | ⟨j, hj, ht⟩
  · simp [vFact] at ht
  · simp [gadget] at ht
    exact ⟨j, hj, ht⟩

theorem e_fact {v w : ℕ} (h : (v, .e, w) ∈ db G) :
    ∃ j < (goodEdges G).length, (v = gN j 1 ∧ w = gN j 4) ∨ (v = gN j 8 ∧ w = gN j 4) := by
  rcases (mem_db G).1 h with ⟨u, hu, ht⟩ | ⟨j, hj, ht⟩
  · simp [vFact] at ht
  · simp [gadget] at ht
    exact ⟨j, hj, ht⟩

theorem f_fact {v w : ℕ} (h : (v, .f, w) ∈ db G) :
    ∃ j < (goodEdges G).length, v = gN j 4 ∧ w = gN j 5 := by
  rcases (mem_db G).1 h with ⟨u, hu, ht⟩ | ⟨j, hj, ht⟩
  · simp [vFact] at ht
  · simp [gadget] at ht
    exact ⟨j, hj, ht⟩

end Labels

/-! ### The matches of the gadget copies -/

/-- The five matches of `L` in the completed copy number `j` of the gadget (Figure 16), all of
whose facts lie in `D`. -/
def Matched (D : Database) (j : ℕ) : Prop :=
  -- `abcd` through the out-element
  (vFact (edge G j).2 ∈ D ∧ (tN (edge G j).2, .b, gN j 11) ∈ D ∧ (gN j 11, .c, gN j 9) ∈ D ∧
    (gN j 9, .d, gN j 10) ∈ D) ∨
  -- internal `abcd`
  ((gN j 6, .a, gN j 7) ∈ D ∧ (gN j 7, .b, gN j 8) ∈ D ∧ (gN j 8, .c, gN j 9) ∈ D ∧
    (gN j 9, .d, gN j 10) ∈ D) ∨
  -- internal `bef`
  ((gN j 7, .b, gN j 8) ∈ D ∧ (gN j 8, .e, gN j 4) ∈ D ∧ (gN j 4, .f, gN j 5) ∈ D) ∨
  -- `bef` from the in-element
  ((tN (edge G j).1, .b, gN j 1) ∈ D ∧ (gN j 1, .e, gN j 4) ∈ D ∧ (gN j 4, .f, gN j 5) ∈ D) ∨
  -- `abcd` through the in-element
  (vFact (edge G j).1 ∈ D ∧ (tN (edge G j).1, .b, gN j 1) ∈ D ∧ (gN j 1, .c, gN j 2) ∈ D ∧
    (gN j 2, .d, gN j 3) ∈ D)

theorem satisfies_of_matched {D : Database} {j : ℕ} (h : Matched G D j) : Satisfies D := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3, h4⟩
  · exact ⟨[.a, .b, .c, .d], by simp [L], _, _, h1, _, h2, _, h3, _, h4, trivial⟩
  · exact ⟨[.a, .b, .c, .d], by simp [L], _, _, h1, _, h2, _, h3, _, h4, trivial⟩
  · exact ⟨[.b, .e, .f], by simp [L], _, _, h1, _, h2, _, h3, trivial⟩
  · exact ⟨[.b, .e, .f], by simp [L], _, _, h1, _, h2, _, h3, trivial⟩
  · exact ⟨[.a, .b, .c, .d], by simp [L], _, _, h1, _, h2, _, h3, _, h4, trivial⟩

theorem gN_inj {j j' i : ℕ} (h : gN j i = gN j' i) : j = j' := by
  simp only [gN] at h; omega

theorem tN_inj {u u' : ℕ} (h : tN u = tN u') : u' = u := by
  simp only [tN] at h; omega

set_option linter.unusedTactic false in
set_option maxHeartbeats 1000000 in
theorem exists_matched {D : Database} (hsub : D ⊆ db G) (h : Satisfies D) :
    ∃ j < (goodEdges G).length, Matched G D j := by
  obtain ⟨α, hα, v₀, hw⟩ := h
  simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff] at hα
  rcases hα with rfl | rfl
  · obtain ⟨v₁, f₁, v₂, f₂, v₃, f₃, v₄, f₄, -⟩ := hw
    rcases d_fact (hsub f₄) with ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    rcases c_fact (hsub f₃) with ⟨j', hj', ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;>
    (first | (exfalso; simp only [gN] at h; omega) | (obtain rfl := gN_inj h)) <;>
    rcases b_fact (hsub f₂) with ⟨j', hj', ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;>
    (first | (exfalso; simp only [gN] at h; omega) | (obtain rfl := gN_inj h)) <;>
    rcases a_fact (hsub f₁) with ⟨j', hu, rfl, h⟩ | ⟨j', hj', rfl, h⟩ <;>
    (first | (exfalso; simp only [gN, tN] at h; omega) | (obtain rfl := gN_inj h) |
      (obtain rfl := tN_inj h)) <;>
    refine ⟨j, hj, ?_⟩ <;>
    first
      | exact Or.inl ⟨f₁, f₂, f₃, f₄⟩
      | exact Or.inr (Or.inl ⟨f₁, f₂, f₃, f₄⟩)
      | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f₁, f₂, f₃, f₄⟩)))
  · obtain ⟨v₁, f₁, v₂, f₂, v₃, f₃, -⟩ := hw
    rcases f_fact (hsub f₃) with ⟨j, hj, rfl, rfl⟩
    rcases e_fact (hsub f₂) with ⟨j', hj', ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;>
    (first | (exfalso; simp only [gN] at h; omega) | (obtain rfl := gN_inj h)) <;>
    rcases b_fact (hsub f₁) with ⟨j', hj', ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;>
    (first | (exfalso; simp only [gN] at h; omega) | (obtain rfl := gN_inj h)) <;>
    refine ⟨j, hj, ?_⟩ <;>
    first
      | exact Or.inr (Or.inr (Or.inl ⟨f₁, f₂, f₃⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f₁, f₂, f₃⟩)))

/-! ### From a vertex cover to a contingency set -/

theorem edge_cover {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S)
    {j : ℕ} (hj : j < (goodEdges G).length) : (edge G j).1 ∈ S ∨ (edge G j).2 ∈ S := by
  obtain ⟨he, h1, h2, hne⟩ := (mem_goodEdges G).1 (edge_mem G hj)
  exact hS _ h1 _ h2 (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl he⟩)

/-- The facts removed from copy `j` of the gadget, depending on whether the in-vertex is in the
cover. -/
def pick (S : Finset ℕ) (j : ℕ) : Finset Fact :=
  if (edge G j).1 ∈ S then {(gN j 9, .d, gN j 10), (gN j 4, .f, gN j 5)}
  else {(gN j 7, .b, gN j 8), (tN (edge G j).1, .b, gN j 1)}

/-- The contingency set built from a vertex cover `S`. -/
def removal (S : Finset ℕ) : Finset Fact :=
  S.image vFact ∪ (Finset.range (goodEdges G).length).biUnion (pick G S)

theorem card_removal_le (S : Finset ℕ) :
    (removal G S).card ≤ S.card + 2 * (goodEdges G).length := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
  refine Finset.card_biUnion_le.trans ?_
  have : ∀ j ∈ Finset.range (goodEdges G).length, (pick G S j).card ≤ 2 := by
    intro j _
    unfold pick
    split_ifs <;> exact Finset.card_le_two
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_comm]

theorem not_satisfies_removal {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    ¬ Satisfies (db G \ removal G S) := by
  intro hsat
  obtain ⟨j, hj, hm⟩ := exists_matched G Finset.sdiff_subset hsat
  have hv : ∀ u ∈ S, vFact u ∈ removal G S := fun u hu =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
  have hp : ∀ t ∈ pick G S j, t ∈ removal G S := fun t ht =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, ht⟩)
  have hin : (edge G j).1 ∈ S → (gN j 9, .d, gN j 10) ∈ removal G S ∧
      (gN j 4, .f, gN j 5) ∈ removal G S := fun h =>
    ⟨hp _ (by simp [pick, h]), hp _ (by simp [pick, h])⟩
  have hout : (edge G j).1 ∉ S → (gN j 7, .b, gN j 8) ∈ removal G S ∧
      (tN (edge G j).1, .b, gN j 1) ∈ removal G S := fun h =>
    ⟨hp _ (by simp [pick, h]), hp _ (by simp [pick, h])⟩
  have hcov := edge_cover G hS hj
  simp only [Matched, Finset.mem_sdiff] at hm
  by_cases h1 : (edge G j).1 ∈ S
  · obtain ⟨hd, hf⟩ := hin h1
    rcases hm with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact h.2 hd
    · exact h.2 hd
    · exact h.2 hf
    · exact h.2 hf
    · exact h.2 (hv _ h1)
  · obtain ⟨hb, hb'⟩ := hout h1
    have h2 : (edge G j).2 ∈ S := hcov.resolve_left h1
    rcases hm with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact h.2 (hv _ h2)
    · exact h.2 hb
    · exact h.2 hb
    · exact h.2 hb'
    · exact h.2 hb'

theorem isYes_of_cover {S : Finset ℕ} (k : ℕ)
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S)
    (hcard : S.card ≤ k) : IsYes ⟨db G, k + 2 * (goodEdges G).length⟩ := by
  refine ⟨db G ∩ removal G S, Finset.inter_subset_left, ?_, ?_⟩
  · exact (Finset.card_le_card Finset.inter_subset_right).trans
      ((card_removal_le G S).trans (by dsimp only; omega))
  · simp only [Finset.sdiff_inter_self_left]
    exact not_satisfies_removal G hS

/-! ### From a contingency set to a vertex cover -/

/-- Indicator of a proposition. -/
def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem ind_le_one (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split_ifs <;> omega

theorem ind_of {p : Prop} [Decidable p] (h : p) : ind p = 1 := by simp [ind, h]

theorem one_le_ind3 {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : p ∨ q ∨ r) :
    1 ≤ ind p + ind q + ind r := by
  rcases h with h | h | h <;> simp only [ind_of h] <;> omega

theorem one_le_ind4 {p q r s : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    (h : p ∨ q ∨ r ∨ s) : 1 ≤ ind p + ind q + ind r + ind s := by
  rcases h with h | h | h | h <;> simp only [ind_of h] <;> omega

theorem gadget_nodup (j u v : ℕ) : (gadget j u v).Nodup := by
  simp [gadget, gN, tN]

/-- The removed facts that belong to the copy `j` of the gadget, identified by their target
node `13 j + i + 1` with `1 ≤ i ≤ 11`. -/
def part (D' : Database) (j : ℕ) : Finset Fact :=
  D'.filter (fun t => t.2.2 % 13 ≠ 1 ∧ t.2.2 / 13 = j)

theorem arith (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 au av : ℕ)
    (_ : n1 ≤ 1) (_ : n2 ≤ 1) (_ : n3 ≤ 1) (_ : n4 ≤ 1) (_ : n5 ≤ 1) (_ : n6 ≤ 1)
    (_ : n7 ≤ 1) (_ : n8 ≤ 1) (_ : n9 ≤ 1) (_ : n10 ≤ 1) (_ : n11 ≤ 1) (_ : n12 ≤ 1)
    (h1 : 1 ≤ av + n11 + n12 + n10) (h2 : 1 ≤ n6 + n7 + n9 + n10) (h3 : 1 ≤ n7 + n8 + n5)
    (h4 : 1 ≤ n1 + n4 + n5) (h5 : 1 ≤ au + n1 + n2 + n3) :
    2 ≤ n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 ∧
      (3 ≤ n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 ∨ 1 ≤ au ∨ 1 ≤ av) := by
  omega

theorem part_card {D' : Database} (hsat : ¬ Satisfies (db G \ D'))
    {j : ℕ} (hj : j < (goodEdges G).length) :
    2 ≤ (part D' j).card ∧ (3 ≤ (part D' j).card ∨ vFact (edge G j).1 ∈ D' ∨
      vFact (edge G j).2 ∈ D') := by
  set u := (edge G j).1
  set v := (edge G j).2
  have hg : ∀ t ∈ gadget j u v, t ∈ db G := fun t ht => (mem_db G).2 (Or.inr ⟨j, hj, ht⟩)
  obtain ⟨-, hu, hv, -⟩ := (mem_goodEdges G).1 (edge_mem G hj)
  have hvu : vFact u ∈ db G := (mem_db G).2 (Or.inl ⟨u, hu, rfl⟩)
  have hvv : vFact v ∈ db G := (mem_db G).2 (Or.inl ⟨v, hv, rfl⟩)
  have hnm : ¬ Matched G (db G \ D') j := fun h => hsat (satisfies_of_matched G h)
  -- every match is hit
  have key : ∀ t ∈ db G, t ∉ D' → t ∈ db G \ D' := fun t ht hn => Finset.mem_sdiff.2 ⟨ht, hn⟩
  have hgm : ∀ {t}, t ∈ gadget j u v → t ∉ D' → t ∈ db G \ D' := fun ht hn => key _ (hg _ ht) hn
  simp only [Matched, not_or, not_and_or] at hnm
  obtain ⟨m1, m2, m3, m4, m5⟩ := hnm
  have H1 : vFact v ∈ D' ∨ (tN v, .b, gN j 11) ∈ D' ∨ (gN j 11, .c, gN j 9) ∈ D' ∨
      (gN j 9, .d, gN j 10) ∈ D' := by
    by_contra hc; simp only [not_or] at hc
    exact m1.elim (fun h => h (key _ hvv hc.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.2.1)) fun h => h (hgm (by simp [gadget, u, v]) hc.2.2.2)
  have H2 : (gN j 6, .a, gN j 7) ∈ D' ∨ (gN j 7, .b, gN j 8) ∈ D' ∨ (gN j 8, .c, gN j 9) ∈ D' ∨
      (gN j 9, .d, gN j 10) ∈ D' := by
    by_contra hc; simp only [not_or] at hc
    exact m2.elim (fun h => h (hgm (by simp [gadget, u, v]) hc.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.2.1)) fun h => h (hgm (by simp [gadget, u, v]) hc.2.2.2)
  have H3 : (gN j 7, .b, gN j 8) ∈ D' ∨ (gN j 8, .e, gN j 4) ∈ D' ∨ (gN j 4, .f, gN j 5) ∈ D' := by
    by_contra hc; simp only [not_or] at hc
    exact m3.elim (fun h => h (hgm (by simp [gadget, u, v]) hc.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.1)) fun h => h (hgm (by simp [gadget, u, v]) hc.2.2)
  have H4 : (tN u, .b, gN j 1) ∈ D' ∨ (gN j 1, .e, gN j 4) ∈ D' ∨ (gN j 4, .f, gN j 5) ∈ D' := by
    by_contra hc; simp only [not_or] at hc
    exact m4.elim (fun h => h (hgm (by simp [gadget, u, v]) hc.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.1)) fun h => h (hgm (by simp [gadget, u, v]) hc.2.2)
  have H5 : vFact u ∈ D' ∨ (tN u, .b, gN j 1) ∈ D' ∨ (gN j 1, .c, gN j 2) ∈ D' ∨
      (gN j 2, .d, gN j 3) ∈ D' := by
    by_contra hc; simp only [not_or] at hc
    exact m5.elim (fun h => h (key _ hvu hc.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.1)) fun h => h.elim
      (fun h => h (hgm (by simp [gadget, u, v]) hc.2.2.1)) fun h => h (hgm (by simp [gadget, u, v]) hc.2.2.2)
  -- counting
  have hsub : (gadget j u v).toFinset.filter (· ∈ D') ⊆ part D' j := by
    intro t ht
    simp only [Finset.mem_filter, List.mem_toFinset] at ht
    simp only [part, Finset.mem_filter]
    refine ⟨ht.2, ?_⟩
    have := ht.1
    simp only [gadget, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [gN]; omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_filter, List.sum_toFinset _ (gadget_nodup j u v)] at hcard
  simp only [gadget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hcard
  have := arith (ind ((tN u, .b, gN j 1) ∈ D')) (ind ((gN j 1, .c, gN j 2) ∈ D'))
    (ind ((gN j 2, .d, gN j 3) ∈ D')) (ind ((gN j 1, .e, gN j 4) ∈ D'))
    (ind ((gN j 4, .f, gN j 5) ∈ D')) (ind ((gN j 6, .a, gN j 7) ∈ D'))
    (ind ((gN j 7, .b, gN j 8) ∈ D')) (ind ((gN j 8, .e, gN j 4) ∈ D'))
    (ind ((gN j 8, .c, gN j 9) ∈ D')) (ind ((gN j 9, .d, gN j 10) ∈ D'))
    (ind ((tN v, .b, gN j 11) ∈ D')) (ind ((gN j 11, .c, gN j 9) ∈ D'))
    (ind (vFact u ∈ D')) (ind (vFact v ∈ D'))
    (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _)
    (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _) (ind_le_one _)
    (by have := one_le_ind4 H1; omega) (one_le_ind4 H2) (by have := one_le_ind3 H3; omega)
    (by have := one_le_ind3 H4; omega) (by have := one_le_ind4 H5; omega)
  simp only [ind] at this
  refine ⟨by omega, ?_⟩
  rcases this.2 with h | h | h
  · left; omega
  · right; left; by_contra hc; simp [hc] at h
  · right; right; by_contra hc; simp [hc] at h

theorem cover_of_isYes {k : ℕ} (h : IsYes ⟨db G, k + 2 * (goodEdges G).length⟩) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ k := by
  obtain ⟨D', hsub, hcard, hsat⟩ := h
  dsimp only at hsub hcard hsat
  set m := (goodEdges G).length with hm
  set A' := D'.filter (fun t => t.2.2 % 13 = 1) with hA'
  set S1 := G.vertices.toFinset.filter (fun u => vFact u ∈ D') with hS1
  set J := (Finset.range m).filter (fun j => 3 ≤ (part D' j).card) with hJ
  set S2 := J.image (fun j => (edge G j).1) with hS2
  have hpart : ∀ j ∈ Finset.range m, 2 ≤ (part D' j).card ∧ (3 ≤ (part D' j).card ∨
      vFact (edge G j).1 ∈ D' ∨ vFact (edge G j).2 ∈ D') := fun j hj =>
    part_card G hsat (Finset.mem_range.1 hj)
  -- the vertices of `S1` are counted by distinct endpoint facts
  have hc1 : S1.card ≤ A'.card := by
    refine Finset.card_le_card_of_injOn vFact (fun u hu => ?_) (fun u _ u' _ h => ?_)
    · simp only [hS1, Finset.coe_filter, Set.mem_ofPred_eq] at hu
      simp only [hA', Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨hu.2, by simp [vFact, tN]⟩
    · simp only [vFact, sN, tN, Prod.mk.injEq] at h
      omega
  -- the parts of the gadget copies and the endpoint facts are disjoint pieces of `D'`
  have hc2 : A'.card + ∑ j ∈ Finset.range m, (part D' j).card ≤ D'.card := by
    have hB : ∑ j ∈ Finset.range m, (part D' j).card =
        (D'.filter (fun t => t.2.2 % 13 ≠ 1 ∧ t.2.2 / 13 < m)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Fact => t.2.2 / 13)
        (t := Finset.range m) (fun t ht => by
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
          simp [ht.2.2])]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      ext t
      simp only [part, Finset.mem_filter, Finset.mem_range] at hj ⊢
      constructor
      · rintro ⟨ht, h1, h2⟩; exact ⟨⟨ht, h1, h2 ▸ hj⟩, h2⟩
      · rintro ⟨⟨ht, h1, -⟩, h2⟩; exact ⟨ht, h1, h2⟩
    rw [hB, ← Finset.card_filter_add_card_filter_not (s := D') (fun t : Fact => t.2.2 % 13 = 1)]
    refine Nat.add_le_add_left (Finset.card_le_card fun t ht => ?_) _
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.1⟩
  -- each copy needs two removed facts, and three when no endpoint fact is removed
  have hc3 : 2 * m + J.card ≤ ∑ j ∈ Finset.range m, (part D' j).card := by
    rw [hJ, Finset.card_filter]
    have : 2 * m = ∑ j ∈ Finset.range m, 2 := by simp [mul_comm]
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have := (hpart j hj).1
    split_ifs <;> omega
  have hc4 : S2.card ≤ J.card := Finset.card_image_le
  refine ⟨S1 ∪ S2, fun v hv => ?_, fun u hu v hv huv => ?_, ?_⟩
  · rcases Finset.mem_union.1 hv with hv | hv
    · simp only [hS1, Finset.mem_filter, List.mem_toFinset] at hv
      exact hv.1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      simp only [hJ, Finset.mem_filter, Finset.mem_range] at hj
      exact ((mem_goodEdges G).1 (edge_mem G hj.1)).2.1
  · -- every edge between declared vertices is a gadget copy, and is covered
    have hcov : ∀ j < m, (edge G j).1 ∈ S1 ∪ S2 ∨ (edge G j).2 ∈ S1 ∪ S2 := by
      intro j hj
      obtain ⟨-, h1, h2, -⟩ := (mem_goodEdges G).1 (edge_mem G hj)
      rcases (hpart j (Finset.mem_range.2 hj)).2 with h | h | h
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨j, by simp [hJ, hj, h], rfl⟩))
      · exact Or.inl (Finset.mem_union_left _ (by simp [hS1, h1, h]))
      · exact Or.inr (Finset.mem_union_left _ (by simp [hS1, h2, h]))
    obtain ⟨hne, he | he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
    · obtain ⟨j, hj, hej⟩ := exists_edge_eq G ((mem_goodEdges G).2 ⟨he, hu, hv, hne⟩)
      have := hcov j hj
      rw [hej] at this
      exact this
    · obtain ⟨j, hj, hej⟩ := exists_edge_eq G
        ((mem_goodEdges G).2 ⟨he, hv, hu, fun h => hne h.symm⟩)
      have := hcov j hj
      rw [hej] at this
      exact this.symm
  · have := Finset.card_union_le S1 S2
    omega

/-- **Correctness of the reduction.** -/
theorem cover_iff_isYes (k : ℕ) :
    (∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ k) ↔ IsYes ⟨db G, k + 2 * (goodEdges G).length⟩ :=
  ⟨fun ⟨_, _, hS, hcard⟩ => isYes_of_cover G k hS hcard, cover_of_isYes G⟩

end Proof
