import Proof.AddTop

/-!
# Chains of attached components
-/

namespace Proof

open Finset

/-- Attaching a list of components, in order. -/
def chain (base : Finset ℕ) (L : List (Finset ℕ × ℕ)) : Finset ℕ :=
  L.foldl (fun S p => addTop S p.1 p.2) base

/-- Validity of a chain: increasing attachment bits above the current bound. -/
def Valid : ℕ → List (Finset ℕ × ℕ) → Prop
  | _, [] => True
  | b, p :: L => b ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1.Nonempty ∧ (∀ x ∈ p.1, x < 2 ^ p.2) ∧ Valid (p.2 + 1) L

/-- The bound after a chain. -/
def topB : ℕ → List (Finset ℕ × ℕ) → ℕ
  | b, [] => b
  | _, p :: L => topB (p.2 + 1) L

theorem lt_pow_mono {x a b : ℕ} (h : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hab)

theorem nodes_of_lt {S : Finset ℕ} (hne : S.Nonempty) {H : ℕ} (hS : ∀ x ∈ S, x < 2 ^ H) {j : ℕ}
    (hj : H ≤ j) : nodes S j = 0 := by
  unfold nodes; rw [bc_of_lt hne hS hj, bc_of_lt hne hS (by omega)]

theorem cov_of_lt {S : Finset ℕ} {H : ℕ} (hS : ∀ x ∈ S, x < 2 ^ H) {j : ℕ} (hj : H ≤ j) :
    cov S j = 0 := by
  apply cov_eq_zero
  rw [Finset.sup_le_iff]
  intro x hx
  rw [Nat.size_le]
  exact lt_pow_mono (hS x hx) hj

theorem nodes_addTop {S C : Finset ℕ} (hSn : S.Nonempty) (hCn : C.Nonempty) {H : ℕ}
    (hS : ∀ x ∈ S, x < 2 ^ H) (hC : ∀ x ∈ C, x < 2 ^ H) (j : ℕ) :
    nodes (addTop S C H) j = nodes S j + nodes C j + if j = H then 1 else 0 := by
  unfold nodes
  rw [bc_addTop hSn hCn hS hC, bc_addTop hSn hCn hS hC]
  rcases lt_trichotomy j H with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
    have := bc_succ_le S j; have := bc_succ_le C j; omega
  · subst h
    rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, bc_of_lt hSn hS le_rfl, bc_of_lt hCn hC le_rfl,
      bc_of_lt hSn hS (by omega : j ≤ j + 1), bc_of_lt hCn hC (by omega : j ≤ j + 1)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), bc_of_lt hSn hS (by omega : H ≤ j),
      bc_of_lt hCn hC (by omega : H ≤ j), bc_of_lt hSn hS (by omega : H ≤ j + 1),
      bc_of_lt hCn hC (by omega : H ≤ j + 1)]

theorem Pw_addTop {S C : Finset ℕ} (hSn : S.Nonempty) (hCn : C.Nonempty) {H : ℕ} (hH : 1 ≤ H)
    (hS : ∀ x ∈ S, x < 2 ^ H) (hC : ∀ x ∈ C, x < 2 ^ H) :
    Pw (addTop S C H) = Pw S + Pw C + 2 ^ H := by
  have hTn : (addTop S C H).Nonempty := hSn.mono subset_union_left
  set N := max (bnd (addTop S C H)) (max (bnd S) (max (bnd C) (H + 1)))
  have hN1 : bnd S ≤ N := le_max_of_le_right (le_max_left _ _)
  have hN2 : bnd C ≤ N := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hN3 : H + 1 ≤ N := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  rw [Pw_nodes' hTn (le_max_left _ _), Pw_nodes' hSn hN1, Pw_nodes' hCn hN2]
  rw [← sum_add_distrib]
  have hH : H ∈ Ico 1 N := mem_Ico.mpr ⟨hH, by omega⟩
  rw [← sum_erase_add _ _ hH, ← sum_erase_add _ _ hH]
  rw [nodes_addTop hSn hCn hS hC, if_pos rfl, nodes_of_lt hSn hS le_rfl, nodes_of_lt hCn hC le_rfl]
  have : ∑ x ∈ (Ico 1 N).erase H, nodes (addTop S C H) x * 2 ^ x =
      ∑ x ∈ (Ico 1 N).erase H, (nodes S x * 2 ^ x + nodes C x * 2 ^ x) := by
    apply sum_congr rfl
    intro j hj
    rw [nodes_addTop hSn hCn hS hC, if_neg (ne_of_mem_erase hj)]
    ring
  rw [this]
  ring

theorem cov_addTop' {S C : Finset ℕ} (hSn : S.Nonempty) (hCn : C.Nonempty) {H : ℕ} (hH : 1 ≤ H)
    (hS : ∀ x ∈ S, x < 2 ^ H) (hC : ∀ x ∈ C, x < 2 ^ H) {j : ℕ} (hj : j ≠ H) :
    cov (addTop S C H) j = cov S j + cov C j := by
  rw [cov_addTop hSn hCn hH hS hC]
  by_cases h1 : j < H
  · rw [if_pos h1]
  · rw [if_neg h1, if_neg hj, cov_of_lt hS (by omega), cov_of_lt hC (by omega)]

theorem mem_addTop {S C : Finset ℕ} {H x : ℕ} :
    x ∈ addTop S C H ↔ x ∈ S ∨ ∃ y ∈ C, x = y + 2 ^ H := by
  unfold addTop; simp [eq_comm]

/-! ### Chains -/

theorem chain_nil (base : Finset ℕ) : chain base [] = base := rfl

theorem chain_cons (base : Finset ℕ) (p : Finset ℕ × ℕ) (L : List (Finset ℕ × ℕ)) :
    chain base (p :: L) = chain (addTop base p.1 p.2) L := rfl

theorem chain_append (base : Finset ℕ) (L1 L2 : List (Finset ℕ × ℕ)) :
    chain base (L1 ++ L2) = chain (chain base L1) L2 := by
  unfold chain; rw [List.foldl_append]

theorem chain_props (L : List (Finset ℕ × ℕ)) : ∀ (b : ℕ) (base : Finset ℕ), Valid b L →
    base.Nonempty → (∀ x ∈ base, x < 2 ^ b) →
    (chain base L).Nonempty ∧ (∀ x ∈ chain base L, x < 2 ^ topB b L) ∧ b ≤ topB b L := by
  induction L with
  | nil => intro b base _ hn hb; exact ⟨hn, hb, le_rfl⟩
  | cons p L ih =>
    intro b base hv hn hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    obtain ⟨e1, e2, e3⟩ := ih (p.2 + 1) (addTop base p.1 p.2) h5 (show (addTop base p.1 p.2).Nonempty from hn.mono subset_union_left)
      (addTop_lt (fun x hx => lt_pow_mono (hb x hx) h1) h4)
    exact ⟨e1, e2, by simp only [topB]; omega⟩

theorem nodes_chain (L : List (Finset ℕ × ℕ)) : ∀ (b : ℕ) (base : Finset ℕ), Valid b L →
    base.Nonempty → (∀ x ∈ base, x < 2 ^ b) → ∀ j,
    nodes (chain base L) j = nodes base j + (L.map (fun p => nodes p.1 j + if j = p.2 then 1 else 0)).sum := by
  induction L with
  | nil => intro b base _ _ _ j; simp [chain_nil]
  | cons p L ih =>
    intro b base hv hn hb j
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    rw [chain_cons, ih (p.2 + 1) (addTop base p.1 p.2) h5 (show (addTop base p.1 p.2).Nonempty from hn.mono subset_union_left)
      (addTop_lt (fun x hx => lt_pow_mono (hb x hx) h1) h4),
      nodes_addTop hn h3 (fun x hx => lt_pow_mono (hb x hx) h1) h4]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem Pw_chain (L : List (Finset ℕ × ℕ)) : ∀ (b : ℕ) (base : Finset ℕ), Valid b L →
    base.Nonempty → (∀ x ∈ base, x < 2 ^ b) →
    Pw (chain base L) = Pw base + (L.map (fun p => Pw p.1 + 2 ^ p.2)).sum := by
  induction L with
  | nil => intro b base _ _ _; simp [chain_nil]
  | cons p L ih =>
    intro b base hv hn hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    rw [chain_cons, ih (p.2 + 1) (addTop base p.1 p.2) h5 (show (addTop base p.1 p.2).Nonempty from hn.mono subset_union_left)
      (addTop_lt (fun x hx => lt_pow_mono (hb x hx) h1) h4),
      Pw_addTop hn h3 h2 (fun x hx => lt_pow_mono (hb x hx) h1) h4]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem cov_chain (L : List (Finset ℕ × ℕ)) : ∀ (b : ℕ) (base : Finset ℕ), Valid b L →
    base.Nonempty → (∀ x ∈ base, x < 2 ^ b) → ∀ j, (∀ p ∈ L, j ≠ p.2) →
    cov (chain base L) j = cov base j + (L.map (fun p => cov p.1 j)).sum := by
  induction L with
  | nil => intro b base _ _ _ j _; simp [chain_nil]
  | cons p L ih =>
    intro b base hv hn hb j hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    rw [chain_cons, ih (p.2 + 1) (addTop base p.1 p.2) h5 (show (addTop base p.1 p.2).Nonempty from hn.mono subset_union_left)
      (addTop_lt (fun x hx => lt_pow_mono (hb x hx) h1) h4) j (fun q hq => hj q (List.mem_cons_of_mem _ hq)),
      cov_addTop' hn h3 h2 (fun x hx => lt_pow_mono (hb x hx) h1) h4 (hj p List.mem_cons_self)]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem dbl_singleton (x : ℕ) : ¬ dbl {x} := by
  rintro ⟨a, ha, b, hb, hne, -⟩; rw [mem_singleton] at ha hb; exact hne (ha.trans hb.symm)

theorem cov_singleton (x j : ℕ) : cov {x} j = 0 := by
  classical
  rw [cov_eq_blocks, card_eq_zero, filter_eq_empty_iff]
  intro c _ ⟨⟨a, ha, b, hb, e⟩, _⟩
  unfold blk at ha hb
  rw [mem_filter, mem_singleton] at ha hb
  exact e (by rw [ha.1, hb.1])

open Classical in
theorem cov_chain_inner (L : List (Finset ℕ × ℕ)) (hL : ∀ p ∈ L, p.1 = {0}) :
    ∀ (b : ℕ) (base : Finset ℕ), Valid b L →
    base.Nonempty → (∀ x ∈ base, x < 2 ^ b) → ∀ j,
    cov (chain base L) j = cov base j + (L.map (fun p => if j = p.2 ∧ dbl base then 1 else 0)).sum ∧
    (dbl (chain base L) ↔ dbl base) := by
  induction L with
  | nil => intro b base _ _ _ j; simp [chain_nil]
  | cons p L ih =>
    intro b base hv hn hb j
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    have hp : p.1 = {0} := hL p List.mem_cons_self
    have hb' : ∀ x ∈ base, x < 2 ^ p.2 := fun x hx => lt_pow_mono (hb x hx) h1
    obtain ⟨e1, e2⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (p.2 + 1) (addTop base p.1 p.2) h5
      (show (addTop base p.1 p.2).Nonempty from hn.mono subset_union_left) (addTop_lt hb' h4) j
    have hd : dbl (addTop base p.1 p.2) ↔ dbl base := by
      rw [dbl_addTop h2 hb' h4, hp]; simp [dbl_singleton]
    refine ⟨?_, by rw [chain_cons, e2, hd]⟩
    rw [chain_cons, e1, cov_addTop hn h3 h2 hb' h4]
    simp only [List.map_cons, List.sum_cons, hp, cov_singleton, dbl_singleton, or_false]
    have hmap : (L.map (fun q => if j = q.2 ∧ dbl (addTop base {0} p.2) then 1 else 0)) =
        (L.map (fun q => if j = q.2 ∧ dbl base then 1 else 0)) := by
      rw [← hp]; congr 1; funext q; rw [hd]
    rw [hp] at hd
    rw [hmap]
    by_cases hj : j < p.2
    · rw [if_pos hj, if_neg (by omega)]; ring
    · rw [if_neg hj, cov_of_lt hb' (by omega)]
      by_cases hj2 : j = p.2
      · subst hj2
        by_cases hdb : dbl base <;> simp [hdb]
      · simp [hj2]

theorem mem_chain (L : List (Finset ℕ × ℕ)) : ∀ (base : Finset ℕ) (x : ℕ),
    x ∈ chain base L ↔ x ∈ base ∨ ∃ p ∈ L, ∃ y ∈ p.1, x = y + 2 ^ p.2 := by
  induction L with
  | nil => intro base x; simp [chain_nil]
  | cons p L ih =>
    intro base x
    rw [chain_cons, ih, mem_addTop]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨y, hy, e⟩) | ⟨q, hq, y, hy, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl rfl, y, hy, e⟩
      · exact Or.inr ⟨q, Or.inr hq, y, hy, e⟩
    · rintro (h | ⟨q, (rfl | hq), y, hy, e⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨y, hy, e⟩)
      · exact Or.inr ⟨q, hq, y, hy, e⟩

theorem card_chain (L : List (Finset ℕ × ℕ)) : ∀ (b : ℕ) (base : Finset ℕ), Valid b L →
    (∀ x ∈ base, x < 2 ^ b) →
    (chain base L).card = base.card + (L.map (fun p => p.1.card)).sum := by
  induction L with
  | nil => intro b base _ _; simp [chain_nil]
  | cons p L ih =>
    intro b base hv hb
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    have hb' : ∀ x ∈ base, x < 2 ^ p.2 := fun x hx => lt_pow_mono (hb x hx) h1
    rw [chain_cons, ih (p.2 + 1) (addTop base p.1 p.2) h5 (addTop_lt hb' h4)]
    unfold addTop
    rw [card_union_of_disjoint, card_image_of_injective _ (add_left_injective _)]
    · simp only [List.map_cons, List.sum_cons]; ring
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx'
      have := hb' _ hx
      omega

end Proof
