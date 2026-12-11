import Proof.Construction
import Proof.Count

/-!
# The parsimonious digit construction counts models

For a formula `φ` with clauses of at most three literals, the number of sub-families of the items
of `nums φ` summing to `tgt φ` is the number of models of `φ`.
-/

namespace Thm9

open Cslib.Complexity Cslib.Logic.PL Finset

/-- Literal items `(i, b)` and slack items `(j, c)`. -/
abbrev Item : Type := (ℕ × Bool) ⊕ (ℕ × Bool)

section

variable (φ : CNF ℕ)

/-- The items, in the order of `nums`. -/
def items : List Item :=
  ((List.range φ.distinctVars.length).flatMap fun i => [.inl (i, true), .inl (i, false)]) ++
    (List.range φ.length).flatMap fun j => [.inr (j, true), .inr (j, false)]

/-- Slack digit: `1` for `true`, `2` for `false`. -/
def sd (c : Bool) : ℕ := if c then 1 else 2

/-- The value of an item. -/
def val : Item → ℕ :=
  Sum.elim (fun a => ThreeSAT.octal (ThreeSAT.literalDigits φ a.1 a.2))
    fun c => sd c.2 * 8 ^ (φ.distinctVars.length + c.1)

/-- The base-8 digit of an item at a position. -/
def dig : Item → ℕ → ℕ :=
  Sum.elim (fun a p => if p ∈ ThreeSAT.literalDigits φ a.1 a.2 then 1 else 0)
    fun c p => if p = φ.distinctVars.length + c.1 then sd c.2 else 0

/-- All items. -/
def itemSet : Finset Item :=
  (range φ.distinctVars.length ×ˢ univ).disjSum (range φ.length ×ˢ univ)

theorem nums_eq : nums φ = (items φ).map (val φ) := by
  simp [nums, items, List.map_flatMap, val, sd]

theorem mem_items {x : Item} : x ∈ items φ ↔ x ∈ itemSet φ := by
  rcases x with ⟨i, b⟩ | ⟨j, c⟩
  · cases b <;> simp [items, itemSet]
  · cases c <;> simp [items, itemSet]

theorem nodup_items : (items φ).Nodup := by
  refine List.Nodup.append ?_ ?_ ?_
  · refine List.nodup_flatMap.2 ⟨fun i _ => by simp, ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun i _ i' _ h => by
      simpa [Function.onFun] using h.symm
  · refine List.nodup_flatMap.2 ⟨fun j _ => by simp, ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun j _ j' _ h => by
      simpa [Function.onFun] using h.symm
  · simp [List.disjoint_left]

theorem items_toFinset : (items φ).toFinset = itemSet φ := by
  ext x; simp [mem_items]

theorem mem_lit {i : ℕ} {b : Bool} {p : ℕ} :
    p ∈ ThreeSAT.literalDigits φ i b ↔
      p = i ∨ ∃ j < φ.length, ThreeSAT.covers φ i b j = true ∧ p = φ.distinctVars.length + j := by
  simp only [ThreeSAT.literalDigits, List.mem_cons, List.mem_map, List.mem_filter,
    List.mem_range]
  constructor
  · rintro (h | ⟨j, ⟨hj, hc⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, hc, rfl⟩
  · rintro (h | ⟨j, hj, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, ⟨hj, hc⟩, rfl⟩

theorem nodup_lit {i : ℕ} (hi : i < φ.distinctVars.length) (b : Bool) :
    (ThreeSAT.literalDigits φ i b).Nodup := by
  refine List.nodup_cons.2 ⟨fun h => ?_, ((List.nodup_range).filter _).map
    (fun _ _ h => Nat.add_left_cancel h)⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
  omega

theorem val_eq {x : Item} (hx : x ∈ itemSet φ) :
    val φ x = ∑ p ∈ range (φ.distinctVars.length + φ.length), dig φ x p * 8 ^ p := by
  rcases x with ⟨i, b⟩ | ⟨j, c⟩
  · have hi : i < φ.distinctVars.length := by simpa [itemSet] using hx
    simp only [val, dig, Sum.elim_inl, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, ThreeSAT.octal, ← List.sum_toFinset _ (nodup_lit φ hi b)]
    congr 1
    ext p
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      refine ⟨?_, hp⟩
      rcases (mem_lit φ).1 hp with rfl | ⟨j, hj, -, rfl⟩ <;> omega
    · exact fun h => h.2
  · have hj : j < φ.length := by simpa [itemSet] using hx
    simp only [val, dig, Sum.elim_inr, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (range _) (φ.distinctVars.length + j)]
    simp [hj]

theorem tgt_eq : tgt φ = ∑ p ∈ range (φ.distinctVars.length + φ.length),
    (if p < φ.distinctVars.length then 1 else 4) * 8 ^ p := by
  rw [sum_range_add, tgt, List.sum_map_range_eq_sum_range, List.sum_map_range_eq_sum_range]
  congr 1
  · exact sum_congr rfl fun p hp => by simp [mem_range.1 hp]
  · exact sum_congr rfl fun j _ => by simp

theorem pairSum (S : Finset (ℕ × Bool)) (j : ℕ) (g : Bool → ℕ) :
    ∑ c ∈ S, (if j = c.1 then g c.2 else 0) =
      (if (j, true) ∈ S then g true else 0) + (if (j, false) ∈ S then g false else 0) := by
  have h1 : ∑ c ∈ S, (if j = c.1 then g c.2 else 0) =
      ∑ c ∈ ({(j, true), (j, false)} : Finset (ℕ × Bool)), if c ∈ S then g c.2 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_comm]
    symm
    rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := S) (s₂ := {(j, true), (j, false)}))]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rcases c with ⟨j', b⟩
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq] at hc
      rcases hc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · intro c hcS hc
      rcases c with ⟨j', b⟩
      have : ¬ j = j' := by
        intro h; subst h; apply hc; cases b <;> simp [hcS]
      simp [this]
  rw [h1, Finset.sum_pair (by simp)]

theorem dig_inl_var {a : ℕ × Bool} {i : ℕ} (hi : i < φ.distinctVars.length) :
    dig φ (.inl a) i = if i = a.1 then 1 else 0 := by
  simp only [dig, Sum.elim_inl]
  congr 1
  apply propext
  rw [mem_lit]
  constructor
  · rintro (h | ⟨j, -, -, rfl⟩)
    · exact h
    · omega
  · exact Or.inl

theorem dig_inl_clause {a : ℕ × Bool} (ha : a.1 < φ.distinctVars.length) {j : ℕ}
    (hj : j < φ.length) :
    dig φ (.inl a) (φ.distinctVars.length + j) =
      if ThreeSAT.covers φ a.1 a.2 j = true then 1 else 0 := by
  simp only [dig, Sum.elim_inl]
  congr 1
  apply propext
  rw [mem_lit]
  constructor
  · rintro (h | ⟨j', -, hc, h⟩)
    · omega
    · rwa [Nat.add_left_cancel h]
  · exact fun h => Or.inr ⟨j, hj, h, rfl⟩

theorem digSum_var (A B : Finset (ℕ × Bool)) {i : ℕ} (hi : i < φ.distinctVars.length) :
    ∑ x ∈ A.disjSum B, dig φ x i =
      (if (i, true) ∈ A then 1 else 0) + (if (i, false) ∈ A then 1 else 0) := by
  rw [Finset.sum_disjSum]
  have hB : ∑ c ∈ B, dig φ (.inr c) i = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [dig, Sum.elim_inr]
    exact ite_eq_right_iff.2 fun h => by omega
  rw [hB, add_zero]
  rw [Finset.sum_congr rfl fun a _ => dig_inl_var φ (a := a) hi]
  exact pairSum A i fun _ => 1

theorem digSum_clause {A : Finset (ℕ × Bool)} (hA : A ⊆ range φ.distinctVars.length ×ˢ univ)
    (B : Finset (ℕ × Bool)) {j : ℕ} (hj : j < φ.length) :
    ∑ x ∈ A.disjSum B, dig φ x (φ.distinctVars.length + j) =
      #{a ∈ A | ThreeSAT.covers φ a.1 a.2 j = true} +
        ((if (j, true) ∈ B then 1 else 0) + (if (j, false) ∈ B then 2 else 0)) := by
  rw [Finset.sum_disjSum, Finset.card_filter]
  congr 1
  · refine Finset.sum_congr rfl fun a ha => ?_
    exact dig_inl_clause φ (by simpa using (mem_product.1 (hA ha)).1) hj
  · have : ∀ c : ℕ × Bool, dig φ (.inr c) (φ.distinctVars.length + j) =
        if j = c.1 then sd c.2 else 0 := fun c => by
      simp only [dig, Sum.elim_inr, Nat.add_left_cancel_iff]
    rw [Finset.sum_congr rfl fun c _ => this c, pairSum B j sd]
    simp [sd]

theorem card_covers_le (A : Finset (ℕ × Bool)) (j : ℕ) :
    #{a ∈ A | ThreeSAT.covers φ a.1 a.2 j = true} ≤ (φ.getD j []).length := by
  classical
  calc #{a ∈ A | ThreeSAT.covers φ a.1 a.2 j = true}
      ≤ #(((φ.getD j []).map fun l => (φ.distinctVars.idxOf l.1, l.2)).toFinset) := by
        refine card_le_card fun a ha => ?_
        obtain ⟨l, hl, hi, hb⟩ := ThreeSAT.covers_eq_true_iff.1 (mem_filter.1 ha).2
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, by rw [hi, hb]⟩)
    _ ≤ _ := (List.toFinset_card_le _).trans (List.length_map ..).le

theorem forall_lt_add_iff' {L k : ℕ} {P : ℕ → Prop} :
    (∀ p < L + k, P p) ↔ (∀ i < L, P i) ∧ ∀ j < k, P (L + j) := by
  refine ⟨fun h => ⟨fun i hi => h i (by omega), fun j hj => h _ (by omega)⟩, fun h p hp => ?_⟩
  rcases Nat.lt_or_ge p L with hpL | hpL
  · exact h.1 p hpL
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hpL
    exact h.2 j (by omega)

/-- The digit conditions on a family `A` of literal items and `B` of slack items. -/
def Good (A B : Finset (ℕ × Bool)) : Prop :=
  (∀ i < φ.distinctVars.length,
      (if (i, true) ∈ A then 1 else 0) + (if (i, false) ∈ A then 1 else 0) = 1) ∧
    ∀ j < φ.length, #{a ∈ A | ThreeSAT.covers φ a.1 a.2 j = true} +
      ((if (j, true) ∈ B then 1 else 0) + (if (j, false) ∈ B then 2 else 0)) = 4

instance (A B : Finset (ℕ × Bool)) : Decidable (Good φ A B) := by
  unfold Good; infer_instance

theorem sum_eq_tgt_iff (hφ : ∀ c ∈ φ, c.length ≤ 3) {F : Finset Item} (hF : F ⊆ itemSet φ) :
    ∑ x ∈ F, val φ x = tgt φ ↔ Good φ F.toLeft F.toRight := by
  have hsplit := subset_disjSum.1 hF
  have hswap : ∑ x ∈ F, val φ x = ∑ p ∈ range (φ.distinctVars.length + φ.length),
      (∑ x ∈ F, dig φ x p) * 8 ^ p := by
    rw [Finset.sum_congr rfl fun x hx => val_eq φ (hF hx), Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul ..).symm
  have hU : ∀ p < φ.distinctVars.length + φ.length, ∑ x ∈ itemSet φ, dig φ x p < 8 := by
    refine forall_lt_add_iff'.2 ⟨fun i hi => ?_, fun j hj => ?_⟩
    · rw [itemSet, digSum_var φ _ _ hi]
      split_ifs <;> omega
    · rw [itemSet, digSum_clause φ subset_rfl _ hj]
      have h₁ := card_covers_le φ (range φ.distinctVars.length ×ˢ (univ : Finset Bool)) j
      have h₂ := hφ _ (List.getD_mem [] hj)
      split_ifs <;> omega
  have hFle : ∀ p < φ.distinctVars.length + φ.length, ∑ x ∈ F, dig φ x p < 8 := fun p hp =>
    (Finset.sum_le_sum_of_subset hF).trans_lt (hU p hp)
  rw [hswap, tgt_eq, Nat.sum_range_mul_pow_inj hFle (fun p _ => by split_ifs <;> omega),
    forall_lt_add_iff', ← toLeft_disjSum_toRight (u := F)]
  simp only [toLeft_disjSum, toRight_disjSum]
  refine and_congr (forall₂_congr fun i hi => ?_) (forall₂_congr fun j hj => ?_)
  · rw [digSum_var φ _ _ hi]
    simp only [hi, ↓reduceIte]
  · rw [digSum_clause φ hsplit.1 _ hj]
    have h : ¬ (φ.distinctVars.length + j < φ.distinctVars.length) := by omega
    simp only [h, ↓reduceIte]

/-- The literal items chosen by an assignment of the numbered variables. -/
def toA (b : Fin φ.distinctVars.length → Bool) : Finset (ℕ × Bool) :=
  univ.image fun i => (i.val, b i)

theorem mem_toA {b : Fin φ.distinctVars.length → Bool} {i : ℕ} {c : Bool} :
    (i, c) ∈ toA φ b ↔ ∃ h : i < φ.distinctVars.length, b ⟨i, h⟩ = c := by
  simp only [toA, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨i', rfl, rfl⟩; exact ⟨i'.2, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨⟨i, h⟩, rfl, rfl⟩

theorem toA_subset (b : Fin φ.distinctVars.length → Bool) :
    toA φ b ⊆ range φ.distinctVars.length ×ˢ univ := by
  rintro ⟨i, c⟩ h
  obtain ⟨hi, -⟩ := (mem_toA φ).1 h
  simpa using hi

/-- Number of chosen literal items covering clause `j`. -/
def cnt (b : Fin φ.distinctVars.length → Bool) (j : ℕ) : ℕ :=
  #{a ∈ toA φ b | ThreeSAT.covers φ a.1 a.2 j = true}

/-- The slack items completing clause digits to `4`. -/
def toB (b : Fin φ.distinctVars.length → Bool) : Finset (ℕ × Bool) :=
  (range φ.length ×ˢ univ).filter fun c => if c.2 then cnt φ b c.1 ≠ 2 else cnt φ b c.1 ≤ 2

/-- The assignment of all variables induced by an assignment of the numbered ones. -/
def σb (b : Fin φ.distinctVars.length → Bool) (v : ℕ) : Bool :=
  if h : φ.distinctVars.idxOf v < φ.distinctVars.length then b ⟨_, h⟩ else false

theorem mem_vars_of_mem_clause {j : ℕ} {l : Literal ℕ} (hl : l ∈ φ.getD j []) :
    l.1 ∈ φ.distinctVars := by
  refine CNF.mem_distinctVars.2 ?_
  rcases Nat.lt_or_ge j φ.length with hj | hj
  · exact List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨_, List.getD_mem [] hj, hl⟩, rfl⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj] at hl
    simp at hl

theorem eval_iff_cnt (b : Fin φ.distinctVars.length → Bool) :
    φ.eval (σb φ b) = true ↔ ∀ j < φ.length, 1 ≤ cnt φ b j := by
  constructor
  · intro hσ j hj
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff _ _).1
      ((CNF.eval_eq_true_iff _ _).1 hσ _ (List.getD_mem [] hj))
    have hidx : φ.distinctVars.idxOf l.1 < φ.distinctVars.length :=
      List.idxOf_lt_length_iff.2 (mem_vars_of_mem_clause φ hl)
    refine card_pos.2 ⟨(φ.distinctVars.idxOf l.1, l.2), mem_filter.2 ⟨(mem_toA φ).2
      ⟨hidx, ?_⟩, ThreeSAT.covers_eq_true_iff.2 ⟨l, hl, rfl, rfl⟩⟩⟩
    simpa [σb, hidx] using hσl
  · intro h
    refine (CNF.eval_eq_true_iff _ _).2 fun c hc => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨⟨i, e⟩, ha⟩ := card_pos.1 (h j hj)
    obtain ⟨haA, hcov⟩ := mem_filter.1 ha
    obtain ⟨hi, rfl⟩ := (mem_toA φ).1 haA
    obtain ⟨l, hl, hli, hle⟩ := ThreeSAT.covers_eq_true_iff.1 hcov
    rw [List.getD_eq_getElem _ _ hj] at hl
    refine (Clause.eval_eq_true_iff _ _).2 ⟨l, hl, ?_⟩
    simp only at hli hle
    subst hli
    simp [σb, hi, hle]

theorem modelCount_eq :
    φ.modelCount = #{b : Fin φ.distinctVars.length → Bool | φ.eval (σb φ b) = true} := by
  have hnd := CNF.nodup_distinctVars φ
  have hsb : ∀ σ : ℕ → Bool, ∀ v ∈ φ.vars,
      σb φ (fun i => σ φ.distinctVars[i]) v = σ v := by
    intro σ v hv
    have hv' := CNF.mem_distinctVars.2 hv
    have hidx : φ.distinctVars.idxOf v < φ.distinctVars.length := List.idxOf_lt_length_iff.2 hv'
    simp [σb, hidx, List.getElem_idxOf hidx]
  refine CNF.modelCount_eq_card_filter (fun σ i => σ φ.distinctVars[i]) _ ?_ ?_
  · intro σ τ _ _
    constructor
    · intro h v hv
      have hidx : φ.distinctVars.idxOf v < φ.distinctVars.length :=
        List.idxOf_lt_length_iff.2 (CNF.mem_distinctVars.2 hv)
      have := congrFun h ⟨_, hidx⟩
      simpa [List.getElem_idxOf hidx] using this
    · intro h
      funext i
      exact h _ (CNF.mem_distinctVars.1 (List.getElem_mem _))
  · intro b
    constructor
    · intro hb
      refine ⟨σb φ b, hb, funext fun i => ?_⟩
      have h1 := hnd.idxOf_getElem i.1 i.2
      simp [σb, h1]
    · rintro ⟨σ, hσ, rfl⟩
      rw [CNF.eval_congr (hsb σ)]
      exact hσ

theorem cnt_le (hφ : ∀ c ∈ φ, c.length ≤ 3) (b : Fin φ.distinctVars.length → Bool) {j : ℕ}
    (hj : j < φ.length) : cnt φ b j ≤ 3 :=
  (card_covers_le φ _ j).trans (hφ _ (List.getD_mem [] hj))

theorem A_eq {A : Finset (ℕ × Bool)} (hA : A ⊆ range φ.distinctVars.length ×ˢ univ)
    (hvar : ∀ i < φ.distinctVars.length,
      (if (i, true) ∈ A then 1 else 0) + (if (i, false) ∈ A then 1 else 0) = 1) :
    A = toA φ (fun i => decide ((i.val, true) ∈ A)) := by
  ext ⟨i, c⟩
  rw [mem_toA]
  constructor
  · intro h
    have hi : i < φ.distinctVars.length := by simpa using (mem_product.1 (hA h)).1
    refine ⟨hi, ?_⟩
    have := hvar i hi
    cases c <;> split_ifs at this <;> simp_all
  · rintro ⟨hi, hc⟩
    have := hvar i hi
    cases c <;> split_ifs at this <;> simp_all

theorem B_eq (hφ : ∀ c ∈ φ, c.length ≤ 3) (b : Fin φ.distinctVars.length → Bool)
    {B : Finset (ℕ × Bool)} (hB : B ⊆ range φ.length ×ˢ univ)
    (hcl : ∀ j < φ.length, cnt φ b j +
      ((if (j, true) ∈ B then 1 else 0) + (if (j, false) ∈ B then 2 else 0)) = 4) :
    B = toB φ b := by
  ext ⟨j, c⟩
  simp only [toB, mem_filter, mem_product, mem_range, mem_univ, and_true]
  constructor
  · intro h
    have hj : j < φ.length := by simpa using (mem_product.1 (hB h)).1
    refine ⟨hj, ?_⟩
    have h1 := hcl j hj
    have h2 := cnt_le φ hφ b hj
    cases c <;> split_ifs at h1 <;> simp_all
  · rintro ⟨hj, hc⟩
    have h1 := hcl j hj
    have h2 := cnt_le φ hφ b hj
    cases c <;> split_ifs at h1 with ha hb <;> simp_all

theorem good_of (hφ : ∀ c ∈ φ, c.length ≤ 3) (b : Fin φ.distinctVars.length → Bool)
    (h : ∀ j < φ.length, 1 ≤ cnt φ b j) : Good φ (toA φ b) (toB φ b) := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have h1 : (i, true) ∈ toA φ b ↔ b ⟨i, hi⟩ = true := by simp [mem_toA, hi]
    have h2 : (i, false) ∈ toA φ b ↔ b ⟨i, hi⟩ = false := by simp [mem_toA, hi]
    cases hb : b ⟨i, hi⟩ <;> simp_all
  · have h1 := h j hj
    have h2 := cnt_le φ hφ b hj
    change cnt φ b j + _ = 4
    simp only [toB, mem_filter, mem_product, mem_range, mem_univ, and_true, hj, true_and,
      ↓reduceIte, Bool.false_eq_true]
    split_ifs <;> omega

theorem card_good (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    #{b : Fin φ.distinctVars.length → Bool | φ.eval (σb φ b) = true} =
      #{F ∈ (itemSet φ).powerset | Good φ F.toLeft F.toRight} := by
  refine Finset.card_bij' (fun b _ => (toA φ b).disjSum (toB φ b))
    (fun F _ i => decide ((i.val, true) ∈ F.toLeft)) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_filter, eval_iff_cnt] at hb
    rw [mem_filter, mem_powerset, toLeft_disjSum, toRight_disjSum]
    refine ⟨disjSum_mono (toA_subset φ b) (filter_subset _ _), good_of φ hφ b hb.2⟩
  · intro F hF
    rw [mem_filter, mem_powerset] at hF
    obtain ⟨hFU, hvar, hcl⟩ := hF
    have hsplit := subset_disjSum.1 hFU
    rw [mem_filter, eval_iff_cnt]
    refine ⟨mem_univ _, fun j hj => ?_⟩
    have h1 := hcl j hj
    rw [A_eq φ hsplit.1 hvar] at h1
    change cnt φ _ j + _ = 4 at h1
    split_ifs at h1 <;> omega
  · intro b _
    funext i
    simp [mem_toA]
  · intro F hF
    rw [mem_filter, mem_powerset] at hF
    obtain ⟨hFU, hvar, hcl⟩ := hF
    have hsplit := subset_disjSum.1 hFU
    have hA := A_eq φ hsplit.1 hvar
    conv_rhs => rw [← toLeft_disjSum_toRight (u := F)]
    congr 1
    · exact hA.symm
    · refine (B_eq φ hφ _ hsplit.2 fun j hj => ?_).symm
      have := hcl j hj
      rw [hA] at this
      exact this

end

end Thm9
