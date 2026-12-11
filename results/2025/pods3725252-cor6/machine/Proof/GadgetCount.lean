import Proof.Gadget

/-!
# Counting the independent sets of the gadget hypergraph modulo `2^(m+1)`
-/

namespace MCSProof

open Finset Cslib.Logic.PL

section

variable {m s : ℕ} {ψ : CNF ℕ}

/-- The explicit form of independence (`indepS_PKs_iff`). -/
def Good (m s : ℕ) (ψ : CNF ℕ) (V : Finset ℕ) : Prop :=
  (m * s ∉ V ∧ m * s + 1 ∉ V) ∧
  (∀ i < m, ¬ (i * s ∈ V ∧ i * s + 1 ∈ V)) ∧
  (∀ i < m, ∀ j < m + 1, i * s + 2 + j ∈ V → i * s ∉ V ∧ i * s + 1 ∉ V) ∧
  (∀ C ∈ ψ, ∃ l ∈ C, litV s l ∉ V)

/-- Every variable is assigned. -/
def Full (m s : ℕ) (V : Finset ℕ) : Prop := ∀ i < m, i * s ∈ V ∨ i * s + 1 ∈ V

/-- The independent set of a full assignment. -/
def Vσ (m s : ℕ) (σ : ℕ → Bool) : Finset ℕ :=
  (Finset.range (m * s + 2)).filter fun k =>
    k < m * s ∧ ((k % s = 0 ∧ σ (k / s) = true) ∨ (k % s = 1 ∧ σ (k / s) = false))

theorem mem_Vσ_block {σ : ℕ → Bool} {i r : ℕ} (hi : i < m) (hr : r < s) :
    i * s + r ∈ Vσ m s σ ↔ ((r = 0 ∧ σ i = true) ∨ (r = 1 ∧ σ i = false)) := by
  have h := div_mod_block (i := i) hr
  have hl := block_lt hi hr
  simp only [Vσ, Finset.mem_filter, Finset.mem_range, h.1, h.2]
  constructor
  · rintro ⟨-, -, h⟩; exact h
  · intro h; exact ⟨by omega, hl, h⟩

theorem lt_of_mem_Vσ {σ : ℕ → Bool} {k : ℕ} (h : k ∈ Vσ m s σ) : k < m * s := by
  simp only [Vσ, Finset.mem_filter] at h; exact h.2.1

theorem litV_eq {l : Literal ℕ} : litV s l = l.1 * s + (if l.2 then 1 else 0) := rfl

variable (hs : s = m + 3)
include hs

theorem good_Vσ_iff (hψ : ∀ v ∈ ψ.vars, v < m) (σ : ℕ → Bool) :
    Good m s ψ (Vσ m s σ) ↔ ψ.eval σ = true := by
  have hsp : 3 ≤ s := by omega
  unfold Good
  rw [CNF.eval_eq_true_iff]
  have hd : m * s ∉ Vσ m s σ ∧ m * s + 1 ∉ Vσ m s σ :=
    ⟨fun h => by have := lt_of_mem_Vσ h; omega, fun h => by have := lt_of_mem_Vσ h; omega⟩
  have hp : ∀ i < m, ¬ (i * s ∈ Vσ m s σ ∧ i * s + 1 ∈ Vσ m s σ) := by
    rintro i hi ⟨h1, h2⟩
    rw [← Nat.add_zero (i * s), mem_Vσ_block hi (by omega)] at h1
    rw [mem_Vσ_block hi (by omega)] at h2
    have e1 : σ i = true := by rcases h1 with ⟨-, h⟩ | ⟨h, -⟩ <;> first | exact h | omega
    have e2 : σ i = false := by rcases h2 with ⟨h, -⟩ | ⟨-, h⟩ <;> first | exact h | omega
    rw [e1] at e2; exact absurd e2 (by decide)
  have hg : ∀ i < m, ∀ j < m + 1, i * s + 2 + j ∈ Vσ m s σ →
      i * s ∉ Vσ m s σ ∧ i * s + 1 ∉ Vσ m s σ := by
    intro i hi j hj h
    rw [Nat.add_assoc, mem_Vσ_block hi (by omega)] at h
    omega
  suffices hcl : (∀ C ∈ ψ, ∃ l ∈ C, litV s l ∉ Vσ m s σ) ↔ ∀ c ∈ ψ, Clause.eval σ c = true from
    ⟨fun h => hcl.1 h.2.2.2, fun h => ⟨hd, hp, hg, hcl.2 h⟩⟩
  refine forall₂_congr fun C hC => ?_
  rw [Clause.eval_eq_true_iff]
  refine exists_congr fun l => and_congr_right fun hl => ?_
  have hv : l.1 < m := hψ l.1 (CNF.mem_vars.2 ⟨C, hC, l.2, hl⟩)
  rw [litV_eq, mem_Vσ_block hv (by split_ifs <;> omega)]
  rcases l with ⟨v, b⟩
  cases b <;> cases hσ : σ v <;> simp [hσ]

theorem full_Vσ (σ : ℕ → Bool) : Full m s (Vσ m s σ) := by
  intro i hi
  have h0 := mem_Vσ_block (σ := σ) hi (show 0 < s by omega)
  have h1 := mem_Vσ_block (σ := σ) hi (show 1 < s by omega)
  rw [Nat.add_zero] at h0
  cases hσ : σ i <;> simp_all

theorem eq_Vσ_of_good_full {V : Finset ℕ} (hV : V ⊆ Finset.range (m * s + 2))
    (hg : Good m s ψ V) (hf : Full m s V) :
    V = Vσ m s (fun i => decide (i * s ∈ V)) := by
  have hs0 : 0 < s := by omega
  ext k
  by_cases hk : k < m * s
  · obtain ⟨i, r, rfl, hr, hi⟩ : ∃ i r, k = i * s + r ∧ r < s ∧ i < m :=
      ⟨k / s, k % s, eq_block s k, Nat.mod_lt _ hs0, div_lt_of_lt_mul hk⟩
    rw [mem_Vσ_block hi hr]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    have hpair := hg.2.1 i hi
    have hfull := hf i hi
    by_cases h0 : r = 0
    · subst h0; simp
    · by_cases h1 : r = 1
      · subst h1; simp only [one_ne_zero, false_and, true_and, false_or]
        tauto
      · simp only [h0, h1, false_and, or_self, iff_false]
        intro hkV
        have hj : r - 2 < m + 1 := by omega
        have := hg.2.2.1 i hi (r - 2) hj
          (by rwa [show i * s + 2 + (r - 2) = i * s + r by omega])
        tauto
  · have : k ∉ Vσ m s (fun i => decide (i * s ∈ V)) := fun h => hk (lt_of_mem_Vσ h)
    simp only [this, iff_false]
    intro hkV
    have := Finset.mem_range.1 (hV hkV)
    have : k = m * s ∨ k = m * s + 1 := by omega
    rcases this with rfl | rfl
    · exact hg.1.1 hkV
    · exact hg.1.2 hkV

variable (hψ : ∀ v ∈ ψ.vars, v < m)
include hψ

theorem good_iff_indep (V : Finset ℕ) : IndepS (PKs m s ψ) (m * s + 2) V ↔ Good m s ψ V :=
  indepS_PKs_iff (by omega) hψ V

open Classical in
/-- **Full independent sets are satisfying assignments.** -/
theorem card_full (hψ' : ∀ v < m, v ∈ ψ.vars) :
    ((Finset.range (m * s + 2)).powerset.filter fun V => Good m s ψ V ∧ Full m s V).card =
      ψ.modelCount := by
  have hs0 : 0 < s := by omega
  let S := (Finset.range (m * s + 2)).powerset
  let f : (ℕ → Bool) → S := fun σ =>
    ⟨Vσ m s σ, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
  have hvars : ∀ v, v ∈ ψ.vars ↔ v < m := fun v => ⟨hψ v, hψ' v⟩
  have hdet : ∀ σ τ : ℕ → Bool, (∀ v < m, σ v = τ v) → Vσ m s σ = Vσ m s τ := by
    intro σ τ h
    ext k
    simp only [Vσ, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := h (k / s) (div_lt_of_lt_mul h2)
      exact ⟨h1, h2, by rwa [← this]⟩
    · rintro ⟨h1, h2, h3⟩
      have := h (k / s) (div_lt_of_lt_mul h2)
      exact ⟨h1, h2, by rwa [this]⟩
  rw [CNF.modelCount_eq_card_filter (ι := S) f (fun V => Good m s ψ V.1 ∧ Full m s V.1)]
  · symm
    refine Finset.card_bij (fun V _ => V.1) ?_ ?_ ?_
    · intro V hV
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢
      exact ⟨V.2, hV⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro V hV
      simp only [Finset.mem_filter] at hV
      exact ⟨⟨V, hV.1⟩, by simpa using hV.2, rfl⟩
  · intro σ τ hσ hτ
    simp only [f, Subtype.mk.injEq]
    constructor
    · intro h v hv
      have hv' := hψ v hv
      have h1 := mem_Vσ_block (σ := σ) hv' (show 0 < s by omega)
      have h2 := mem_Vσ_block (σ := τ) hv' (show 0 < s by omega)
      rw [h] at h1
      rw [h1] at h2
      cases hσv : σ v <;> cases hτv : τ v <;> simp_all
    · intro h
      exact hdet σ τ fun v hv => h v ((hvars v).2 hv)
  · intro V
    constructor
    · rintro ⟨hg, hf⟩
      refine ⟨fun i => decide (i * s ∈ V.1), ?_, ?_⟩
      · rw [← good_Vσ_iff hs hψ, ← eq_Vσ_of_good_full hs (Finset.mem_powerset.1 V.2) hg hf]
        exact hg
      · apply Subtype.ext
        exact (eq_Vσ_of_good_full hs (Finset.mem_powerset.1 V.2) hg hf).symm
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨(good_Vσ_iff hs hψ σ).2 hσ, full_Vσ hs σ⟩


/-! ### The independent sets with an unassigned variable -/

/-- The vertices `aᵢ`, `bᵢ`. -/
def ABs (m s : ℕ) : Finset ℕ := (Finset.range (m * s)).filter fun k => k % s < 2

/-- The vertices `yᵢⱼ`. -/
def YSs (m s : ℕ) : Finset ℕ := (Finset.range (m * s)).filter fun k => 2 ≤ k % s

omit hs hψ in
theorem mem_ABs_block {i r : ℕ} (hi : i < m) (hr : r < s) : i * s + r ∈ ABs m s ↔ r < 2 := by
  have h := div_mod_block (i := i) hr
  simp only [ABs, Finset.mem_filter, Finset.mem_range, h.2, block_lt hi hr, true_and]

omit hs hψ in
theorem mem_YSs_block {i r : ℕ} (hi : i < m) (hr : r < s) : i * s + r ∈ YSs m s ↔ 2 ≤ r := by
  have h := div_mod_block (i := i) hr
  simp only [YSs, Finset.mem_filter, Finset.mem_range, h.2, block_lt hi hr, true_and]

omit hs hψ in
theorem ABs_sub {k : ℕ} (h : k ∈ ABs m s) : k < m * s := by
  simp only [ABs, Finset.mem_filter, Finset.mem_range] at h; exact h.1

omit hs hψ in
theorem YSs_sub {k : ℕ} (h : k ∈ YSs m s) : k < m * s := by
  simp only [YSs, Finset.mem_filter, Finset.mem_range] at h; exact h.1

omit hs hψ in
theorem not_mem_ABs_of_YSs {k : ℕ} (h : k ∈ YSs m s) : k ∉ ABs m s := by
  simp only [YSs, ABs, Finset.mem_filter, Finset.mem_range] at h ⊢; omega

omit hs hψ in
theorem sub_AB_Y {V : Finset ℕ} (hV : V ⊆ Finset.range (m * s + 2)) (hg : Good m s ψ V) :
    V ⊆ ABs m s ∪ YSs m s := by
  intro k hk
  have := Finset.mem_range.1 (hV hk)
  simp only [Finset.mem_union, ABs, YSs, Finset.mem_filter, Finset.mem_range]
  by_cases hk' : k < m * s
  · omega
  · exfalso
    have : k = m * s ∨ k = m * s + 1 := by omega
    rcases this with rfl | rfl
    · exact hg.1.1 hk
    · exact hg.1.2 hk

theorem litV_mem_ABs {C : Clause ℕ} (hC : C ∈ ψ) {l : Literal ℕ} (hl : l ∈ C) :
    litV s l ∈ ABs m s := by
  have hv : l.1 < m := hψ l.1 (CNF.mem_vars.2 ⟨C, hC, l.2, hl⟩)
  rw [litV_eq, mem_ABs_block hv (by split_ifs <;> omega)]
  split_ifs <;> omega

/-- Replacing the `y`-vertices by free `y`-vertices of the unassigned variables keeps
independence. -/
theorem good_union {V₀ Y : Finset ℕ} (hg : Good m s ψ V₀)
    (hY : Y ⊆ (YSs m s).filter fun k => k / s * s ∉ V₀ ∩ ABs m s ∧ k / s * s + 1 ∉ V₀ ∩ ABs m s) :
    Good m s ψ (V₀ ∩ ABs m s ∪ Y) := by
  have hs0 : 0 < s := by omega
  have hYS : ∀ k ∈ Y, k ∈ YSs m s := fun k hk => (Finset.mem_filter.1 (hY hk)).1
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_inter, not_or]
    exact ⟨fun h => by have := ABs_sub h.2; omega, fun h => by have := YSs_sub (hYS _ h); omega⟩
  · simp only [Finset.mem_union, Finset.mem_inter, not_or]
    exact ⟨fun h => by have := ABs_sub h.2; omega, fun h => by have := YSs_sub (hYS _ h); omega⟩
  · intro i hi ⟨h1, h2⟩
    have n1 : i * s ∉ Y := fun h => by
      have := (mem_YSs_block (i := i) (r := 0) hi (by omega)).1 (by simpa using hYS _ h); omega
    have n2 : i * s + 1 ∉ Y := fun h => by
      have := (mem_YSs_block (i := i) (r := 1) hi (by omega)).1 (hYS _ h); omega
    simp only [Finset.mem_union, Finset.mem_inter, n1, n2, or_false] at h1 h2
    exact hg.2.1 i hi ⟨h1.1, h2.1⟩
  · intro i hi j hj hy
    have hyAB : i * s + 2 + j ∉ ABs m s := by
      rw [Nat.add_assoc, mem_ABs_block hi (by omega)]; omega
    simp only [Finset.mem_union, Finset.mem_inter, hyAB, and_false, false_or] at hy
    have hf := (Finset.mem_filter.1 (hY hy)).2
    have hd : (i * s + 2 + j) / s = i := by
      rw [Nat.add_assoc]; exact (div_mod_block (i := i) (show 2 + j < s by omega)).1
    rw [hd] at hf
    have n1 : i * s ∉ Y := fun h => by
      have := (mem_YSs_block (i := i) (r := 0) hi (by omega)).1 (by simpa using hYS _ h); omega
    have n2 : i * s + 1 ∉ Y := fun h => by
      have := (mem_YSs_block (i := i) (r := 1) hi (by omega)).1 (hYS _ h); omega
    simp only [Finset.mem_union, n1, n2, or_false]
    exact hf
  · intro C hC
    obtain ⟨l, hl, hlV⟩ := hg.2.2.2 C hC
    refine ⟨l, hl, ?_⟩
    simp only [Finset.mem_union, Finset.mem_inter, not_or]
    exact ⟨fun h => hlV h.1, fun h => not_mem_ABs_of_YSs (hYS _ h) (litV_mem_ABs hs hψ hC hl)⟩

open Classical in
/-- **The independent sets with an unassigned variable come in groups of `2^(m+1)`.** -/
theorem dvd_card_notFull :
    2 ^ (m + 1) ∣ ((Finset.range (m * s + 2)).powerset.filter
      fun V => Good m s ψ V ∧ ¬ Full m s V).card := by
  have hs0 : 0 < s := by omega
  set NF := (Finset.range (m * s + 2)).powerset.filter fun V => Good m s ψ V ∧ ¬ Full m s V
  rw [Finset.card_eq_sum_card_image (fun V => V ∩ ABs m s) NF]
  apply Finset.dvd_sum
  intro A hA
  obtain ⟨V₀, hV₀, rfl⟩ := Finset.mem_image.1 hA
  simp only [NF, Finset.mem_filter, Finset.mem_powerset] at hV₀
  set Yf := (YSs m s).filter fun k => k / s * s ∉ V₀ ∩ ABs m s ∧ k / s * s + 1 ∉ V₀ ∩ ABs m s
  have hcard : (NF.filter fun V => V ∩ ABs m s = V₀ ∩ ABs m s).card = Yf.powerset.card := by
    refine Finset.card_nbij' (fun V => V ∩ YSs m s) (fun Y => V₀ ∩ ABs m s ∪ Y) ?_ ?_ ?_ ?_
    · intro V hV
      rw [Finset.mem_coe] at hV ⊢
      simp only [NF, Finset.mem_filter, Finset.mem_powerset] at hV
      rw [Finset.mem_powerset]
      intro k hk
      obtain ⟨hkV, hkY⟩ := Finset.mem_inter.1 hk
      refine Finset.mem_filter.2 ⟨hkY, ?_⟩
      rw [← hV.2]
      have hkl := YSs_sub hkY
      have hi : k / s < m := div_lt_of_lt_mul hkl
      have hr : 2 ≤ k % s := by simp only [YSs, Finset.mem_filter] at hkY; exact hkY.2
      have hj : k % s - 2 < m + 1 := by have := Nat.mod_lt k hs0; omega
      have := hV.1.2.1.2.2.1 (k / s) hi (k % s - 2) hj
        (by rwa [show k / s * s + 2 + (k % s - 2) = k by have := eq_block s k; omega])
      simp only [Finset.mem_inter, not_and]
      exact ⟨fun h _ => this.1 h, fun h _ => this.2 h⟩
    · intro Y hY
      rw [Finset.mem_coe, Finset.mem_powerset] at hY
      rw [Finset.mem_coe]
      simp only [NF, Finset.mem_filter, Finset.mem_powerset]
      have hYS : ∀ k ∈ Y, k ∈ YSs m s := fun k hk => (Finset.mem_filter.1 (hY hk)).1
      refine ⟨⟨?_, good_union hs hψ hV₀.2.1 hY, ?_⟩, ?_⟩
      · intro k hk
        rcases Finset.mem_union.1 hk with h | h
        · exact hV₀.1 (Finset.mem_inter.1 h).1
        · have := YSs_sub (hYS _ h); simp; omega
      · intro hf
        apply hV₀.2.2
        intro i hi
        have n1 : i * s ∉ Y := fun h => by
          have := (mem_YSs_block (i := i) (r := 0) hi (by omega)).1 (by simpa using hYS _ h)
          omega
        have n2 : i * s + 1 ∉ Y := fun h => by
          have := (mem_YSs_block (i := i) (r := 1) hi (by omega)).1 (hYS _ h); omega
        have := hf i hi
        simp only [Finset.mem_union, Finset.mem_inter, n1, n2, or_false] at this
        exact this.imp And.left And.left
      · ext k
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hk⟩
          · exact h
          · exact absurd hk (not_mem_ABs_of_YSs (hYS _ h))
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h1, h2⟩, h2⟩
    · intro V hV
      rw [Finset.mem_coe] at hV
      simp only [NF, Finset.mem_filter, Finset.mem_powerset] at hV
      have hsub := sub_AB_Y hV.1.1 hV.1.2.1
      simp only
      rw [← hV.2]
      ext k
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hk
        rcases Finset.mem_union.1 (hsub hk) with h | h
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨hk, h⟩
    · intro Y hY
      rw [Finset.mem_coe, Finset.mem_powerset] at hY
      have hYS : ∀ k ∈ Y, k ∈ YSs m s := fun k hk => (Finset.mem_filter.1 (hY hk)).1
      ext k
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hk⟩
        · exact absurd h.2 (not_mem_ABs_of_YSs hk)
        · exact h
      · intro h; exact ⟨Or.inr h, hYS _ h⟩
  rw [hcard, Finset.card_powerset]
  apply Nat.pow_dvd_pow
  -- an unassigned variable has `m + 1` free `y`-vertices
  obtain ⟨i₀, hi₀, hu⟩ : ∃ i < m, i * s ∉ V₀ ∧ i * s + 1 ∉ V₀ := by
    have := hV₀.2.2
    simp only [Full, not_forall, not_or] at this
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, hi, h⟩
  have himg : (Finset.range (m + 1)).image (fun j => i₀ * s + (2 + j)) ⊆ Yf := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    have hj' := Finset.mem_range.1 hj
    refine Finset.mem_filter.2 ⟨(mem_YSs_block hi₀ (by omega)).2 (by omega), ?_⟩
    rw [(div_mod_block (i := i₀) (show 2 + j < s by omega)).1]
    simp only [Finset.mem_inter, not_and]
    exact ⟨fun h _ => hu.1 h, fun h _ => hu.2 h⟩
  have := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
    at this
  exact this

open Classical in
/-- **The independent sets of the gadget hypergraph count the satisfying assignments modulo
`2^(m+1)`.** -/
theorem card_indep_mod (hψ' : ∀ v < m, v ∈ ψ.vars) :
    ((Finset.range (m * s + 2)).powerset.filter (IndepS (PKs m s ψ) (m * s + 2))).card %
      2 ^ (m + 1) = ψ.modelCount := by
  have hfilt : (Finset.range (m * s + 2)).powerset.filter (IndepS (PKs m s ψ) (m * s + 2)) =
      (Finset.range (m * s + 2)).powerset.filter (Good m s ψ) :=
    Finset.filter_congr fun V _ => good_iff_indep hs hψ V
  rw [hfilt, ← Finset.card_filter_add_card_filter_not (p := Full m s), Finset.filter_filter,
    Finset.filter_filter, card_full hs hψ hψ']
  obtain ⟨c, hc⟩ := dvd_card_notFull hs hψ
  rw [hc, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have hnum : ψ.numVars = m := by
    rw [CNF.numVars]
    have : ψ.vars.toFinset = Finset.range m := by
      ext v; simp only [List.mem_toFinset, Finset.mem_range]; exact ⟨hψ v, hψ' v⟩
    rw [this, Finset.card_range]
  calc ψ.modelCount ≤ 2 ^ ψ.numVars := CNF.modelCount_le_two_pow_numVars ψ
    _ = 2 ^ m := by rw [hnum]
    _ < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

end

end MCSProof
