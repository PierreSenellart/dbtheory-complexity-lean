import Proof.Gaps

/-!
# Attaching a component at a high bit

For `S` and `C` below `2 ^ H`, the set `S ∪ (C + 2 ^ H)` has the blocks of `S` and of `C`
at the levels `≤ H`, and a single block above.
-/

namespace Proof

open Finset

/-- `S` has a doubled pair. -/
def dbl (S : Finset ℕ) : Prop := ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x >>> 1 = y >>> 1

/-- Attaching `C` at bit `H` on top of `S`. -/
def addTop (S C : Finset ℕ) (H : ℕ) : Finset ℕ := S ∪ C.image (· + 2 ^ H)

theorem shr_add_pow {y H h : ℕ} (hh : h ≤ H) : (y + 2 ^ H) >>> h = y >>> h + 2 ^ (H - h) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have : 2 ^ H = 2 ^ (H - h) * 2 ^ h := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.add_mul_div_right _ _ (by positivity)]

theorem shr_lt_of_lt {x H h : ℕ} (hx : x < 2 ^ H) (hh : h ≤ H) : x >>> h < 2 ^ (H - h) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rwa [show H - h + h = H by omega]

theorem shr_eq_zero_of_lt {x H h : ℕ} (hx : x < 2 ^ H) (hh : H ≤ h) : x >>> h = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  right; exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hh)

theorem addTop_lt {S C : Finset ℕ} {H : ℕ} (hS : ∀ x ∈ S, x < 2 ^ H) (hC : ∀ x ∈ C, x < 2 ^ H) :
    ∀ x ∈ addTop S C H, x < 2 ^ (H + 1) := by
  intro x hx
  unfold addTop at hx
  rw [mem_union, mem_image] at hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · have := hS x hx; rw [pow_succ]; omega
  · have := hC y hy; rw [pow_succ]; omega

theorem bc_of_lt {S : Finset ℕ} (hne : S.Nonempty) {H : ℕ} (hS : ∀ x ∈ S, x < 2 ^ H) {h : ℕ}
    (hh : H ≤ h) : bc S h = 1 := by
  unfold bc
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext c
  simp only [mem_image, mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact shr_eq_zero_of_lt (hS x hx) hh
  · rintro rfl; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, shr_eq_zero_of_lt (hS x hx) hh⟩

theorem image_translate (C : Finset ℕ) (H h : ℕ) (hh : h ≤ H) :
    (C.image (· + 2 ^ H)).image (· >>> h) = (C.image (· >>> h)).image (· + 2 ^ (H - h)) := by
  rw [image_image, image_image]
  apply image_congr
  intro y _
  simp only [Function.comp]
  exact shr_add_pow hh

theorem bc_addTop {S C : Finset ℕ} (hSn : S.Nonempty) (hCn : C.Nonempty) {H : ℕ}
    (hS : ∀ x ∈ S, x < 2 ^ H) (hC : ∀ x ∈ C, x < 2 ^ H) (h : ℕ) :
    bc (addTop S C H) h = if h ≤ H then bc S h + bc C h else 1 := by
  split_ifs with hh
  · unfold bc addTop
    rw [image_union, card_union_of_disjoint, image_translate C H h hh,
      card_image_of_injective _ (add_left_injective _)]
    rw [disjoint_left]
    intro c hc1 hc2
    rw [mem_image] at hc1 hc2
    obtain ⟨x, hx, rfl⟩ := hc1
    obtain ⟨y, hy, e⟩ := hc2
    obtain ⟨y', _, rfl⟩ := mem_image.mp hy
    rw [shr_add_pow hh] at e
    have h1 := shr_lt_of_lt (hS x hx) hh
    generalize y' >>> h = a at e
    generalize x >>> h = b at e h1
    omega
  · exact bc_of_lt (by unfold addTop; exact hSn.mono subset_union_left) (addTop_lt hS hC) (by omega)

theorem dbl_translate (C : Finset ℕ) (H : ℕ) (hH : 1 ≤ H) : dbl (C.image (· + 2 ^ H)) ↔ dbl C := by
  unfold dbl
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, e⟩
    rw [shr_add_pow hH, shr_add_pow hH] at e
    exact ⟨x, hx, y, hy, fun h => hne (by rw [h]), by omega⟩
  · rintro ⟨x, hx, y, hy, hne, e⟩
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, fun h => hne (by omega), ?_⟩
    rw [shr_add_pow hH, shr_add_pow hH, e]

theorem dbl_addTop {S C : Finset ℕ} {H : ℕ} (hH : 1 ≤ H) (hS : ∀ x ∈ S, x < 2 ^ H)
    (hC : ∀ x ∈ C, x < 2 ^ H) : dbl (addTop S C H) ↔ dbl S ∨ dbl C := by
  rw [← dbl_translate C H hH]
  unfold dbl addTop
  constructor
  · rintro ⟨x, hx, y, hy, hne, e⟩
    rw [mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl ⟨x, hx, y, hy, hne, e⟩
    · exfalso
      obtain ⟨y', _, rfl⟩ := mem_image.mp hy
      rw [shr_add_pow hH] at e
      have := shr_lt_of_lt (hS x hx) hH
      omega
    · exfalso
      obtain ⟨x', _, rfl⟩ := mem_image.mp hx
      rw [shr_add_pow hH] at e
      have := shr_lt_of_lt (hS y hy) hH
      omega
    · exact Or.inr ⟨x, hx, y, hy, hne, e⟩
  · rintro (⟨x, hx, y, hy, hne, e⟩ | ⟨x, hx, y, hy, hne, e⟩)
    · exact ⟨x, mem_union_left _ hx, y, mem_union_left _ hy, hne, e⟩
    · exact ⟨x, mem_union_right _ hx, y, mem_union_right _ hy, hne, e⟩

end Proof

namespace Proof

open Finset

theorem bsplit_eq (S : Finset ℕ) (j c : ℕ) :
    bsplit S j c ↔ ∃ x ∈ blk S j c, ∃ y ∈ blk S j c, x >>> j ≠ y >>> j := Iff.rfl

theorem bdbl_eq (S : Finset ℕ) (j c : ℕ) : bdbl S j c ↔ dbl (blk S j c) := Iff.rfl

theorem split_translate (X : Finset ℕ) (H j : ℕ) (hj : j ≤ H) :
    (∃ x ∈ X.image (· + 2 ^ H), ∃ y ∈ X.image (· + 2 ^ H), x >>> j ≠ y >>> j) ↔
      (∃ x ∈ X, ∃ y ∈ X, x >>> j ≠ y >>> j) := by
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, e⟩
    rw [shr_add_pow hj, shr_add_pow hj] at e
    exact ⟨x, hx, y, hy, fun h => e (by rw [h])⟩
  · rintro ⟨x, hx, y, hy, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [shr_add_pow hj, shr_add_pow hj]; omega⟩

theorem blk_union_left {S C' : Finset ℕ} {j c : ℕ} (h : ∀ y ∈ C', y >>> (j + 1) ≠ c) :
    blk (S ∪ C') j c = blk S j c := by
  unfold blk; rw [filter_union]
  have : C'.filter (fun x => x >>> (j + 1) = c) = ∅ := by
    rw [filter_eq_empty_iff]; exact h
  rw [this, union_empty]

theorem blk_union_right {S C' : Finset ℕ} {j c : ℕ} (h : ∀ y ∈ S, y >>> (j + 1) ≠ c) :
    blk (S ∪ C') j c = blk C' j c := by
  unfold blk; rw [filter_union]
  have : S.filter (fun x => x >>> (j + 1) = c) = ∅ := by
    rw [filter_eq_empty_iff]; exact h
  rw [this, empty_union]

theorem blk_translate (C : Finset ℕ) {H j : ℕ} (hj : j + 1 ≤ H) (c : ℕ) :
    blk (C.image (· + 2 ^ H)) j (c + 2 ^ (H - (j + 1))) = (blk C j c).image (· + 2 ^ H) := by
  unfold blk
  ext x
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, e⟩
    rw [shr_add_pow hj] at e
    exact ⟨y, ⟨hy, by omega⟩, rfl⟩
  · rintro ⟨y, ⟨hy, e⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rw [shr_add_pow hj, e]⟩

open Classical in
theorem cov_addTop {S C : Finset ℕ} (hSn : S.Nonempty) (hCn : C.Nonempty) {H : ℕ} (hH : 1 ≤ H)
    (hS : ∀ x ∈ S, x < 2 ^ H) (hC : ∀ x ∈ C, x < 2 ^ H) (j : ℕ) :
    cov (addTop S C H) j =
      if j < H then cov S j + cov C j else if j = H then (if dbl S ∨ dbl C then 1 else 0) else 0 := by
  classical
  by_cases h1 : j < H
  · -- below the attachment bit
    rw [if_pos h1]
    rw [cov_eq_blocks, cov_eq_blocks, cov_eq_blocks]
    unfold addTop
    rw [image_union, filter_union, card_union_of_disjoint]
    · congr 1
      · apply congrArg card
        apply filter_congr
        intro c hc
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
        have hb : blk (S ∪ C.image (· + 2 ^ H)) j (x >>> (j + 1)) = blk S j (x >>> (j + 1)) := by
          apply blk_union_left
          intro y hy e
          obtain ⟨y', _, rfl⟩ := mem_image.mp hy
          rw [shr_add_pow (show j + 1 ≤ H by omega)] at e
          have h5 := shr_lt_of_lt (hS x hx) (show j + 1 ≤ H by omega)
          generalize y' >>> (j + 1) = a at e
          generalize x >>> (j + 1) = b at e h5
          omega
        rw [bsplit_eq, bdbl_eq, bsplit_eq, bdbl_eq, hb]
      · rw [image_translate C H (j + 1) (by omega), filter_image, card_image_of_injective _ (add_left_injective _)]
        apply congrArg card
        apply filter_congr
        intro c hc
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
        have hb : blk (S ∪ C.image (· + 2 ^ H)) j (y >>> (j + 1) + 2 ^ (H - (j + 1))) =
            (blk C j (y >>> (j + 1))).image (· + 2 ^ H) := by
          rw [blk_union_right, blk_translate C (by omega)]
          intro x hx e
          have h5 := shr_lt_of_lt (hS x hx) (show j + 1 ≤ H by omega)
          generalize y >>> (j + 1) = a at e
          generalize x >>> (j + 1) = b at e h5
          omega
        rw [bsplit_eq, bdbl_eq, bsplit_eq, bdbl_eq, hb, split_translate _ H j (by omega),
          dbl_translate _ H hH]
    · rw [disjoint_left]
      intro c hc1 hc2
      rw [mem_filter, mem_image] at hc1 hc2
      obtain ⟨⟨x, hx, rfl⟩, -⟩ := hc1
      obtain ⟨⟨y, hy, e⟩, -⟩ := hc2
      obtain ⟨y', _, rfl⟩ := mem_image.mp hy
      rw [shr_add_pow (show j + 1 ≤ H by omega)] at e
      have h5 := shr_lt_of_lt (hS x hx) (show j + 1 ≤ H by omega)
      generalize y' >>> (j + 1) = a at e
      generalize x >>> (j + 1) = b at e h5
      omega
  rw [if_neg h1]
  by_cases h2 : j = H
  · -- at the attachment bit
    rw [if_pos h2]
    subst h2
    rw [cov_eq_blocks]
    have hT := addTop_lt hS hC
    have himg : (addTop S C j).image (· >>> (j + 1)) = {0} := by
      ext c
      simp only [mem_image, mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact shr_eq_zero_of_lt (hT x hx) le_rfl
      · rintro rfl
        obtain ⟨x, hx⟩ := hSn
        exact ⟨x, mem_union_left _ hx, shr_eq_zero_of_lt (hT x (mem_union_left _ hx)) le_rfl⟩
    have hblk : blk (addTop S C j) j 0 = addTop S C j := by
      unfold blk; rw [filter_true_of_mem]; intro x hx; exact shr_eq_zero_of_lt (hT x hx) le_rfl
    have hsp : bsplit (addTop S C j) j 0 := by
      rw [bsplit_eq, hblk]
      obtain ⟨x, hx⟩ := hSn
      obtain ⟨y, hy⟩ := hCn
      refine ⟨x, mem_union_left _ hx, y + 2 ^ j, mem_union_right _ (mem_image_of_mem _ hy), ?_⟩
      rw [shr_add_pow le_rfl, shr_eq_zero_of_lt (hS x hx) le_rfl]
      simp
    rw [himg, filter_singleton]
    rw [bdbl_eq, hblk, dbl_addTop hH hS hC]
    by_cases hd : dbl S ∨ dbl C
    · rw [if_pos ⟨hsp, hd⟩, if_pos hd]; rfl
    · rw [if_neg (fun h => hd h.2), if_neg hd]; rfl
  · rw [if_neg h2]
    apply cov_eq_zero
    rw [Finset.sup_le_iff]
    intro x hx
    rw [Nat.size_le]
    exact lt_of_lt_of_le (addTop_lt hS hC x hx) (Nat.pow_le_pow_right (by norm_num) (by omega))

end Proof
