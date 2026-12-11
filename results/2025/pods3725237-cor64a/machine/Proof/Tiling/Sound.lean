import Proof.Tiling.ParseK

/-!
# A word of `K` without error factor gives a tiling
-/

set_option linter.unusedSectionVars false

namespace ProofTiling

open ProofRegex ProofLang RegularExpression

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-! ### Fixed bit patterns -/

theorem eq_of_bitsPat_some {f : ℕ → Bool} {m : ℕ} {w : List ℕ}
    (h : w ∈ (bitsPat (fun i => some (f i)) m).matches') :
    w = (List.range m).map (fun i => bitL (f i)) := by
  rw [mem_bitsPat] at h
  apply List.ext_getElem (by simp [h.1])
  intro i h1 h2
  have := h.2 i h1
  simp only [allowed, List.mem_singleton] at this
  simp [this]

theorem zeros_eq {m : ℕ} {w : List ℕ} (h : w ∈ (bitsPat zerosP m).matches') : w = addrW m 0 := by
  rw [eq_of_bitsPat_some (f := fun _ => false) h]; simp [addrW]

theorem ones_eq {m : ℕ} {w : List ℕ} (h : w ∈ (bitsPat onesP m).matches') :
    w = addrW m (2 ^ m - 1) := by
  rw [eq_of_bitsPat_some (f := fun _ => true) h]
  simp only [addrW]
  apply List.map_congr_left
  intro i hi
  simp [Nat.testBit_two_pow_sub_one, List.mem_range.1 hi]

theorem c0_eq {m : ℕ} (hm : 1 ≤ m) {w : List ℕ} (h : w ∈ (bitsPat (c0P m) m).matches') :
    w = addrW m (c0 m) := by
  rw [eq_of_bitsPat_some (f := fun i => decide (i + 1 < m)) h]
  simp only [addrW, c0]
  apply List.map_congr_left
  intro i hi
  rw [Nat.testBit_two_pow_sub_one]
  congr 2
  apply propext; omega

theorem addrW_mem {m a : ℕ} {p : ℕ → Option Bool}
    (h : ∀ i < m, bitL (a.testBit i) ∈ allowed (p i)) : addrW m a ∈ (bitsPat p m).matches' :=
  mem_bitsPat_addrW h

/-! ### Error memberships -/

theorem mem_errF_of {S : Sys Γ} {m : ℕ} {x : List ℕ}
    {r : RE} (hr : r ∈ [errH S m, errEL S, errER S m, errC3 (Γ := Γ) m, errC1 (Γ := Γ) m,
      errC2 (Γ := Γ) m]) (h : x ∈ r.matches') : x ∈ (errF S m).matches' := by
  rw [errF, mem_alt]; exact ⟨r, hr, h⟩

theorem mem_errC1 {m l : ℕ} (hl : l < m) (v : Bool) (σ τ : Γ) {w w' : List ℕ}
    (hw : w ∈ (bitsPat (p1 l v) m).matches') (hw' : w' ∈ (bitsPat (singleP l v) m).matches') :
    code σ :: (w ++ code τ :: w') ∈ (errC1 (Γ := Γ) m).matches' := by
  rw [errC1, mem_alt]
  refine ⟨_, List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_map.2 ⟨v, by cases v <;> simp,
    rfl⟩⟩, ?_⟩
  rw [show code σ :: (w ++ code τ :: w') = [[code σ], w, [code τ], w'].flatten by simp]
  exact mem_cat_of_forall₂ (by
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨tile_mem_anyTile σ, hw, tile_mem_anyTile τ, hw'⟩)

theorem mem_errC2 {m l j : ℕ} (hl : l < m) (hj : j < l) (v : Bool) (σ τ : Γ) {w w' : List ℕ}
    (hw : w ∈ (bitsPat (p2 j l v) m).matches') (hw' : w' ∈ (bitsPat (singleP l (!v)) m).matches') :
    code σ :: (w ++ code τ :: w') ∈ (errC2 (Γ := Γ) m).matches' := by
  rw [errC2, mem_alt]
  refine ⟨_, List.mem_flatMap.2 ⟨l, List.mem_range.2 hl, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
    List.mem_map.2 ⟨v, by cases v <;> simp, rfl⟩⟩⟩, ?_⟩
  rw [show code σ :: (w ++ code τ :: w') = [[code σ], w, [code τ], w'].flatten by simp]
  exact mem_cat_of_forall₂ (by
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨tile_mem_anyTile σ, hw, tile_mem_anyTile τ, hw'⟩)

theorem mem_errC3 {m : ℕ} (σ τ : Γ) {w : List ℕ} (hw : w ∈ (bitsPat onesP m).matches') :
    code σ :: (w ++ [code τ]) ∈ (errC3 (Γ := Γ) m).matches' := by
  rw [errC3, show code σ :: (w ++ [code τ]) = [[code σ], w, [code τ]].flatten by simp]
  exact mem_cat_of_forall₂ (by
    simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨tile_mem_anyTile σ, hw, tile_mem_anyTile τ⟩)

/-- One step of the address counter. -/
theorem counter_step {m a : ℕ} (ha : a < 2 ^ m) {w' : List ℕ}
    (hw' : w' ∈ (bitsPat anyP m).matches') {σ τ : Γ}
    (h3 : code σ :: (addrW m a ++ [code τ]) ∉ (errC3 (Γ := Γ) m).matches')
    (h1 : code σ :: (addrW m a ++ code τ :: w') ∉ (errC1 (Γ := Γ) m).matches')
    (h2 : code σ :: (addrW m a ++ code τ :: w') ∉ (errC2 (Γ := Γ) m).matches') :
    a + 1 < 2 ^ m ∧ w' = addrW m (a + 1) := by
  have hlt : a + 1 < 2 ^ m := by
    by_contra hc
    have : a = 2 ^ m - 1 := by omega
    subst this
    exact h3 (mem_errC3 σ τ (addrW_ones m))
  refine ⟨hlt, ?_⟩
  have hwl := (mem_bitsPat.1 hw').1
  apply List.ext_getElem (by simp [hwl])
  intro l hl1 hl2
  have hl : l < m := by omega
  have h01 : w'[l] = 0 ∨ w'[l] = 1 := by
    have := (mem_bitsPat.1 hw').2 l hl1
    simpa [anyP, allowed] using this
  simp only [getElem_addrW]
  rw [testBit_succ_eq]
  by_cases hall : ∀ i < l, a.testBit i = true
  · rw [decide_eq_true hall]
    by_contra hne
    apply h1
    refine mem_errC1 hl (a.testBit l) σ τ (addrW_mem (fun i hi => ?_)) ?_
    · simp only [p1, allowed]
      split_ifs with h h'
      · simp [hall i h]
      · subst h'; simp
      · cases a.testBit i <;> simp [bitL]
    · rw [mem_bitsPat]
      refine ⟨hwl, fun i hi => ?_⟩
      simp only [singleP, allowed]
      split_ifs with h
      · subst h
        simp only [List.mem_singleton]
        cases hb : a.testBit i <;> rcases h01 with h0 | h0 <;> simp_all [bitL]
      · have := (mem_bitsPat.1 hw').2 i hi; simpa [anyP, allowed] using this
  · push Not at hall
    obtain ⟨j, hj, hjb⟩ := hall
    have hnot : ¬ ∀ i < l, a.testBit i = true := fun h => hjb (h j hj)
    rw [decide_eq_false hnot, Bool.xor_false]
    by_contra hne
    apply h2
    refine mem_errC2 hl hj (a.testBit l) σ τ (addrW_mem (fun i hi => ?_)) ?_
    · simp only [p2, allowed]
      split_ifs with h h'
      · subst h; simp at hjb; simp [hjb]
      · subst h'; simp
      · cases a.testBit i <;> simp [bitL]
    · rw [mem_bitsPat]
      refine ⟨hwl, fun i hi => ?_⟩
      simp only [singleP, allowed]
      split_ifs with h
      · subst h
        simp only [List.mem_singleton]
        cases hb : a.testBit i <;> rcases h01 with h0 | h0 <;> simp_all [bitL]
      · have := (mem_bitsPat.1 hw').2 i hi; simpa [anyP, allowed] using this

/-- Addresses along a row without counter errors. -/
theorem row_addr {m : ℕ} {cs : List (Γ × List ℕ)} (hs : RowShape m cs)
    (hC : ∀ A B c₁ c₂, cs = A ++ c₁ :: c₂ :: B →
      code c₁.1 :: (c₁.2 ++ [code c₂.1]) ∉ (errC3 (Γ := Γ) m).matches' ∧
      code c₁.1 :: (c₁.2 ++ code c₂.1 :: c₂.2) ∉ (errC1 (Γ := Γ) m).matches' ∧
      code c₁.1 :: (c₁.2 ++ code c₂.1 :: c₂.2) ∉ (errC2 (Γ := Γ) m).matches') :
    cs.length = 2 ^ m ∧ ∀ i (h : i < cs.length), cs[i].2 = addrW m i := by
  obtain ⟨σ₀, w₀, mid, σ₁, w₁, hcs, hw₀, hw₁, hbits⟩ := hs
  have key : ∀ i (h : i < cs.length), cs[i].2 = addrW m i ∧ i < 2 ^ m := by
    intro i
    induction i with
    | zero =>
      intro h
      refine ⟨?_, Nat.pos_of_ne_zero (by positivity)⟩
      simp only [hcs, List.cons_append, List.getElem_cons_zero]
      exact zeros_eq hw₀
    | succ i ih =>
      intro h
      obtain ⟨hi, hia⟩ := ih (by omega)
      have hsplit : cs = cs.take i ++ cs[i] :: cs[i + 1] :: cs.drop (i + 2) := by
        conv_lhs => rw [← List.take_append_drop i cs]
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      obtain ⟨h3, h1, h2⟩ := hC _ _ _ _ hsplit
      rw [hi] at h3 h1 h2
      obtain ⟨hlt, heq⟩ := counter_step hia (hbits _ (List.getElem_mem _)) h3 h1 h2
      exact ⟨heq, hlt⟩
  refine ⟨?_, fun i h => (key i h).1⟩
  have hlen : 2 ≤ cs.length := by rw [hcs]; simp
  have hlast : cs[cs.length - 1].2 = w₁ := by
    simp only [hcs, List.cons_append, List.length_cons, List.length_append, List.length_singleton]
    rw [List.getElem_cons]
    split_ifs with h
    · simp at h
    · rw [List.getElem_append_right (by simp)]
      simp
  obtain ⟨h1, h2⟩ := key (cs.length - 1) (by omega)
  rw [hlast, ones_eq hw₁] at h1
  have := addrW_injective (Nat.sub_lt (by positivity) (by norm_num)) h2 h1
  omega

end ProofTiling
