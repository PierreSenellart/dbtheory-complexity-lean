import Mathlib

/-!
# Binary numbers as tuples of bits

`bitsR w v` is the list of the `w` lowest bits of `v`, least significant first, as the
constants `0` and `1`. `valF w f` is the number with bits `f 0, …, f (w - 1)`.
-/

namespace ProofSim

/-- The `w` lowest bits of `v`, least significant first. -/
def bitsR (w v : ℕ) : List ℕ := (List.range w).map (fun i => v / 2 ^ i % 2)

@[simp] theorem length_bitsR (w v : ℕ) : (bitsR w v).length = w := by simp [bitsR]

theorem bitsR_zero_w (v : ℕ) : bitsR 0 v = [] := rfl

theorem bitsR_succ (w v : ℕ) : bitsR (w + 1) v = (v % 2) :: bitsR w (v / 2) := by
  simp only [bitsR, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero,
    Nat.div_one, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, pow_succ, Nat.div_div_eq_div_mul]
  rw [mul_comm]

theorem mem_bitsR {w v x : ℕ} (h : x ∈ bitsR w v) : x ≤ 1 := by
  simp only [bitsR, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  have := Nat.mod_lt (v / 2 ^ i) (by norm_num : 0 < 2)
  omega

/-- The number with bits `f 0, …, f (w - 1)`. -/
def valF : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | w + 1, f => f 0 + 2 * valF w (fun i => f (i + 1))

theorem valF_lt : ∀ (w : ℕ) (f : ℕ → ℕ), (∀ i < w, f i ≤ 1) → valF w f < 2 ^ w
  | 0, _, _ => by simp [valF]
  | w + 1, f, h => by
    have h0 := h 0 (by omega)
    have := valF_lt w (fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega))
    simp only [valF, pow_succ]
    omega

theorem range_map_eq_bitsR : ∀ (w : ℕ) (f : ℕ → ℕ), (∀ i < w, f i ≤ 1) →
    (List.range w).map f = bitsR w (valF w f)
  | 0, _, _ => rfl
  | w + 1, f, h => by
    rw [bitsR_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h0 := h 0 (by omega)
    have ih := range_map_eq_bitsR w (fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega))
    simp only [valF]
    congr 1
    · omega
    · rw [show (f 0 + 2 * valF w (fun i => f (i + 1))) / 2 = valF w (fun i => f (i + 1)) by omega]
      exact ih

theorem bitsR_injective {w u v : ℕ} (hu : u < 2 ^ w) (hv : v < 2 ^ w) (h : bitsR w u = bitsR w v) :
    u = v := by
  induction w generalizing u v with
  | zero => simp at hu hv; omega
  | succ w ih =>
    rw [bitsR_succ, bitsR_succ, List.cons.injEq] at h
    have := ih (u := u / 2) (v := v / 2) (by rw [pow_succ] at hu; omega)
      (by rw [pow_succ] at hv; omega) h.2
    omega

theorem bitsR_val {w v : ℕ} (hv : v < 2 ^ w) : valF w (fun i => v / 2 ^ i % 2) = v := by
  induction w generalizing v with
  | zero => simp at hv; simp [valF, hv]
  | succ w ih =>
    simp only [valF, pow_zero, Nat.div_one]
    have : (fun i => v / 2 ^ (i + 1) % 2) = (fun i => v / 2 / 2 ^ i % 2) := by
      funext i; rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm]
    rw [this, ih (by rw [pow_succ] at hv; omega)]
    omega

/-- Bits tuples are the bit tuples of their value. -/
theorem eq_bitsR_of_bits {w : ℕ} {l : List ℕ} (hl : l.length = w) (hb : ∀ x ∈ l, x ≤ 1) :
    ∃ v < 2 ^ w, l = bitsR w v := by
  subst hl
  refine ⟨valF l.length (fun i => l.getD i 0), valF_lt _ _ fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hb _ (List.getElem_mem hi), ?_⟩
  rw [← range_map_eq_bitsR _ _ fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hb _ (List.getElem_mem hi)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h1]

/-! ### Successors -/

theorem valF_congr : ∀ (w : ℕ) (f g : ℕ → ℕ), (∀ i < w, f i = g i) → valF w f = valF w g
  | 0, _, _, _ => rfl
  | w + 1, f, g, h => by
    simp only [valF]
    rw [h 0 (by omega), valF_congr w _ _ fun i hi => h (i + 1) (by omega)]

theorem div_two_pow_succ (v i : ℕ) : v / 2 ^ (i + 1) = v / 2 / 2 ^ i := by
  rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm]

/-- The bit pattern of a successor with lowest `0` at position `j`. -/
def SuccPat (w j : ℕ) (f g : ℕ → ℕ) : Prop :=
  j < w ∧ ∀ i < w, (i < j → f i = 1 ∧ g i = 0) ∧ (i = j → f i = 0 ∧ g i = 1) ∧
    (j < i → f i ≤ 1 ∧ g i = f i)

theorem succPat_bits {w j : ℕ} {f g : ℕ → ℕ} (h : SuccPat w j f g) :
    (∀ i < w, f i ≤ 1) ∧ (∀ i < w, g i ≤ 1) := by
  obtain ⟨_, hp⟩ := h
  constructor <;> intro i hi <;> rcases lt_trichotomy i j with h | rfl | h
  · have := ((hp i hi).1 h); omega
  · have := ((hp i hi).2.1 rfl); omega
  · have := ((hp i hi).2.2 h); omega
  · have := ((hp i hi).1 h); omega
  · have := ((hp i hi).2.1 rfl); omega
  · have := ((hp i hi).2.2 h); omega

theorem succPat_val : ∀ (w j : ℕ) (f g : ℕ → ℕ), SuccPat w j f g → valF w g = valF w f + 1
  | 0, _, _, _, ⟨hj, _⟩ => absurd hj (by omega)
  | w + 1, j, f, g, ⟨hj, hp⟩ => by
    cases j with
    | zero =>
      have h0 := (hp 0 (by omega)).2.1 rfl
      have hrest : valF w (fun i => g (i + 1)) = valF w (fun i => f (i + 1)) :=
        valF_congr w _ _ fun i hi => ((hp (i + 1) (by omega)).2.2 (by omega)).2
      simp only [valF, hrest]
      omega
    | succ j' =>
      have h0 := (hp 0 (by omega)).1 (by omega)
      have ih := succPat_val w j' (fun i => f (i + 1)) (fun i => g (i + 1))
        ⟨by omega, fun i hi => ⟨fun h => (hp (i + 1) (by omega)).1 (by omega),
          fun h => (hp (i + 1) (by omega)).2.1 (by omega),
          fun h => (hp (i + 1) (by omega)).2.2 (by omega)⟩⟩
      simp only [valF, ih]
      omega

theorem exists_succPat : ∀ (w v : ℕ), v + 1 < 2 ^ w →
    ∃ j, SuccPat w j (fun i => v / 2 ^ i % 2) (fun i => (v + 1) / 2 ^ i % 2)
  | 0, v, h => by simp at h
  | w + 1, v, h => by
    rcases Nat.mod_two_eq_zero_or_one v with hv | hv
    · refine ⟨0, by omega, fun i hi => ⟨fun h => absurd h (by omega), fun h => ?_, fun h => ?_⟩⟩
      · subst h; simp; omega
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        beta_reduce
        rw [div_two_pow_succ, div_two_pow_succ, show (v + 1) / 2 = v / 2 by omega]
        exact ⟨Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)), rfl⟩
    · obtain ⟨j', hj', hp⟩ := exists_succPat w (v / 2) (by rw [pow_succ] at h; omega)
      refine ⟨j' + 1, by omega, fun i hi => ?_⟩
      cases i with
      | zero => simp; omega
      | succ i =>
        beta_reduce at hp ⊢
        rw [div_two_pow_succ, div_two_pow_succ, show (v + 1) / 2 = v / 2 + 1 by omega]
        obtain ⟨h1, h2, h3⟩ := hp i (by omega)
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega), fun h => h3 (by omega)⟩

end ProofSim
