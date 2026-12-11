import Proof.Cover

/-! Counting the weight vectors that satisfy all clauses. -/

namespace Thm16

open Cslib.Complexity

section

variable (A : List (List Bool))

/-- The blocks that contain a one of `u`. -/
def pat (u : Fin (mm A.length) → Bool) : Finset ℕ :=
  (Finset.range (nb A.length)).filter fun b =>
    ∃ c : Fin (mm A.length), (c : ℕ) / kk A.length = b ∧ u c = true

/-- The number of weight vectors on the main columns satisfying every clause. -/
def S : ℕ := (Finset.univ.filter fun u : Fin (mm A.length) → Bool =>
  ∀ v < 2 * A.length, ∃ c : Fin (mm A.length), inC A v (c / kk A.length) = true ∧ u c = true).card

theorem kk_pos (n : ℕ) : 0 < kk n := by unfold kk; omega

theorem div_lt_nb (c : Fin (mm A.length)) : (c : ℕ) / kk A.length < nb A.length :=
  Nat.div_lt_of_lt_mul (by have := c.2; unfold mm at this; linarith [mul_comm (nb A.length) (kk A.length)])

theorem sat_pat_iff (u : Fin (mm A.length) → Bool) :
    Sat A (pat A u) ↔
      ∀ v < 2 * A.length, ∃ c : Fin (mm A.length), inC A v (c / kk A.length) = true ∧ u c = true := by
  unfold Sat pat
  refine forall₂_congr fun v hv => ?_
  constructor
  · rintro ⟨b, hb, h⟩
    simp only [Finset.mem_filter] at hb
    obtain ⟨_, c, rfl, hc⟩ := hb
    exact ⟨c, h, hc⟩
  · rintro ⟨c, h, hc⟩
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (div_lt_nb A c), c, rfl, hc⟩, h⟩

/-- The block decomposition of the main columns. -/
def blockEquiv : (Fin (nb A.length) → Fin (kk A.length) → Bool) ≃ (Fin (mm A.length) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

theorem blockEquiv_apply (U : Fin (nb A.length) → Fin (kk A.length) → Bool) (b : Fin (nb A.length))
    (c : Fin (kk A.length)) : blockEquiv A U (finProdFinEquiv (b, c)) = U b c := by
  change (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)) (Function.uncurry U) _ = _
  rw [Equiv.arrowCongr_apply]
  simp

theorem finProdFinEquiv_div (b : Fin (nb A.length)) (c : Fin (kk A.length)) :
    ((finProdFinEquiv (b, c) : Fin (nb A.length * kk A.length)) : ℕ) / kk A.length = b := by
  simp only [finProdFinEquiv_apply_val]
  exact (div_mod_eq c.2 (by ring)).1

theorem mem_pat_blockEquiv (U : Fin (nb A.length) → Fin (kk A.length) → Bool)
    (b : Fin (nb A.length)) : (b : ℕ) ∈ pat A (blockEquiv A U) ↔ ∃ c, U b c = true := by
  simp only [pat, Finset.mem_filter, Finset.mem_range, b.2, true_and]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨⟨b', c'⟩, rfl⟩ := finProdFinEquiv.surjective c
    have := finProdFinEquiv_div A b' c'
    rw [hc] at this
    have hb : b' = b := Fin.ext this.symm
    subst hb
    exact ⟨c', by rwa [blockEquiv_apply] at h⟩
  · rintro ⟨c, h⟩
    exact ⟨finProdFinEquiv (b, c), finProdFinEquiv_div A b c, by rwa [blockEquiv_apply]⟩

theorem card_fun_exists (k : ℕ) :
    Fintype.card {f : Fin k → Bool // ∃ c, f c = true} = 2 ^ k - 1 := by
  have h := Fintype.card_subtype_compl (p := fun f : Fin k → Bool => ∀ c, f c = false)
  have h1 : Fintype.card {f : Fin k → Bool // ∀ c, f c = false} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => false, fun _ => rfl⟩, fun ⟨f, hf⟩ => Subtype.ext (funext hf)⟩
  simp only [Fintype.card_bool, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, h1] at h
  rw [← h]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight fun f => ?_
  simp only [not_forall, Bool.not_eq_false]

theorem card_fun_not_exists (k : ℕ) :
    Fintype.card {f : Fin k → Bool // ¬∃ c, f c = true} = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun _ => false, by simp⟩, fun ⟨f, hf⟩ => Subtype.ext (funext fun c => ?_)⟩
  push Not at hf
  simpa using hf c

theorem card_fiber (P : Finset ℕ) (hP : P ⊆ Finset.range (nb A.length)) :
    (Finset.univ.filter fun u => pat A u = P).card = (2 ^ kk A.length - 1) ^ P.card := by
  classical
  rw [← Fintype.card_subtype]
  have e1 : {u // pat A u = P} ≃
      {U : Fin (nb A.length) → Fin (kk A.length) → Bool //
        ∀ b : Fin (nb A.length), (∃ c, U b c = true) ↔ (b : ℕ) ∈ P} := by
    refine (Equiv.subtypeEquiv (blockEquiv A).symm fun u => ?_)
    rw [← (blockEquiv A).apply_symm_apply u]
    simp only [Equiv.symm_apply_apply]
    set U := (blockEquiv A).symm u
    constructor
    · rintro h b; rw [← mem_pat_blockEquiv, h]
    · intro h
      ext x
      constructor
      · intro hx
        have hxD : x < nb A.length := by
          simp only [pat, Finset.mem_filter, Finset.mem_range] at hx; exact hx.1
        exact (h ⟨x, hxD⟩).1 ((mem_pat_blockEquiv A U ⟨x, hxD⟩).1 hx)
      · intro hx
        have hxD : x < nb A.length := by simpa using hP hx
        exact (mem_pat_blockEquiv A U ⟨x, hxD⟩).2 ((h ⟨x, hxD⟩).2 hx)
  rw [Fintype.card_congr (e1.trans (Equiv.subtypePiEquivPi
    (p := fun (b : Fin (nb A.length)) (f : Fin (kk A.length) → Bool) => (∃ c, f c = true) ↔ (b : ℕ) ∈ P))),
    Fintype.card_pi]
  have : ∀ b : Fin (nb A.length),
      Fintype.card {f : Fin (kk A.length) → Bool // (∃ c, f c = true) ↔ (b : ℕ) ∈ P} =
        if (b : ℕ) ∈ P then 2 ^ kk A.length - 1 else 1 := by
    intro b
    split_ifs with hb
    · rw [← card_fun_exists]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun f => by simp [hb])
    · rw [← card_fun_not_exists (kk A.length)]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun f => by simp [hb])
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  apply Finset.card_bij (fun (b : Fin (nb A.length)) _ => (b : ℕ))
  · intro b hb; simpa using hb
  · intro a _ b _ h; exact Fin.ext h
  · intro x hx
    exact ⟨⟨x, by simpa using hP hx⟩, by simpa using hx, rfl⟩

theorem S_eq_sum : S A = ∑ P ∈ (Finset.range (nb A.length)).powerset.filter (Sat A),
    (2 ^ kk A.length - 1) ^ P.card := by
  classical
  unfold S
  simp_rw [← sat_pat_iff]
  rw [Finset.card_eq_sum_card_fiberwise (f := pat A)
    (t := (Finset.range (nb A.length)).powerset.filter (Sat A))]
  · refine Finset.sum_congr rfl fun P hP => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hP
    rw [← card_fiber A P hP.1]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hP.2, h⟩
  · intro u hu
    rw [Finset.mem_coe] at hu ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hu ⊢
    exact ⟨Finset.filter_subset _ _, hu⟩

/-- The digit of `S` in base `z = 2^k - 1` at position `n` is the permanent. -/
theorem S_digit :
    S A / (2 ^ kk A.length - 1) ^ A.length % (2 ^ kk A.length - 1) = ZeroOnePermanent A := by
  set z := 2 ^ kk A.length - 1 with hz
  have hz3 : 3 ≤ z := by
    have : 4 ≤ 2 ^ kk A.length := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ kk A.length := Nat.pow_le_pow_right (by norm_num) (by unfold kk; omega)
    omega
  set T := (Finset.range (nb A.length)).powerset.filter (Sat A)
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun P => P.card = A.length)
    (fun P => z ^ P.card)
  have h1 : ∑ P ∈ T.filter (fun P => P.card = A.length), z ^ P.card =
      z ^ A.length * ZeroOnePermanent A := by
    rw [Finset.sum_congr rfl (g := fun _ => z ^ A.length) (fun P hP => by
      simp only [Finset.mem_filter] at hP; rw [hP.2]), Finset.sum_const, smul_eq_mul, mul_comm,
      ← card_tight_covers]
    congr 2
    ext P; simp [T, and_assoc]
  have h2 : z ^ (A.length + 1) ∣ ∑ P ∈ T.filter (fun P => ¬P.card = A.length), z ^ P.card := by
    apply Finset.dvd_sum
    intro P hP
    simp only [T, Finset.mem_filter, Finset.mem_powerset] at hP
    have := card_ge A P hP.1.1 hP.1.2
    exact pow_dvd_pow z (by omega)
  obtain ⟨R, hR⟩ := h2
  rw [S_eq_sum, ← hsplit, h1, hR, pow_succ, mul_assoc, ← mul_add,
    Nat.mul_div_cancel_left _ (pow_pos (by omega) _), Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  -- the permanent is at most `n!`
  calc ZeroOnePermanent A ≤ Fintype.card (Equiv.Perm (Fin A.length)) := by
        rw [zeroOnePermanent_eq_card]; exact Finset.card_le_univ _
    _ = A.length.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    _ ≤ A.length ^ A.length := Nat.factorial_le_pow _
    _ ≤ 2 ^ (A.length * A.length) := by
        calc A.length ^ A.length ≤ (2 ^ A.length) ^ A.length :=
              Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
            _ = _ := by rw [← pow_mul]
    _ < z := by
        rw [hz]; unfold kk
        have : 2 ^ (A.length * A.length + 2) = 4 * 2 ^ (A.length * A.length) := by
          rw [pow_add]; ring
        have : 1 ≤ 2 ^ (A.length * A.length) := Nat.one_le_two_pow
        omega

end

end Thm16
