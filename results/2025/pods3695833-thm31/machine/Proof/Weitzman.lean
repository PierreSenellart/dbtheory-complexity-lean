import Problem

namespace ProofW
open Problem

variable {n : ℕ} (d : Fin n → Fin n → ℚ)

theorem weitzman_of_card_le {S : Finset (Fin n)} (h : S.card ≤ 1) : weitzman d S = 0 := by
  rw [weitzman, dif_neg (by omega)]

theorem le_weitzman {S : Finset (Fin n)} (h : 2 ≤ S.card) (a : Fin n) (ha : a ∈ S)
    (hne : (S.erase a).Nonempty) :
    weitzman d (S.erase a) + (S.erase a).inf' hne (d a) ≤ weitzman d S := by
  rw [weitzman.eq_1 d S, dif_pos h]
  exact Finset.le_sup' (fun x : S => weitzman d (S.erase x.1) + (S.erase x.1).inf' _ (d x.1))
    (Finset.mem_attach _ ⟨a, ha⟩)

theorem exists_weitzman_eq {S : Finset (Fin n)} (h : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ hne : (S.erase a).Nonempty,
      weitzman d S = weitzman d (S.erase a) + (S.erase a).inf' hne (d a) := by
  rw [weitzman.eq_1 d S, dif_pos h]
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup' (s := S.attach) (by
      rw [Finset.attach_nonempty_iff, ← Finset.card_pos]; omega)
    (fun x : S => weitzman d (S.erase x.1) + (S.erase x.1).inf' (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem x.2]; omega) (d x.1))
  exact ⟨x.1, x.2, _, hx⟩

/-- Pairwise at distance `2`. -/
def Indep (I : Finset (Fin n)) : Prop := ∀ a ∈ I, ∀ b ∈ I, a ≠ b → d a b = 2

variable {d}

theorem lower (H : ∀ a b, a ≠ b → d a b = 1 ∨ d a b = 2) :
    ∀ k, ∀ S I : Finset (Fin n), S.card = k → I ⊆ S → I.Nonempty → Indep d I →
      (S.card : ℚ) + I.card - 2 ≤ weitzman d S := by
  intro k
  induction k with
  | zero =>
    intro S I hk hIS hI _
    have := Finset.card_pos.2 (hI.mono hIS); omega
  | succ k ih =>
    intro S I hk hIS hI hind
    by_cases h2 : S.card ≤ 1
    · have h1 : S.card = 1 := by have := Finset.card_pos.2 (hI.mono hIS); omega
      have hI1 : I.card = 1 := by
        have := Finset.card_le_card hIS; have := Finset.card_pos.2 hI; omega
      rw [weitzman_of_card_le d h2, h1, hI1]; norm_num
    push Not at h2
    have hd1 : ∀ a b, a ≠ b → 1 ≤ d a b := fun a b hab => by
      rcases H a b hab with h | h <;> rw [h]; norm_num
    by_cases hex : ∃ a ∈ S, a ∉ I
    · obtain ⟨a, ha, haI⟩ := hex
      have hne : (S.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
      have hle := le_weitzman d (by omega) a ha hne
      have hIH := ih (S.erase a) I (by rw [Finset.card_erase_of_mem ha]; omega)
        (fun x hx => Finset.mem_erase.2 ⟨fun h => haI (h ▸ hx), hIS hx⟩) hI hind
      have hinf : 1 ≤ (S.erase a).inf' hne (d a) :=
        (Finset.le_inf'_iff _ _).2 fun b hb => hd1 a b (Finset.ne_of_mem_erase hb).symm
      rw [Finset.card_erase_of_mem ha] at hIH
      have : ((S.card - 1 : ℕ) : ℚ) = S.card - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      linarith
    · push Not at hex
      have hSI : S = I := Finset.Subset.antisymm hex hIS
      subst hSI
      obtain ⟨a, ha⟩ := hI
      have hne : (S.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
      have hle := le_weitzman d (by omega) a ha hne
      have hIH := ih (S.erase a) (S.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
        le_rfl hne (fun x hx y hy hxy => hind x (Finset.mem_of_mem_erase hx) y
          (Finset.mem_of_mem_erase hy) hxy)
      have hinf : 2 ≤ (S.erase a).inf' hne (d a) :=
        (Finset.le_inf'_iff _ _).2 fun b hb =>
          (hind a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm).ge
      rw [Finset.card_erase_of_mem ha] at hIH
      have : ((S.card - 1 : ℕ) : ℚ) = S.card - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      linarith

theorem upper (H : ∀ a b, a ≠ b → d a b = 1 ∨ d a b = 2) (Hs : ∀ a b, d a b = d b a) :
    ∀ k, ∀ S : Finset (Fin n), S.card = k → S.Nonempty →
      ∃ I ⊆ S, I.Nonempty ∧ Indep d I ∧ weitzman d S ≤ (S.card : ℚ) + I.card - 2 := by
  intro k
  induction k with
  | zero =>
    intro S hk hS
    have := Finset.card_pos.2 hS; omega
  | succ k ih =>
    intro S hk hS
    by_cases h2 : S.card ≤ 1
    · refine ⟨S, le_rfl, hS, fun a ha b hb hab => ?_, ?_⟩
      · exact absurd (Finset.card_le_one.1 h2 a ha b hb) hab
      · have h1 : S.card = 1 := by have := Finset.card_pos.2 hS; omega
        rw [weitzman_of_card_le d h2, h1]; norm_num
    push Not at h2
    obtain ⟨a, ha, hne, heq⟩ := exists_weitzman_eq d (S := S) (by omega)
    obtain ⟨J, hJS, hJ, hJind, hJle⟩ :=
      ih (S.erase a) (by rw [Finset.card_erase_of_mem ha]; omega) hne
    rw [Finset.card_erase_of_mem ha] at hJle
    have hcast : ((S.card - 1 : ℕ) : ℚ) = S.card - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    obtain ⟨b, hb, hbeq⟩ := Finset.exists_mem_eq_inf' hne (d a)
    rcases H a b (Finset.ne_of_mem_erase hb).symm with h1 | h2'
    · refine ⟨J, hJS.trans (Finset.erase_subset _ _), hJ, hJind, ?_⟩
      rw [heq, hbeq, h1]; linarith
    · have hall : ∀ c ∈ S.erase a, d a c = 2 := fun c hc => by
        have hle := Finset.inf'_le (d a) hc
        rw [hbeq, h2'] at hle
        rcases H a c (Finset.ne_of_mem_erase hc).symm with h | h
        · rw [h] at hle; norm_num at hle
        · exact h
      have haJ : a ∉ J := fun h => by simpa using hJS h
      refine ⟨insert a J, Finset.insert_subset ha (hJS.trans (Finset.erase_subset _ _)),
        Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with hx' | hx' <;>
          rcases Finset.mem_insert.1 hy with hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxy
        · subst hx'; exact hall y (hJS hy')
        · subst hy'; rw [Hs]; exact hall x (hJS hx')
        · exact hJind x hx' y hy' hxy
      · rw [Finset.card_insert_of_notMem haJ, heq, hbeq, h2']; push_cast; linarith

theorem key (H : ∀ a b, a ≠ b → d a b = 1 ∨ d a b = 2) (Hs : ∀ a b, d a b = d b a)
    (hn : 0 < n) (k : ℕ) :
    (((n + k - 2 : ℕ) : ℚ) ≤ weitzman d Finset.univ) ↔
      ∃ I : Finset (Fin n), I.card = k ∧ Indep d I := by
  constructor
  · intro hth
    obtain ⟨I, -, hI, hind, hle⟩ := upper H Hs _ Finset.univ rfl
      (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hkI : k ≤ I.card := by
      by_cases h : 2 ≤ n + k
      · rw [Nat.cast_sub h] at hth; push_cast at hth
        have : (k : ℚ) ≤ I.card := by linarith
        exact_mod_cast this
      · have := Finset.card_pos.2 hI; omega
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hkI
    exact ⟨J, hJ, fun a ha b hb hab => hind a (hJI ha) b (hJI hb) hab⟩
  · rintro ⟨I, hIk, hind⟩
    by_cases hI : I.Nonempty
    · have := lower H _ Finset.univ I rfl (Finset.subset_univ _) hI hind
      rw [Finset.card_univ, Fintype.card_fin, hIk] at this
      have hk : 1 ≤ k := hIk ▸ Finset.card_pos.2 hI
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    · have := lower H _ Finset.univ {⟨0, hn⟩} rfl (Finset.subset_univ _)
        (Finset.singleton_nonempty _) (fun a ha b hb hab => by
          simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab)
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Nat.cast_one] at this
      rw [Finset.not_nonempty_iff_eq_empty] at hI
      subst hI
      simp only [Finset.card_empty] at hIk
      subst hIk
      by_cases h : 2 ≤ n
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
      · have h1 : n = 1 := by omega
        subst h1
        rw [Nat.sub_eq_zero_of_le (by omega)]; norm_num at this ⊢; linarith

end ProofW
