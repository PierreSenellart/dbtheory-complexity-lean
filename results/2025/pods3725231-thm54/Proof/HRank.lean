import Proof.HSlot

/-!
# Hardness: ranks of slots and the clock values of a sweep
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A]

open Classical

set_option linter.unusedSectionVars false

/-- The number of slots. -/
noncomputable def nSl (A : Type) [Language.turing.Structure A] [Fintype A] : ℕ := (slots A).card

/-- The rank of a slot. -/
noncomputable def rk (p a : A) : ℕ := ((slots A).filter fun s => SlLt s.1 s.2 p a).card

theorem mem_slots (p a : A) : (p, a) ∈ slots A ↔ TMPosn p := by
  simp [slots]

theorem rk_lt {p a : A} (hp : TMPosn p) : rk p a < nSl A := by
  apply Finset.card_lt_card
  refine Finset.filter_ssubset.mpr ⟨(p, a), (mem_slots p a).mpr hp, slLt_irrefl p a⟩

theorem rk_mono {p a p' a' : A} (hp : TMPosn p) (h : SlLt p a p' a') : rk p a < rk p' a' := by
  apply Finset.card_lt_card
  refine ⟨fun s hs => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, slLt_trans hs.2 h⟩
  · have := hsub (Finset.mem_filter.mpr ⟨(mem_slots p a).mpr hp, h⟩)
    exact slLt_irrefl p a (Finset.mem_filter.mp this).2

theorem rk_inj {p a p' a' : A} (hp : TMPosn p) (hp' : TMPosn p') (h : rk p a = rk p' a') :
    p = p' ∧ a = a' := by
  rcases slLt_total p a p' a' with h1 | h1 | h1
  · exact absurd h (rk_mono hp h1).ne
  · exact h1
  · exact absurd h (rk_mono hp' h1).ne'

theorem rk_first {p a : A} (h : FirstSlot p a) : rk p a = 0 := by
  rw [rk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs
  exact h.2 s.1 s.2 ((mem_slots s.1 s.2).mp hs)

theorem rk_next {p a p' a' : A} (h : NextSlot p a p' a') : rk p' a' = rk p a + 1 := by
  have e : ((slots A).filter fun s => SlLt s.1 s.2 p' a') =
      insert (p, a) ((slots A).filter fun s => SlLt s.1 s.2 p a) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hs, hl⟩
      rcases slLt_total s.1 s.2 p a with h1 | ⟨h1, h2⟩ | h1
      · exact Or.inr ⟨hs, h1⟩
      · left; ext <;> assumption
      · exact absurd ⟨h1, hl⟩ (h.2.2.2 s.1 s.2 ((mem_slots s.1 s.2).mp hs))
    · rintro (rfl | ⟨hs, hl⟩)
      · exact ⟨(mem_slots _ _).mpr h.1, h.2.2.1⟩
      · exact ⟨hs, slLt_trans hl h.2.2.1⟩
  rw [rk, e, Finset.card_insert_of_notMem]
  · rfl
  · simp [slLt_irrefl]

theorem rk_last {p a : A} (h : LastSlot p a) : rk p a = nSl A - 1 := by
  have e : ((slots A).filter fun s => SlLt s.1 s.2 p a) = (slots A).erase (p, a) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hs, hl⟩
      refine ⟨fun e => ?_, hs⟩
      rw [e] at hl; exact slLt_irrefl _ _ hl
    · rintro ⟨hne, hs⟩
      refine ⟨hs, ?_⟩
      rcases slLt_total s.1 s.2 p a with h1 | ⟨h1, h2⟩ | h1
      · exact h1
      · exact absurd (Prod.ext h1 h2) hne
      · exact absurd h1 (h.2 s.1 s.2 ((mem_slots s.1 s.2).mp hs))
  rw [rk, e, Finset.card_erase_of_mem ((mem_slots p a).mpr h.1)]
  rfl

theorem last_of_rk {p a : A} (hp : TMPosn p) (h : rk p a + 1 = nSl A) : LastSlot p a := by
  by_contra hl
  obtain ⟨p', a', hn⟩ := exists_next hp hl
  have := rk_lt (a := a') hn.2.1
  rw [rk_next hn] at this
  omega

theorem not_last_of_rk {p a : A} (h : rk p a + 1 < nSl A) : ¬ LastSlot p a := by
  intro hl; rw [rk_last hl] at h; omega

theorem nSl_pos (hp : ∃ p : A, TMPosn p) : 0 < nSl A := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨a⟩ : Nonempty A := ⟨p⟩
  exact (rk_lt (a := a) hp).trans_le' (Nat.zero_le _)

/-! ### Clock values along a sweep -/

/-- The value, in steps, of the timing clock of the slot of rank `r` before the
event of the slot of rank `i`. -/
def cwN (N i r : ℕ) : ℕ := if r < i then i - r - 1 else N + i - r - 1

theorem cwN_succ {N i r : ℕ} (hr : r < N) (hi : i < N) (hne : r ≠ i) :
    cwN N ((i + 1) % N) r = cwN N i r + 1 := by
  by_cases h : i + 1 < N
  · rw [Nat.mod_eq_of_lt h]; unfold cwN; split_ifs <;> omega
  · have e : i + 1 = N := by omega
    rw [e, Nat.mod_self]; unfold cwN; split_ifs <;> omega

theorem cwN_self {N i : ℕ} (hi : i < N) : cwN N ((i + 1) % N) i = 0 := by
  by_cases h : i + 1 < N
  · rw [Nat.mod_eq_of_lt h]; unfold cwN; split_ifs <;> omega
  · have e : i + 1 = N := by omega
    rw [e, Nat.mod_self]; unfold cwN; split_ifs <;> omega

theorem cwN_cur {N i : ℕ} (hi : i < N) : cwN N i i + 1 = N := by
  unfold cwN; split_ifs <;> omega

/-- The value of the timing clock. -/
noncomputable def CW (N i r : ℕ) : ℚ := (cwN N i r : ℚ) / N

theorem CW_nonneg (N i r : ℕ) : 0 ≤ CW N i r := by unfold CW; positivity

theorem CW_succ {N i r : ℕ} (hr : r < N) (hi : i < N) (hne : r ≠ i) :
    CW N ((i + 1) % N) r = CW N i r + 1 / N := by
  unfold CW; rw [cwN_succ hr hi hne]; push_cast; ring

theorem CW_self {N i : ℕ} (hi : i < N) : CW N ((i + 1) % N) i = 0 := by
  unfold CW; rw [cwN_self hi]; simp

theorem CW_cur {N i : ℕ} (hi : i < N) : CW N i i + 1 / N = 1 := by
  have hN : (N : ℚ) ≠ 0 := by have : 0 < N := by omega
                              exact_mod_cast this.ne'
  unfold CW
  rw [← add_div, div_eq_one_iff_eq hN]
  exact_mod_cast cwN_cur hi

end Proof
