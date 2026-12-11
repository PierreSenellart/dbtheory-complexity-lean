import Proof.Machine.Defs

/-!
# One step of a machine, cell by cell
-/

namespace Proof

namespace TM

open Turing Turing.MultiTapeTM

variable {k : ℕ} {State : Type} {w : List Bool}

/-- The work heads are within the row. -/
def InRange (off W : ℕ) (cfg : Cfg k Bool State w) : Prop :=
  ∀ i, 0 ≤ cfg.workTapePos i + off + 1 ∧ cfg.workTapePos i + off + 1 < W

theorem insymAt_eq_rend {p : ℕ} : insymAt w p = .rend ↔ p = w.length + 1 := by
  unfold insymAt
  split_ifs <;> simp_all

theorem insymAt_eq_lend {p : ℕ} : insymAt w p = .lend ↔ p = 0 := by
  unfold insymAt
  split_ifs <;> simp_all

theorem inSymAddr_of_le {off a : ℕ} (h : off ≤ a) : inSymAddr w off a = insymAt w (a - off) := by
  simp [inSymAddr, h]

theorem signType_cases (s : SignType) : s = -1 ∨ s = 0 ∨ s = 1 := by
  rcases s with _ | _ | _ <;> simp <;> rfl

theorem signType_cast_cases (s : SignType) :
    (s = -1 ∧ (s : ℤ) = -1) ∨ (s = 0 ∧ (s : ℤ) = 0) ∨ (s = 1 ∧ (s : ℤ) = 1) := by
  rcases s with _ | _ | _ <;> simp <;> rfl

theorem inputSymbol_read (cfg : Cfg k Bool State w) :
    (insymAt w cfg.inputPos.val).read = cfg.inputSymbol := by
  have hp := cfg.inputPos.isLt
  unfold Cfg.inputSymbol insymAt
  by_cases h0 : cfg.inputPos = 0
  · have : cfg.inputPos.val = 0 := by rw [h0]; rfl
    simp [h0, this, InSym.read]
  · have h0' : cfg.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
    by_cases h1 : cfg.inputPos.val = w.length + 1
    · have : cfg.inputPos = ⟨w.length + 1, by omega⟩ := Fin.ext h1
      simp [h0, h0', h1, this, InSym.read]
    · have h1' : cfg.inputPos ≠ ⟨w.length + 1, by omega⟩ := fun h => h1 (by rw [h])
      rw [dif_neg h0]
      simp only [h0', h1, if_false]
      rw [dif_neg (by simpa using h1'), if_pos (by omega)]
      simp [InSym.read, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show cfg.inputPos.val - 1 < w.length by omega)]

theorem exists_l_iff {off W a : ℕ} (cfg : Cfg k Bool State w) (P : Cont k → Prop) :
    (∃ x, (letterOf off W cfg a).l = some x ∧ P x) ↔ a ≠ 0 ∧ P (contOf off cfg (a - 1)) := by
  simp only [letterOf]
  split_ifs with h <;> simp [h]

theorem exists_r_iff {off W a : ℕ} (cfg : Cfg k Bool State w) (P : Cont k → Prop) :
    (∃ x, (letterOf off W cfg a).r = some x ∧ P x) ↔ a + 1 < W ∧ P (contOf off cfg (a + 1)) := by
  simp only [letterOf]
  split_ifs with h <;> simp [h]

/-- **One step, cell by cell.** -/
theorem contOf_step (tm : MultiTapeTM k Bool State) {off W : ℕ} (hW : W = 2 * off)
    (hn : w.length + 3 ≤ off) (cfg : Cfg k Bool State w) {q : State} (hq : cfg.state = some q)
    (hR : InRange off W cfg) {a : ℕ} (ha : a < W) :
    contOf off (tm.step cfg) a =
      upd (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) (letterOf off W cfg a).l (contOf off cfg a)
        (letterOf off W cfg a).r := by
  set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols with hact
  have hp := cfg.inputPos.isLt
  rw [upd]
  simp only [exists_l_iff, exists_r_iff]
  simp only [contOf, Cont.mk.injEq]
  refine ⟨?_, trivial, ?_⟩
  · funext i
    have hRi := hR i
    simp only [Prod.mk.injEq]
    constructor
    · rw [step_workTapes_of_state (tm := tm) hq i, ← hact]
      rcases hw : (act.workTapes i).1 with _ | s
      · simp
      · by_cases hz : cfg.workTapePos i = (a : ℤ) - off - 1
        · simp [hz]
        · simp [hz, Function.update_of_ne (Ne.symm hz)]
    · rw [step_workTapePos_of_state (tm := tm) hq i, ← hact]
      apply decide_eq_decide.2
      simp only [decide_eq_true_eq]
      rcases signType_cast_cases (act.workTapes i).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [h2, h1] <;> simp <;> omega
  · rw [step_inputPos_of_state (tm := tm) hq, ← hact]
    apply decide_eq_decide.2
    have hv := val_moveInputPos_eq cfg.inputPos act.inputTape
    simp only [decide_eq_true_eq]
    set p := cfg.inputPos.val with hpdef
    have hrend : ∀ x, p + off = x → (inSymAddr w off x = .rend ↔ p = w.length + 1) := by
      intro x hx
      rw [inSymAddr_of_le (by omega), show x - off = p by omega, insymAt_eq_rend]
    have hlend : ∀ x, p + off = x → (inSymAddr w off x = .lend ↔ p = 0) := by
      intro x hx
      rw [inSymAddr_of_le (by omega), show x - off = p by omega, insymAt_eq_lend]
    rcases signType_cast_cases act.inputTape with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h2] at hv <;> rw [h1] at hv ⊢
    · -- moving left
      constructor
      · intro h
        by_cases hp0 : p = 0
        · right; left
          refine ⟨by omega, Or.inr (Or.inl ⟨rfl, (hlend a (by omega)).2 hp0⟩)⟩
        · right; right
          refine ⟨by omega, by omega, rfl, fun he => hp0 ((hlend _ (by omega)).1 he)⟩
      · rintro (⟨-, -, h, -⟩ | ⟨hpa, hd⟩ | ⟨-, hpa, -, hne⟩)
        · exact absurd h (by decide)
        · rcases hd with hd | ⟨-, hl⟩ | ⟨hd, -⟩
          · exact absurd hd (by decide)
          · have := (hlend a hpa).1 hl; omega
          · exact absurd hd (by decide)
        · have : p ≠ 0 := fun h0 => hne ((hlend _ hpa).2 h0)
          omega
    · -- not moving
      constructor
      · intro h; right; left; exact ⟨by omega, Or.inl rfl⟩
      · rintro (⟨-, -, h, -⟩ | ⟨hpa, -⟩ | ⟨-, -, h, -⟩)
        · exact absurd h (by decide)
        · omega
        · exact absurd h (by decide)
    · -- moving right
      constructor
      · intro h
        by_cases hpn : p = w.length + 1
        · right; left
          refine ⟨by omega, Or.inr (Or.inr ⟨rfl, (hrend a (by omega)).2 hpn⟩)⟩
        · left
          refine ⟨by omega, by omega, rfl, fun he => hpn ((hrend _ (by omega)).1 he)⟩
      · rintro (⟨-, hpa, -, hne⟩ | ⟨hpa, hd⟩ | ⟨-, -, h, -⟩)
        · have : p ≠ w.length + 1 := fun hn' => hne ((hrend _ hpa).2 hn')
          omega
        · rcases hd with hd | ⟨hd, -⟩ | ⟨-, hr⟩
          · exact absurd hd (by decide)
          · exact absurd hd (by decide)
          · have := (hrend a hpa).1 hr; omega
        · exact absurd h (by decide)

end TM

end Proof
