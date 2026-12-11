import Proof.GameSem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.WordGame

/-!
# The winning positions of the satisfiability game
-/

namespace ProofDL

open Problem Turing.MultiTapeATM

/-- The update of the game on words: the typed update on words of positions. -/
noncomputable def Uw (sch : Schema) (w : List Bool) : List Bool := by
  classical
  exact if h : ∃ p : Pos, encPos p = w then Fpos sch h.choose else [false]

theorem Uw_encPos (sch : Schema) (p : Pos) : Uw sch (encPos p) = Fpos sch p := by
  classical
  have h : ∃ q : Pos, encPos q = encPos p := ⟨p, rfl⟩
  unfold Uw
  rw [dif_pos h, encPos.injective h.choose_spec]

theorem posWord_inl (b : Bool) (x : Problem.Instance) (c : ℕ) (g : Goal) (buf : List Bool) :
    posWord b (x, c, .inl (g, buf)) = false :: b :: encRest (x, c, .inl (g, buf)) := rfl

theorem posWord_inr (b : Bool) (x : Problem.Instance) (c : ℕ) (ps : List Goal) (buf : List Bool) :
    posWord b (x, c, .inr (ps, buf)) = true :: b :: encRest (x, c, .inr (ps, buf)) := rfl

theorem wins_inl_iff (sch : Schema) (x : Problem.Instance) (c : ℕ) (g : Goal) (buf : List Bool)
    (b : Bool) : WordGame.Wins (Uw sch) (posWord b (x, c, .inl (g, buf))) ↔
      ∃ b', WordGame.Wins (Uw sch) (Fpos sch (b', x, c, .inl (g, buf))) := by
  rw [posWord_inl, WordGame.wins_false_cons_cons_iff]
  refine exists_congr fun b' => ?_
  rw [← posWord_inl, ← Uw_encPos sch (b', x, c, .inl (g, buf))]
  rfl

theorem wins_inr_iff (sch : Schema) (x : Problem.Instance) (c : ℕ) (ps : List Goal)
    (buf : List Bool) (b : Bool) : WordGame.Wins (Uw sch) (posWord b (x, c, .inr (ps, buf))) ↔
      ∀ b', WordGame.Wins (Uw sch) (Fpos sch (b', x, c, .inr (ps, buf))) := by
  rw [posWord_inr, WordGame.wins_true_cons_cons_iff]
  refine forall_congr' fun b' => ?_
  rw [← posWord_inr, ← Uw_encPos sch (b', x, c, .inr (ps, buf))]
  rfl

theorem winsE_buf (sch : Schema) (x : Problem.Instance) (c : ℕ) (g : Goal) :
    ∀ (m : ℕ) (buf : List Bool), max (Bsz sch x) 1 = buf.length + m + 1 → ∀ b : Bool,
      (WordGame.Wins (Uw sch) (posWord b (x, c, .inl (g, buf))) ↔
        ∃ s : List Bool, (buf ++ s).length = max (Bsz sch x) 1 ∧
          WordGame.Wins (Uw sch) (stepE sch x c g (buf ++ s))) := by
  intro m
  induction m with
  | zero =>
    intro buf hm b
    rw [wins_inl_iff]
    constructor
    · rintro ⟨b', hb'⟩
      refine ⟨[b'], by simp <;> omega, ?_⟩
      have : ¬ (buf.length + 1 < Bsz sch x) := by omega
      simpa [Fpos, this] using hb'
    · rintro ⟨s, hs, hw⟩
      have hs1 : s.length = 1 := by simp at hs; omega
      obtain ⟨b', rfl⟩ : ∃ b', s = [b'] := List.length_eq_one_iff.mp hs1
      refine ⟨b', ?_⟩
      have : ¬ (buf.length + 1 < Bsz sch x) := by omega
      simpa [Fpos, this] using hw
  | succ m ih =>
    intro buf hm b
    rw [wins_inl_iff]
    have hlt : ∀ b', (buf ++ [b']).length < Bsz sch x := by
      intro b'; simp
      have : 1 ≤ Bsz sch x ∨ Bsz sch x = 0 := by omega
      rcases this with h | h
      · rw [max_eq_left h] at hm; omega
      · rw [h] at hm; simp at hm <;> omega
    constructor
    · rintro ⟨b', hb'⟩
      simp only [Fpos, Sum.elim_inl, hlt b', ↓reduceIte] at hb'
      obtain ⟨s, hs, hw⟩ := (ih (buf ++ [b']) (by simp <;> omega) false).mp hb'
      exact ⟨b' :: s, by simpa using hs, by simpa using hw⟩
    · rintro ⟨s, hs, hw⟩
      cases s with
      | nil => simp at hs; omega
      | cons b' s =>
        refine ⟨b', ?_⟩
        simp only [Fpos, Sum.elim_inl, hlt b', ↓reduceIte]
        exact (ih (buf ++ [b']) (by simp <;> omega) false).mpr ⟨s, by simpa using hs, by simpa using hw⟩

theorem winsU_buf (sch : Schema) (x : Problem.Instance) (c : ℕ) (ps : List Goal) :
    ∀ (m : ℕ) (buf : List Bool), ps.length = buf.length + m + 1 → ∀ b : Bool,
      (WordGame.Wins (Uw sch) (posWord b (x, c, .inr (ps, buf))) ↔
        ∀ s : List Bool, (buf ++ s).length = ps.length →
          WordGame.Wins (Uw sch) (stepU x c ps (buf ++ s))) := by
  intro m
  induction m with
  | zero =>
    intro buf hm b
    rw [wins_inr_iff]
    have hnlt : ∀ _b' : Bool, ¬ (buf.length + 1 < ps.length) := by intro _; omega
    constructor
    · intro h s hs
      have hs1 : s.length = 1 := by simp at hs; omega
      obtain ⟨b', rfl⟩ : ∃ b', s = [b'] := List.length_eq_one_iff.mp hs1
      simpa [Fpos, hnlt b'] using h b'
    · intro h b'
      simpa [Fpos, hnlt b'] using h [b'] (by simp <;> omega)
  | succ m ih =>
    intro buf hm b
    rw [wins_inr_iff]
    have hlt : ∀ b', (buf ++ [b']).length < ps.length := by intro b'; simp; omega
    constructor
    · intro h s hs
      cases s with
      | nil => simp at hs; omega
      | cons b' s =>
        have := h b'
        simp only [Fpos, Sum.elim_inr, hlt b', ↓reduceIte] at this
        have := (ih (buf ++ [b']) (by simp <;> omega) false).mp this s (by simpa using hs)
        simpa using this
    · intro h b'
      simp only [Fpos, Sum.elim_inr, hlt b', ↓reduceIte]
      refine (ih (buf ++ [b']) (by simp <;> omega) false).mpr fun s hs => ?_
      simpa using h (b' :: s) (by simpa using hs)

theorem wins_stepU (sch : Schema) (x : Problem.Instance) (c : ℕ) (ps : List Goal) :
    (∀ s : List Bool, s.length = ps.length → WordGame.Wins (Uw sch) (stepU x c ps s)) ↔
      ∀ g ∈ ps, WordGame.Wins (Uw sch) (posWord false (x, c - 1, .inl (g, []))) := by
  constructor
  · intro h g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have := h ((List.range ps.length).map (fun t => decide (t = j))) (by simp)
    simpa [stepU, firstTrue_mask _ _ hj, List.getElem?_eq_getElem hj] using this
  · intro h s _
    unfold stepU
    cases hj : ps[firstTrue s]? with
    | none => exact WordGame.Wins.accept
    | some g => exact h g (List.mem_of_getElem? hj)

theorem wins_stepE (sch : Schema) (x : Problem.Instance) (c : ℕ) (g : Goal) (buf : List Bool) :
    WordGame.Wins (Uw sch) (stepE sch x c g buf) ↔
      ∃ r, decRule x buf = some r ∧ validB sch x g r (decNu x buf) (decP sch x buf) = true ∧
        (premsOf r (decNu x buf) (decP sch x buf) = [] ∨ (c ≠ 0 ∧
          WordGame.Wins (Uw sch)
            (posWord false (x, c, .inr (premsOf r (decNu x buf) (decP sch x buf), []))))) := by
  unfold stepE
  cases hr : decRule x buf with
  | none => simp [WordGame.wins_singleton_iff]
  | some r =>
    simp only [Option.elim_some, Option.some.injEq, exists_eq_left']
    by_cases hv : validB sch x g r (decNu x buf) (decP sch x buf) = true
    · simp only [hv, ↓reduceIte, true_and]
      by_cases he : premsOf r (decNu x buf) (decP sch x buf) = []
      · simp [he, WordGame.wins_singleton_iff]
      · have : (premsOf r (decNu x buf) (decP sch x buf)).isEmpty = false := by
          simpa using he
        simp only [this, Bool.false_eq_true, ↓reduceIte, he, false_or]
        by_cases hc : c = 0
        · simp [hc, WordGame.wins_singleton_iff]
        · simp [hc]
    · simp [hv, WordGame.wins_singleton_iff]

/-- **The winning positions**: the existential player wins from the goal `g` with counter `c`
exactly when `g` has a derivation of depth at most `c + 1`. -/
theorem winsE_iff (sch : Schema) (x : Problem.Instance) :
    ∀ (c : ℕ) (g : Goal), WordGame.Wins (Uw sch) (posWord false (x, c, .inl (g, []))) ↔
      AbsDerG sch x (c + 1) g := by
  intro c
  induction c with
  | zero =>
    intro g
    rw [winsE_buf sch x 0 g (max (Bsz sch x) 1 - 1) [] (by simp <;> omega) false]
    simp only [List.nil_append, wins_stepE, AbsDerG]
    refine exists_congr fun buf => and_congr_right fun _ => exists_congr fun r =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · intro h p hp; rw [h] at hp; simp at hp
    · intro h
      cases hps : premsOf r (decNu x buf) (decP sch x buf) with
      | nil => rfl
      | cons p ps => exact (h p (by rw [hps]; simp)).elim
  | succ c ih =>
    intro g
    rw [winsE_buf sch x (c + 1) g (max (Bsz sch x) 1 - 1) [] (by simp <;> omega) false]
    simp only [List.nil_append, wins_stepE, AbsDerG]
    refine exists_congr fun buf => and_congr_right fun _ => exists_congr fun r =>
      and_congr_right fun _ => and_congr_right fun _ => ?_
    set ps := premsOf r (decNu x buf) (decP sch x buf)
    have key : ps ≠ [] → (WordGame.Wins (Uw sch) (posWord false (x, c + 1, .inr (ps, [])))
        ↔ ∀ p ∈ ps, AbsDerG sch x (c + 1) p) := by
      intro hne
      have hlen : ps.length = ([] : List Bool).length + (ps.length - 1) + 1 := by
        have := List.length_pos_iff.mpr hne; simp; omega
      rw [winsU_buf sch x (c + 1) ps _ [] hlen false]
      simp only [List.nil_append]
      rw [wins_stepU]
      simp only [Nat.add_sub_cancel]
      exact forall₂_congr fun p _ => ih p
    by_cases hne : ps = []
    · simp [hne]
    · simp only [hne, false_or, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, true_and]
      exact key hne

end ProofDL
