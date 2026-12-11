import Proof.TMCore
import Proof.SchemaBound

/-! # The label sequence of the run, and valid sequences of the schema -/

namespace Proof

open DescriptiveComplexity

namespace TMP

noncomputable section

open Classical

variable {A : Type} {M : TMData A} (C : Ctx M)

namespace Ctx

def run : ℕ → Config A
  | 0 => C.c0
  | t + 1 => nxt M (run t)

/-- The period: two separators and one label per position. -/
def L : ℕ := C.posL.length + 2

/-- The label sequence of the run: row after row. -/
def u (k : ℕ) : Lab A := C.rowLab (C.run (k / C.L)) (k % C.L)

theorem L_pos : 0 < C.L := by simp [L]

theorem u_eq (t r : ℕ) (hr : r < C.L) : C.u (t * C.L + r) = C.rowLab (C.run t) r := by
  have hL := C.L_pos
  have h1 : (t * C.L + r) / C.L = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, zero_add]
  have h2 : (t * C.L + r) % C.L = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [u, h1, h2]

theorem u_sep (t : ℕ) : C.u (t * C.L) = .sep := by
  have := C.u_eq t 0 C.L_pos
  rw [Nat.add_zero] at this
  rw [this, rowLab_small _ _ _ (by omega)]

theorem u_init (k : ℕ) (hk : k < C.L) : C.u k = C.rowLab C.c0 k := by
  have := C.u_eq 0 k hk
  simpa [run] using this

variable (hwf : M.WellFormed) (hdet : M.Deterministic)

include hwf in
theorem run_head_posn : ∀ t, M.Posn (C.run t).head
  | 0 => C.init.2.1.1
  | t + 1 => by
    simp only [run, nxt]
    split_ifs with h
    · obtain ⟨τ, -, -, -, -, -, -, hmove⟩ := Classical.choose_spec h
      rcases hmove with ⟨-, hs⟩ | ⟨-, hs⟩
      · exact hs.2.1
      · exact hs.1
    · exact run_head_posn t

include hwf hdet in
theorem window (j : ℕ) :
    Succ3 M (C.u j) (C.u (j + 1)) (C.u (j + 2)) (C.u (j + C.L + 1)) := by
  have hL := C.L_pos
  set m := j + 1 with hm
  have hdm := Nat.div_add_mod' m C.L
  set t := m / C.L
  set r := m % C.L
  have hr : r < C.L := Nat.mod_lt _ hL
  have e1 : C.u (j + 1) = C.rowLab (C.run t) r := by rw [← hm, ← hdm, C.u_eq t r hr]
  have e2 : C.u (j + C.L + 1) = C.rowLab (C.run (t + 1)) r := by
    rw [← C.u_eq (t + 1) r hr]; congr 1; rw [Nat.add_mul, one_mul]; omega
  rw [e1, e2]
  by_cases hr2 : r < 2
  · rw [rowLab_small _ _ _ hr2, rowLab_small _ _ _ hr2]
    simp [Succ3]
  obtain ⟨i, hi⟩ : ∃ i, r = i + 2 := ⟨r - 2, by omega⟩
  have hil : i < C.posL.length := by simp only [L] at hr; omega
  have e0 : C.u j = C.rowLab (C.run t) (i + 1) := by
    rw [← C.u_eq t (i + 1) (by omega)]; congr 1; omega
  have e3 : C.u (j + 2) = C.rowLab (C.run t) (i + 3) := by
    by_cases h3 : i + 3 < C.L
    · rw [← C.u_eq t (i + 3) h3]; congr 1; omega
    · have : j + 2 = (t + 1) * C.L + 0 := by rw [Nat.add_mul, one_mul]; omega
      rw [this, C.u_eq _ 0 hL, rowLab_small _ _ _ (by omega), rowLab_out _ _ (i + 1)]
      simp only [L] at h3; omega
  rw [e0, e3, hi]
  exact core C hwf hdet (C.run t) (C.run_head_posn hwf t) i hil

include C hwf hdet in
theorem step_functional {c c1 c2 : Config A} (h1 : M.Step c c1) (h2 : M.Step c c2) :
    c1 = c2 := by
  have hlin := hwf.1
  obtain ⟨τ, ht, hs, hr, hd, hw, hf, hm⟩ := h1
  obtain ⟨τ', ht', hs', hr', hd', hw', hf', hm'⟩ := h2
  obtain rfl := hdet.2.1 τ τ' _ _ ht ht' hs hs' hr hr'
  have hstate := hdet.2.2.1 _ _ _ hd hd'
  have hhead : c1.head = c2.head := by
    rcases hm with ⟨hR, s1⟩ | ⟨hR, s1⟩ <;> rcases hm' with ⟨hR', s2⟩ | ⟨hR', s2⟩
    · obtain ⟨j, hj, a1, a2⟩ := (C.succPos_iff hlin _ _).mp s1
      obtain ⟨j', hj', b1, b2⟩ := (C.succPos_iff hlin _ _).mp s2
      have := C.getElem_inj (by omega) (by omega) (a1.trans b1.symm)
      subst this; rw [← a2, ← b2]
    · exact absurd hR hR'
    · exact absurd hR' hR
    · obtain ⟨j, hj, a1, a2⟩ := (C.succPos_iff hlin _ _).mp s1
      obtain ⟨j', hj', b1, b2⟩ := (C.succPos_iff hlin _ _).mp s2
      have := C.getElem_inj hj hj' (a2.trans b2.symm)
      have : j = j' := by omega
      subst this; rw [← a1, ← b1]
  have htape : c1.tape = c2.tape := by
    funext p
    by_cases hp : p = c.head
    · subst hp; exact hdet.2.2.2 _ _ _ hw hw'
    · rw [hf p hp, hf' p hp]
  cases c1; cases c2
  simp_all

include C hwf hdet in
theorem isInit_unique {c c' : Config A} (h : M.IsInit c) (h' : M.IsInit c') : c = c' := by
  have hlin := hwf.1
  obtain ⟨hs, hm, ht⟩ := h
  obtain ⟨hs', hm', ht'⟩ := h'
  have e1 := hdet.1 _ _ hs hs'
  obtain ⟨_, a⟩ := (C.minPos_iff hlin _).mp hm
  obtain ⟨_, b⟩ := (C.minPos_iff hlin _).mp hm'
  have e2 : c.head = c'.head := a.symm.trans b
  have e3 : c.tape = c'.tape := by
    funext p
    rcases ht p with h1 | ⟨h1, h1'⟩ <;> rcases ht' p with h2 | ⟨h2, h2'⟩
    · exact hwf.2.2.1 _ _ _ h1 h2
    · exact absurd h1 (h2 _)
    · exact absurd h2 (h1 _)
    · exact hwf.2.2.2.2 _ _ h1' h2'
  cases c; cases c'
  simp_all

theorem reach (t : ℕ) : Relation.ReflTransGen M.Step C.c0 (C.run t) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    simp only [run, nxt]
    split_ifs with h
    · exact ih.tail (Classical.choose_spec h)
    · exact ih

include hwf hdet in
theorem accepts_iff : M.AcceptsSpace ↔ ∃ t, M.Acc (C.run t).state := by
  constructor
  · rintro ⟨c0', c, hi, hr, hacc⟩
    obtain rfl := isInit_unique C hwf hdet C.init hi
    have : ∀ c, Relation.ReflTransGen M.Step C.c0 c → ∃ t, C.run t = c := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, rfl⟩
      | tail _ hbc ih =>
        obtain ⟨t, rfl⟩ := ih
        refine ⟨t + 1, ?_⟩
        have hex : ∃ c', M.Step (C.run t) c' := ⟨_, hbc⟩
        have hn : M.Step (C.run t) (C.run (t + 1)) := by
          simp only [run, nxt, dif_pos hex]; exact Classical.choose_spec hex
        exact step_functional C hwf hdet hn hbc
    obtain ⟨t, rfl⟩ := this c hr
    exact ⟨t, hacc⟩
  · rintro ⟨t, h⟩
    exact ⟨C.c0, C.run t, C.init, C.reach t, h⟩

include hwf in
theorem stop_of_acc (t : ℕ) (hacc : M.Acc (C.run t).state) : ∃ k, 1 ≤ k ∧ Stop M (C.u k) := by
  obtain ⟨ih, hih, hhd⟩ := C.exists_idx (C.run_head_posn hwf t)
  refine ⟨t * C.L + (ih + 2), by omega, ?_⟩
  rw [C.u_eq t _ (by simp only [L]; omega), rowLab_cell _ _ _ hih, hhd, labOf_head]
  exact ⟨_, _, rfl, hacc⟩

theorem acc_of_stop (k : ℕ) (h : Stop M (C.u k)) : ∃ t, M.Acc (C.run t).state := by
  obtain ⟨s, q, hsq, hacc⟩ := h
  rw [u] at hsq
  obtain ⟨-, -, -, -, rfl⟩ := C.rowLab_c1 _ _ s q hsq
  exact ⟨_, hacc⟩

/-! ### Valid sequences of a schema reading the run -/

variable {S : Sch (Lab A)} (hW : S.W = C.L + 1)
  (hInit : ∀ k < S.W, ∀ ℓ, S.InitErr k ℓ ↔ ℓ ≠ C.u k)
  (hErr : ∀ a b c d, S.Err a b c d ↔ ¬ Succ3 M a b c d ∨ Stop M b)

include hwf hdet hW hInit hErr

theorem valid_eq (s : ℕ → Lab A) (n : ℕ) (hv : S.Valid s n) : ∀ i < n, s i = C.u i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hiW : i < S.W
    · have := hv.1 i hi hiW
      rw [hInit i hiW] at this
      push_neg at this
      exact this
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + S.W := ⟨i - S.W, by omega⟩
      have hL2 : 2 ≤ C.L := by simp [L]
      have := hv.2 j hi
      rw [hErr] at this
      push_neg at this
      have h1 := this.1
      rw [ih j (by omega) (by omega), ih (j + 1) (by omega) (by omega),
        ih (j + 2) (by omega) (by omega)] at h1
      have h2 := C.window hwf hdet j
      rw [show j + C.L + 1 = j + S.W by omega] at h2
      exact succ3_functional hdet h1 h2

theorem valid_bounded (hacc : M.AcceptsSpace) : ∃ N, ∀ s n, S.Valid s n → n ≤ N := by
  obtain ⟨t, ht⟩ := (C.accepts_iff hwf hdet).mp hacc
  obtain ⟨k, hk, hstop⟩ := C.stop_of_acc hwf t ht
  refine ⟨k - 1 + S.W, fun s n hv => ?_⟩
  by_contra hn
  push_neg at hn
  have := hv.2 (k - 1) (by omega)
  rw [hErr] at this
  apply this
  right
  rw [C.valid_eq hwf hdet hW hInit hErr s n hv (k - 1 + 1) (by omega)]
  rwa [show k - 1 + 1 = k by omega]

theorem not_valid_bounded (hnacc : ¬ M.AcceptsSpace) (x : A) :
    ∀ N, ∃ s n d', S.Valid s n ∧ N < n ∧ S.W ≤ n ∧
      S.Err (s (n - S.W)) (s (n - S.W + 1)) (s (n - S.W + 2)) d' := by
  intro N
  have hL2 : 2 ≤ C.L := by simp [L]
  have hm : N + 1 ≤ (N + 1) * C.L := Nat.le_mul_of_pos_right _ (by omega)
  have hm2 : C.L ≤ (N + 1) * C.L := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨C.u, (N + 1) * C.L + C.L, .c0 x, ⟨?_, ?_⟩, by omega, by omega, ?_⟩
  · intro k _ hk h
    rw [hInit k hk] at h
    exact h rfl
  · intro j _ h
    rw [hErr] at h
    rcases h with h | h
    · apply h
      have := C.window hwf hdet j
      rwa [show j + C.L + 1 = j + S.W by omega] at this
    · obtain ⟨t, ht⟩ := C.acc_of_stop _ h
      exact hnacc ((C.accepts_iff hwf hdet).mpr ⟨t, ht⟩)
  · rw [hErr]
    left
    rw [show (N + 1) * C.L + C.L - S.W + 1 = (N + 1) * C.L by omega, u_sep]
    simp [Succ3]

end Ctx

end

end TMP

end Proof
