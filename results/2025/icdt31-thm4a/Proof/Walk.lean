import Mathlib

/-!
# Countermodels as lasso walks

An abstract version of the polynomial-space procedure: a trace over the
timeline `ℤ` (a set of atoms at each time) is checked through *frames*, a
window of `w + 1` consecutive time points together with the atoms holding
somewhere after and somewhere before the window. A trace satisfying all the
local checks exists exactly when a finite walk through frames exists that
loops on the left of the database, crosses it, and loops on the right.
-/

namespace Walk

/-- A frame: a window of `w + 1` consecutive slots, and the atoms holding
somewhere after (`fut`) and somewhere before (`past`) the window. -/
@[ext]
structure Frame (At : Type) (w : ℕ) where
  win : Fin (w + 1) → At → Prop
  fut : At → Prop
  past : At → Prop

variable {At : Type} {w : ℕ}

/-- The frame of a trace whose window starts at time `t`. -/
def frameAt (F : ℤ → At → Prop) (t : ℤ) : Frame At w where
  win j a := F (t + j) a
  fut a := ∃ s, t + w < s ∧ F s a
  past a := ∃ s, s < t ∧ F s a

/-- The phases of the walk: in the left loop, between the left loop and the
database, in the database, between the database and the right loop, in the
right loop. -/
inductive Phase
  | L0
  | L1
  | D
  | R0
  | R1
  deriving DecidableEq

/-- The rank of a phase. -/
def Phase.rk : Phase → ℕ
  | .L0 => 0
  | .L1 => 1
  | .D => 2
  | .R0 => 3
  | .R1 => 4

/-- A state of the walk. -/
structure St (At : Type) (w : ℕ) where
  /-- The current frame. -/
  fr : Frame At w
  /-- The saved frame, at the start of a loop. -/
  sv : Frame At w
  /-- The atoms accumulated along a loop. -/
  acc : At → Prop
  /-- The position in the database of the entering slot (the last slot). -/
  cur : Option ℕ
  /-- The phase. -/
  ph : Phase
  /-- Whether the right loop has made a step. -/
  mv : Prop

/-- The data of the walk. -/
structure Data (At : Type) (w : ℕ) where
  /-- The EDB atoms, read from the database. -/
  IsE : At → Prop
  /-- The IDB atoms that a model may contain. -/
  Allowed : At → Prop
  /-- The number of time points of the database. -/
  n : ℕ
  /-- The EDB atoms at each time. -/
  DB : ℤ → At → Prop
  /-- The local condition on frames. -/
  Check : Frame At w → Prop
  /-- The time of the goal. -/
  ℓ : ℕ
  /-- The goal atom. -/
  g : At

variable (d : Data At w)

/-- The EDB atoms at a position of the database. -/
def DBat : Option ℕ → At → Prop
  | none, _ => False
  | some i, a => d.DB i a

/-- Consecutive frames. -/
def Shift (f f' : Frame At w) : Prop :=
  (∀ j : Fin w, f'.win j.castSucc = f.win j.succ) ∧
  f'.past = f.past ⊔ f.win 0 ∧
  f.fut = f'.win (Fin.last w) ⊔ f'.fut

/-- The entering slot of a frame agrees with the database at position `c`. -/
def Enter (f : Frame At w) (c : Option ℕ) : Prop :=
  (∀ a, d.IsE a → (f.win (Fin.last w) a ↔ DBat d c a)) ∧
  (∀ a, ¬ d.IsE a → f.win (Fin.last w) a → d.Allowed a)

/-- The goal atom does not hold in the entering slot when it is the time of the
goal. -/
def GoalOK (f : Frame At w) (c : Option ℕ) : Prop :=
  c = some d.ℓ → ¬ f.win (Fin.last w) d.g

/-- The change of phase, position, saved frame and accumulator along a step. -/
def Trans (s s' : St At w) : Prop :=
  (s.ph = .L0 ∧ s'.cur = none ∧ s'.sv = s.sv ∧ s'.acc = s.acc ⊔ s.fr.win 0 ∧
    (s'.ph = .L0 ∨ (s'.ph = .L1 ∧ s'.fr = s.sv ∧ s.sv.past ≤ s'.acc))) ∨
  (s.ph = .L1 ∧ ((s'.ph = .L1 ∧ s'.cur = none) ∨ (s'.ph = .D ∧ s'.cur = some 0))) ∨
  (s.ph = .D ∧ ∃ i, s.cur = some i ∧
    ((s'.ph = .D ∧ i + 1 < d.n ∧ s'.cur = some (i + 1)) ∨
      (s'.ph = .R0 ∧ i + 1 = d.n ∧ s'.cur = none))) ∨
  (s.ph = .R0 ∧ s'.cur = none ∧
    (s'.ph = .R0 ∨ (s'.ph = .R1 ∧ s'.sv = s'.fr ∧ s'.acc = ⊥ ∧ ¬ s'.mv))) ∨
  (s.ph = .R1 ∧ s'.ph = .R1 ∧ s'.cur = none ∧ s'.sv = s.sv ∧
    s'.acc = s.acc ⊔ s'.fr.win (Fin.last w) ∧ s'.mv)

/-- A step of the walk. -/
def Step (s s' : St At w) : Prop :=
  Shift s.fr s'.fr ∧ Enter d s'.fr s'.cur ∧ d.Check s'.fr ∧ GoalOK d s'.fr s'.cur ∧
    Trans d s s'

/-- The starting states. -/
def Src (s : St At w) : Prop :=
  s.ph = .L0 ∧ s.sv = s.fr ∧ s.acc = ⊥ ∧ s.cur = none ∧ d.Check s.fr ∧
    ∀ j a, (d.IsE a → ¬ s.fr.win j a) ∧ (¬ d.IsE a → s.fr.win j a → d.Allowed a)

/-- The accepting states. -/
def Tgt (s : St At w) : Prop :=
  s.ph = .R1 ∧ s.mv ∧ s.fr = s.sv ∧ s.sv.fut ≤ s.acc

/-- A trace is good: its EDB atoms are those of the database, its IDB atoms are
allowed, every frame passes the check, and the goal does not hold at `ℓ`. -/
def Good (F : ℤ → At → Prop) : Prop :=
  (∀ t a, d.IsE a → (F t a ↔ d.DB t a)) ∧ (∀ t a, ¬ d.IsE a → F t a → d.Allowed a) ∧
    (∀ t, d.Check (frameAt F t)) ∧ ¬ F d.ℓ d.g

/-! ### General facts -/

theorem shift_frameAt (F : ℤ → At → Prop) (t : ℤ) :
    Shift (frameAt (w := w) F t) (frameAt F (t + 1)) := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · funext a
    simp only [frameAt, Fin.coe_castSucc, Fin.val_succ]
    push_cast
    ring_nf
  · funext a
    simp only [frameAt, Fin.val_zero, Nat.cast_zero, add_zero]
    apply propext
    constructor
    · rintro ⟨s, hs, h⟩
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hs) with hs | rfl
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr h
    · rintro (⟨s, hs, h⟩ | h)
      · exact ⟨s, by omega, h⟩
      · exact ⟨t, by omega, h⟩
  · funext a
    simp only [frameAt, Fin.val_last]
    apply propext
    constructor
    · rintro ⟨s, hs, h⟩
      rcases lt_or_eq_of_le (Int.add_one_le_iff.mpr hs) with hs | hs
      · exact Or.inr ⟨s, by omega, h⟩
      · left
        rw [show t + 1 + (w : ℤ) = s by omega]
        exact h
    · rintro (h | ⟨s, hs, h⟩)
      · exact ⟨_, by omega, h⟩
      · exact ⟨s, by omega, h⟩

theorem reflTransGen_of_chain {α : Type} {R : α → α → Prop} (f : ℕ → α) :
    ∀ N : ℕ, (∀ i < N, R (f i) (f (i + 1))) → Relation.ReflTransGen R (f 0) (f N)
  | 0, _ => Relation.ReflTransGen.refl
  | N + 1, h => (reflTransGen_of_chain f N (fun i hi => h i (by omega))).tail (h N (by omega))

theorem chain_of_reflTransGen {α : Type} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ (N : ℕ) (f : ℕ → α), f 0 = a ∧ f N = b ∧ ∀ i < N, R (f i) (f (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  | @tail b' c' _ hbc ih =>
    obtain ⟨N, f, h0, hN, hf⟩ := ih
    refine ⟨N + 1, fun i => if i ≤ N then f i else c', by simp [h0], by simp, fun i hi => ?_⟩
    by_cases h : i + 1 ≤ N
    · simp only [show i ≤ N by omega, h, if_true]
      exact hf i (by omega)
    · have : i = N := by omega
      subst this
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false]
      rw [hN]
      exact hbc

/-- A function from `ℤ` to a finite type takes some value at arbitrarily low
arguments. -/
theorem exists_recurrent_left {β : Type} [Finite β] (h : ℤ → β) :
    ∃ b, ∀ M : ℤ, ∃ t ≤ M, h t = b := by
  by_contra hc
  push Not at hc
  choose M hM using hc
  obtain ⟨T, hT⟩ := (Set.finite_range M).bddBelow
  exact hM (h T) T (hT ⟨_, rfl⟩) rfl

/-- A function from `ℤ` to a finite type takes some value at arbitrarily high
arguments. -/
theorem exists_recurrent_right {β : Type} [Finite β] (h : ℤ → β) :
    ∃ b, ∀ M : ℤ, ∃ t ≥ M, h t = b := by
  obtain ⟨b, hb⟩ := exists_recurrent_left (fun t => h (-t))
  refine ⟨b, fun M => ?_⟩
  obtain ⟨t, ht, e⟩ := hb (-M)
  exact ⟨-t, by omega, e⟩

instance [Finite At] : Finite (Frame At w) :=
  Finite.of_injective (fun f : Frame At w => (f.win, f.fut, f.past)) (by
    intro f f' h
    simp only [Prod.mk.injEq] at h
    exact Frame.ext h.1 h.2.1 h.2.2)

/-- The atoms holding before `t` stabilize as `t` decreases. -/
theorem past_stable [Finite At] (F : ℤ → At → Prop) :
    ∃ T : ℤ, ∀ t ≤ T, ∀ a, (∃ s < t, F s a) → ∀ t', ∃ s < t', F s a := by
  classical
  let f : At → ℤ := fun a => if h : ∃ t', ∀ s < t', ¬ F s a then h.choose else 0
  obtain ⟨T, hT⟩ := (Set.finite_range f).bddBelow
  refine ⟨T, fun t ht a ⟨s, hs, hf⟩ => ?_⟩
  by_contra hc
  push Not at hc
  have h : ∃ t', ∀ s < t', ¬ F s a := hc
  have hfa : f a = h.choose := by simp only [f, h, dite_true]
  have := hT ⟨a, rfl⟩
  exact h.choose_spec s (by omega) hf

/-- The atoms holding after `t` stabilize as `t` increases. -/
theorem fut_stable [Finite At] (F : ℤ → At → Prop) :
    ∃ T : ℤ, ∀ t ≥ T, ∀ a, (∃ s > t, F s a) → ∀ t', ∃ s > t', F s a := by
  obtain ⟨T, hT⟩ := past_stable (fun t => F (-t))
  refine ⟨-T, fun t ht a ⟨s, hs, hf⟩ t' => ?_⟩
  obtain ⟨s', hs', hf'⟩ := hT (-t) (by omega) a ⟨-s, by omega, by simpa using hf⟩ (-t')
  exact ⟨-s', by omega, hf'⟩

/-! ### From a good trace to a walk -/

section Forward

/-- The walk read off a trace: frames from `t₁` on, a left loop of `p` steps,
the database entered at step `e`, and a right loop from step `r`. -/
def mkSt (F : ℤ → At → Prop) (t₁ : ℤ) (p e r : ℕ) (i : ℕ) : St At w where
  fr := frameAt F (t₁ + i)
  sv := if i ≤ p then frameAt F t₁ else frameAt F (t₁ + r)
  acc := if i ≤ p then (fun a => ∃ j < i, F (t₁ + j) a)
    else (fun a => ∃ j, r < j ∧ j ≤ i ∧ F (t₁ + j + w) a)
  cur := if e ≤ i ∧ i < e + d.n then some (i - e) else none
  ph := if i < p then .L0 else if i < e then .L1 else if i < e + d.n then .D
    else if i < r then .R0 else .R1
  mv := r < i

variable {d}

theorem acc_succ_L {F : ℤ → At → Prop} {t₁ : ℤ} (i : ℕ) :
    (fun a => ∃ j < i + 1, F (t₁ + j) a) =
      (fun a => ∃ j < i, F (t₁ + j) a) ⊔ (frameAt (w := w) F (t₁ + i)).win 0 := by
  funext a
  simp only [Pi.sup_apply, frameAt, Fin.val_zero, Nat.cast_zero, add_zero, sup_Prop_eq]
  apply propext
  constructor
  · rintro ⟨j, hj, h⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

theorem acc_succ_R {F : ℤ → At → Prop} {t₁ : ℤ} (r i : ℕ) (hi : r ≤ i) :
    (fun a => ∃ j, r < j ∧ j ≤ i + 1 ∧ F (t₁ + j + w) a) =
      (fun a => ∃ j, r < j ∧ j ≤ i ∧ F (t₁ + j + w) a) ⊔
        (frameAt (w := w) F (t₁ + ((i + 1 : ℕ) : ℤ))).win (Fin.last w) := by
  funext a
  simp only [Pi.sup_apply, frameAt, Fin.val_last, sup_Prop_eq]
  apply propext
  constructor
  · rintro ⟨j, hj, hj', h⟩
    rcases lt_or_eq_of_le hj' with hj' | rfl
    · exact Or.inl ⟨j, hj, by omega, h⟩
    · exact Or.inr h
  · rintro (⟨j, hj, hj', h⟩ | h)
    · exact ⟨j, hj, by omega, h⟩
    · exact ⟨i + 1, by omega, le_refl _, h⟩

section MkLemmas

variable (F : ℤ → At → Prop) (t₁ : ℤ) {p e r : ℕ} {i : ℕ}

theorem mk_ph_L0 (h : i < p) : (mkSt d F t₁ p e r i).ph = .L0 := by
  simp only [mkSt, if_pos h]
theorem mk_ph_L1 (h : p ≤ i) (h' : i < e) : (mkSt d F t₁ p e r i).ph = .L1 := by
  simp only [mkSt, if_neg (show ¬ i < p by omega), if_pos h']
theorem mk_ph_D (hpe : p ≤ e) (h : e ≤ i) (h' : i < e + d.n) : (mkSt d F t₁ p e r i).ph = .D := by
  simp only [mkSt, if_neg (show ¬ i < p by omega), if_neg (show ¬ i < e by omega), if_pos h']
theorem mk_ph_R0 (hpe : p ≤ e) (h : e + d.n ≤ i) (h' : i < r) :
    (mkSt d F t₁ p e r i).ph = .R0 := by
  simp only [mkSt, if_neg (show ¬ i < p by omega), if_neg (show ¬ i < e by omega),
    if_neg (show ¬ i < e + d.n by omega), if_pos h']
theorem mk_ph_R1 (hpe : p ≤ e) (her : e + d.n ≤ r) (h : r ≤ i) :
    (mkSt d F t₁ p e r i).ph = .R1 := by
  simp only [mkSt, if_neg (show ¬ i < p by omega), if_neg (show ¬ i < e by omega),
    if_neg (show ¬ i < e + d.n by omega), if_neg (show ¬ i < r by omega)]
theorem mk_cur_none (h : ¬ (e ≤ i ∧ i < e + d.n)) : (mkSt d F t₁ p e r i).cur = none := by
  simp only [mkSt, if_neg h]
theorem mk_cur_some (h : e ≤ i) (h' : i < e + d.n) :
    (mkSt d F t₁ p e r i).cur = some (i - e) := by
  simp only [mkSt, if_pos (show e ≤ i ∧ i < e + d.n from ⟨h, h'⟩)]
theorem mk_sv_L (h : i ≤ p) : (mkSt d F t₁ p e r i).sv = frameAt F t₁ := by
  simp only [mkSt, if_pos h]
theorem mk_sv_R (h : p < i) : (mkSt d F t₁ p e r i).sv = frameAt F (t₁ + r) := by
  simp only [mkSt, if_neg (show ¬ i ≤ p by omega)]
theorem mk_acc_L (h : i ≤ p) :
    (mkSt d F t₁ p e r i).acc = fun a => ∃ j < i, F (t₁ + j) a := by
  simp only [mkSt, if_pos h]
theorem mk_acc_R (h : p < i) :
    (mkSt d F t₁ p e r i).acc = fun a => ∃ j, r < j ∧ j ≤ i ∧ F (t₁ + j + w) a := by
  simp only [mkSt, if_neg (show ¬ i ≤ p by omega)]
theorem mk_fr : (mkSt d F t₁ p e r i).fr = frameAt F (t₁ + i) := rfl
theorem mk_mv : (mkSt d F t₁ p e r i).mv = (r < i) := rfl

end MkLemmas

theorem trans_mkSt {F : ℤ → At → Prop}
    {t₁ : ℤ} {p e r : ℕ} (hn : 0 < d.n) (hpe : p < e) (her : e + d.n < r)
    (hloopL : frameAt (w := w) F (t₁ + p) = frameAt F t₁)
    (haccL : ∀ a, (frameAt (w := w) F t₁).past a → ∃ j < p, F (t₁ + j) a)
    (i : ℕ) :
    Trans d (mkSt d F t₁ p e r i) (mkSt d F t₁ p e r (i + 1)) := by
  classical
  by_cases h1 : i + 1 ≤ p
  · left
    rw [mk_ph_L0 F t₁ (by omega), mk_cur_none F t₁ (by omega), mk_sv_L F t₁ h1,
      mk_sv_L F t₁ (by omega), mk_acc_L F t₁ h1, mk_acc_L F t₁ (by omega), mk_fr]
    refine ⟨rfl, rfl, rfl, acc_succ_L i, ?_⟩
    by_cases h2 : i + 1 < p
    · exact Or.inl (mk_ph_L0 F t₁ h2)
    · have h2' : i + 1 = p := by omega
      refine Or.inr ⟨mk_ph_L1 F t₁ (by omega) (by omega), ?_, fun a ha => ?_⟩
      · rw [mk_fr, h2']
        exact hloopL
      · obtain ⟨j, hj, h⟩ := haccL a ha
        exact ⟨j, by omega, h⟩
  by_cases h3 : i + 1 < e
  · right; left
    exact ⟨mk_ph_L1 F t₁ (by omega) (by omega),
      Or.inl ⟨mk_ph_L1 F t₁ (by omega) h3, mk_cur_none F t₁ (by omega)⟩⟩
  by_cases h4 : i + 1 = e
  · right; left
    refine ⟨mk_ph_L1 F t₁ (by omega) (by omega),
      Or.inr ⟨mk_ph_D F t₁ (by omega) (by omega) (by omega), ?_⟩⟩
    rw [mk_cur_some F t₁ (by omega) (by omega)]
    congr 1
    omega
  by_cases h5 : i + 1 < e + d.n
  · right; right; left
    refine ⟨mk_ph_D F t₁ (by omega) (by omega) (by omega), i - e,
      mk_cur_some F t₁ (by omega) (by omega),
      Or.inl ⟨mk_ph_D F t₁ (by omega) (by omega) h5, by omega, ?_⟩⟩
    rw [mk_cur_some F t₁ (by omega) h5]
    congr 1
    omega
  by_cases h6 : i + 1 = e + d.n
  · right; right; left
    exact ⟨mk_ph_D F t₁ (by omega) (by omega) (by omega), i - e,
      mk_cur_some F t₁ (by omega) (by omega),
      Or.inr ⟨mk_ph_R0 F t₁ (by omega) (by omega) (by omega), by omega,
        mk_cur_none F t₁ (by omega)⟩⟩
  by_cases h7 : i + 1 < r
  · right; right; right; left
    exact ⟨mk_ph_R0 F t₁ (by omega) (by omega) (by omega), mk_cur_none F t₁ (by omega),
      Or.inl (mk_ph_R0 F t₁ (by omega) (by omega) h7)⟩
  by_cases h8 : i + 1 = r
  · right; right; right; left
    refine ⟨mk_ph_R0 F t₁ (by omega) (by omega) (by omega), mk_cur_none F t₁ (by omega),
      Or.inr ⟨mk_ph_R1 F t₁ (by omega) her.le (by omega), ?_, ?_, ?_⟩⟩
    · rw [mk_sv_R F t₁ (by omega), mk_fr, h8]
    · rw [mk_acc_R F t₁ (by omega)]
      funext a
      apply propext
      constructor
      · rintro ⟨j, hj, hj', -⟩
        omega
      · intro h
        exact h.elim
    · rw [mk_mv]
      omega
  · right; right; right; right
    refine ⟨mk_ph_R1 F t₁ (by omega) her.le (by omega), mk_ph_R1 F t₁ (by omega) her.le (by omega),
      mk_cur_none F t₁ (by omega), by rw [mk_sv_R F t₁ (by omega), mk_sv_R F t₁ (by omega)],
      ?_, ?_⟩
    · rw [mk_acc_R F t₁ (by omega), mk_acc_R F t₁ (by omega), mk_fr]
      exact acc_succ_R r i (by omega)
    · rw [mk_mv]
      omega

theorem step_mkSt {F : ℤ → At → Prop} (hF : Good d F)
    (hDB : ∀ t a, d.DB t a → 0 ≤ t ∧ t < d.n)
    {t₁ : ℤ} {p e r : ℕ} (hn : 0 < d.n) (hpe : p < e) (her : e + d.n < r)
    (he : t₁ + e + w = 0)
    (hloopL : frameAt (w := w) F (t₁ + p) = frameAt F t₁)
    (haccL : ∀ a, (frameAt (w := w) F t₁).past a → ∃ j < p, F (t₁ + j) a)
    (i : ℕ) :
    Step d (mkSt d F t₁ p e r i) (mkSt d F t₁ p e r (i + 1)) := by
  classical
  have htime : t₁ + ((i + 1 : ℕ) : ℤ) + w = (i : ℤ) + 1 - e := by push_cast; omega
  refine ⟨?_, ⟨fun a ha => ?_, fun a ha h => ?_⟩, hF.2.2.1 _, fun hc => ?_,
    trans_mkSt hn hpe her hloopL haccL i⟩
  · rw [mk_fr, mk_fr, show t₁ + ((i + 1 : ℕ) : ℤ) = t₁ + (i : ℤ) + 1 by push_cast; ring]
    exact shift_frameAt F _
  · rw [mk_fr]
    simp only [frameAt, Fin.val_last]
    rw [hF.1 _ _ ha, htime]
    by_cases hc : e ≤ i + 1 ∧ i + 1 < e + d.n
    · rw [mk_cur_some F t₁ hc.1 hc.2]
      simp only [DBat]
      rw [show ((i : ℤ) + 1 - e) = ((i + 1 - e : ℕ) : ℤ) by omega]
    · rw [mk_cur_none F t₁ hc]
      simp only [DBat, iff_false]
      intro hd
      have := hDB _ _ hd
      omega
  · rw [mk_fr] at h
    exact hF.2.1 _ _ ha h
  · intro hg
    rw [mk_fr] at hg
    simp only [frameAt, Fin.val_last] at hg
    by_cases hc' : e ≤ i + 1 ∧ i + 1 < e + d.n
    · rw [mk_cur_some F t₁ hc'.1 hc'.2, Option.some.injEq] at hc
      apply hF.2.2.2
      rw [htime] at hg
      convert hg using 2
      omega
    · rw [mk_cur_none F t₁ hc'] at hc
      exact absurd hc (by simp)

/-- **A good trace gives an accepting walk.** -/
theorem exists_walk [Finite At] (hDB : ∀ t a, d.DB t a → 0 ≤ t ∧ t < d.n) (hn : 0 < d.n)
    {F : ℤ → At → Prop} (hF : Good d F) :
    ∃ s s', Src d s ∧ Tgt s' ∧ Relation.ReflTransGen (Step d) s s' := by
  classical
  -- the left loop
  obtain ⟨T, hT⟩ := past_stable F
  obtain ⟨φ, hφ⟩ := exists_recurrent_left (fun t => frameAt (w := w) F t)
  obtain ⟨t₂, ht₂, hφ₂⟩ := hφ (min T (-(w : ℤ) - 1))
  let sA : At → ℤ := fun a => if h : ∃ s < t₂, F s a then h.choose else t₂
  obtain ⟨m, hm⟩ := (Set.finite_range sA).bddBelow
  obtain ⟨t₁, ht₁, hφ₁⟩ := hφ (min m (t₂ - 1))
  -- the right loop
  obtain ⟨T', hT'⟩ := fut_stable F
  obtain ⟨φ', hφ'⟩ := exists_recurrent_right (fun t => frameAt (w := w) F t)
  obtain ⟨t₃, ht₃, hφ₃⟩ := hφ' (max T' (d.n + 1))
  let sB : At → ℤ := fun a => if h : ∃ s > t₃ + w, F s a then h.choose else t₃
  obtain ⟨M, hM⟩ := (Set.finite_range sB).bddAbove
  obtain ⟨t₄, ht₄, hφ₄⟩ := hφ' (max M (t₃ + 1))

  have h12 : t₁ < t₂ := by omega
  have h34 : t₃ < t₄ := by omega
  set p := (t₂ - t₁).toNat with hp
  set e := (-(w : ℤ) - t₁).toNat with he
  set r := (t₃ - t₁).toNat with hr
  set N := (t₄ - t₁).toNat with hN
  have hpe : p < e := by omega
  have her : e + d.n < r := by omega
  have hrN : r < N := by omega
  have he' : t₁ + e + w = 0 := by omega
  have hloopL : frameAt (w := w) F (t₁ + p) = frameAt F t₁ := by
    rw [show t₁ + (p : ℤ) = t₂ by omega, hφ₂, hφ₁]
  have haccL : ∀ a, (frameAt (w := w) F t₁).past a → ∃ j < p, F (t₁ + j) a := by
    intro a ⟨s, hs, hf⟩
    have hrec := hT t₁ (by omega) a ⟨s, hs, hf⟩ t₂
    have hsA : sA a = hrec.choose := by simp only [sA, hrec, dite_true]
    have h1 := hrec.choose_spec
    have h2 := hm ⟨a, rfl⟩
    rw [hsA] at h2
    refine ⟨(hrec.choose - t₁).toNat, by omega, ?_⟩
    rw [show t₁ + ((hrec.choose - t₁).toNat : ℤ) = hrec.choose by omega]
    exact h1.2
  refine ⟨mkSt d F t₁ p e r 0, mkSt d F t₁ p e r N, ?_, ?_,
    reflTransGen_of_chain _ N (fun i _ => step_mkSt hF hDB hn hpe her he' hloopL haccL i)⟩
  · refine ⟨mk_ph_L0 F t₁ (by omega), ?_, ?_, mk_cur_none F t₁ (by omega), hF.2.2.1 _,
      fun j a => ⟨fun ha h => ?_, fun ha h => ?_⟩⟩
    · rw [mk_sv_L F t₁ (by omega), mk_fr, Nat.cast_zero, add_zero]
    · rw [mk_acc_L F t₁ (by omega)]
      funext a
      apply propext
      constructor
      · rintro ⟨j, hj, -⟩
        omega
      · intro h
        exact h.elim
    · rw [mk_fr] at h
      simp only [frameAt] at h
      have := hDB _ _ ((hF.1 _ _ ha).mp h)
      have := j.isLt
      omega
    · rw [mk_fr] at h
      exact hF.2.1 _ _ ha h
  · refine ⟨mk_ph_R1 F t₁ hpe.le her.le hrN.le, by rw [mk_mv]; exact hrN, ?_, ?_⟩
    · rw [mk_fr, mk_sv_R F t₁ (by omega), show t₁ + (N : ℤ) = t₄ by omega, hφ₄,
        show t₁ + (r : ℤ) = t₃ by omega, hφ₃]
    · rw [mk_sv_R F t₁ (by omega), mk_acc_R F t₁ (by omega)]
      intro a ⟨s, hs, hf⟩
      rw [show t₁ + (r : ℤ) = t₃ by omega] at hs
      have hrec := hT' (t₃ + w) (by omega) a ⟨s, hs, hf⟩ (t₃ + w)
      have hsB : sB a = hrec.choose := by simp only [sB, hrec, dite_true]
      have h1 := hrec.choose_spec
      have h2 := hM ⟨a, rfl⟩
      rw [hsB] at h2
      refine ⟨(hrec.choose - w - t₁).toNat, by omega, by omega, ?_⟩
      rw [show t₁ + ((hrec.choose - w - t₁).toNat : ℤ) + w = hrec.choose by omega]
      exact h1.2

end Forward

/-! ### From a walk to a good trace -/

section Backward

variable {d}

theorem trans_rk {s s' : St At w} (h : Trans d s s') :
    s'.ph.rk = s.ph.rk ∨ s'.ph.rk = s.ph.rk + 1 := by
  rcases h with ⟨h1, -, -, -, h2 | ⟨h2, -⟩⟩ | ⟨h1, ⟨h2, -⟩ | ⟨h2, -⟩⟩ |
    ⟨h1, i, -, ⟨h2, -⟩ | ⟨h2, -⟩⟩ | ⟨h1, -, h2 | ⟨h2, -⟩⟩ | ⟨h1, h2, -⟩ <;>
  simp [h1, h2, Phase.rk]

theorem trans_L0 {s s' : St At w} (h : Trans d s s') (hs : s.ph = .L0) :
    s'.cur = none ∧ s'.sv = s.sv ∧ s'.acc = s.acc ⊔ s.fr.win 0 ∧
      (s'.ph = .L0 ∨ (s'.ph = .L1 ∧ s'.fr = s.sv ∧ s.sv.past ≤ s'.acc)) := by
  rcases h with h | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h.2
  all_goals rw [hs] at h1; exact absurd h1 (by decide)

theorem trans_L1 {s s' : St At w} (h : Trans d s s') (hs : s.ph = .L1) :
    (s'.ph = .L1 ∧ s'.cur = none) ∨ (s'.ph = .D ∧ s'.cur = some 0) := by
  rcases h with ⟨h1, -⟩ | h | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hs] at h1; exact absurd h1 (by decide)
  · exact h.2
  all_goals rw [hs] at h1; exact absurd h1 (by decide)

theorem trans_D {s s' : St At w} (h : Trans d s s') (hs : s.ph = .D) :
    ∃ i, s.cur = some i ∧ ((s'.ph = .D ∧ i + 1 < d.n ∧ s'.cur = some (i + 1)) ∨
      (s'.ph = .R0 ∧ i + 1 = d.n ∧ s'.cur = none)) := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | h | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hs] at h1; exact absurd h1 (by decide)
  · rw [hs] at h1; exact absurd h1 (by decide)
  · exact h.2
  all_goals rw [hs] at h1; exact absurd h1 (by decide)

theorem trans_R0 {s s' : St At w} (h : Trans d s s') (hs : s.ph = .R0) :
    s'.cur = none ∧ (s'.ph = .R0 ∨ (s'.ph = .R1 ∧ s'.sv = s'.fr ∧ s'.acc = ⊥ ∧ ¬ s'.mv)) := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h | ⟨h1, -⟩
  · rw [hs] at h1; exact absurd h1 (by decide)
  · rw [hs] at h1; exact absurd h1 (by decide)
  · rw [hs] at h1; exact absurd h1 (by decide)
  · exact h.2
  · rw [hs] at h1; exact absurd h1 (by decide)

theorem trans_R1 {s s' : St At w} (h : Trans d s s') (hs : s.ph = .R1) :
    s'.ph = .R1 ∧ s'.cur = none ∧ s'.sv = s.sv ∧
      s'.acc = s.acc ⊔ s'.fr.win (Fin.last w) ∧ s'.mv := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | h
  all_goals first
    | exact h.2
    | (rw [hs] at h1; exact absurd h1 (by decide))

theorem Phase.rk_inj {a b : Phase} (h : a.rk = b.rk) : a = b := by
  cases a <;> cases b <;> simp_all [Phase.rk]

theorem Phase.rk_le (a : Phase) : a.rk ≤ 4 := by cases a <;> simp [Phase.rk]

section Chain

variable {N : ℕ} {f : ℕ → St At w} (h0 : Src d (f 0)) (hN : Tgt (f N))
  (hs : ∀ i < N, Step d (f i) (f (i + 1)))
include h0 hN hs

theorem rk_mono : ∀ {i j : ℕ}, i ≤ j → j ≤ N → (f i).ph.rk ≤ (f j).ph.rk := by
  intro i j hij hjN
  induction j, hij using Nat.le_induction with
  | base => exact le_refl _
  | succ j hij ih =>
    have := trans_rk (hs j (by omega)).2.2.2.2
    have := ih (by omega)
    omega

theorem exists_first (k : ℕ) (hk : k ≤ 4) :
    ∃ q ≤ N, (f q).ph.rk = k ∧ ∀ i < q, (f i).ph.rk < k := by
  classical
  have hex : ∃ i, i ≤ N ∧ k ≤ (f i).ph.rk := ⟨N, le_refl _, by rw [hN.1]; exact hk⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, fun i hi => ?_⟩
  · have h1 := (Nat.find_spec hex).2
    by_cases hq : Nat.find hex = 0
    · rw [hq] at h1 ⊢
      rw [h0.1] at h1 ⊢
      simp [Phase.rk] at h1 ⊢
      omega
    · have h2 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      have h3 := trans_rk (hs (Nat.find hex - 1) (by have := (Nat.find_spec hex).1; omega)).2.2.2.2
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h3
      push Not at h2
      have := h2 (by have := (Nat.find_spec hex).1; omega)
      omega
  · have h2 := Nat.find_min hex hi
    push Not at h2
    exact h2 (by have := (Nat.find_spec hex).1; omega)

theorem chain_struct : ∃ p e r : ℕ, 0 < p ∧ p < e ∧ e + d.n < r ∧ r < N ∧
    (f p).fr = (f 0).fr ∧ (∀ a, (f 0).fr.past a → ∃ j < p, (f j).fr.win 0 a) ∧
    (∀ i ≤ N, (f i).cur = if e ≤ i ∧ i < e + d.n then some (i - e) else none) ∧
    (f N).fr = (f r).fr ∧
    (∀ a, (f r).fr.fut a → ∃ j, r < j ∧ j ≤ N ∧ (f j).fr.win (Fin.last w) a) := by
  obtain ⟨q1, hq1N, hq1, hq1m⟩ := exists_first h0 hN hs 1 (by omega)
  obtain ⟨q2, hq2N, hq2, hq2m⟩ := exists_first h0 hN hs 2 (by omega)
  obtain ⟨q3, hq3N, hq3, hq3m⟩ := exists_first h0 hN hs 3 (by omega)
  obtain ⟨q4, hq4N, hq4, hq4m⟩ := exists_first h0 hN hs 4 (by omega)
  have mono := fun {i j : ℕ} (h : i ≤ j) (h' : j ≤ N) => rk_mono h0 hN hs h h'
  have h0rk : (f 0).ph.rk = 0 := by rw [h0.1]; rfl
  have hq1pos : 0 < q1 := by
    by_contra h
    have : q1 = 0 := by omega
    rw [this, h0rk] at hq1
    omega
  have h12 : q1 < q2 := by
    by_contra h
    have := mono (show q2 ≤ q1 by omega) hq1N
    omega
  have h23 : q2 < q3 := by
    by_contra h
    have := mono (show q3 ≤ q2 by omega) hq2N
    omega
  have h34 : q3 < q4 := by
    by_contra h
    have := mono (show q4 ≤ q3 by omega) hq3N
    omega
  -- phase of each index
  have rkL0 : ∀ i < q1, (f i).ph = .L0 := fun i hi =>
    Phase.rk_inj (by have := hq1m i hi; show (f i).ph.rk = 0; omega)
  have rkL1 : ∀ i, q1 ≤ i → i < q2 → (f i).ph = .L1 := fun i h h' =>
    Phase.rk_inj (by have := hq2m i h'; have := mono h (by omega); show (f i).ph.rk = 1; omega)
  have rkD : ∀ i, q2 ≤ i → i < q3 → (f i).ph = .D := fun i h h' =>
    Phase.rk_inj (by have := hq3m i h'; have := mono h (by omega); show (f i).ph.rk = 2; omega)
  have rkR0 : ∀ i, q3 ≤ i → i < q4 → (f i).ph = .R0 := fun i h h' =>
    Phase.rk_inj (by have := hq4m i h'; have := mono h (by omega); show (f i).ph.rk = 3; omega)
  have rkR1 : ∀ i, q4 ≤ i → i ≤ N → (f i).ph = .R1 := fun i h h' =>
    Phase.rk_inj (by have := (f i).ph.rk_le; have := mono h h'; show (f i).ph.rk = 4; omega)
  -- the left loop
  have left : ∀ i ≤ q1, (f i).sv = (f 0).fr ∧
      (f i).acc = (fun a => ∃ j < i, (f j).fr.win 0 a) ∧ (f i).cur = none := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨h0.2.1, ?_, h0.2.2.2.1⟩
      rw [h0.2.2.1]
      funext a
      apply propext
      constructor
      · intro h; exact h.elim
      · rintro ⟨j, hj, -⟩; omega
    | succ i ih =>
      obtain ⟨ihs, iha, -⟩ := ih (by omega)
      obtain ⟨hc, hsv, hacc, -⟩ := trans_L0 (hs i (by omega)).2.2.2.2 (rkL0 i (by omega))
      refine ⟨hsv.trans ihs, ?_, hc⟩
      rw [hacc, iha]
      funext a
      simp only [Pi.sup_apply, sup_Prop_eq]
      apply propext
      constructor
      · rintro (⟨j, hj, h⟩ | h)
        · exact ⟨j, by omega, h⟩
        · exact ⟨i, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
        · exact Or.inl ⟨j, hj, h⟩
        · exact Or.inr h
  have closure := trans_L0 (hs (q1 - 1) (by omega)).2.2.2.2 (rkL0 (q1 - 1) (by omega))
  rw [show q1 - 1 + 1 = q1 by omega] at closure
  obtain ⟨-, -, -, hcl⟩ := closure
  have hcl' : (f q1).fr = (f 0).fr ∧ (f 0).fr.past ≤ (f q1).acc := by
    rcases hcl with hcl | ⟨-, hfr, hle⟩
    · rw [rkL1 q1 le_rfl h12] at hcl; exact absurd hcl (by decide)
    · rw [(left (q1 - 1) (by omega)).1] at hfr hle
      exact ⟨hfr, hle⟩
  -- the cursor
  have curL1 : ∀ i, q1 ≤ i → i < q2 → (f i).cur = none := by
    intro i hi hi'
    induction i, hi using Nat.le_induction with
    | base => exact (left q1 le_rfl).2.2
    | succ i hi ih =>
      rcases trans_L1 (hs i (by omega)).2.2.2.2 (rkL1 i hi (by omega)) with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · rw [rkL1 (i + 1) (by omega) hi'] at h; exact absurd h (by decide)
  have curE : (f q2).cur = some 0 := by
    have := trans_L1 (hs (q2 - 1) (by omega)).2.2.2.2 (rkL1 (q2 - 1) (by omega) (by omega))
    rw [show q2 - 1 + 1 = q2 by omega] at this
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · rw [rkD q2 le_rfl h23] at h; exact absurd h (by decide)
    · exact h
  have curD : ∀ k, q2 + k < q3 → (f (q2 + k)).cur = some k := by
    intro k hk
    induction k with
    | zero => exact curE
    | succ k ih =>
      obtain ⟨i, hi, hn⟩ := trans_D (hs (q2 + k) (by omega)).2.2.2.2
        (rkD (q2 + k) (by omega) (by omega))
      rw [ih (by omega), Option.some.injEq] at hi
      subst hi
      rcases hn with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h
      · rw [show q2 + k + 1 = q2 + (k + 1) by omega, rkD _ (by omega) hk] at h
        exact absurd h (by decide)
  have hq3e : q3 = q2 + d.n ∧ (f q3).cur = none := by
    obtain ⟨i, hi, hn⟩ := trans_D (hs (q3 - 1) (by omega)).2.2.2.2
      (rkD (q3 - 1) (by omega) (by omega))
    rw [show q3 - 1 + 1 = q3 by omega] at hn
    rw [show q3 - 1 = q2 + (q3 - 1 - q2) by omega, curD _ (by omega), Option.some.injEq] at hi
    subst hi
    rcases hn with ⟨h, -⟩ | ⟨-, h, h'⟩
    · rw [rkR0 q3 le_rfl h34] at h; exact absurd h (by decide)
    · exact ⟨by omega, h'⟩
  have curR0 : ∀ i, q3 ≤ i → i < q4 → (f i).cur = none := by
    intro i hi hi'
    induction i, hi using Nat.le_induction with
    | base => exact hq3e.2
    | succ i hi ih => exact (trans_R0 (hs i (by omega)).2.2.2.2 (rkR0 i hi (by omega))).1
  have start := trans_R0 (hs (q4 - 1) (by omega)).2.2.2.2 (rkR0 (q4 - 1) (by omega) (by omega))
  rw [show q4 - 1 + 1 = q4 by omega] at start
  obtain ⟨hc4, hst⟩ := start
  have hst' : (f q4).sv = (f q4).fr ∧ (f q4).acc = ⊥ ∧ ¬ (f q4).mv := by
    rcases hst with h | ⟨-, h⟩
    · rw [rkR1 q4 le_rfl hq4N] at h; exact absurd h (by decide)
    · exact h
  have right : ∀ i, q4 ≤ i → i ≤ N → (f i).cur = none ∧ (f i).sv = (f q4).fr ∧
      (f i).acc = (fun a => ∃ j, q4 < j ∧ j ≤ i ∧ (f j).fr.win (Fin.last w) a) ∧
      ((f i).mv ↔ q4 < i) := by
    intro i hi hiN
    induction i, hi using Nat.le_induction with
    | base =>
      refine ⟨hc4, hst'.1, ?_, ⟨fun h => absurd h hst'.2.2, fun h => absurd h (lt_irrefl _)⟩⟩
      rw [hst'.2.1]
      funext a
      apply propext
      constructor
      · intro h; exact h.elim
      · rintro ⟨j, hj, hj', -⟩; omega
    | succ i hi ih =>
      obtain ⟨-, ihs, iha, -⟩ := ih (by omega)
      obtain ⟨-, hc, hsv, hacc, hmv⟩ :=
        trans_R1 (hs i (by omega)).2.2.2.2 (rkR1 i hi (by omega))
      refine ⟨hc, hsv.trans ihs, ?_, ⟨fun _ => by omega, fun _ => hmv⟩⟩
      rw [hacc, iha]
      funext a
      simp only [Pi.sup_apply, sup_Prop_eq]
      apply propext
      constructor
      · rintro (⟨j, hj, hj', h⟩ | h)
        · exact ⟨j, hj, by omega, h⟩
        · exact ⟨i + 1, by omega, le_rfl, h⟩
      · rintro ⟨j, hj, hj', h⟩
        rcases lt_or_eq_of_le hj' with hj' | rfl
        · exact Or.inl ⟨j, hj, by omega, h⟩
        · exact Or.inr h
  obtain ⟨-, hsvN, haccN, hmvN⟩ := right N hq4N le_rfl
  have hq4N' : q4 < N := hmvN.mp hN.2.1
  refine ⟨q1, q2, q4, hq1pos, h12, by omega, hq4N', hcl'.1, fun a ha => ?_, ?_,
    hN.2.2.1.trans hsvN, fun a ha => ?_⟩
  · have := hcl'.2 a ha
    rw [(left q1 le_rfl).2.1] at this
    exact this
  · intro i hi
    split_ifs with hc
    · have := curD (i - q2) (by omega)
      rwa [show q2 + (i - q2) = i by omega] at this
    · by_cases h1 : i < q1
      · exact (left i h1.le).2.2
      by_cases h2 : i < q2
      · exact curL1 i (by omega) h2
      by_cases h3 : i < q4
      · exact curR0 i (by omega) h3
      · exact (right i (by omega) hi).1
  · have := hN.2.2.2 a (by rw [hsvN]; exact ha)
    rw [haccN] at this
    exact this

end Chain

section Unroll

theorem emod_succ (i p : ℤ) (hp : 0 < p) :
    (i + 1) % p = if i % p + 1 < p then i % p + 1 else 0 := by
  have h := Int.emod_add_mul_ediv i p
  have h1 := Int.emod_nonneg i (show p ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos i hp
  have h3 : (i + 1) % p = (i % p + 1) % p := by
    conv_lhs => rw [← h]
    rw [show i % p + p * (i / p) + 1 = (i % p + 1) + p * (i / p) by ring,
      Int.add_mul_emod_self_left]
  rw [h3]
  split_ifs with hc
  · exact Int.emod_eq_of_lt (by omega) hc
  · rw [show i % p + 1 = p by omega, Int.emod_self]

variable {N : ℕ} {f : ℕ → St At w} {p e r : ℕ}

/-- The index of the state of the walk standing for an integer step: periodic
with period `p` on the left, with period `N - r` on the right. -/
def idx (N p r : ℕ) (i : ℤ) : ℕ :=
  if i < 0 then (i % p).toNat else if i < r then i.toNat else r + ((i - r) % (N - r : ℕ)).toNat

theorem idx_neg (hp : 0 < p) {i : ℤ} (hi : i < 0) : (idx N p r i : ℤ) = i % p ∧ idx N p r i < p := by
  simp only [idx, if_pos hi]
  have h1 := Int.emod_nonneg i (show (p : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos i (show (0 : ℤ) < p by omega)
  omega

theorem idx_mid {i : ℤ} (hi : 0 ≤ i) (hi' : i < r) : (idx N p r i : ℤ) = i := by
  simp only [idx, if_neg (show ¬ i < 0 by omega), if_pos hi']
  omega

theorem idx_right (hrN : r < N) {i : ℤ} (hi : r ≤ i) :
    (idx N p r i : ℤ) = r + (i - r) % (N - r : ℕ) ∧ r ≤ idx N p r i ∧ idx N p r i < N := by
  simp only [idx, if_neg (show ¬ i < 0 by omega), if_neg (show ¬ i < r by omega)]
  have h1 := Int.emod_nonneg (i - r) (show ((N - r : ℕ) : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (i - r) (show (0 : ℤ) < (N - r : ℕ) by omega)
  omega

theorem idx_lt (hp : 0 < p) (hpr : p < r) (hrN : r < N) (i : ℤ) : idx N p r i < N := by
  by_cases h1 : i < 0
  · have := (idx_neg (N := N) (r := r) hp h1).2; omega
  by_cases h2 : i < r
  · have := idx_mid (N := N) (p := p) (show 0 ≤ i by omega) h2; omega
  · exact (idx_right (p := p) hrN (by omega)).2.2

variable (hp : 0 < p) (hpr : p < r) (hrN : r < N)
  (hloopL : (f p).fr = (f 0).fr) (hloopR : (f N).fr = (f r).fr)
include hp hpr hrN hloopL hloopR

/-- The frame following the frame of an integer step is the frame of the next
integer step. -/
theorem g_succ (i : ℤ) : (f (idx N p r i + 1)).fr = (f (idx N p r (i + 1))).fr := by
  by_cases h1 : i + 1 < 0
  · obtain ⟨e1, l1⟩ := idx_neg (N := N) (r := r) hp (show i < 0 by omega)
    obtain ⟨e2, l2⟩ := idx_neg (N := N) (r := r) hp h1
    have h3 := emod_succ i p (by omega)
    split_ifs at h3 with hc
    · rw [show idx N p r (i + 1) = idx N p r i + 1 by omega]
    · rw [show idx N p r (i + 1) = 0 by omega, show idx N p r i + 1 = p by omega, hloopL]
  by_cases h2 : i + 1 = 0
  · have hi : i = -1 := by omega
    obtain ⟨e1, l1⟩ := idx_neg (N := N) (r := r) hp (show i < 0 by omega)
    have h3 := emod_succ i p (by omega)
    rw [show i + 1 = 0 by omega, Int.zero_emod] at h3
    have h0 : idx N p r (i + 1) = 0 := by
      have := idx_mid (N := N) (p := p) (r := r) (show (0 : ℤ) ≤ i + 1 by omega) (by omega)
      omega
    split_ifs at h3 with hc
    · omega
    · rw [h0, show idx N p r i + 1 = p by omega, hloopL]
  by_cases h3 : i + 1 < r
  · have e1 := idx_mid (N := N) (p := p) (r := r) (show 0 ≤ i by omega) (by omega)
    have e2 := idx_mid (N := N) (p := p) (r := r) (show 0 ≤ i + 1 by omega) h3
    rw [show idx N p r (i + 1) = idx N p r i + 1 by omega]
  by_cases h4 : i + 1 = r
  · have e1 := idx_mid (N := N) (p := p) (r := r) (show 0 ≤ i by omega) (by omega)
    obtain ⟨e2, -, -⟩ := idx_right (p := p) hrN (show (r : ℤ) ≤ i + 1 by omega)
    rw [show i + 1 - r = 0 by omega, Int.zero_emod] at e2
    rw [show idx N p r (i + 1) = idx N p r i + 1 by omega]
  · obtain ⟨e1, l1, u1⟩ := idx_right (p := p) hrN (show (r : ℤ) ≤ i by omega)
    obtain ⟨e2, l2, u2⟩ := idx_right (p := p) hrN (show (r : ℤ) ≤ i + 1 by omega)
    have h5 := emod_succ (i - r) (N - r : ℕ) (by omega)
    rw [show i - r + 1 = i + 1 - r by ring] at h5
    split_ifs at h5 with hc
    · rw [show idx N p r (i + 1) = idx N p r i + 1 by omega]
    · rw [show idx N p r (i + 1) = r by omega, show idx N p r i + 1 = N by omega, hloopR]

variable (hs : ∀ i < N, Step d (f i) (f (i + 1)))
include hs

theorem shift_g (i : ℤ) : Shift (f (idx N p r i)).fr (f (idx N p r (i + 1))).fr := by
  rw [← g_succ hp hpr hrN hloopL hloopR]
  exact (hs _ (idx_lt hp hpr hrN i)).1

theorem win_shift : ∀ (j : ℕ) (hj : j < w + 1) (i : ℤ),
    (f (idx N p r i)).fr.win ⟨j, hj⟩ = (f (idx N p r (i + j))).fr.win 0
  | 0, _, i => by simp
  | j + 1, hj, i => by
    have h := (shift_g hp hpr hrN hloopL hloopR hs i).1 ⟨j, by omega⟩
    have h' : (f (idx N p r i)).fr.win ⟨j + 1, hj⟩ = (f (idx N p r (i + 1))).fr.win ⟨j, by omega⟩ :=
      h.symm
    rw [h', win_shift j (by omega) (i + 1),
      show i + 1 + (j : ℤ) = i + ((j + 1 : ℕ) : ℤ) by push_cast; ring]

theorem past_g (haccL : ∀ a, (f 0).fr.past a → ∃ j < p, (f j).fr.win 0 a) (i : ℤ) :
    (f (idx N p r i)).fr.past = fun a => ∃ t < i, (f (idx N p r t)).fr.win 0 a := by
  have hsh : ∀ j < N, (f (j + 1)).fr.past = (f j).fr.past ⊔ (f j).fr.win 0 :=
    fun j hj => (hs j hj).1.2.1
  have mono : ∀ j k, j ≤ k → k ≤ p → (f j).fr.past ≤ (f k).fr.past := by
    intro j k hjk hkp
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [hsh k (by omega)]
      exact le_sup_of_le_left (ih (by omega))
  have hP : ∀ j ≤ p, (f j).fr.past = (f 0).fr.past := fun j hj =>
    le_antisymm (by have := mono j p hj le_rfl; rwa [hloopL] at this) (mono 0 j (by omega) hj)
  have hW : ∀ j < p, (f j).fr.win 0 ≤ (f 0).fr.past := by
    intro j hj
    rw [← hP (j + 1) (by omega), hsh j (by omega)]
    exact le_sup_right
  have base : ∀ i ≤ (p : ℤ), (f (idx N p r i)).fr.past = (f 0).fr.past ∧
      ∀ a, ((∃ t < i, (f (idx N p r t)).fr.win 0 a) ↔ (f 0).fr.past a) := by
    have hidx : ∀ t < (p : ℤ), idx N p r t < p := by
      intro t ht
      by_cases ht0 : t < 0
      · exact (idx_neg hp ht0).2
      · have := idx_mid (N := N) (p := p) (r := r) (show 0 ≤ t by omega) (by omega); omega
    intro i hi
    refine ⟨?_, fun a => ⟨fun ⟨t, ht, h⟩ => hW _ (hidx t (by omega)) a h, fun ha => ?_⟩⟩
    · by_cases hi' : i < p
      · exact hP _ (hidx i hi').le
      · have := idx_mid (N := N) (p := p) (r := r) (show 0 ≤ i by omega) (by omega)
        exact hP _ (by omega)
    · obtain ⟨j, hj, h⟩ := haccL a ha
      have h1 : -i ≤ (i.natAbs : ℤ) := by omega
      have h2 : (i.natAbs : ℤ) ≤ p * i.natAbs := by
        have : (1 : ℤ) ≤ p := by omega
        nlinarith [Int.natCast_nonneg i.natAbs]
      refine ⟨(j : ℤ) + p * (-(i.natAbs + 1 : ℤ)), by nlinarith, ?_⟩
      have hneg : (j : ℤ) + p * (-(i.natAbs + 1 : ℤ)) < 0 := by nlinarith
      obtain ⟨e1, -⟩ := idx_neg (N := N) (r := r) hp hneg
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at e1
      rw [show idx N p r _ = j by omega]
      exact h
  have step : ∀ k : ℕ, (f (idx N p r (p + k))).fr.past =
      fun a => ∃ t < (p : ℤ) + k, (f (idx N p r t)).fr.win 0 a := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [(base p le_rfl).1]
      funext a
      exact propext ((base p le_rfl).2 a).symm
    | succ k ih =>
      rw [show (p : ℤ) + ((k + 1 : ℕ) : ℤ) = (p + k) + 1 by push_cast; ring,
        ← g_succ hp hpr hrN hloopL hloopR, hsh _ (idx_lt hp hpr hrN _), ih]
      funext a
      simp only [Pi.sup_apply, sup_Prop_eq]
      apply propext
      constructor
      · rintro (⟨t, ht, h⟩ | h)
        · exact ⟨t, by omega, h⟩
        · exact ⟨p + k, by omega, h⟩
      · rintro ⟨t, ht, h⟩
        rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp ht) with ht | rfl
        · exact Or.inl ⟨t, ht, h⟩
        · exact Or.inr h
  by_cases hi : i ≤ p
  · rw [(base i hi).1]
    funext a
    exact propext ((base i hi).2 a).symm
  · have := step (i - p).toNat
    rwa [show (p : ℤ) + ((i - p).toNat : ℤ) = i by omega] at this

theorem fut_g (haccR : ∀ a, (f r).fr.fut a → ∃ j, r < j ∧ j ≤ N ∧ (f j).fr.win (Fin.last w) a)
    (i : ℤ) :
    (f (idx N p r i)).fr.fut = fun a => ∃ t, i < t ∧ (f (idx N p r t)).fr.win (Fin.last w) a := by
  have hsh : ∀ j < N, (f j).fr.fut = (f (j + 1)).fr.win (Fin.last w) ⊔ (f (j + 1)).fr.fut :=
    fun j hj => (hs j hj).1.2.2
  have anti : ∀ j k, j ≤ k → k ≤ N → (f k).fr.fut ≤ (f j).fr.fut := by
    intro j k hjk hkN
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine le_trans ?_ (ih (by omega))
      rw [hsh k (by omega)]
      exact le_sup_right
  have hQ : ∀ j, r ≤ j → j ≤ N → (f j).fr.fut = (f r).fr.fut := fun j hj hjN =>
    le_antisymm (anti r j hj hjN) (by have := anti j N hjN le_rfl; rwa [hloopR] at this)
  have hW : ∀ j, r < j → j ≤ N → (f j).fr.win (Fin.last w) ≤ (f r).fr.fut := by
    intro j hj hjN
    rw [← hQ (j - 1) (by omega) (by omega), hsh (j - 1) (by omega),
      show j - 1 + 1 = j by omega]
    exact le_sup_left
  have base : ∀ i, (r : ℤ) ≤ i → (f (idx N p r i)).fr.fut = (f r).fr.fut ∧
      ∀ a, ((∃ t, i < t ∧ (f (idx N p r t)).fr.win (Fin.last w) a) ↔ (f r).fr.fut a) := by
    intro i hi
    obtain ⟨-, l1, u1⟩ := idx_right (p := p) hrN hi
    refine ⟨hQ _ l1 u1.le, fun a => ⟨fun ⟨t, ht, h⟩ => ?_, fun ha => ?_⟩⟩
    · obtain ⟨-, l2, u2⟩ := idx_right (p := p) hrN (show (r : ℤ) ≤ t by omega)
      rcases lt_or_eq_of_le l2 with l2 | l2
      · exact hW _ l2 u2.le a h
      · rw [← l2, ← hloopR] at h
        exact hW N hrN le_rfl a h
    · obtain ⟨j, hj, hjN, h⟩ := haccR a ha
      have h1 : -i ≤ (i.natAbs : ℤ) := by omega
      have h1' : i ≤ (i.natAbs : ℤ) := by omega
      have h2 : (i.natAbs : ℤ) ≤ ((N - r : ℕ) : ℤ) * i.natAbs := by
        have : (1 : ℤ) ≤ ((N - r : ℕ) : ℤ) := by omega
        nlinarith [Int.natCast_nonneg i.natAbs]
      have hpos : (1 : ℤ) ≤ ((N - r : ℕ) : ℤ) := by omega
      refine ⟨(j : ℤ) + ((N - r : ℕ) : ℤ) * (i.natAbs + 1 : ℤ), by nlinarith, ?_⟩
      obtain ⟨e2, -, -⟩ := idx_right (p := p) hrN
        (show (r : ℤ) ≤ (j : ℤ) + ((N - r : ℕ) : ℤ) * (i.natAbs + 1 : ℤ) by nlinarith)
      rw [show (j : ℤ) + ((N - r : ℕ) : ℤ) * (i.natAbs + 1 : ℤ) - r =
        ((j : ℤ) - r) + ((N - r : ℕ) : ℤ) * (i.natAbs + 1 : ℤ) by ring,
        Int.add_mul_emod_self_left] at e2
      rcases lt_or_eq_of_le hjN with hjN | hjN
      · rw [Int.emod_eq_of_lt (by omega) (by omega)] at e2
        rw [show idx N p r _ = j by omega]
        exact h
      · rw [hjN] at e2 h ⊢
        rw [show ((N : ℤ) - r) = ((N - r : ℕ) : ℤ) by omega, Int.emod_self] at e2
        rw [show idx N p r _ = r by omega, ← hloopR]
        exact h
  have step : ∀ k : ℕ, (f (idx N p r (r - k))).fr.fut =
      fun a => ∃ t, (r : ℤ) - k < t ∧ (f (idx N p r t)).fr.win (Fin.last w) a := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      rw [(base r le_rfl).1]
      funext a
      exact propext ((base r le_rfl).2 a).symm
    | succ k ih =>
      have e := (shift_g hp hpr hrN hloopL hloopR hs ((r : ℤ) - (k + 1 : ℕ))).2.2
      rw [show (r : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 = r - k by push_cast; ring, ih] at e
      rw [e]
      funext a
      simp only [Pi.sup_apply, sup_Prop_eq]
      apply propext
      constructor
      · rintro (h | ⟨t, ht, h⟩)
        · exact ⟨r - k, by push_cast; omega, h⟩
        · exact ⟨t, by push_cast at ht ⊢; omega, h⟩
      · rintro ⟨t, ht, h⟩
        push_cast at ht
        rcases lt_or_eq_of_le (show (r : ℤ) - k ≤ t by omega) with ht' | ht'
        · exact Or.inr ⟨t, ht', h⟩
        · rw [← ht'] at h
          exact Or.inl h
  by_cases hi : (r : ℤ) ≤ i
  · rw [(base i hi).1]
    funext a
    exact propext ((base i hi).2 a).symm
  · have := step (r - i).toNat
    rwa [show (r : ℤ) - ((r - i).toNat : ℤ) = i by omega] at this

end Unroll

/-- **An accepting walk gives a good trace.** -/
theorem good_of_walk (hDB : ∀ t a, d.DB t a → 0 ≤ t ∧ t < d.n) (hℓ : d.ℓ < d.n)
    {s s' : St At w} (hsrc : Src d s) (htgt : Tgt s')
    (hr : Relation.ReflTransGen (Step d) s s') : ∃ F, Good d F := by
  obtain ⟨N, f, hf0, hfN, hs⟩ := chain_of_reflTransGen hr
  subst hf0 hfN
  obtain ⟨p, e, r, hp, hpe, her, hrN, hloopL, haccL, hcur, hloopR, haccR⟩ :=
    chain_struct hsrc htgt hs
  have hpr : p < r := by omega
  have hlt := idx_lt (N := N) hp hpr hrN
  have hcur0 : (f 0).cur = none := by
    rw [hcur 0 (by omega), if_neg (by omega)]
  have hloc : ∀ i : ℤ, Enter d (f (idx N p r i)).fr (f (idx N p r i)).cur ∧
      d.Check (f (idx N p r i)).fr ∧ GoalOK d (f (idx N p r i)).fr (f (idx N p r i)).cur := by
    intro i
    by_cases h0 : idx N p r i = 0
    · rw [h0, hcur0]
      refine ⟨⟨fun a ha => ?_, fun a ha h => (hsrc.2.2.2.2.2 _ a).2 ha h⟩, hsrc.2.2.2.2.1,
        fun hc => absurd hc (by simp)⟩
      simp only [DBat, iff_false]
      exact (hsrc.2.2.2.2.2 _ a).1 ha
    · have h := hs (idx N p r i - 1) (by have := hlt i; omega)
      rw [show idx N p r i - 1 + 1 = idx N p r i by omega] at h
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hcurZ : ∀ i : ℤ, (f (idx N p r i)).cur =
      if e ≤ i ∧ i < e + d.n then some (i - e).toNat else none := by
    intro i
    by_cases h1 : i < 0
    · obtain ⟨-, l⟩ := idx_neg (N := N) (r := r) hp h1
      rw [hcur _ (hlt i).le, if_neg (by omega), if_neg (by omega)]
    by_cases h2 : i < r
    · have e1 := idx_mid (N := N) (p := p) (r := r) (show 0 ≤ i by omega) h2
      rw [hcur _ (hlt i).le]
      by_cases hc : e ≤ i ∧ i < e + d.n
      · rw [if_pos (by omega), if_pos hc]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hc]
    · obtain ⟨-, l, u⟩ := idx_right (p := p) hrN (show (r : ℤ) ≤ i by omega)
      rw [hcur _ u.le, if_neg (by omega), if_neg (by omega)]
  have hwin0 : ∀ i : ℤ, (f (idx N p r i)).fr.win (Fin.last w) =
      (f (idx N p r (i + w))).fr.win 0 := fun i =>
    win_shift hp hpr hrN hloopL hloopR hs w (by omega) i
  let F : ℤ → At → Prop := fun t => (f (idx N p r (t + e + w))).fr.win 0
  have hF : ∀ t, F t = (f (idx N p r (t + e))).fr.win (Fin.last w) := by
    intro t
    rw [hwin0]
  have hframe : ∀ t, frameAt F t = (f (idx N p r (t + e + w))).fr := by
    intro t
    refine Frame.ext ?_ ?_ ?_
    · funext j a
      have := win_shift hp hpr hrN hloopL hloopR hs j.val j.isLt (t + e + w)
      simp only [frameAt, F]
      rw [show (⟨j.val, j.isLt⟩ : Fin (w + 1)) = j from rfl] at this
      rw [this, show t + (j : ℤ) + e + w = t + e + w + j by ring]
    · funext a
      rw [fut_g hp hpr hrN hloopL hloopR hs haccR]
      simp only [frameAt, hF]
      apply propext
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨u + e, by omega, h⟩
      · rintro ⟨u, hu, h⟩
        exact ⟨u - e, by omega, by rw [show u - e + e = u by ring]; exact h⟩
    · funext a
      rw [past_g hp hpr hrN hloopL hloopR hs haccL]
      simp only [frameAt, F]
      apply propext
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨u + e + w, by omega, h⟩
      · rintro ⟨u, hu, h⟩
        exact ⟨u - e - w, by omega, by rw [show u - e - w + e + w = u by ring]; exact h⟩
  refine ⟨F, fun t a ha => ?_, fun t a ha h => ?_, fun t => ?_, ?_⟩
  · rw [hF, (hloc _).1.1 a ha, hcurZ]
    by_cases hc : e ≤ t + e ∧ t + e < e + d.n
    · rw [if_pos hc]
      simp only [DBat]
      rw [show ((t + e - e).toNat : ℤ) = t by omega]
    · rw [if_neg hc]
      simp only [DBat, false_iff]
      intro hd
      have := hDB _ _ hd
      omega
  · rw [hF] at h
    exact (hloc _).1.2 a ha h
  · rw [hframe]
    exact (hloc _).2.1
  · rw [hF]
    refine (hloc _).2.2 ?_
    rw [hcurZ, if_pos (by omega)]
    congr 1
    omega

/-- **The walk characterizes good traces.** -/
theorem good_iff_walk [Finite At] (hDB : ∀ t a, d.DB t a → 0 ≤ t ∧ t < d.n)
    (hℓ : d.ℓ < d.n) :
    (∃ F, Good d F) ↔ ∃ s s', Src d s ∧ Tgt s' ∧ Relation.ReflTransGen (Step d) s s' :=
  ⟨fun ⟨_, hF⟩ => exists_walk hDB (by omega) hF,
    fun ⟨_, _, hs, ht, hr⟩ => good_of_walk hDB hℓ hs ht hr⟩

end Backward

end Walk
