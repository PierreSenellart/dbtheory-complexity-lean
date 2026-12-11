import Proof.HTA

/-!
# Hardness: a bad path makes the machine accept

Along a run of the output automaton, the bit of a slot is whether its two
clocks agree. The guards of the main sweeps read the bits faithfully, so the
run follows a computation of the machine; reaching the accepting control,
where the two gadget transitions live, means the machine accepts.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxRecDepth 100000

variable {A : Type} [Language.turing.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical

/-! ### Valuations -/

/-- Non-negative valuations. -/
def NN (V : Valuation) : Prop := ∀ c v, V c = some v → 0 ≤ v

theorem nn_empty : NN Valuation.empty := fun _ _ h => by simp [Valuation.empty] at h

theorem nn_step {V : Valuation} (hN : NN V) {δ : ℚ} (hδ : 0 < δ) (Z : Finset ℕ) :
    NN (Valuation.reset Z (V.add δ)) := by
  intro c v hv
  simp only [Valuation.reset, Valuation.add] at hv
  split_ifs at hv
  · cases hv; exact le_rfl
  · obtain ⟨v', h1, rfl⟩ := Option.map_eq_some_iff.mp hv
    have := hN c v' h1; linarith

theorem bit_keep {V : Valuation} {δ : ℚ} {Z : Finset ℕ} {zn wn : ℕ} (hz : zn ∉ Z) (hw : wn ∉ Z) :
    (Valuation.reset Z (V.add δ) zn = Valuation.reset Z (V.add δ) wn) ↔ V zn = V wn := by
  simp only [Valuation.reset, Valuation.add, if_neg hz, if_neg hw]
  exact (Option.map_injective (add_left_injective δ)).eq_iff

theorem bit_set {V : Valuation} (hN : NN V) {δ : ℚ} (hδ : 0 < δ) {Z : Finset ℕ} {zn wn : ℕ}
    (hw : wn ∈ Z) :
    (Valuation.reset Z (V.add δ) zn = Valuation.reset Z (V.add δ) wn) ↔ zn ∈ Z := by
  simp only [Valuation.reset, Valuation.add, if_pos hw]
  by_cases hz : zn ∈ Z
  · simp [hz]
  · simp only [hz, if_false, iff_false]
    intro h
    obtain ⟨v', h1, h2⟩ := Option.map_eq_some_iff.mp h
    have := hN _ _ h1; linarith

theorem bit_read {V : Valuation} {δ : ℚ} {zn wn : ℕ} {v : ℚ} (hw : V.add δ wn = some 1)
    (hz : V.add δ zn = some v) : V zn = V wn ↔ v = 1 := by
  simp only [Valuation.add] at hw hz
  obtain ⟨w1, h1, e1⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨z1, h2, e2⟩ := Option.map_eq_some_iff.mp hz
  rw [h1, h2]
  constructor
  · intro e; cases e; linarith
  · intro e; congr 1; linarith

/-! ### Bits of slots -/

/-- The bit of a slot. -/
def bitV (V : Valuation) (p a : A) (hp : TMPosn p) : Prop :=
  V (pos (hO A) (eZ p a hp)) = V (pos (hO A) (eW p a hp))

/-- The resets of the clocks of a slot. -/
abbrev RW (k : TK) (x : Fin 5 → A) (p a : A) : Prop :=
  ResetR k x (.idx .w) (tup p a (amin A) (amin A) (amin A))
abbrev RZ (k : TK) (x : Fin 5 → A) (p a : A) : Prop :=
  ResetR k x (.idx .z) (tup p a (amin A) (amin A) (amin A))

theorem rz_rw {k : TK} {x : Fin 5 → A} {p a : A} (h : RZ k x p a) : RW k x p a := by
  cases k <;> simp only [RZ, RW, ResetR] at h ⊢ <;> try tauto
  all_goals (obtain ⟨h1, -, h2⟩ := h; cases h2 <;> simp_all)

theorem bit_after (t : OU A) (k : TK) (hk : t.1.1 = .tr k) {V : Valuation} (hN : NN V)
    {δ : ℚ} (hδ : 0 < δ) (p a : A) (hp : TMPosn p) :
    bitV (Valuation.reset (trE (hO A) t).resets (V.add δ)) p a hp ↔
      if RW k t.1.2 p a then RZ k t.1.2 p a else bitV V p a hp := by
  have ew := reset_iff t k hk (eW p a hp)
  have ez := reset_iff t k hk (eZ p a hp)
  rw [eW_1, eW_2] at ew
  rw [eZ_1, eZ_2] at ez
  rw [bitV]
  split_ifs with hw
  · rw [bit_set hN hδ (ew.mpr hw)]; exact ez
  · have h1 : (pos (hO A) (eZ p a hp)).val ∉ (trE (hO A) t).resets :=
      fun h => hw (rz_rw (ez.mp h))
    have h2 : (pos (hO A) (eW p a hp)).val ∉ (trE (hO A) t).resets := fun h => hw (ew.mp h)
    rw [bit_keep h1 h2]; rfl

theorem bit_guard (t : OU A) (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true)
    {V : Valuation} {δ : ℚ} (p a : A) (hp : TMPosn p) (hs : SlotOf k t.1.2 p a)
    (hg : ClockCond.Sat (V.add δ) (trE (hO A) t).guard) : bitV V p a hp ↔ bit1 k = true := by
  obtain ⟨h1, v, h2, h3⟩ := (guard_sat_tm t k hk htm _ p a hp hs).mp hg
  rw [bitV, bit_read h1 h2]
  by_cases hb : bit1 k = true
  · rw [if_pos hb] at h3; simp [h3, hb]
  · rw [if_neg hb] at h3
    constructor
    · intro e; rw [e] at h3; exact absurd h3 (lt_irrefl _)
    · intro e; exact absurd e hb

/-! ### Slots -/

theorem clockT_tup (p a p' a' : A) :
    ClockT p a (tup p' a' (amin A) (amin A) (amin A)) ↔ p' = p ∧ a' = a := by
  simp [ClockT, tail2_tup]

theorem next_lt {p a p' a' p'' a'' : A} (h : NextSlot p a p' a') (hp'' : TMPosn p'') :
    SlLt p'' a'' p' a' ↔ SlLt p'' a'' p a ∨ (p'' = p ∧ a'' = a) := by
  constructor
  · intro hl
    rcases slLt_total p'' a'' p a with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd ⟨h1, hl⟩ (h.2.2.2 p'' a'' hp'')
  · rintro (h1 | ⟨rfl, rfl⟩)
    · exact slLt_trans h1 h.2.2.1
    · exact h.2.2.1

theorem not_lt_first {p a p' a' : A} (h : FirstSlot p a) (hp' : TMPosn p') : ¬ SlLt p' a' p a :=
  h.2 p' a' hp'

theorem lt_last {p a p' a' : A} (h : LastSlot p a) (hp' : TMPosn p') :
    SlLt p' a' p a ∨ (p' = p ∧ a' = a) := by
  rcases slLt_total p' a' p a with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 (h.2 p' a' hp')

/-! ### Configurations -/

/-- The tape after writing `b` at `h`. -/
def upd (c : Config A) (h b : A) (p : A) : A := if p = h then b else c.tape p

/-- Reachable configurations. -/
def Reach (c : Config A) : Prop :=
  ∃ c₀, (tmData A).IsInit c₀ ∧ Relation.ReflTransGen (tmData A).Step c₀ c

/-- The initial tape. -/
noncomputable def tape0 (hw : MWF A) (p : A) : A :=
  if h : ∃ b, TMInp p b then Classical.choose h else Classical.choose hw.2.2.2.1

theorem itape_tape0 (hw : MWF A) (p : A) : ITape p (tape0 hw p) := by
  unfold tape0
  split_ifs with h
  · exact Or.inl (Classical.choose_spec h)
  · exact Or.inr ⟨fun b hb => h ⟨b, hb⟩, Classical.choose_spec hw.2.2.2.1⟩

theorem itape_iff (hw : MWF A) (p a : A) : ITape p a ↔ tape0 hw p = a := by
  constructor
  · intro ha
    have hb := itape_tape0 hw p
    rcases ha with ha | ⟨hna, ha⟩ <;> rcases hb with hb | ⟨hnb, hb⟩
    · exact hw.2.2.1 p _ _ hb ha
    · exact absurd ha (hnb _)
    · exact absurd hb (hna _)
    · exact hw.2.2.2.2 _ _ hb ha
  · rintro rfl; exact itape_tape0 hw p

theorem reach_init (hw : MWF A) {q h : A} (hq : TMStart q) (hh : MinPos TMLe TMPosn h) :
    Reach (⟨q, h, tape0 hw⟩ : Config A) :=
  ⟨⟨q, h, tape0 hw⟩, ⟨hq, hh, itape_tape0 hw⟩, Relation.ReflTransGen.refl⟩

theorem newbit_upd (k : TK) (x : Fin 5 → A) (c : Config A) (p a : A)
    (hr : bit1 k = true ↔ c.tape p = a) : NewBit k x p a ↔ upd c (x 2) (x 1) p = a := by
  unfold NewBit upd
  by_cases hb : bit1 k = true
  · rw [if_pos hb]
    have := hr.mp hb
    by_cases hp : p = x 2
    · simp [hp, eq_comm]
    · simp [hp, this]
  · rw [if_neg hb]
    have : c.tape p ≠ a := fun e => hb (hr.mpr e)
    by_cases hp : p = x 2
    · simp [hp, eq_comm]
    · simp [hp, this]

theorem last_step {c : Config A} (hc : Reach c) {τ h b q h' : A} (hsrc : TMSrc τ c.state)
    (hhead : c.head = h) (hwr : TMWrite τ b) (hread : TMRead τ (c.tape h)) (htr : TMTr τ)
    (hdst : TMDst τ q) (hmove : Move τ h h') :
    Reach (⟨q, h', fun p => upd c h b p⟩ : Config A) := by
  obtain ⟨c₀, hi, hr⟩ := hc
  refine ⟨c₀, hi, hr.tail ⟨τ, htr, hsrc, ?_, hdst, ?_, ?_, ?_⟩⟩
  · rw [hhead]; exact hread
  · show TMWrite τ (upd c h b c.head); rw [hhead]; simp [upd, hwr]
  · intro p hp; show upd c h b p = c.tape p; rw [← hhead]; simp [upd, hp]
  · rw [hhead]; exact hmove

/-! ### The invariant -/

/-- The invariant attached to a control. -/
def InvT : HT → (Fin 5 → A) → Valuation → Prop
  | .idx .ci, x, V => MWF A ∧
      ∀ p a (hp : TMPosn p), bitV V p a hp ↔ (SlLt p a (x 0) (x 1) → ITape p a)
  | .idx .cr, x, V => MWF A ∧ ∃ c : Config A, Reach c ∧ TMSrc (x 0) c.state ∧ c.head = x 2 ∧
      TMWrite (x 0) (x 1) ∧
      (∀ p a (hp : TMPosn p), bitV V p a hp ↔
        if SlLt p a (x 3) (x 4) then upd c (x 2) (x 1) p = a else c.tape p = a) ∧
      (SlLt (x 2) (c.tape (x 2)) (x 3) (x 4) → TMRead (x 0) (c.tape (x 2)))
  | .idx .acc, _, _ => (tmData A).AcceptsSpace
  | _, _, _ => True

/-- The head symbol is read correctly at the end of a sweep. -/
theorem read_last {x : Fin 5 → A} {V : Valuation} {c : Config A}
    (hpos : TMPosn (x 2)) (hh : c.head = x 2)
    (hbits : ∀ p a (hp : TMPosn p), bitV V p a hp ↔
        if SlLt p a (x 3) (x 4) then upd c (x 2) (x 1) p = a else c.tape p = a)
    (hrd : SlLt (x 2) (c.tape (x 2)) (x 3) (x 4) → TMRead (x 0) (c.tape (x 2)))
    (hl : LastSlot (x 3) (x 4)) (b : Bool) (hb : bitV V (x 3) (x 4) hl.1 ↔ b = true)
    (hra : b = true → ReadAtLast (x 0) (x 2)) : TMRead (x 0) (c.tape (x 2)) := by
  rcases lt_last hl hpos (a' := c.tape (x 2)) with h1 | ⟨h1, h2⟩
  · exact hrd h1
  · have e : bitV V (x 3) (x 4) hl.1 :=
      (hbits _ _ hl.1).mpr (by rw [if_neg (slLt_irrefl _ _), ← h1]; exact h2)
    have := hra (hb.mp e) (x 3) (x 4) hl h1.symm
    rw [h2]; exact this

/-! ### Resets per kind -/

theorem rw_t0 (x : Fin 5 → A) (p a : A) (hp : TMPosn p) : RW .t0 x p a ∧ RZ .t0 x p a := by
  simp [RW, RZ, ResetR, hp, tail2_tup]

theorem rw_ti (x : Fin 5 → A) (p a : A) : (RW .ti x p a ↔ p = x 0 ∧ a = x 1) ∧
    (RZ .ti x p a ↔ (p = x 0 ∧ a = x 1) ∧ ITape (x 0) (x 1)) := by
  simp [RW, RZ, ResetR, clockT_tup]

theorem rw_til (x : Fin 5 → A) (p a : A) : (RW .til x p a ↔ LastSlot p a) ∧
    (RZ .til x p a ↔ LastSlot p a ∧ ITape p a) := by
  simp [RW, RZ, ResetR, tail2_tup]

theorem rw_tm (k : TK) (hk : isTM k = true) (x : Fin 5 → A) (p a : A) :
    (RW k x p a ↔ SlotOf k x p a) ∧ (RZ k x p a ↔ SlotOf k x p a ∧ NewBit k x p a) := by
  cases k <;> simp [isTM] at hk <;> simp [RW, RZ, ResetR, tail2_tup]

theorem rw_g1 (x : Fin 5 → A) (p a : A) : ¬ RW .g1 x p a := by
  simp [RW, ResetR]

theorem rw_g2 (x : Fin 5 → A) (p a : A) : ¬ RZ .g2 x p a := by
  simp [RZ, ResetR]

/-! ### One step preserves the invariant -/

section Step

variable (t : OU A) {V : Valuation} (hN : NN V) {δ : ℚ} (hδ : 0 < δ) {U U' : HT}
  {y y' : Fin 5 → A}

include hN hδ

theorem step_t0 (hk : t.1.1 = .tr .t0) (hd : DstR .t0 t.1.2 U' y') :
    InvT U' y' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨rfl, hf, -⟩ := hd
  simp only [InvT]
  refine ⟨(tdom_of t _ hk).1, fun p a hp => ?_⟩
  rw [bit_after t _ hk hN hδ p a hp, if_pos (rw_t0 _ p a hp).1]
  simp only [(rw_t0 _ p a hp).2, true_iff]
  intro h; exact absurd h (not_lt_first hf hp)

theorem step_ti (hk : t.1.1 = .tr .ti) (hs : SrcR .ti t.1.2 U y) (hd : DstR .ti t.1.2 U' y')
    (hI : InvT U y V) :
    InvT U' y' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨rfl, hy⟩ := hs
  obtain ⟨rfl, hn, -⟩ := hd
  simp only [InvT] at hI ⊢
  obtain ⟨hw, hb⟩ := hI
  rw [clockT_iff] at hy
  refine ⟨hw, fun p a hp => ?_⟩
  rw [bit_after t _ hk hN hδ p a hp, next_lt hn hp]
  by_cases e : p = t.1.2 0 ∧ a = t.1.2 1
  · rw [if_pos ((rw_ti _ p a).1.mpr e), (rw_ti _ p a).2]
    obtain ⟨rfl, rfl⟩ := e
    simp
  · rw [if_neg (fun h => e ((rw_ti _ p a).1.mp h)), hb p a hp, hy]
    simp [e]

theorem step_til (hk : t.1.1 = .tr .til) (hs : SrcR .til t.1.2 U y)
    (hd : DstR .til t.1.2 U' y') (hI : InvT U y V) :
    InvT U' y' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨rfl, hl, -⟩ := hs
  obtain ⟨rfl, e0, e1, hmin, hf⟩ := hd
  simp only [InvT] at hI ⊢
  obtain ⟨hw, hb⟩ := hI
  obtain ⟨-, ⟨q, hq, hsrc⟩, hwr, -⟩ := (tdom_of t _ hk).2
  refine ⟨hw, ⟨q, y' 2, tape0 hw⟩, reach_init hw hq hmin, by rw [e0]; exact hsrc, rfl,
    by rw [e0, e1]; exact hwr, fun p a hp => ?_, fun h => absurd h (not_lt_first hf hmin.1)⟩
  · rw [bit_after t _ hk hN hδ p a hp, if_neg (not_lt_first hf hp)]
    show _ ↔ tape0 hw p = a
    rw [← itape_iff hw]
    by_cases hl' : LastSlot p a
    · rw [if_pos ((rw_til _ p a).1.mpr hl'), (rw_til _ p a).2]
      simp [hl']
    · rw [if_neg (fun h => hl' ((rw_til _ p a).1.mp h)), hb p a hp]
      rcases lt_last hl hp (a' := a) with h1 | ⟨rfl, rfl⟩
      · simp [h1]
      · exact absurd hl hl'

theorem step_tia (hk : t.1.1 = .tr .tia) (hd : DstR .tia t.1.2 U' y') :
    InvT U' y' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨rfl, -⟩ := hd
  simp only [InvT]
  obtain ⟨hw, -, q, hq, hacc⟩ := tdom_of t _ hk
  obtain ⟨h0, hh0⟩ := exists_minPos' hw
  exact ⟨⟨q, h0, tape0 hw⟩, _, ⟨hq, hh0, itape_tape0 hw⟩, .refl, hacc⟩

theorem step_tm (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true) (hnl : atLast k = false)
    (hs : U = .idx .cr ∧ y = t.1.2)
    (hd : U' = .idx .cr ∧ y' 0 = t.1.2 0 ∧ y' 1 = t.1.2 1 ∧ y' 2 = t.1.2 2 ∧
      NextSlot (t.1.2 3) (t.1.2 4) (y' 3) (y' 4))
    (hpos : TMPosn (t.1.2 2)) (hp3 : TMPosn (t.1.2 3))
    (hread : bit1 k = true → t.1.2 3 = t.1.2 2 → TMRead (t.1.2 0) (t.1.2 4))
    (hI : InvT U y V) (hg : ClockCond.Sat (V.add δ) (trE (hO A) t).guard) :
    InvT U' y' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨rfl, e0, e1, e2, hn⟩ := hd
  simp only [InvT] at hI ⊢
  obtain ⟨hw, c, hc, hsrc, hh, hwr, hb, hrd⟩ := hI
  set x := t.1.2 with hx
  have hsl : SlotOf k x (x 3) (x 4) := by simp [SlotOf, hnl]
  have hread' : bitV V (x 3) (x 4) hp3 ↔ bit1 k = true := bit_guard t k hk htm _ _ hp3 hsl hg
  have hcur : bit1 k = true ↔ c.tape (x 3) = x 4 :=
    hread'.symm.trans ((hb _ _ hp3).trans (by rw [if_neg (slLt_irrefl _ _)]))
  refine ⟨hw, c, hc, by rw [e0]; exact hsrc, by rw [e2]; exact hh, by rw [e0, e1]; exact hwr,
    fun p a hp => ?_, ?_⟩
  · rw [bit_after t _ hk hN hδ p a hp, next_lt hn hp, e1, e2]
    by_cases e : p = x 3 ∧ a = x 4
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos ((rw_tm k htm _ _ _).1.mpr hsl), (rw_tm k htm _ _ _).2,
        if_pos (Or.inr ⟨rfl, rfl⟩)]
      rw [and_iff_right hsl]
      exact newbit_upd k x c _ _ hcur
    · have hns : ¬ SlotOf k x p a := fun h => e (by simpa [SlotOf, hnl] using h)
      rw [if_neg (fun h => hns ((rw_tm k htm _ p a).1.mp h)), hb p a hp]
      simp [e]
  · rw [e2, e0, next_lt hn hpos]
    rintro (h1 | ⟨h1, h2⟩)
    · exact hrd h1
    · have hb1 : bit1 k = true := hcur.mpr (by rw [← h1]; exact h2)
      rw [h2]; exact hread hb1 h1.symm

omit hN hδ in
theorem move_posn {τ h h' : A} (hm : Move τ h h') : TMPosn h' := by
  rcases hm with ⟨-, hs⟩ | ⟨-, hs⟩
  · exact hs.2.1
  · exact hs.1

theorem step_last (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true) (hl : atLast k = true)
    (hs : U = .idx .cr ∧ y 0 = t.1.2 0 ∧ y 1 = t.1.2 1 ∧ y 2 = t.1.2 2 ∧ LastSlot (y 3) (y 4))
    (hpos : TMPosn (t.1.2 2)) (hra : bit1 k = true → ReadAtLast (t.1.2 0) (t.1.2 2))
    (htr : TMTr (t.1.2 0)) {q h' : A} (hdst : TMDst (t.1.2 0) q) (hmove : Move (t.1.2 0) (t.1.2 2) h')
    (hI : InvT U y V) (hg : ClockCond.Sat (V.add δ) (trE (hO A) t).guard) :
    MWF A ∧ ∃ c' : Config A, Reach c' ∧ c'.state = q ∧ c'.head = h' ∧
      ∀ p a (hp : TMPosn p),
        bitV (Valuation.reset (trE (hO A) t).resets (V.add δ)) p a hp ↔ c'.tape p = a := by
  obtain ⟨rfl, e0, e1, e2, hl'⟩ := hs
  simp only [InvT] at hI
  obtain ⟨hw, c, hc, hsrc, hh, hwr, hb, hrd⟩ := hI
  set x := t.1.2 with hx
  have hsl : SlotOf k x (y 3) (y 4) := by simp [SlotOf, hl, hl']
  have hread' := bit_guard t k hk htm _ _ hl'.1 hsl hg
  have hR : TMRead (y 0) (c.tape (y 2)) :=
    read_last (x := y) (by rw [e2]; exact hpos) hh hb hrd hl' (bit1 k) hread'
      (by rw [e0, e2]; exact hra)
  have hcur : bit1 k = true ↔ c.tape (y 3) = y 4 :=
    hread'.symm.trans ((hb _ _ hl'.1).trans (by rw [if_neg (slLt_irrefl _ _)]))
  refine ⟨hw, ⟨q, h', fun p => upd c (y 2) (y 1) p⟩,
    last_step hc hsrc hh hwr hR (by rw [e0]; exact htr) (by rw [e0]; exact hdst)
      (by rw [e0, e2]; exact hmove), rfl, rfl, fun p a hp => ?_⟩
  show _ ↔ upd c (y 2) (y 1) p = a
  rw [bit_after t _ hk hN hδ p a hp]
  by_cases hlp : LastSlot p a
  · obtain ⟨rfl, rfl⟩ := last_unique hlp hl'
    rw [if_pos ((rw_tm k htm _ _ _).1.mpr hsl), (rw_tm k htm _ _ _).2]
    rw [and_iff_right hsl]
    rw [e1, e2]; exact newbit_upd k x c _ _ hcur
  · have hns : ¬ SlotOf k x p a := fun h => hlp (by simpa [SlotOf, hl] using h)
    rw [if_neg (fun h => hns ((rw_tm k htm _ p a).1.mp h)), hb p a hp]
    rcases lt_last hl' hp (a' := a) with h1 | ⟨rfl, rfl⟩
    · rw [if_pos h1]
    · exact absurd hl' hlp

theorem step_tml (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true) (hl : atLast k = true)
    (hs : U = .idx .cr ∧ y 0 = t.1.2 0 ∧ y 1 = t.1.2 1 ∧ y 2 = t.1.2 2 ∧ LastSlot (y 3) (y 4))
    (hd : U' = .idx .cr ∧ y' 0 = t.1.2 3 ∧ y' 1 = t.1.2 4 ∧ Move (t.1.2 0) (t.1.2 2) (y' 2) ∧
      FirstSlot (y' 3) (y' 4))
    (hpos : TMPosn (t.1.2 2)) (hra : bit1 k = true → ReadAtLast (t.1.2 0) (t.1.2 2))
    (htr : TMTr (t.1.2 0)) {q : A} (hq : TMDst (t.1.2 0) q ∧ TMSrc (t.1.2 3) q)
    (hwr : TMWrite (t.1.2 3) (t.1.2 4))
    (hI : InvT U y V) (hg : ClockCond.Sat (V.add δ) (trE (hO A) t).guard) :
    InvT U' y' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨hw, c', hc', hst, hh', hbits⟩ :=
    step_last t hN hδ k hk htm hl hs hpos hra htr hq.1 hd.2.2.2.1 hI hg
  obtain ⟨rfl, e0, e1, hm, hf⟩ := hd
  simp only [InvT]
  refine ⟨hw, c', hc', by rw [hst, e0]; exact hq.2, hh', by rw [e0, e1]; exact hwr,
    fun p a hp => ?_, fun h => absurd h (not_lt_first hf (move_posn hm))⟩
  rw [if_neg (not_lt_first hf hp)]; exact hbits p a hp

theorem step_tma (k : TK) (hk : t.1.1 = .tr k) (htm : isTM k = true) (hl : atLast k = true)
    (hs : U = .idx .cr ∧ y 0 = t.1.2 0 ∧ y 1 = t.1.2 1 ∧ y 2 = t.1.2 2 ∧ LastSlot (y 3) (y 4))
    (hd : U' = .idx .acc)
    (hpos : TMPosn (t.1.2 2)) (hra : bit1 k = true → ReadAtLast (t.1.2 0) (t.1.2 2))
    (htr : TMTr (t.1.2 0)) {q h' : A} (hq : TMDst (t.1.2 0) q ∧ TMAcc q)
    (hmove : Move (t.1.2 0) (t.1.2 2) h')
    (hI : InvT U y V) (hg : ClockCond.Sat (V.add δ) (trE (hO A) t).guard) :
    InvT U' y' (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  obtain ⟨-, c', ⟨c₀, hi, hr⟩, hst, -, -⟩ :=
    step_last t hN hδ k hk htm hl hs hpos hra htr hq.1 hmove hI hg
  subst hd
  exact ⟨c₀, c', hi, hr, by rw [hst]; exact hq.2⟩

end Step

theorem inv_step (t u u' : OU A) (k : TK) (hk : t.1.1 = .tr k)
    (hs : SrcR k t.1.2 u.1.1 u.1.2) (hd : DstR k t.1.2 u'.1.1 u'.1.2)
    {V : Valuation} (hN : NN V) {δ : ℚ} (hδ : 0 < δ) (hI : InvT u.1.1 u.1.2 V)
    (hg : ClockCond.Sat (V.add δ) (trE (hO A) t).guard) :
    InvT u'.1.1 u'.1.2 (Valuation.reset (trE (hO A) t).resets (V.add δ)) := by
  have hT := tdom_of t k hk
  cases k
  · exact step_t0 t hN hδ hk hd
  · exact step_ti t hN hδ hk hs hd hI
  · exact step_til t hN hδ hk hs hd hI
  · exact step_tia t hN hδ hk hd
  · obtain ⟨-, -, hp2, hp3, -⟩ := hT
    exact step_tm t hN hδ .tm0 hk rfl rfl hs hd hp2 hp3 (fun h => by simp [bit1] at h) hI hg
  · obtain ⟨-, -, hp2, hp3, -, hrd⟩ := hT
    exact step_tm t hN hδ .tm1 hk rfl rfl hs hd hp2 hp3 (fun _ h => hrd h) hI hg
  · obtain ⟨-, htr, hp2, -, ⟨q, hq⟩, hwr, -⟩ := hT
    exact step_tml t hN hδ .tml0 hk rfl rfl hs hd hp2 (fun h => by simp [bit1] at h) htr hq hwr
      hI hg
  · obtain ⟨-, htr, hp2, -, ⟨q, hq⟩, hwr, -, hra⟩ := hT
    exact step_tml t hN hδ .tml1 hk rfl rfl hs hd hp2 (fun _ => hra) htr hq hwr hI hg
  · obtain ⟨-, htr, hp2, ⟨q, hq⟩, ⟨h', hm⟩, -⟩ := hT
    exact step_tma t hN hδ .tma0 hk rfl rfl hs hd.1 hp2 (fun h => by simp [bit1] at h) htr hq hm
      hI hg
  · obtain ⟨-, htr, hp2, ⟨q, hq⟩, ⟨h', hm⟩, -, hra⟩ := hT
    exact step_tma t hN hδ .tma1 hk rfl rfl hs hd.1 hp2 (fun _ => hra) htr hq hm hI hg
  · rw [hs.1] at hI; rw [hd.1]; exact hI
  · rw [hs.1] at hI; rw [hd.1]; exact hI

theorem initE_eq : initE (hO A) = eInit :=
  ((initE_spec (hO A)).2 eInit ((ou_init eInit).mpr rfl)).symm

/-- **Soundness of the reduction**: a bad path makes the machine accept. -/
theorem sound_hard (hb : BadPath (TA (OU A))) : MWF A ∧ (tmData A).AcceptsSpace := by
  obtain ⟨m, p, p', ν, τ, τ', e, δ, hp0, hp'0, hν0, hall, hlt, hm⟩ := hb
  have key : ∀ j ≤ m, ∃ u : OU A, p j = (pos (hO A) u).val ∧ InvT u.1.1 u.1.2 (ν j) ∧
      NN (ν j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨eInit, ?_, ?_, ?_⟩
      · rw [hp0, init_eq (hO A), initE_eq]
      · show InvT (.idx .init) _ _; simp [InvT]
      · rw [hν0]; exact nn_empty
    | succ j ih =>
      intro hj
      obtain ⟨u, hu, hI, hN⟩ := ih (by omega)
      obtain ⟨hmem, -, hsrc, -, -, -, -, -, hδ, hg, -⟩ := hall j (by omega)
      obtain ⟨hres, hdst, -, hν⟩ := hlt j (by omega)
      obtain ⟨t, ht, et⟩ := (mem_trans_iff (hO A) _).mp hmem
      rw [et] at hsrc hg hdst hν
      obtain ⟨k, hk⟩ := trans_kind t ht
      obtain ⟨u', hu'⟩ := dst_exists t k hk
      refine ⟨u', ?_, ?_, ?_⟩
      · rw [← hdst, hu']
      · rw [hν]
        exact inv_step t u u' k hk ((src_iff t k hk u).mp (hsrc.trans hu))
          ((dst_iff t k hk u').mp hu') hN hδ hI hg
      · rw [hν]; exact nn_step hN hδ _
  obtain ⟨u, hu, hI, -⟩ := key m le_rfl
  obtain ⟨hmem, hmem', hsrc, -, hlab, -⟩ := hall m le_rfl
  obtain ⟨t, ht, e1⟩ := (mem_trans_iff (hO A) _).mp hmem
  obtain ⟨t', ht', e2⟩ := (mem_trans_iff (hO A) _).mp hmem'
  obtain ⟨k, hk⟩ := trans_kind t ht
  obtain ⟨k', hk'⟩ := trans_kind t' ht'
  rw [e1, e2] at hlab hm
  rw [e1] at hsrc
  have hs := (src_iff t k hk u).mp (hsrc.trans hu)
  refine ⟨(tdom_of t k hk).1, ?_⟩
  rcases gadget_of t t' k hk k' hk' hlab hm with rfl | rfl
  · rw [hs.1] at hI; exact hI
  · rw [hs.1] at hI; exact hI

end Proof
