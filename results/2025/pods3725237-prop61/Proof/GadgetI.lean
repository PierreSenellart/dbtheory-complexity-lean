import Proof.Lang

/-! # The increment gadget -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]
  {o : OTag} (ho : o ≠ .K) (y : B)
include ho

/-- In-block tags of the first block. -/
def TI1 : Bool ⊕ Bool → StTag
  | .inl c => .I (.a c)
  | .inr e => .I (.b e)

/-- Reading a cell of the first block. -/
def RI1 (B : Type) [LinearOrder B] [Finite B] [Nonempty B] [Language.wtile.Structure B] :
    (Bool ⊕ Bool) × B → B → Bool × Bool → (Bool ⊕ Bool) × B → Prop
  | (.inl carry, sl), z, (b, _), (.inl carry', sl') =>
      sl = m0 B ∧ sl' = m0 B ∧ (carry' = true ↔ carry = true ∧ (WTDig z → b = true))
  | (.inl carry, sl), z, (b, _), (.inr e, sl') =>
      sl = m0 B ∧ sl' = z ∧ WTDig z ∧ e = (b ^^ carry)
  | (.inr e, r), _, _, x' => x' = (.inr e, r)

theorem istep_i0 (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (.I .i0, s1, s2) ℓ ↔
      s1 = m0 B ∧ s2 = m0 B ∧ isStart ℓ = true ∧ t = st0 B (.I .bs1) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_I y s1 s2 ℓ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [iStep, amin_iff, st0] at hev ⊢; tauto
  · rintro ⟨rfl, rfl, hst, ht⟩
    simp only [st0, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨.bs1, rfl, by simp [iStep, amin_iff, m0_le, hst]⟩

theorem istep_cell1 (k : Bool ⊕ Bool) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (TI1 k, sl, cur) (cellL b m) ↔
      ∃ x z, t = (TI1 x.1, x.2, z) ∧ Cond.WSucc z cur ∧ RI1 B (k, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rcases k with carry | e <;> simp only [TI1] <;> rw [step_I y sl cur _ _ ho]
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [iStep, incA, amin_iff] at hev
      case a carry' =>
        exact ⟨(.inl carry', t1), t2, rfl, by tauto, by simp [RI1]; tauto⟩
      case b e' =>
        exact ⟨(.inr e', t1), t2, rfl, by tauto, by simp [RI1]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      rcases k' with carry' | e' <;> simp only [TI1, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht
      · simp only [RI1] at hR
        refine ⟨.a carry', rfl, ?_⟩
        simp [iStep, incA, amin_iff, hsucc]; tauto
      · simp only [RI1] at hR
        refine ⟨.b e', rfl, ?_⟩
        simp [iStep, incA, amin_iff, hsucc]; tauto
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [iStep] at hev
      case b e' =>
        obtain ⟨h0, h1, h2⟩ := hev
        exact ⟨(.inr e, sl), t2, by simp [TI1, h2, h0], h1, by simp [RI1]⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      simp only [RI1, Prod.mk.injEq] at hR
      obtain ⟨rfl, rfl⟩ := hR
      simp only [TI1, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨.b e, rfl, by simp [iStep, hsucc]⟩

theorem istep_bs1 (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (st0 B (.I .bs1)) (cellL b m) ↔
      ∃ x z, t = (TI1 x.1, x.2, z) ∧ (∀ w, WTLe w z) ∧ RI1 B (.inl true, m0 B) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_I y _ _ _ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [iStep, incA, amin_iff] at hev
    case a carry' => exact ⟨(.inl carry', t1), t2, rfl, by tauto, by simp [RI1]; tauto⟩
    case b e' => exact ⟨(.inr e', t1), t2, rfl, by tauto, by simp [RI1]; tauto⟩
  · rintro ⟨⟨k', sl'⟩, z, ht, hlast, hR⟩
    rcases k' with carry' | e' <;> simp only [TI1, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · simp only [RI1] at hR
      refine ⟨.a carry', rfl, ?_⟩
      simp [iStep, incA, amin_iff, hlast, m0_le]; tauto
    · simp only [RI1] at hR
      refine ⟨.b e', rfl, ?_⟩
      simp [iStep, incA, amin_iff, hlast, m0_le]; tauto

theorem istep_bs1_noncell (ℓ : Fin 8) (t : StTag × B × B) (hc : isCell ℓ = false) :
    t ∉ (semNFA o y).step (st0 B (.I .bs1)) ℓ := by
  rw [st0, step_I y _ _ _ _ ho]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [iStep, incA, hc] at hev

theorem istep_noncell1 (k : Bool ⊕ Bool) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA o y).step (TI1 k, sl, cur) ℓ) : ∀ z, WTLe cur z := by
  rcases k with carry | e <;> simp only [TI1] at h <;> rw [step_I y _ _ _ _ ho] at h <;>
    obtain ⟨s', -, hev⟩ := h
  · cases s' <;> simp [iStep, incA, hc] at hev
  · cases s' <;> simp [iStep, hc] at hev
    exact hev.2.1

/-- In-block tags of the second block. -/
def TI2 : Bool ⊕ Unit → StTag
  | .inl e => .I (.c e)
  | .inr _ => .I .d

/-- Reading a cell of the second block. -/
def RI2 (B : Type) [LinearOrder B] [Finite B] [Nonempty B] :
    (Bool ⊕ Unit) × B → B → Bool × Bool → (Bool ⊕ Unit) × B → Prop
  | (.inl e, r), z, _, (.inl e', r') => e' = e ∧ r' = r ∧ z ≠ r
  | (.inl e, r), z, (b, _), (.inr _, s') => z = r ∧ b ≠ e ∧ s' = m0 B
  | (.inr _, sl), _, _, (.inr _, s') => sl = m0 B ∧ s' = m0 B
  | (.inr _, _), _, _, (.inl _, _) => False

theorem istep_cell2 (k : Bool ⊕ Unit) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (TI2 k, sl, cur) (cellL b m) ↔
      ∃ x z, t = (TI2 x.1, x.2, z) ∧ Cond.WSucc z cur ∧ RI2 B (k, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rcases k with e | u <;> simp only [TI2] <;> rw [step_I y sl cur _ _ ho]
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [iStep, incC, amin_iff] at hev
      case c e' => exact ⟨(.inl e', t1), t2, rfl, by tauto, by simp [RI2]; tauto⟩
      case d => exact ⟨(.inr (), t1), t2, rfl, by tauto, by simp [RI2]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      rcases k' with e' | u <;> simp only [TI2, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht
      · simp only [RI2] at hR
        refine ⟨.c e', rfl, ?_⟩
        simp [iStep, incC, amin_iff, hsucc]; tauto
      · simp only [RI2] at hR
        refine ⟨.d, rfl, ?_⟩
        simp [iStep, incC, amin_iff, hsucc]; tauto
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [iStep, amin_iff] at hev
      case d => exact ⟨(.inr (), t1), t2, rfl, by tauto, by simp [RI2]; tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      rcases k' with e' | u' <;> simp only [RI2] at hR
      simp only [TI2, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
      refine ⟨.d, rfl, ?_⟩
      simp [iStep, amin_iff, hsucc]; tauto

theorem istep_cs (e : Bool) (r : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (.I (.cs e), r, m0 B) (cellL b m) ↔
      ∃ x z, t = (TI2 x.1, x.2, z) ∧ (∀ w, WTLe w z) ∧ RI2 B (.inl e, r) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_I y _ _ _ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [iStep, incC, amin_iff] at hev
    case c e' => exact ⟨(.inl e', t1), t2, rfl, by tauto, by simp [RI2]; tauto⟩
    case d => exact ⟨(.inr (), t1), t2, rfl, by tauto, by simp [RI2]; tauto⟩
  · rintro ⟨⟨k', sl'⟩, z, ht, hlast, hR⟩
    rcases k' with e' | u <;> simp only [TI2, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · simp only [RI2] at hR
      refine ⟨.c e', rfl, ?_⟩
      simp [iStep, incC, amin_iff, hlast, m0_le]; tauto
    · simp only [RI2] at hR
      refine ⟨.d, rfl, ?_⟩
      simp [iStep, incC, amin_iff, hlast, m0_le]; tauto

theorem istep_cs_noncell (e : Bool) (r : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) : t ∉ (semNFA o y).step (.I (.cs e), r, m0 B) ℓ := by
  rw [step_I y _ _ _ _ ho]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [iStep, incC, hc] at hev

theorem istep_noncell2 (k : Bool ⊕ Unit) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA o y).step (TI2 k, sl, cur) ℓ) : ∀ z, WTLe cur z := by
  rcases k with e | u <;> simp only [TI2] at h <;> rw [step_I y _ _ _ _ ho] at h <;>
    obtain ⟨s', -, hev⟩ := h
  · cases s' <;> simp [iStep, incC, hc] at hev
  · cases s' <;> simp [iStep, hc] at hev

theorem iacc (s : IT) (s1 s2 : B) :
    (.I s, s1, s2) ∈ (semNFA o y).accept ↔ s = .d ∧ s1 = m0 B ∧ ∀ z, WTLe s2 z := by
  rw [accept_iff]
  cases o <;> cases s <;> simp_all [finalCond, endS, amin_iff]

section End

variable (hlin : IsLinOrd (WTLe (A := B)))
include hlin

theorem istep_b_end (e : Bool) (r last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8)
    (t : StTag × B × B) :
    t ∈ (semNFA o y).step (.I (.b e), r, last) ℓ ↔ ℓ = LD ∧ t = (.I (.cs e), r, m0 B) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_I y _ _ _ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [iStep, amin_iff] at hev ⊢
    case b e' => exact absurd (by tauto) (no_wsucc_last hlin hlast)
    case cs e' => tauto
  · rintro ⟨rfl, ht⟩
    simp only [Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨.cs e, rfl, by simp [iStep, amin_iff, m0_le, hlast]⟩

theorem istep_a_end (carry : Bool) (sl last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8)
    (t : StTag × B × B) : t ∉ (semNFA o y).step (.I (.a carry), sl, last) ℓ := by
  rw [step_I y _ _ _ _ ho]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [iStep, incA] at hev
  case a carry' => exact no_wsucc_last hlin hlast (by tauto)
  case b e' => exact no_wsucc_last hlin hlast (by tauto)

theorem istep_2_end (k : Bool ⊕ Unit) (sl last : B) (hlast : ∀ z, WTLe last z) (ℓ : Fin 8)
    (t : StTag × B × B) : t ∉ (semNFA o y).step (TI2 k, sl, last) ℓ := by
  rcases k with e | u <;> simp only [TI2] <;> rw [step_I y _ _ _ _ ho] <;>
    rintro ⟨s', -, hev⟩
  · cases s' <;> simp [iStep, incC] at hev
    case c e' => exact no_wsucc_last hlin hlast (by tauto)
    case d => exact no_wsucc_last hlin hlast (by tauto)
  · cases s' <;> simp [iStep] at hev
    exact no_wsucc_last hlin hlast (by tauto)

end End

/-! ### Chains of the increment gadget -/

omit ho in
theorem chain1_inr (c : B → Bool × Bool) : ∀ (l : List B) (e : Bool) (r : B) x',
    ChainR (RI1 B) c (.inr e, r) l x' ↔ x' = (.inr e, r)
  | [], e, r, x' => by simp [eq_comm]
  | z :: l, e, r, x' => by
    rw [chainR_cons]
    constructor
    · rintro ⟨x1, h1, h2⟩
      simp only [RI1] at h1
      subst h1
      exact (chain1_inr c l e r x').mp h2
    · rintro rfl
      exact ⟨_, by simp [RI1], (chain1_inr c l e r _).mpr rfl⟩

omit ho in
open Classical in
theorem chain1_inl (c : B → Bool × Bool) : ∀ (l : List B) (carry e : Bool) (r : B),
    ChainR (RI1 B) c (.inl carry, m0 B) l (.inr e, r) ↔
      ∃ p q, l = p ++ r :: q ∧ WTDig r ∧
        ∃ cb : Bool, (cb = true ↔ carry = true ∧ ∀ z ∈ p, WTDig z → (c z).1 = true) ∧
          e = ((c r).1 ^^ cb)
  | [], carry, e, r => by simp
  | z :: l, carry, e, r => by
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨k1, sl1⟩, h1, h2⟩
      rcases k1 with carry' | e'
      · simp only [RI1] at h1
        obtain ⟨-, rfl, hc⟩ := h1
        obtain ⟨p, q, rfl, hd, cb, hcb, rfl⟩ := (chain1_inl c l carry' e r).mp h2
        refine ⟨z :: p, q, rfl, hd, cb, ?_, rfl⟩
        rw [hcb, hc]
        simp only [List.mem_cons, forall_eq_or_imp]
        tauto
      · simp only [RI1] at h1
        obtain ⟨-, rfl, hd, rfl⟩ := h1
        rw [chain1_inr] at h2
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨[], l, rfl, hd, carry, by simp, rfl⟩
    · rintro ⟨p, q, hl, hd, cb, hcb, rfl⟩
      rcases p with _ | ⟨z', p⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        refine ⟨(.inr ((c z).1 ^^ carry), z), by simp [RI1, hd], ?_⟩
        rw [chain1_inr]
        have : cb = carry := by
          cases cb <;> cases carry <;> simp_all
        rw [this]
      · simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        let carry' : Bool := carry && decide (WTDig z → (c z).1 = true)
        have h1 : RI1 B (.inl carry, m0 B) z (c z) (.inl carry', m0 B) := by
          simp only [RI1, carry', Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨trivial, trivial, trivial⟩
        refine ⟨(.inl carry', m0 B), h1, ?_⟩
        rw [chain1_inl c _ carry' _ r]
        refine ⟨p, q, rfl, hd, cb, ?_, rfl⟩
        rw [hcb]
        simp only [carry', List.mem_cons, forall_eq_or_imp, Bool.and_eq_true, decide_eq_true_eq]
        tauto

omit ho in
theorem chain2_inr (c : B → Bool × Bool) : ∀ (l : List B) x',
    ChainR (RI2 B) c (.inr (), m0 B) l x' ↔ x' = (.inr (), m0 B)
  | [], x' => by simp [eq_comm]
  | z :: l, x' => by
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨k1, sl1⟩, h1, h2⟩
      rcases k1 with e | u
      · simp [RI2] at h1
      · simp only [RI2] at h1
        obtain ⟨-, rfl⟩ := h1
        exact (chain2_inr c l x').mp h2
    · rintro rfl
      exact ⟨_, by simp [RI2], (chain2_inr c l _).mpr rfl⟩

omit ho in
theorem chain2_inl (c : B → Bool × Bool) : ∀ (l : List B) (e : Bool) (r s : B),
    ChainR (RI2 B) c (.inl e, r) l (.inr (), s) ↔
      s = m0 B ∧ ∃ p q, l = p ++ r :: q ∧ r ∉ p ∧ (c r).1 ≠ e
  | [], e, r, s => by simp
  | z :: l, e, r, s => by
    rw [chainR_cons]
    constructor
    · rintro ⟨⟨k1, sl1⟩, h1, h2⟩
      rcases k1 with e' | u
      · simp only [RI2] at h1
        obtain ⟨he, hr, hne⟩ := h1
        rw [he, hr] at h2
        obtain ⟨hs, p, q, rfl, hp, hb⟩ := (chain2_inl c l e r s).mp h2
        exact ⟨hs, z :: p, q, rfl, by simp [hp, Ne.symm hne], hb⟩
      · simp only [RI2] at h1
        obtain ⟨rfl, hb, rfl⟩ := h1
        rw [chain2_inr] at h2
        simp only [Prod.mk.injEq] at h2
        exact ⟨h2.2, [], l, rfl, by simp, hb⟩
    · rintro ⟨rfl, p, q, hl, hp, hb⟩
      rcases p with _ | ⟨z', p⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨(.inr (), m0 B), by simp [RI2, hb], (chain2_inr c _ _).mpr rfl⟩
      · simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [List.mem_cons, not_or] at hp
        refine ⟨(.inl e, r), by simp [RI2, Ne.symm hp.1], ?_⟩
        exact (chain2_inl c _ e r _).mpr ⟨rfl, p, q, rfl, hp.2, hb⟩

/-! ### The language of the increment gadget -/

/-- An increment error between the addresses of two blocks. -/
def IncErr (c1 c2 : B → Bool × Bool) : Prop :=
  ∃ r, WTDig r ∧ ∃ cb : Bool,
    (cb = true ↔ ∀ z, WTDig z → WTLe r z → z ≠ r → (c1 z).1 = true) ∧ (c2 r).1 ≠ ((c1 r).1 ^^ cb)

theorem reach_I {s : IT} {s1 s2 : B} {w : List (Fin 8)} {t : StTag × B × B}
    (h : Reach (semNFA o y) (.I s, s1, s2) w t) : ∃ s', t.1 = .I s' := by
  induction w generalizing s s1 s2 with
  | nil => rw [reach_nil] at h; subst h; exact ⟨s, rfl⟩
  | cons ℓ w ih =>
    rw [reach_cons] at h
    obtain ⟨⟨σ', u1, u2⟩, hs', h⟩ := h
    rw [step_I y _ _ _ _ ho] at hs'
    obtain ⟨s'', hσ, -⟩ := hs'
    simp only at hσ
    subst hσ
    exact ih h

variable {es : List B} (hs : IsScan es) (hlin : IsLinOrd (WTLe (A := B)))
  {y0 : B} {rest : List B} (hes : es = y0 :: rest)
include hs hlin hes

theorem lang_I (w : List (Fin 8)) :
    w ∈ (semNFA o y).acceptsFrom {st0 B (.I .i0)} ↔
      ∃ S c1 c2, isStart S = true ∧ w = S :: (cellWord es c1 ++ LD :: cellWord es c2) ∧
        IncErr c1 c2 := by
  have hlast : ∀ z, WTLe ((y0 :: rest).getLast (List.cons_ne_nil _ _)) z :=
    ((hs.last_iff hlin (p := (y0 :: rest).dropLast) (by rw [hes, List.dropLast_append_getLast]))
      _).mpr rfl
  set last := (y0 :: rest).getLast (List.cons_ne_nil _ _) with hlastdef
  rw [mem_acceptsFrom_single]
  constructor
  · rintro ⟨⟨σ, t1, t2⟩, ht, h⟩
    cases w with
    | nil =>
      rw [reach_nil] at h
      simp only [st0, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      simp [accept_iff, finalCond] at ht
    | cons ℓ w1 =>
      rw [reach_cons] at h
      obtain ⟨s', hs', h⟩ := h
      rw [st0, istep_i0 ho] at hs'
      obtain ⟨-, -, hS, rfl⟩ := hs'
      have hσ : ∃ s, σ = .I s := reach_I ho y h
      obtain ⟨s, rfl⟩ := hσ
      rw [iacc ho] at ht
      obtain ⟨rfl, rfl, ht2⟩ := ht
      obtain ⟨c1, w2, x0, ⟨k, r⟩, rfl, h0, hc, h2⟩ :=
        parse_block hs hlin (semNFA o y) TI1 (RI1 B) (istep_cell1 ho y) (istep_noncell1 ho y)
          (st0 B (.I .bs1)) (RI1 B (.inl true, m0 B)) (istep_bs1 ho y) (istep_bs1_noncell ho y)
          hes h (by rintro rfl; simp [st0] at h) (Or.inl (by intro k; cases k <;> simp [TI1]))
      have hch : ChainR (RI1 B) c1 (.inl true, m0 B) es (k, r) := by
        rw [hes, chainR_cons]; exact ⟨x0, h0, hc⟩
      rcases k with carry | e
      · exfalso
        cases w2 with
        | nil => rw [reach_nil] at h2; simp [TI1] at h2
        | cons ℓ2 w3 =>
          rw [reach_cons] at h2
          obtain ⟨s'', hs'', -⟩ := h2
          exact istep_a_end ho y hlin carry r last hlast ℓ2 s'' hs''
      · obtain ⟨p, q, hpq, hd, cb, hcb, rfl⟩ := (chain1_inl c1 es true _ r).mp hch
        cases w2 with
        | nil => rw [reach_nil] at h2; simp [TI1] at h2
        | cons ℓ2 w3 =>
          rw [reach_cons] at h2
          obtain ⟨s'', hs'', h3⟩ := h2
          simp only [TI1] at hs''
          rw [istep_b_end ho y hlin _ r last hlast] at hs''
          obtain ⟨rfl, rfl⟩ := hs''
          obtain ⟨c2, w4, x0', ⟨k', s4⟩, rfl, h0', hc', h4⟩ :=
            parse_block hs hlin (semNFA o y) TI2 (RI2 B) (istep_cell2 ho y) (istep_noncell2 ho y)
              (.I (.cs ((c1 r).1 ^^ cb)), r, m0 B) (RI2 B (.inl ((c1 r).1 ^^ cb), r))
              (istep_cs ho y _ r) (istep_cs_noncell ho y _ r) hes h3
              (by rintro rfl; simp at h3) (Or.inr ht2)
          cases w4 with
          | cons ℓ4 w5 =>
            rw [reach_cons] at h4
            obtain ⟨s5, hs5, -⟩ := h4
            exact absurd hs5 (istep_2_end ho y hlin _ _ last hlast ℓ4 s5)
          | nil =>
            rw [reach_nil] at h4
            rcases k' with e' | u
            · simp [TI2] at h4
            · simp only [TI2, Prod.mk.injEq] at h4
              obtain ⟨-, rfl, -⟩ := h4
              have hch2 : ChainR (RI2 B) c2 (.inl ((c1 r).1 ^^ cb), r) es (.inr (), m0 B) := by
                rw [hes, chainR_cons]; exact ⟨x0', h0', hc'⟩
              obtain ⟨-, p', q', -, -, hb⟩ := (chain2_inl c2 es _ r _).mp hch2
              refine ⟨ℓ, c1, c2, hS, by simp, r, hd, cb, ?_, hb⟩
              rw [hcb]
              simp only [true_and]
              constructor
              · intro h z hz h1 h2
                exact h z ((hs.mem_prefix_iff hlin hpq z).mpr ⟨h1, h2⟩) hz
              · intro h z hz hdz
                obtain ⟨h1, h2⟩ := (hs.mem_prefix_iff hlin hpq z).mp hz
                exact h z hdz h1 h2
  · rintro ⟨S, c1, c2, hS, rfl, r, hd, cb, hcb, hb⟩
    obtain ⟨p, q, hpq⟩ := List.append_of_mem (hs.mem r)
    refine ⟨(.I .d, m0 B, last), (iacc ho y _ _ _).mpr ⟨rfl, rfl, hlast⟩, ?_⟩
    rw [reach_cons]
    refine ⟨_, (istep_i0 ho y _ _ _ _).mpr ⟨rfl, rfl, hS, rfl⟩, ?_⟩
    rw [reach_append]
    have hch : ChainR (RI1 B) c1 (.inl true, m0 B) es (.inr ((c1 r).1 ^^ cb), r) := by
      rw [chain1_inl]
      refine ⟨p, q, hpq, hd, cb, ?_, rfl⟩
      rw [hcb]
      simp only [true_and]
      constructor
      · intro h z hz hdz
        obtain ⟨h1, h2⟩ := (hs.mem_prefix_iff hlin hpq z).mp hz
        exact h z hdz h1 h2
      · intro h z hz h1 h2
        exact h z ((hs.mem_prefix_iff hlin hpq z).mpr ⟨h1, h2⟩) hz
    rw [hes, chainR_cons] at hch
    obtain ⟨x0, h0, hc⟩ := hch
    refine ⟨(TI1 (.inr ((c1 r).1 ^^ cb)), r, last),
      (scan_block hs hlin (semNFA o y) TI1 (RI1 B) (istep_cell1 ho y) _ _ (istep_bs1 ho y) hes c1 _).mpr
        ⟨x0, _, h0, hc, rfl⟩, ?_⟩
    rw [reach_cons]
    refine ⟨_, (istep_b_end ho y hlin _ r last hlast _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    have hr : r ∉ p := fun h => by
      have := hs.nodup; rw [hpq] at this
      simp only [List.nodup_append, List.nodup_cons] at this
      exact this.2.2 r h r List.mem_cons_self rfl
    have hch2 : ChainR (RI2 B) c2 (.inl ((c1 r).1 ^^ cb), r) es (.inr (), m0 B) :=
      (chain2_inl c2 es _ r _).mpr ⟨rfl, p, q, hpq, hr, hb⟩
    rw [hes, chainR_cons] at hch2
    obtain ⟨x0', h0', hc'⟩ := hch2
    exact (scan_block hs hlin (semNFA o y) TI2 (RI2 B) (istep_cell2 ho y) _ _ (istep_cs ho y _ r) hes
      c2 _).mpr ⟨x0', _, h0', hc', rfl⟩

end Proof
