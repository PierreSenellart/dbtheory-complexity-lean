import Proof.Skip

/-! # The bottom-row gadget -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]
  {o : OTag} (ho : o ≠ .K) (y : B)
include ho

/-- Controls of the bottom-row gadget: branch A before the largest bit (mark seen) or after it
(mark pending), and branch B (violation status, mark seen). -/
abbrev FC := (Bool ⊕ Bool) ⊕ (FV × Bool)

/-- In-block tags. -/
def TF : FC → StTag
  | .inl (.inl km) => .F (.a0 km)
  | .inl (.inr p) => .F (.a1 p)
  | .inr (v, km) => .F (.b v km)

/-- The violation status of branch B. -/
def FVR (b : Bool) (H : Prop) : FV → FV → Prop
  | .none, .done => b = true ∧ ¬ H
  | .none, .seen1 => b = true ∧ H
  | .none, .none => b = false
  | .seen1, .done => (b = true ↔ ¬ H)
  | .seen1, .seen1 => (b = true ↔ H)
  | .done, .done => True
  | _, _ => False

/-- Reading a cell. -/
def RF (B : Type) [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B] :
    FC × B → B → Bool × Bool → FC × B → Prop
  | (.inl (.inl km), sl), z, (b, m), (.inl (.inl km'), sl') =>
      b = false ∧ (if m = true then km = false ∧ km' = true ∧ sl' = z else km' = km ∧ sl' = sl)
  | (.inl (.inl km), sl), z, (b, m), (.inl (.inr p), sl') => b = true ∧ WTHasFirst z ∧
      ((km = false ∧ m = false ∧ p = true ∧ sl' = z) ∨
        (km = false ∧ m = true ∧ p = false ∧ ¬ WTFirst z z ∧ sl' = m0 B) ∨
        (km = true ∧ m = false ∧ p = false ∧ ¬ WTFirst z sl ∧ sl' = m0 B))
  | (.inl (.inr p), sl), z, (b, m), (.inl (.inr p'), sl') => (b = true ↔ WTHasFirst z) ∧
      ((p = true ∧ m = true ∧ p' = false ∧ ¬ WTFirst sl z ∧ sl' = m0 B) ∨
        (p = true ∧ m = false ∧ p' = true ∧ sl' = sl) ∨
        (p = false ∧ m = false ∧ p' = false ∧ sl = m0 B ∧ sl' = m0 B))
  | (.inr (v, km), sl), z, (b, m), (.inr (v', km'), sl') => sl = m0 B ∧ sl' = m0 B ∧
      FVR b (WTHasFirst z) v v' ∧
      (if m = true then km = false ∧ km' = true ∧ ¬ WTBase z else km' = km)
  | _, _, _, _ => False

omit ho in
theorem fvStep_eval (b : Bool) (v v' : FV) (w : Fin 5 → B) :
    (fvStep b v v').eval w ↔ FVR b (WTHasFirst (w 4)) v v' := by
  cases v <;> cases v' <;> cases b <;> simp [fvStep, FVR]

theorem fstep_cell (k : FC) (sl cur : B) (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (TF k, sl, cur) (cellL b m) ↔
      ∃ x z, t = (TF x.1, x.2, z) ∧ Cond.WSucc z cur ∧ RF B (k, sl) z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rcases k with (km | p) | ⟨v, km⟩ <;> simp only [TF] <;> rw [step_F y sl cur _ _ ho]
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [fStep, firstA0, amin_iff] at hev
      case a0 km' => exact ⟨(.inl (.inl km'), t1), t2, rfl, by tauto, by
        cases m <;> simp [RF, amin_iff] at hev ⊢ <;> tauto⟩
      case a1 p' => exact ⟨(.inl (.inr p'), t1), t2, rfl, by tauto, by
        cases m <;> cases km <;> cases p' <;> simp [RF, amin_iff] at hev ⊢ <;> tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      rcases k' with (km' | p') | ⟨v', km'⟩ <;> simp only [TF, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht
      · refine ⟨.a0 km', rfl, ?_⟩
        cases m <;> simp [RF] at hR <;> simp [fStep, firstA0, amin_iff, hsucc] <;> tauto
      · refine ⟨.a1 p', rfl, ?_⟩
        cases m <;> cases km <;> cases p' <;> simp [RF] at hR <;>
          simp [fStep, firstA0, amin_iff, hsucc] <;> tauto
      · simp [RF] at hR
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [fStep, amin_iff] at hev
      case a1 p' => exact ⟨(.inl (.inr p'), t1), t2, rfl, by tauto, by
        cases m <;> cases p <;> cases p' <;> simp [RF, amin_iff] at hev ⊢ <;> tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      rcases k' with (km' | p') | ⟨v', km'⟩ <;> simp only [TF, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht
      · simp [RF] at hR
      · refine ⟨.a1 p', rfl, ?_⟩
        cases m <;> cases p <;> cases p' <;> simp [RF] at hR <;>
          simp [fStep, amin_iff, hsucc] <;> tauto
      · simp [RF] at hR
  · constructor
    · rintro ⟨s', hσ, hev⟩
      simp only at hσ; subst hσ
      cases s' <;> simp [fStep, firstB, amin_iff] at hev
      case b v' km' => exact ⟨(.inr (v', km'), t1), t2, rfl, by tauto, by
        cases m <;> simp [RF, fvStep_eval] at hev ⊢ <;> tauto⟩
    · rintro ⟨⟨k', sl'⟩, z, ht, hsucc, hR⟩
      rcases k' with (km' | p') | ⟨v', km'⟩ <;> simp only [TF, Prod.mk.injEq] at ht <;>
        obtain ⟨rfl, rfl, rfl⟩ := ht
      · simp [RF] at hR
      · simp [RF] at hR
      · refine ⟨.b v' km', rfl, ?_⟩
        cases m <;> simp [RF] at hR <;> simp [fStep, firstB, amin_iff, hsucc, fvStep_eval] <;>
          tauto

theorem fstep_f0 (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (.F .f0, s1, s2) ℓ ↔
      s1 = m0 B ∧ s2 = m0 B ∧ ℓ = LDol ∧ t = st0 B (.F .f1) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_F y _ _ _ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [fStep, amin_iff, st0] at hev ⊢; tauto
  · rintro ⟨rfl, rfl, rfl, ht⟩
    simp only [st0, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨.f1, rfl, by simp [fStep, amin_iff, m0_le]⟩

theorem fstep_f1 (s1 s2 : B) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (.F .f1, s1, s2) ℓ ↔
      s1 = m0 B ∧ s2 = m0 B ∧ ℓ = LH ∧ t = st0 B (.F .skip) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_F y _ _ _ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [fStep, amin_iff, st0] at hev ⊢; tauto
  · rintro ⟨rfl, rfl, rfl, ht⟩
    simp only [st0, Prod.mk.injEq] at ht; obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨.skip, rfl, by simp [fStep, amin_iff, m0_le]⟩

theorem fstep_skip (ℓ : Fin 8) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (st0 B (.F .skip)) ℓ ↔
      ((isCell ℓ = true ∨ ℓ = LD) ∧ t = st0 B (.F .skip)) ∨ (ℓ = LD ∧ t = st0 B (.F .bs)) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_F y _ _ _ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [fStep, amin_iff, st0] at hev ⊢ <;> tauto
  · rintro (⟨hℓ, ht⟩ | ⟨rfl, ht⟩) <;> simp only [st0, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht
    · refine ⟨.skip, rfl, ?_⟩
      simp [fStep, amin_iff, m0_le]
      rcases hℓ with h | h <;> simp [h]
    · exact ⟨.bs, rfl, by simp [fStep, amin_iff, m0_le]⟩

/-- The start relation of the bad block: either branch. -/
def RF0 (B : Type) [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]
    (z : B) (bm : Bool × Bool) (x : FC × B) : Prop :=
  RF B (.inl (.inl false), m0 B) z bm x ∨ RF B (.inr (.none, false), m0 B) z bm x

theorem fstep_bs (b m : Bool) (t : StTag × B × B) :
    t ∈ (semNFA o y).step (st0 B (.F .bs)) (cellL b m) ↔
      ∃ x z, t = (TF x.1, x.2, z) ∧ (∀ w, WTLe w z) ∧ RF0 B z (b, m) x := by
  rcases t with ⟨σ', t1, t2⟩
  rw [st0, step_F y _ _ _ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ; subst hσ
    cases s' <;> simp [fStep, firstA0, firstB, amin_iff, fvStep_eval] at hev
    case a0 km' => exact ⟨(.inl (.inl km'), t1), t2, rfl, by tauto, Or.inl (by
      cases m <;> simp [RF, amin_iff] at hev ⊢ <;> tauto)⟩
    case a1 p' => exact ⟨(.inl (.inr p'), t1), t2, rfl, by tauto, Or.inl (by
      cases m <;> cases p' <;> simp [RF, amin_iff] at hev ⊢ <;> tauto)⟩
    case b v' km' => exact ⟨(.inr (v', km'), t1), t2, rfl, by tauto, Or.inr (by
      cases m <;> simp [RF, amin_iff, fvStep_eval] at hev ⊢ <;> tauto)⟩
  · rintro ⟨⟨k', sl'⟩, z, ht, hlast, hR⟩
    rcases k' with (km' | p') | ⟨v', km'⟩ <;> simp only [TF, Prod.mk.injEq] at ht <;>
      obtain ⟨rfl, rfl, rfl⟩ := ht <;> rcases hR with hR | hR
    · refine ⟨.a0 km', rfl, ?_⟩
      cases m <;> simp [RF] at hR <;> simp [fStep, firstA0, amin_iff, hlast, m0_le] <;> tauto
    · simp [RF] at hR
    · refine ⟨.a1 p', rfl, ?_⟩
      cases m <;> cases p' <;> simp [RF] at hR <;>
        simp [fStep, firstA0, amin_iff, hlast, m0_le] <;> tauto
    · simp [RF] at hR
    · simp [RF] at hR
    · refine ⟨.b v' km', rfl, ?_⟩
      cases m <;> simp [RF] at hR <;>
        simp [fStep, firstB, amin_iff, hlast, m0_le, fvStep_eval] <;> tauto

theorem fstep_bs_noncell (ℓ : Fin 8) (t : StTag × B × B) (hc : isCell ℓ = false) :
    t ∉ (semNFA o y).step (st0 B (.F .bs)) ℓ := by
  rw [st0, step_F y _ _ _ _ ho]
  rintro ⟨s', -, hev⟩
  cases s' <;> simp [fStep, firstA0, firstB, hc] at hev

theorem fstep_noncell (k : FC) (sl cur : B) (ℓ : Fin 8) (t : StTag × B × B)
    (hc : isCell ℓ = false) (h : t ∈ (semNFA o y).step (TF k, sl, cur) ℓ) : ∀ z, WTLe cur z := by
  exfalso
  rcases k with (km | p) | ⟨v, km⟩ <;> simp only [TF] at h <;> rw [step_F y _ _ _ _ ho] at h <;>
    obtain ⟨s', -, hev⟩ := h <;> cases s' <;> simp [fStep, firstA0, firstB, hc] at hev

theorem facc (s : FT) (s1 s2 : B) :
    (.F s, s1, s2) ∈ (semNFA o y).accept ↔
      (s = .a1 false ∨ s = .b .done true) ∧ s1 = m0 B ∧ ∀ z, WTLe s2 z := by
  rw [accept_iff]
  rcases s with _ | _ | _ | _ | km | p | ⟨v, km⟩ <;> (try cases km) <;> (try cases p) <;>
    (try cases v) <;> cases o <;> simp_all [finalCond, endS, amin_iff]

theorem fstep_end (hlin : IsLinOrd (WTLe (A := B))) (k : FC) (sl last : B)
    (hlast : ∀ z, WTLe last z) (ℓ : Fin 8) (t : StTag × B × B) :
    t ∉ (semNFA o y).step (TF k, sl, last) ℓ := by
  rcases k with (km | p) | ⟨v, km⟩ <;> simp only [TF] <;> rw [step_F y _ _ _ _ ho] <;>
    rintro ⟨s', -, hev⟩ <;> cases s' <;> simp [fStep, firstA0, firstB] at hev
  all_goals exact no_wsucc_last hlin hlast (by tauto)

theorem reach_F {s : FT} {s1 s2 : B} {w : List (Fin 8)} {t : StTag × B × B}
    (h : Reach (semNFA o y) (.F s, s1, s2) w t) : ∃ s', t.1 = .F s' := by
  induction w generalizing s s1 s2 with
  | nil => rw [reach_nil] at h; subst h; exact ⟨s, rfl⟩
  | cons ℓ w ih =>
    rw [reach_cons] at h
    obtain ⟨⟨σ', u1, u2⟩, hs', h⟩ := h
    rw [step_F y _ _ _ _ ho] at hs'
    obtain ⟨s'', hσ, -⟩ := hs'
    simp only at hσ
    subst hσ
    exact ih h

theorem fskip_sound : ∀ (w : List (Fin 8)) (t : StTag × B × B),
    Reach (semNFA o y) (st0 B (.F .skip)) w t → t.1 ≠ .F .skip →
      ∃ mid w', w = mid ++ LD :: w' ∧ NoH mid ∧ Reach (semNFA o y) (st0 B (.F .bs)) w' t
  | [], t, h, ht => by rw [reach_nil] at h; subst h; exact absurd rfl ht
  | ℓ :: w, t, h, ht => by
    rw [reach_cons] at h
    obtain ⟨s', hs', h⟩ := h
    rw [fstep_skip ho] at hs'
    rcases hs' with ⟨hℓ, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨mid, w', rfl, hmid, h'⟩ := fskip_sound w t h ht
      exact ⟨ℓ :: mid, w', rfl, NoH.cons hℓ hmid, h'⟩
    · exact ⟨[], w, rfl, NoH.nil, h⟩

theorem fskip_complete : ∀ (mid : List (Fin 8)), NoH mid →
    Reach (semNFA o y) (st0 B (.F .skip)) (mid ++ [LD]) (st0 B (.F .bs))
  | [], _ => reach_single.mpr ((fstep_skip ho y _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  | ℓ :: mid, h => by
    rw [List.cons_append, reach_cons]
    exact ⟨_, (fstep_skip ho y _ _).mpr (Or.inl ⟨h ℓ List.mem_cons_self, rfl⟩),
      fskip_complete mid fun ℓ' h' => h ℓ' (List.mem_cons_of_mem _ h')⟩

end Proof
