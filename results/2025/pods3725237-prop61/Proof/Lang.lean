import Proof.GadgetK

/-! # The right-hand automata as unions of gadgets, and the gadget `{$!}` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type} [Language.wtile.Structure B] [LinearOrder B] [Finite B] [Nonempty B]

/-- The language accepted from a single state. -/
def LFrom {o : OTag} {y : B} (s : StTag × B × B) : _root_.Language (Fin 8) :=
  (semNFA o y).acceptsFrom {s}

/-- The start state of a gadget. -/
noncomputable def st0 (B : Type) [LinearOrder B] [Finite B] [Nonempty B] (σ : StTag) :
    StTag × B × B := (σ, m0 B, m0 B)

theorem start_L0 (y : B) (s : StTag × B × B) : s ∈ (semNFA .L0 y).start ↔
    s = st0 B (.Z .z0) ∨ s = st0 B (.I .i0) ∨ s = st0 B (.F .f0) ∨ s = st0 B (.V .v0) := by
  rcases s with ⟨σ, s1, s2⟩
  rw [start_iff]
  cases σ with
  | K t => simp [initCond, st0]
  | Z t => cases t <;> simp [initCond, pads3, amin_iff, st0]
  | I t => cases t <;> simp [initCond, pads3, amin_iff, st0]
  | F t => cases t <;> simp [initCond, pads3, amin_iff, st0]
  | G t => simp [initCond, st0]
  | V t => cases t <;> simp [initCond, pads3, amin_iff, st0]

theorem start_Ly (y : B) (s : StTag × B × B) : s ∈ (semNFA .Ly y).start ↔
    s = st0 B (.Z .z0) ∨ s = st0 B (.I .i0) ∨ s = st0 B (.F .f0) ∨ s = st0 B (.G .g0) := by
  rcases s with ⟨σ, s1, s2⟩
  rw [start_iff]
  cases σ with
  | K t => simp [initCond, st0]
  | Z t => cases t <;> simp [initCond, pads3, amin_iff, st0]
  | I t => cases t <;> simp [initCond, pads3, amin_iff, st0]
  | F t => cases t <;> simp [initCond, pads3, amin_iff, st0]
  | G t => cases t <;> simp [initCond, pads3, amin_iff, st0]
  | V t => simp [initCond, st0]

theorem mem_acceptsFrom_single (M : NFA (Fin 8) (StTag × B × B)) (s : StTag × B × B)
    (w : List (Fin 8)) : w ∈ M.acceptsFrom {s} ↔ ∃ t ∈ M.accept, Reach M s w t := by
  rw [NFA.mem_acceptsFrom]
  rfl

theorem mem_accepts_union (M : NFA (Fin 8) (StTag × B × B)) (a b c d : StTag × B × B)
    (h : ∀ s, s ∈ M.start ↔ s = a ∨ s = b ∨ s = c ∨ s = d) (w : List (Fin 8)) :
    w ∈ M.accepts ↔ w ∈ M.acceptsFrom {a} ∨ w ∈ M.acceptsFrom {b} ∨ w ∈ M.acceptsFrom {c} ∨
      w ∈ M.acceptsFrom {d} := by
  simp only [mem_accepts_iff, mem_acceptsFrom_single, h]
  constructor
  · rintro ⟨s, (rfl | rfl | rfl | rfl), ht⟩ <;> simp only [ht, true_or, or_true]
  · rintro (ht | ht | ht | ht)
    exacts [⟨a, Or.inl rfl, ht⟩, ⟨b, Or.inr (Or.inl rfl), ht⟩, ⟨c, Or.inr (Or.inr (Or.inl rfl)), ht⟩,
      ⟨d, Or.inr (Or.inr (Or.inr rfl)), ht⟩]

/-! ### The gadget `{$!}` -/

theorem zstep {o : OTag} (ho : o ≠ .K) (y : B) (s : ZT) (s1 s2 : B) (ℓ : Fin 8)
    (t : StTag × B × B) : t ∈ (semNFA o y).step (.Z s, s1, s2) ℓ ↔
      s1 = m0 B ∧ s2 = m0 B ∧ ((s = .z0 ∧ ℓ = LDol ∧ t = st0 B (.Z .z1)) ∨
        (s = .z1 ∧ ℓ = LBang ∧ t = st0 B (.Z .z2))) := by
  rcases t with ⟨σ', t1, t2⟩
  rw [step_Z y s1 s2 ℓ _ ho]
  constructor
  · rintro ⟨s', hσ, hev⟩
    simp only at hσ
    subst hσ
    cases s <;> cases s' <;> simp [zStep, amin_iff, st0] at hev ⊢ <;> tauto
  · rintro ⟨rfl, rfl, ⟨rfl, rfl, ht⟩ | ⟨rfl, rfl, ht⟩⟩ <;>
      simp only [st0, Prod.mk.injEq] at ht <;> obtain ⟨rfl, rfl, rfl⟩ := ht
    · exact ⟨.z1, rfl, by simp [zStep, amin_iff, m0_le]⟩
    · exact ⟨.z2, rfl, by simp [zStep, amin_iff, m0_le]⟩

theorem zacc {o : OTag} (ho : o ≠ .K) (y : B) (s : ZT) (s1 s2 : B) :
    (.Z s, s1, s2) ∈ (semNFA o y).accept ↔ s = .z2 ∧ s1 = m0 B ∧ s2 = m0 B := by
  rw [accept_iff]
  cases o <;> cases s <;> simp_all [finalCond, pads3, amin_iff]

theorem lang_Z {o : OTag} (ho : o ≠ .K) (y : B) (w : List (Fin 8)) :
    w ∈ (semNFA o y).acceptsFrom {st0 B (.Z .z0)} ↔ w = [LDol, LBang] := by
  rw [mem_acceptsFrom_single]
  constructor
  · rintro ⟨t, ht, h⟩
    rcases w with _ | ⟨ℓ, _ | ⟨ℓ', _ | ⟨ℓ'', w⟩⟩⟩
    · rw [reach_nil] at h; subst h
      simp [st0, zacc ho] at ht
    · rw [reach_single, st0, zstep ho] at h
      obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨h, -⟩⟩ := h
      · simp [st0, zacc ho] at ht
      · cases h
    · rw [reach_cons, st0] at h
      obtain ⟨s', hs', h⟩ := h
      rw [zstep ho] at hs'
      obtain ⟨-, -, ⟨-, rfl, rfl⟩ | ⟨h, -⟩⟩ := hs'
      · rw [reach_single, st0, zstep ho] at h
        obtain ⟨-, -, ⟨h, -⟩ | ⟨-, rfl, -⟩⟩ := h
        · cases h
        · rfl
      · cases h
    · exfalso
      rw [reach_cons, st0] at h
      obtain ⟨s', hs', h⟩ := h
      rw [zstep ho] at hs'
      obtain ⟨-, -, ⟨-, -, rfl⟩ | ⟨h', -⟩⟩ := hs'
      · rw [reach_cons, st0] at h
        obtain ⟨s', hs', h⟩ := h
        rw [zstep ho] at hs'
        obtain ⟨-, -, ⟨h', -⟩ | ⟨-, -, rfl⟩⟩ := hs'
        · cases h'
        · rw [reach_cons, st0] at h
          obtain ⟨s', hs', h⟩ := h
          rw [zstep ho] at hs'
          obtain ⟨-, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := hs' <;> cases h'
      · cases h'
  · rintro rfl
    refine ⟨st0 B (.Z .z2), (zacc ho y _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [reach_cons]
    exact ⟨_, (zstep ho y _ _ _ _ _).mpr ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩,
      reach_single.mpr ((zstep ho y _ _ _ _ _).mpr ⟨rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩)⟩

end Proof
