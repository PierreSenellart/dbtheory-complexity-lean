import Proof.Out

/-!
# The obstruction on the drawn instance, as an explicit product homomorphism
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity
open Spec (IsHead IsQAtom IsPos IsNeg IsIdx Lt Fact Rel Entry)

section

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- `e` has the fact `ρ(v0, v1)`, the relation name `ρ` being given by its tag and
coordinates. -/
def FT (m : A) (e : OutT A) (ρt : BT) (ρ2 ρ3 : A) (v0 v1 : OutT A) : Prop :=
  ∃ k c, AValid k c ∧ e = mkB m (ownerTag k) (c 0) (c 1) ∧ relTag k = ρt ∧ c 2 = ρ2 ∧
    c 3 = ρ3 ∧ v0 = mkB m (v0Tag k) (c 4) (c 5) ∧ v1 = mkB m (v1Tag k) (c 6) (c 7)

/-- The relation name `ρ` is the relation of an atom of the instance. -/
def RelOk (ρt : BT) (ρ2 ρ3 : A) : Prop :=
  ∃ k c, AValid k c ∧ relTag k = ρt ∧ c 2 = ρ2 ∧ c 3 = ρ3 ∧ (ownerTag k ≠ .exN ∨ Lin A)

/-- **The product homomorphism condition, explicitly.** -/
def PHomX (m : A) (g : (PosT (OutT A) → OutT A) → OutT A) : Prop :=
  ∀ ρt ρ2 ρ3, RelOk ρt ρ2 ρ3 → ∀ φ0 φ1 : PosT (OutT A) → OutT A,
    (∀ e : PosT (OutT A), FT m e.1 ρt ρ2 ρ3 (φ0 e) (φ1 e)) →
      FT m (mkB m .exN m m) ρt ρ2 ρ3 (g φ0) (g φ1)

theorem ownerTag_cases (k : AK) :
    ownerTag k = .exD ∨ ownerTag k = .exU ∨ ownerTag k = .exN := by
  cases k <;> simp [ownerTag]

variable {m : A} (hm : IsM m)
include hm

theorem isAtomEl_iff_out (a : OutT A) :
    IsAtomEl a ↔ ∃ k, a.1 = .inr k ∧ AValid k a.2 ∧ (ownerTag k ≠ .exN ∨ Lin A) := by
  constructor
  · rintro (ha | ⟨e, he, hf⟩)
    · exact ha.elim
    obtain ⟨k, h1, h2, h3⟩ := (fact_iff e a).mp hf
    refine ⟨k, h1, h2, ?_⟩
    by_cases hk : ownerTag k = .exN
    · right
      rcases he with he | he
      · exfalso
        rcases (isPos_iff e).mp he with ⟨⟨he, -⟩, -⟩ | ⟨⟨he, -⟩, -⟩ <;> rw [h3.1, hk] at he <;>
          cases he
      · exact ((isNeg_iff e).mp he).1
    · exact Or.inl hk
  · rintro ⟨k, h1, h2, h3⟩
    refine Or.inr ⟨mkB m (ownerTag k) (a.2 0) (a.2 1), ?_,
      (fact_iff _ _).mpr ⟨k, h1, h2, baseAt_mkB hm _ _ _⟩⟩
    rcases ownerTag_cases k with hk | hk | hk
    · left; left
      rw [isBase_iff hm]
      exact ⟨_, _, hk ▸ h2.1, by rw [hk]; rfl⟩
    · left; right
      rw [isBase_iff hm]
      exact ⟨_, _, hk ▸ h2.1, by rw [hk]; rfl⟩
    · right
      refine ⟨h3.resolve_left (· hk), ?_⟩
      rw [isBase_iff hm]
      exact ⟨_, _, hk ▸ h2.1, by rw [hk]; rfl⟩

theorem sameRel_out {a a0 : OutT A} {k k0 : AK} (ha : a.1 = .inr k) (hv : AValid k a.2)
    (ha0 : a0.1 = .inr k0) (hv0 : AValid k0 a0.2) :
    SameRel a a0 ↔ relTag k = relTag k0 ∧ a.2 2 = a0.2 2 ∧ a.2 3 = a0.2 3 := by
  have hr : ∀ (b : OutT A) (kb : AK), b.1 = .inr kb → AValid kb b.2 →
      ∀ r, Rel b r ↔ r = mkB m (relTag kb) (b.2 2) (b.2 3) := by
    intro b kb hb hvb r
    rw [rel_iff]
    constructor
    · rintro ⟨kb', hb', -, h⟩
      rw [hb, Sum.inr.injEq] at hb'
      subst hb'
      exact (baseAt_iff hm _ _ _ _).mp h
    · rintro rfl
      exact ⟨kb, hb, hvb, baseAt_mkB hm _ _ _⟩
  constructor
  · intro h
    have := (h (mkB m (relTag k) (a.2 2) (a.2 3))).mp ((hr a k ha hv _).mpr rfl)
    rw [hr a0 k0 ha0 hv0] at this
    exact mkB_inj hm this
  · rintro ⟨h1, h2, h3⟩ r
    rw [hr a k ha hv, hr a0 k0 ha0 hv0, h1, h2, h3]

theorem entry_i0_out {a v : OutT A} {k : AK} (ha : a.1 = .inr k) :
    Entry a (i0 m) v ↔ AValid k a.2 ∧ v = mkB m (v0Tag k) (a.2 4) (a.2 5) := by
  rw [entry_iff, entryS_iff hm]
  constructor
  · rintro ⟨kk, h1, h2, ⟨-, h⟩ | ⟨h, -⟩⟩
    · rw [ha, Sum.inr.injEq] at h1; subst h1; exact ⟨h2, h⟩
    · exact absurd h (i0_ne_i1 hm)
  · rintro ⟨h1, h2⟩
    exact ⟨k, ha, h1, Or.inl ⟨rfl, h2⟩⟩

theorem entry_i1_out {a v : OutT A} {k : AK} (ha : a.1 = .inr k) :
    Entry a (i1 m) v ↔ AValid k a.2 ∧ v = mkB m (v1Tag k) (a.2 6) (a.2 7) := by
  rw [entry_iff, entryS_iff hm]
  constructor
  · rintro ⟨kk, h1, h2, ⟨h, -⟩ | ⟨-, h⟩⟩
    · exact absurd h.symm (i0_ne_i1 hm)
    · rw [ha, Sum.inr.injEq] at h1; subst h1; exact ⟨h2, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨k, ha, h1, Or.inr ⟨rfl, h2⟩⟩

theorem factTuple_iff {a0 : OutT A} {k0 : AK} (ha0 : a0.1 = .inr k0) (hv0 : AValid k0 a0.2)
    (e v0 v1 : OutT A) :
    (∃ a, Fact e a ∧ SameRel a a0 ∧ Entry a (i0 m) v0 ∧ Entry a (i1 m) v1) ↔
      FT m e (relTag k0) (a0.2 2) (a0.2 3) v0 v1 := by
  constructor
  · rintro ⟨a, hf, hs, he0, he1⟩
    obtain ⟨k, h1, h2, h3⟩ := (fact_iff e a).mp hf
    rw [sameRel_out hm h1 h2 ha0 hv0] at hs
    exact ⟨k, a.2, h2, (baseAt_iff hm _ _ _ _).mp h3, hs.1, hs.2.1, hs.2.2,
      ((entry_i0_out hm h1).mp he0).2, ((entry_i1_out hm h1).mp he1).2⟩
  · rintro ⟨k, c, hv, rfl, h1, h2, h3, rfl, rfl⟩
    refine ⟨mkA k c, (fact_iff _ _).mpr ⟨k, rfl, hv, baseAt_mkB hm _ _ _⟩,
      (sameRel_out hm rfl hv ha0 hv0).mpr ⟨h1, h2, h3⟩, (entry_i0_out hm rfl).mpr ⟨hv, rfl⟩,
      (entry_i1_out hm rfl).mpr ⟨hv, rfl⟩⟩

variable [Finite A]

theorem pHom_iff (hL : Lin A) (g : (PosT (OutT A) → OutT A) → OutT A) :
    PHom (i0 m) (i1 m) (mkB m .exN m m) g ↔ PHomX m g := by
  constructor
  · intro h ρt ρ2 ρ3 ⟨k0, c0, hv0, h1, h2, h3, h4⟩ φ0 φ1 hφ
    have ha0 : IsAtomEl (mkA k0 c0 : OutT A) :=
      (isAtomEl_iff_out hm _).mpr ⟨k0, rfl, hv0, h4⟩
    obtain ⟨b, hb⟩ := h _ ha0 φ0 φ1 fun e => by
      rw [factTuple_iff hm (a0 := (mkA k0 c0 : OutT A)) rfl hv0]
      subst h1 h2 h3
      exact hφ e
    have := (factTuple_iff hm (a0 := (mkA k0 c0 : OutT A)) rfl hv0 _ _ _).mp ⟨b, hb⟩
    subst h1 h2 h3
    exact this
  · intro h a0 ha0 φ0 φ1 hφ
    obtain ⟨k0, h1, h2, h3⟩ := (isAtomEl_iff_out hm a0).mp ha0
    rw [factTuple_iff hm h1 h2]
    exact h _ _ _ ⟨k0, a0.2, h2, rfl, rfl, rfl, h3⟩ φ0 φ1 fun e =>
      (factTuple_iff hm h1 h2 _ _ _).mp (hφ e)

theorem noFit_out_iff : NoFit (OutT A) ↔ Lin A ∧ ∃ g, PHomX m g := by
  have hW := wf_out hm
  have hi := fun a ha k => hasEntry_iff_out hm (a := a) ha k
  constructor
  · rintro (⟨k, hk, -⟩ | ⟨E, hE, g, hg⟩)
    · exact absurd hk (not_headPos hm k)
    · obtain ⟨hL, hE'⟩ := (isNeg_iff E).mp hE
      rw [isBase_m_iff hm (by simp)] at hE'
      subst hE'
      refine ⟨hL, g, (pHom_iff hm hL g).mp ((homCond_iff hW (not_headPos hm) hi hE g).mp hg)⟩
  · rintro ⟨hL, g, hg⟩
    have hE : IsNeg (mkB m .exN m m) := (isNeg_iff _).mpr ⟨hL, (isBase_m_iff hm (by simp) _).mpr rfl⟩
    exact Or.inr ⟨_, hE, g, (homCond_iff hW (not_headPos hm) hi hE g).mpr ((pHom_iff hm hL g).mpr hg)⟩

end

end Proof
