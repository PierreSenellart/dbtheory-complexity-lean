import Proof.Atoms2

/-!
# The interpreted structure is well formed
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Rd

open DescriptiveComplexity FirstOrder Language Structure Enc Fm Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

instance : Finite (B A) := RelFOInterpretation.mapRel_finite interp A

theorem var_eq {x : B A} {v : VT} (h : tg x = .var v) : x = varE v := by
  have hd := dom_of x
  rw [h] at hd
  exact B_ext h (eq_m0 hd.1) (eq_m0 hd.2)

theorem bound_eq {x : B A} (h : tg x = .bound) : x = boundE := by
  have hd := dom_of x
  rw [h] at hd
  exact B_ext h (eq_m0 hd.1) (eq_m0 hd.2)

theorem atom_eq {x : B A} {a : AT} (h : tg x = .atom a) (ha : a ≠ .LD) : x = atE a ha := by
  have hd := dom_of x
  rw [h] at hd
  cases a <;> first
    | exact absurd rfl ha
    | exact B_ext h (eq_m0 hd.1) (eq_m0 hd.2)

theorem atomLD_eq {x : B A} (h : tg x = .atom .LD) : ∃ hd, x = atD (c0 x) hd := by
  have hd := dom_of x
  rw [h] at hd
  exact ⟨hd.1, B_ext h rfl (eq_m0 hd.2)⟩

theorem wfProp : WFProp (B A) := by
  refine ⟨fun p hp => absurd hp (pos_iff p), fun p _ _ hp => absurd hp (pos_iff p),
    fun p _ hp => absurd hp (pos_iff p), fun p hp => absurd hp (pos_iff p), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha⟩ := (atom_iff e).mp he
    refine ⟨varE (srcV a), (src_iff e _).mpr ⟨a, ha, rfl⟩, fun y hy => ?_⟩
    obtain ⟨a', ha', hy'⟩ := (src_iff e y).mp hy
    rw [ha] at ha'
    cases ha'
    exact var_eq hy'
  · intro e he
    obtain ⟨a, ha⟩ := (atom_iff e).mp he
    refine ⟨varE (tgtV a), (tgt_iff e _).mpr ⟨a, ha, rfl⟩, fun y hy => ?_⟩
    obtain ⟨a', ha', hy'⟩ := (tgt_iff e y).mp hy
    rw [ha] at ha'
    cases ha'
    exact var_eq hy'
  · intro x e hx
    obtain ⟨st, a, hxt, he, hsta, -⟩ := (initOf_iff x e).mp hx
    exact ⟨x, (initState_iff x x).mpr ⟨st, hxt, hxt, rfl⟩, (stateOf_iff x e).mpr ⟨st, a, hxt, he, hsta⟩⟩
  · intro x e hx
    obtain ⟨st, a, hxt, he, hsta, -⟩ := (finalOf_iff x e).mp hx
    exact ⟨x, (finalState_iff x x).mpr ⟨st, hxt, hxt, rfl⟩,
      (stateOf_iff x e).mpr ⟨st, a, hxt, he, hsta⟩⟩
  · intro t e ht
    obtain ⟨st, l, a, htt, he, hsta, rs, x, y, hdx, hy, hstep, hrs⟩ := (transOf_iff t e).mp ht
    have hdt := dom_of t
    rw [htt] at hdt
    refine ⟨⟨mkB (.st st) (c0 t) (m0 A) ⟨hdt.1, m0_le⟩, (transSrc_iff t _).mpr ⟨st, l, htt, rfl, rfl⟩,
      (stateOf_iff _ e).mpr ⟨st, a, rfl, he, hsta⟩⟩,
      ⟨mkB (.ltr l) (c1 t) (m0 A) ⟨hdt.2, m0_le⟩, (transLetter_iff t _).mpr ⟨st, l, htt, rfl, rfl⟩,
        (letter_iff _).mpr ⟨l, rfl⟩⟩,
      ⟨mkB (.st rs) x y ⟨hdx, hy⟩, (transTgt_iff t _).mpr ⟨st, l, rs, htt, rfl, hstep⟩,
        (stateOf_iff _ e).mpr ⟨rs, a, rfl, he, hrs⟩⟩⟩

theorem wellFormed_B : wellFormed (B A) := wellFormed_iff.mpr wfProp

end Rd
