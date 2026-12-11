import Proof.FO.Syn
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute

/-!
# Membership in NL (Section 4.1)

The yes-instances of `WhyMinimal_PT[Q]` are defined, on the word structure of their encoding,
by one FO(TC) sentence: the input conditions, derivability of `R(t̄)` from `D'`, and
non-derivability from every `D' \ {α}` (Lemma 4.3, valid for every class of proof trees by
Proposition 4.1). FO(TC) model checking is in NL, and the word structure of the encoding is
computed in logarithmic space.
-/

namespace WM.FO
open Problem Turing Turing.MultiTapeTM Cslib.Logic Cslib.Logic.FO Cslib.Complexity

/-- The candidate facts. -/
def plainX : F (Fin 2) := ap CFactF ![0]

/-- The candidate facts other than the one at the second variable. -/
def exclX : F (Fin 2) := andF (ap CFactF ![0]) (notF (ap eqA ![0, 1]))

variable (q : Param) {i : Instance}

local notation "MI" => WS (Spec.enc i) (two_le_length_enc i)

theorem xspec_plain (hD : DatabaseOver i.database (edb q.program))
    (hC : i.candidate ⊆ i.database) (pa : MI) :
    XSpec q i (i.candidate : Set Fact) plainX pa where
  hD := hD
  hXD := fun f hf => hC hf
  x1 := fun p hp => cfact_frame i (by simpa [plainX] using hp)
  x2 := fun f hf => by
    obtain ⟨p, hp, hfr⟩ := cfact_of_mem i hf
    exact ⟨p, by simpa [plainX] using hp, hfr⟩

theorem xspec_excl (hD : DatabaseOver i.database (edb q.program))
    (hC : i.candidate ⊆ i.database) {pa : MI} {α : Fact} (hpa : Sat (MI) CFactF ![pa])
    (hα : FrameAt (Spec.enc i) pa.val 1 (Spec.encFact α)) :
    XSpec q i ((i.candidate : Set Fact) \ {α}) exclX pa where
  hD := hD
  hXD := fun f hf => hC hf.1
  x1 := fun p hp => by
    simp only [exclX, sat_andF, sat_ap, comp_vec1, comp_vec2, sat_notF, sat_eqA,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hp
    obtain ⟨hp, hne⟩ := hp
    obtain ⟨f, hf, hfr⟩ := cfact_frame i (by simpa using hp)
    refine ⟨f, ⟨hf, fun he => ?_⟩, hfr⟩
    rw [Set.mem_singleton_iff] at he
    subst he
    exact hne (cfact_pos_unique i (by simpa using hp) hpa hfr hα)
  x2 := fun f hf => by
    obtain ⟨p, hp, hfr⟩ := cfact_of_mem i hf.1
    refine ⟨p, ?_, hfr⟩
    simp only [exclX, sat_andF, sat_ap, comp_vec1, comp_vec2, sat_notF, sat_eqA,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by simpa using hp, fun he => hf.2 ?_⟩
    rw [Set.mem_singleton_iff]
    exact fact_unique i (by omega) hfr (he ▸ hα)

/-- The sentence defining the yes-instances. -/
noncomputable def phi : F Empty :=
  andF (synDF q) (andF (synTF q) (andF synCF (andF (exF (ap (provF q plainX) ![none]))
    (allF (impF (ap CFactF ![none]) (notF (ap (provF q exclX) ![none])))))))

theorem sat_phi : Sat (MI) (phi q) Empty.elim ↔ IsYes q i := by
  simp only [phi, sat_andF, sat_exF, sat_allF, sat_impF, sat_notF, sat_ap, comp_vec1,
    Option.elim]
  rw [sat_synDF, sat_synCF]
  unfold IsYes
  rw [inWhyMin_iff q.wellFormed]
  constructor
  · rintro ⟨hD, hT, hC, ⟨pa, hprov⟩, hall⟩
    obtain ⟨hlen, hdom⟩ := (sat_synTF q hD).mp hT
    refine ⟨hD, hlen, hdom, hC, (provF_iff (xspec_plain q hD hC pa) hlen hdom).mp hprov,
      fun α hα hd => ?_⟩
    obtain ⟨p, hp, hfr⟩ := cfact_of_mem i hα
    exact hall p hp ((provF_iff (xspec_excl q hD hC hp hfr) hlen hdom).mpr hd)
  · rintro ⟨hD, hlen, hdom, hC, hd, hnd⟩
    refine ⟨hD, (sat_synTF q hD).mpr ⟨hlen, hdom⟩, hC, ⟨⟨0, by
      have := two_le_length_enc i; rw [size_MI]; omega⟩, (provF_iff (xspec_plain q hD hC _)
        hlen hdom).mpr hd⟩, fun p hp hprov => ?_⟩
    obtain ⟨α, hα, hfr⟩ := cfact_frame i hp
    exact hnd α hα ((provF_iff (xspec_excl q hD hC hp hfr) hlen hdom).mp hprov)

/-- The ordered query defined by the sentence. -/
def K : Ordered.Query Lw := {M | Sat M (phi q) Empty.elim}

theorem tcDefinable : Ordered.TCDefinable (K q) := ⟨phi q, fun _ => Iff.rfl⟩

/-- The word structure of the encoding, as an encoded structure. -/
def red (i : Instance) : EncodedStructure := ((Spec.enc i).length, [Spec.enc i])

theorem computable_red : ComputableInLogSpace red Spec.enc encStructure := by
  have hw : ComputableInLogSpace (fun i : Instance => Spec.enc i) Spec.enc encBits :=
    ComputableInLogSpace.of_eq fun _ => rfl
  exact ComputableInLogSpace.pair (ComputableInLogSpace.bitsLength.comp hw)
    (ComputableInLogSpace.listSingleton.comp hw)

theorem mem_red_iff (i : Instance) : red i ∈ (K q).encodedLanguage vw ↔ IsYes q i := by
  rw [← sat_phi q]
  constructor
  · rintro ⟨-, hn, h⟩
    exact h
  · intro h
    refine ⟨⟨rfl, fun j => ?_⟩, two_le_length_enc i, h⟩
    have hj : j.val = 0 := by have := j.isLt; change _ < 1 at this; omega
    have ha : vw.arity j = 1 := rfl
    rw [ha, hj, pow_one]
    rfl

/-- **Membership in NL.** -/
theorem mem_NL : {i | IsYes q i} ∈ NL Spec.enc :=
  LogSpaceReducible.mem_NL ⟨red, computable_red, fun i => (mem_red_iff q i).symm⟩
    (Ordered.TCDefinable.encodedLanguage_mem_NL (tcDefinable q) vw)

end WM.FO
