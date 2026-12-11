import Proof.MemMain

/-!
# Membership in coNEXPTIME
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

open Classical

attribute [local instance] xStr

section Claims

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] [Nonempty A] [Fintype A]

theorem wfms_iff (hw : WF A) {qb : A} (hqb : Qry qb) : WFMs A ↔ WFM qb := by
  have harg := hw.2.2.2.2.1
  have htup := hw.2.2.2.2.2
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v hv => ?_, fun α β ⟨b, hb, hα⟩ ⟨b', hb', hβ⟩ he => ?_, fun b hb => ?_⟩
    · rw [exS_tuple, mem_listOf hw htup] at hv
      obtain ⟨o, ho, rfl⟩ := hv
      obtain ⟨a, o', ha, ho', hs⟩ := h1 qb o hqb ho
      exact ⟨atomOf a, exS_facts.mpr ⟨a, ha, rfl⟩,
        (mem_listOf hw harg a _).mpr ⟨o', ho', ((sameV_iff hw).mp hs).symm⟩⟩
    · obtain ⟨a, ha, rfl⟩ := exS_facts.mp hα
      obtain ⟨a', ha', rfl⟩ := exS_facts.mp hβ
      exact (sameL_iff hw harg).mp (h2 b b' a a' hb hb' ha ha' ((sameV_iff hw).mpr he))
    · rw [exS_tuple, exS_tuple]
      exact (sameL_iff hw htup).mp (h3 qb b hqb hb)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun q o hq ho => ?_, fun b b' a a' hb hb' ha ha' hs => ?_, fun q b hq hb => ?_⟩
    · rw [qry_unique hw hq hqb] at ho ⊢
      have hv : valOf o ∈ (exS qb).tuple := (mem_listOf hw htup qb _).mpr ⟨o, ho, rfl⟩
      obtain ⟨α, hα, hv'⟩ := h1 _ hv
      obtain ⟨a, ha, rfl⟩ := exS_facts.mp hα
      obtain ⟨o', ho', he⟩ := (mem_listOf hw harg a _).mp hv'
      exact ⟨a, o', ha, ho', (sameV_iff hw).mpr he.symm⟩
    · exact (sameL_iff hw harg).mpr (h2 _ _ ⟨b, hb, exS_facts.mpr ⟨a, ha, rfl⟩⟩
        ⟨b', hb', exS_facts.mpr ⟨a', ha', rfl⟩⟩ ((sameV_iff hw).mp hs))
    · rw [qry_unique hw hq hqb]
      have := h3 b hb
      rw [exS_tuple, exS_tuple] at this
      exact (sameL_iff hw htup).mpr this

theorem bad_iff : (∃ s : XM A, RelMap rBad ![s]) ↔ (¬WF A ∨ ¬WFMs A) := by
  constructor
  · rintro ⟨s, hs⟩; exact ((rm_bad s).mp hs).2
  · intro h; exact ⟨mkS (Classical.arbitrary A), (rm_bad _).mpr ⟨rfl, h⟩⟩

theorem safe_iff (hw : WF A) (hm : WFMs A) {qb : A} (hqb : Qry qb) :
    (∀ f s : XM A, RelMap rTupOf ![f, s] →
      ∃ c f' s', RelMap rArgOf ![f', c, s'] ∧ RelMap rEqv ![f, f']) ↔
    ProdSafe (GF (M := A)) (exS qb).tuple.length := by
  let b₀ : FB A := ⟨qb, Or.inl hqb⟩
  constructor
  · intro h p hp
    rw [exS_tuple] at hp
    obtain ⟨f, s, hfs, hrk⟩ := vpoint_tup hw hm hqb hp
    obtain ⟨c, f', s', ha, he⟩ := h f s hfs
    obtain ⟨⟨-, hc, -⟩, hpt, hb⟩ := (argOf_iff f' c s').mp ha
    refine ⟨_, _, choiceOf c, choice_ok hw hc b₀, rank (elemOf s'),
      entry_lt hw (hb b₀).1 (hb b₀).2 hpt, ?_⟩
    rw [← vals_argOf hw ha, ← vals_of_eqv hw he, vals_tupOf hw hfs, hrk]
  · intro hps f s hfs
    obtain ⟨⟨hf, -⟩, hpt, hb⟩ := (tupOf_iff f s).mp hfs
    have hlt : rank (elemOf s) < (exS qb).tuple.length := by
      rw [exS_tuple]; exact entry_lt hw (hb b₀).1 (hb b₀).2 hpt
    obtain ⟨R, m, c', hch, p', hp', heq⟩ := hps _ hlt
    obtain ⟨c, hc, rfl⟩ := choice_back hw hch
    have hm' : (listOf cgArg (fnOf c b₀)).length = m := (hch b₀).2.2
    obtain ⟨f', s', ha, hrk'⟩ := vpoint_arg hw hc b₀ (i := p') (by rw [hm']; exact hp')
    obtain ⟨⟨hf', -, -⟩, -, -⟩ := (argOf_iff f' c s').mp ha
    refine ⟨c, f', s', ha, eqv_of_vals hw hf hf' ?_⟩
    rw [vals_tupOf hw hfs, vals_argOf hw ha, hrk', heq]

/-- The homomorphism part of the kernel. -/
def HomK (ρH : xBlock.Assignment (XM A)) : Prop :=
  ∃ sb : XM A, RelMap rNb ![sb] ∧
    (∀ f : XM A, ((∃ c s, RelMap rArgOf ![f, c, s]) ∨
      (∃ s, RelMap rTupOf ![f, s])) → ∃ so, Rr ρH f so) ∧
    (∀ f f' so so' : XM A, Rr ρH f so ∧ Rr ρH f' so' ∧ RelMap rEqv ![f, f'] →
      RelMap rSamev ![so, so']) ∧
    (∀ c : XM A, RelMap rIsC ![c] →
      ∃ sa, RelMap rFact ![c, sb, sa] ∧
        ∀ f sp so, RelMap rArgOf ![f, c, sp] ∧ Rr ρH f so →
          ∃ so', RelMap rArgAt ![so', sa, sp] ∧
            RelMap rSamev ![so, so']) ∧
    (∀ f sp so : XM A, RelMap rTupOf ![f, sp] ∧ Rr ρH f so →
      ∃ so', RelMap rTupAt ![so', sb, sp] ∧
        RelMap rSamev ![so, so'])

theorem kernelP_iff (ρH : xBlock.Assignment (XM A)) :
    KernelP ρH ↔ (∃ s : XM A, RelMap rBad ![s]) ∨
      (¬∀ f s : XM A, RelMap rTupOf ![f, s] →
        ∃ c f' s', RelMap rArgOf ![f', c, s'] ∧ RelMap rEqv ![f, f']) ∨ HomK ρH := Iff.rfl

end Claims

end Proof
