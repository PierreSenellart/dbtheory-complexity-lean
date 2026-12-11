import Proof.Mem.Present

/-!
# Facts and tuples of well-formed structures
-/

namespace EDF.Mem
open Problem Spec FirstOrder Language DescriptiveComplexity

variable {A : Type} [L.Structure A] [Finite A]

theorem exists_rep (hwf : WFCore A) (hnb : ∀ a : A, ¬ EFBad a) : ∃ x, Rep A x := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let S := FinPresentation.ofStructure (L := L) A
  let g : A ≃[L] Fin S.card := FinPresentation.equivOfStructure A
  have hnb' : ∀ a : Fin S.card, ¬ EFBad a := by
    intro a ha
    exact hnb (g.symm a) ((relMap_iso₁ g.symm _ a).2 ha)
  have hwf' : WFCore (Fin S.card) := by
    have hW : wellFormed A := (wellFormed_iff A).2 (Or.inr hwf)
    rcases (wellFormed_iff _).1 ((wellFormed.iso_invariant g).1 hW) with ⟨a, ha⟩ | h
    · exact absurd ha (hnb' a)
    · exact h
  obtain ⟨q, hqe, hqq, -⟩ := hwf'.2.2.2.2.1
  exact ⟨_, rep_iso g.symm (rep_build hwf' ⟨hqe, hqq⟩ hnb')⟩

variable (hwf : WFCore A) (hnb : ∀ a : A, ¬ EFBad a)
include hwf hnb

theorem exists_atom {a e : A} (hf : EFFactOf a e) (he : EFEx e) : ∃ f, RepFactB a f := by
  obtain ⟨x, hx⟩ := exists_rep hwf hnb
  obtain ⟨-, -, -, exE, valE, hex, hrep⟩ := hx
  obtain ⟨k, hk, rfl⟩ := (hex e).1 he
  obtain ⟨g, -, hg⟩ := (hrep k hk).2.2.2.1 a hf
  exact ⟨_, repFactB_of_repFact hg⟩

theorem exists_tup {e : A} (he : EFEx e) : ∃ t, RepTupB e t := by
  obtain ⟨x, hx⟩ := exists_rep hwf hnb
  obtain ⟨-, -, -, exE, valE, hex, hrep⟩ := hx
  obtain ⟨k, hk, rfl⟩ := (hex e).1 he
  exact ⟨_, repTupB_of_repTup (hrep k hk).2.2.2.2.1⟩

omit hnb in
theorem sym_fun {a s s' : A} (h : EFSym a s) (h' : EFSym a s') : s = s' :=
  hwf.2.2.2.2.2.2.1 a s s' h h'

omit hnb in
theorem sym_num {a s : A} (h : EFSym a s) : EFNum s := hwf.2.2.2.2.2.1 a s h

omit hnb in
theorem arg_num {a m w : A} (h : EFArg a m w) : EFNum m := hwf.2.2.2.2.2.2.2.2.1 a m w h

omit hnb in
theorem arg_fun {a m w w' : A} (h : EFArg a m w) (h' : EFArg a m w') : w = w' :=
  hwf.2.2.2.2.2.2.2.2.2.1 a m w w' h h'

omit hnb in
theorem exists_sym' {a e : A} (hf : EFFactOf a e) (he : EFEx e) : ∃ s, EFSym a s :=
  hwf.2.2.2.2.2.2.2.1 a e hf he

omit hnb in
/-- Two facts with the same relation symbol have arguments at the same positions. -/
theorem same_pos {a a' s : A} (h : EFSym a s) (h' : EFSym a' s) (m : A) :
    (∃ w, EFArg a m w) ↔ (∃ w, EFArg a' m w) :=
  ⟨fun ⟨w, hw⟩ => hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a a' s m w h h' hw,
   fun ⟨w, hw⟩ => hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a' a s m w h' h hw⟩

omit hnb in
/-- Two examples have tuple entries at the same positions. -/
theorem same_tpos {e e' : A} (he : EFEx e) (he' : EFEx e') (m : A) :
    (∃ w, EFTup e m w) ↔ (∃ w, EFTup e' m w) :=
  ⟨fun ⟨w, hw⟩ => hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e e' m w he he' hw,
   fun ⟨w, hw⟩ => hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e' e m w he' he hw⟩

omit hnb in
theorem tup_num {e m w : A} (h : EFTup e m w) : EFNum m := hwf.2.2.2.2.2.2.2.2.2.2.2.1 e m w h

omit hnb in
theorem tup_fun {e m w w' : A} (h : EFTup e m w) (h' : EFTup e m w') : w = w' :=
  hwf.2.2.2.2.2.2.2.2.2.2.2.2.1 e m w w' h h'

end EDF.Mem
