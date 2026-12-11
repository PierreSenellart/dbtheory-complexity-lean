import Proof.FORep

/-!
# The output structure is well formed
-/

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure ATMSpace

set_option linter.unusedSectionVars false

section WF

variable {A : Type} [(Language.turingAlt 2).Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable (gS : tmaOrd.Sentence)

/-- The owner of an argument position. -/
theorem owner (y : B A gS) (a : AT) (j : PJ) (hy : y.1.1 = .pos a j) :
    ∃ c hv, Spec.Arg (mkB gS (.atm a) c hv) y := by
  have hd := dom_of gS y
  rw [hy] at hd
  cases j with
  | fix k =>
    obtain ⟨hk, hv⟩ := hd
    refine ⟨y.1.2, hv, ?_⟩
    rw [arg_iff]
    simp only [mkB, hy, ArgS, true_and]
    intro _ _; rfl
  | cell =>
    obtain ⟨hW, hrow, hcan⟩ := hd
    have hi := cellIdx_eq hW
    have hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a (Function.update y.1.2 a.cellIdx (mn A)) := by
      refine ⟨(rowP_update _ _ _ hW _ _).mpr hrow, fun d hd => ?_⟩
      by_cases e : d = a.cellIdx
      · subst e; simp
      · rw [Function.update_of_ne e]
        exact hcan d (by have : d.val ≠ a.cellIdx.val := fun h => e (Fin.ext h); omega)
    refine ⟨_, hv, ?_⟩
    rw [arg_iff]
    simp only [mkB, hy, ArgS, true_and]
    intro d hd
    have hne : d ≠ a.cellIdx := fun e => by rw [e] at hd; omega
    rw [Function.update_of_ne hne]

theorem arg_tags {x y : B A gS} (h : Spec.Arg x y) :
    ∃ a j, x.1.1 = .atm a ∧ y.1.1 = .pos a j ∧ AgreeK a.k x.1.2 y.1.2 := by
  rw [arg_iff] at h
  obtain ⟨⟨t, c⟩, _⟩ := x
  obtain ⟨⟨t', c'⟩, _⟩ := y
  cases t <;> cases t' <;> simp [ArgS] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨_, _, rfl, rfl, h⟩

theorem posLt_irrefl (a : AT) (j : PJ) (c : Fin 4 → A) : ¬PosLt a j c j c := by
  cases j <;> simp [PosLt]

theorem posLt_trans (a : AT) {j1 j2 j3 : PJ} {c1 c2 c3 : Fin 4 → A} (h1 : PosLt a j1 c1 j2 c2)
    (h2 : PosLt a j2 c2 j3 c3) : PosLt a j1 c1 j3 c3 := by
  cases j1 <;> cases j2 <;> cases j3 <;> simp_all [PosLt]
  · exact lt_trans h1 h2
  · exact lt_trans h1 h2

theorem wf_B : Spec.WF (B A gS) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [lhs_iff, rhs_iff, bitPos_iff]
    obtain ⟨⟨t, c⟩, hx⟩ := x
    cases t with
    | atm a => cases h : a.rhs <;> simp [LhsS, RhsS, h]
    | pos a j =>
      obtain ⟨c', hv, h⟩ := owner gS ⟨(.pos a j, c), hx⟩ a j rfl
      exact Or.inr (Or.inr (Or.inl ⟨_, h⟩))
    | bp b => simp [BitPosS]
  · intro x
    rw [lhs_iff, rhs_iff]
    obtain ⟨⟨t, c⟩, hx⟩ := x
    cases t <;> simp [LhsS, RhsS]
  · intro a x h
    obtain ⟨_, _, -, hy, -⟩ := arg_tags gS h
    rw [lhs_iff, rhs_iff, bitPos_iff, hy]
    simp [LhsS, RhsS, BitPosS]
  · intro x h
    rw [bitPos_iff] at h
    rw [lhs_iff, rhs_iff]
    obtain ⟨⟨t, c⟩, hx⟩ := x
    cases t <;> simp_all [LhsS, RhsS, BitPosS]
  · intro a p h
    obtain ⟨a', _, hx, -, -⟩ := arg_tags gS h
    rw [lhs_iff, rhs_iff, hx]
    cases h : a'.rhs <;> simp [LhsS, RhsS, h]
  · rintro a a' p ⟨h, h'⟩
    obtain ⟨b, j, hx, hy, hag⟩ := arg_tags gS h
    obtain ⟨b', j', hx', hy', hag'⟩ := arg_tags gS h'
    rw [hy] at hy'
    simp only [OT.pos.injEq] at hy'
    obtain ⟨rfl, rfl⟩ := hy'
    have hv := dom_of gS a
    have hv' := dom_of gS a'
    rw [hx] at hv
    rw [hx'] at hv'
    apply Subtype.ext
    refine Prod.ext (hx.trans hx'.symm) (funext fun d => ?_)
    by_cases hd : d.val < b.k
    · exact (hag d hd).trans (hag' d hd).symm
    · exact (hv.2 d (by omega)).trans (hv'.2 d (by omega)).symm
  · intro p h
    rw [isVar_iff] at h
    obtain ⟨⟨t, c⟩, hx⟩ := p
    cases t with
    | pos a j =>
      obtain ⟨c', hv, h⟩ := owner gS ⟨(.pos a j, c), hx⟩ a j rfl
      exact ⟨_, h⟩
    | _ => simp [IsVarS] at h
  · intro x b h
    rw [bit_iff] at h
    rw [bitPos_iff, bitPos_iff]
    obtain ⟨⟨t, c⟩, _⟩ := x
    obtain ⟨⟨t', c'⟩, _⟩ := b
    cases t <;> cases t' <;> simp_all [BitS, BitPosS]
  · intro x y h
    rw [lt_iff] at h
    rw [bitPos_iff, bitPos_iff]
    obtain ⟨⟨t, c⟩, hx⟩ := x
    obtain ⟨⟨t', c'⟩, hy⟩ := y
    cases t with
    | bp b =>
      cases t' with
      | bp b' => left; simp [BitPosS]
      | _ => simp [LtS] at h
    | pos a j =>
      cases t' with
      | pos a' j' =>
        right
        simp only [LtS] at h
        obtain ⟨rfl, hag, -⟩ := h
        obtain ⟨c0, hv, harg⟩ := owner gS ⟨(.pos a j, c), hx⟩ a j rfl
        have harg' := (arg_iff gS _ _).mp harg
        refine ⟨_, harg, (arg_iff gS _ (⟨(.pos a j', c'), hy⟩ : B A gS)).mpr ?_⟩
        simp only [mkB, ArgS, true_and] at harg' ⊢
        intro d hd
        exact (harg' d hd).trans (hag d hd)
      | _ => simp [LtS] at h
    | atm a => simp [LtS] at h
  · intro x h
    rw [lt_iff] at h
    obtain ⟨⟨t, c⟩, _⟩ := x
    cases t with
    | bp b => simp [LtS] at h
    | pos a j =>
      simp only [LtS] at h
      exact posLt_irrefl _ _ _ h.2.2
    | atm a => simp [LtS] at h
  · rintro x y z ⟨h1, h2⟩
    rw [lt_iff] at h1 h2 ⊢
    obtain ⟨⟨t, c⟩, _⟩ := x
    obtain ⟨⟨t', c'⟩, _⟩ := y
    obtain ⟨⟨t'', c''⟩, _⟩ := z
    cases t with
    | bp b =>
      cases t' with
      | bp b' =>
        cases t'' with
        | bp b'' =>
          simp only [LtS] at h1 h2 ⊢
          rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
          · exact Or.inl (lt_trans h1 h2)
          · exact Or.inl h1
          · exact Or.inl h2
          · exact Or.inr ⟨rfl, lt_trans h1 h2⟩
        | _ => simp [LtS] at h2
      | _ => simp [LtS] at h1
    | pos a j =>
      cases t' with
      | pos a' j' =>
        cases t'' with
        | pos a'' j'' =>
          simp only [LtS] at h1 h2 ⊢
          obtain ⟨rfl, hag1, hp1⟩ := h1
          obtain ⟨rfl, hag2, hp2⟩ := h2
          exact ⟨rfl, fun d hd => (hag1 d hd).trans (hag2 d hd), posLt_trans _ hp1 hp2⟩
        | _ => simp [LtS] at h2
      | _ => simp [LtS] at h1
    | atm a => simp [LtS] at h1
  · rintro x y ⟨hx, hy⟩
    rcases lt_trichotomy (bkey x.1) (bkey y.1) with h | h | h
    · exact Or.inr (Or.inl ((lt_bp_iff gS hx hy).mpr h))
    · exact Or.inl (bkey_inj gS hx hy h)
    · exact Or.inr (Or.inr ((lt_bp_iff gS hy hx).mpr h))
  · rintro a x y ⟨hx, hy⟩
    obtain ⟨b, j, ha, -, -⟩ := arg_tags gS hx
    have hv := dom_of gS a
    rw [ha] at hv
    have e : a = mkB gS (.atm b) a.1.2 hv := Subtype.ext (Prod.ext ha rfl)
    rw [e] at hx hy
    obtain ⟨i, rfl⟩ := (arg_posEl gS b _ hv x).mp hx
    obtain ⟨i', rfl⟩ := (arg_posEl gS b _ hv y).mp hy
    rcases lt_trichotomy i i' with h | rfl | h
    · exact Or.inr (Or.inl ((lt_posEl gS b _ hv i i').mpr h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((lt_posEl gS b _ hv i' i).mpr h))
  · rintro b ⟨hb, hmax⟩
    have hpv : ValidName (Mc A) (mn A) (.pred .W) (zc (mn A)) := ⟨trivial, fun _ _ => rfl⟩
    have htop := bitPos_bpEl gS _ _ hpv
    have hbt : b = bpEl gS (.pred .W) (zc (mn A)) hpv := by
      by_contra hne
      apply hmax _ htop
      rw [lt_bp_iff gS hb htop]
      obtain ⟨b', hb'⟩ := bitPos_tag gS hb
      obtain ⟨⟨t, c⟩, hd⟩ := b
      simp only at hb'
      subst hb'
      have hdv : ValidName (Mc A) (mn A) b' c := dom_of gS ⟨(.bp b', c), hd⟩
      by_cases e : b' = .pred .W
      · subst e
        have : c = zc (mn A) := funext fun d => hdv.2 d (Nat.zero_le _)
        subst this
        exact absurd rfl hne
      · simp only [bkey, bpEl, mkB, Prod.Lex.toLex_lt_toLex]
        exact Or.inl (code_lt_W e)
    have hvU : ValidAtom (Mc A) (mn A) (A ⊨ gS) .hU (zc (mn A)) := ⟨trivial, fun _ _ => rfl⟩
    refine ⟨mkB gS (.atm .hU) (zc (mn A)) hvU, ?_⟩
    rw [hbt, bit_iff]
    simp [mkB, bpEl, BitS, AT.pred]

end WF

end Proof
