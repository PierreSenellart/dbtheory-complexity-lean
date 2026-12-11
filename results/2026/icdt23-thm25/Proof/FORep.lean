import Proof.FONames

/-!
# The output structure represents the built instance

The argument positions of an atom element are enumerated in their order (`posEl`); with the
one-hot naming `N0`, every atom element denotes its atom (`denotes_atm`), and the output
structure represents `inst` (`represents_inst`).
-/

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure ATMSpace

set_option linter.unusedSectionVars false

/-- Counting along an enumeration. -/
theorem card_enum {β : Type} [Finite β] (P : β → Prop) (R : β → β → Prop) {m : ℕ}
    (π : Fin m → β) (hP : ∀ y, P y ↔ ∃ i, π i = y) (hR : ∀ i j, R (π i) (π j) ↔ i < j) :
    Nat.card {y // P y} = m ∧ ∀ k, Nat.card {y // P y ∧ R y (π k)} = k.val := by
  have hinj : Function.Injective π := by
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := (hR i j).mpr hl; rw [h] at this; exact lt_irrefl j ((hR j j).mp this)
    · have := (hR j i).mpr hl; rw [h] at this; exact lt_irrefl j ((hR j j).mp this)
  constructor
  · have hb : Function.Bijective (fun i : Fin m => (⟨π i, (hP _).mpr ⟨i, rfl⟩⟩ : {y // P y})) :=
      ⟨fun i j h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ =>
        let ⟨i, hi⟩ := (hP y).mp hy; ⟨i, Subtype.ext hi⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro k
    have hb : Function.Bijective (fun i : Fin k.val =>
        (⟨π (Fin.castLE k.isLt.le i), (hP _).mpr ⟨_, rfl⟩, (hR _ _).mpr (by
          show (i : ℕ) < k; exact i.isLt)⟩ : {y // P y ∧ R y (π k)})) := by
      refine ⟨fun i j h => ?_, fun ⟨y, hy, hr⟩ => ?_⟩
      · have := hinj (congrArg Subtype.val h)
        exact Fin.castLE_injective _ this
      · obtain ⟨i, rfl⟩ := (hP y).mp hy
        have hik : i < k := (hR i k).mp hr
        exact ⟨⟨i.val, hik⟩, Subtype.ext rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem nFix_le (a : AT) : a.pred.nFix ≤ 5 := by
  cases a <;> simp [AT.pred, PredT.nFix]

section Rep

variable {A : Type} [(Language.turingAlt 2).Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable (gS : tmaOrd.Sentence)

/-- The number of argument positions. -/
def nPos (A : Type) [Fintype A] (a : AT) : ℕ :=
  a.pred.nFix + if a.pred = .W then Fintype.card A else 0

theorem W_of_ge {a : AT} {k : ℕ} (h1 : a.pred.nFix ≤ k) (h2 : k < nPos A a) : a.pred = .W := by
  unfold nPos at h2
  by_contra hW
  rw [if_neg hW] at h2
  omega

theorem lt_card_of {a : AT} {k : ℕ} (h1 : a.pred.nFix ≤ k) (h2 : k < nPos A a) :
    k - a.pred.nFix < Fintype.card A := by
  unfold nPos at h2
  rw [if_pos (W_of_ge h1 h2)] at h2
  omega

theorem dom_cell {a : AT} {c : Fin 4 → A} (hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a c)
    (hW : a.pred = .W) (p : A) :
    DomS (Mc A) (mn A) (A ⊨ gS) (.pos a .cell) (Function.update c a.cellIdx p) := by
  refine ⟨hW, (rowP_update _ _ _ hW c p).mpr hv.1, fun d hd => ?_⟩
  have hi := cellIdx_eq hW
  have hne : d ≠ a.cellIdx := fun h => by rw [h] at hd; omega
  rw [Function.update_of_ne hne]
  exact hv.2 d (by omega)

/-- The argument positions of an atom, in order. -/
noncomputable def posEl (a : AT) (c : Fin 4 → A) (hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a c)
    (k : Fin (nPos A a)) : B A gS :=
  if h : k.val < a.pred.nFix then
    mkB gS (.pos a (.fix ⟨k.val, by have := nFix_le a; omega⟩)) c ⟨h, hv⟩
  else
    mkB gS (.pos a .cell)
      (Function.update c a.cellIdx (ordE A ⟨k.val - a.pred.nFix, lt_card_of (by omega) k.isLt⟩))
      (dom_cell gS hv (W_of_ge (by omega) k.isLt) _)

theorem agree_update {a : AT} (hW : a.pred = .W) (c : Fin 4 → A) (p : A) :
    AgreeK a.k c (Function.update c a.cellIdx p) := by
  intro d hd
  have hi := cellIdx_eq hW
  have hne : d ≠ a.cellIdx := fun h => by rw [h] at hd; omega
  rw [Function.update_of_ne hne]

theorem arg_posEl (a : AT) (c : Fin 4 → A) (hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a c)
    (y : B A gS) : Spec.Arg (mkB gS (.atm a) c hv) y ↔ ∃ k, posEl gS a c hv k = y := by
  rw [arg_iff]
  constructor
  · obtain ⟨⟨t, c'⟩, hy⟩ := y
    intro h
    simp only [mkB] at h
    cases t with
    | atm => simp [ArgS] at h
    | bp => simp [ArgS] at h
    | pos a' j =>
      obtain ⟨rfl, hag⟩ := h
      have hd := (realize_domF gS _ _).mp hy
      cases j with
      | fix k =>
        obtain ⟨hk, hv'⟩ := hd
        have e : c' = c := funext fun d => by
          by_cases hd : d.val < a.k
          · exact (hag d hd).symm
          · exact (hv'.2 d (by omega)).trans (hv.2 d (by omega)).symm
        subst e
        refine ⟨⟨k.val, by unfold nPos; omega⟩, ?_⟩
        apply Subtype.ext
        simp [posEl, hk, mkB]
      | cell =>
        obtain ⟨hW, -, hcan⟩ := hd
        have hi := cellIdx_eq hW
        have e : c' = Function.update c a.cellIdx (c' a.cellIdx) := funext fun d => by
          by_cases hd : d = a.cellIdx
          · subst hd; simp
          · rw [Function.update_of_ne hd]
            have hd' : d.val ≠ a.k := fun h => hd (Fin.ext (h.trans hi.symm))
            by_cases hlt : d.val < a.k
            · exact (hag d hlt).symm
            · exact (hcan d (by omega)).trans (hv.2 d (by omega)).symm
        refine ⟨⟨a.pred.nFix + ((ordE A).symm (c' a.cellIdx)).val, by
          unfold nPos; rw [if_pos hW]; have := ((ordE A).symm (c' a.cellIdx)).isLt; omega⟩, ?_⟩
        apply Subtype.ext
        simp only [posEl, mkB, dif_neg (show ¬(a.pred.nFix + _ < a.pred.nFix) by omega)]
        rw [e]
        simp
  · rintro ⟨k, rfl⟩
    unfold posEl
    split_ifs with hk
    · simp [mkB, ArgS, AgreeK]
    · simp only [mkB, ArgS, true_and]
      exact agree_update (W_of_ge (by omega) k.isLt) c _

theorem lt_posEl (a : AT) (c : Fin 4 → A) (hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a c)
    (i j : Fin (nPos A a)) : Spec.Lt (posEl gS a c hv i) (posEl gS a c hv j) ↔ i < j := by
  rw [lt_iff]
  unfold posEl
  split_ifs with hi hj hj
  · simp only [mkB, LtS, PosLt, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun _ _ => rfl, h⟩⟩
  · simp only [mkB, LtS, PosLt, true_and, and_true]
    refine ⟨fun _ => ?_, fun _ => agree_update (W_of_ge (by omega) j.isLt) c _⟩
    rw [Fin.lt_def]; omega
  · simp only [mkB, LtS, PosLt, true_and, and_false, false_iff, not_lt, Fin.le_def]
    omega
  · have hW := W_of_ge (A := A) (by omega) i.isLt
    simp only [mkB, LtS, PosLt, true_and, Function.update_self]
    constructor
    · rintro ⟨-, h⟩
      rw [OrderIso.lt_iff_lt, Fin.lt_def] at h
      rw [Fin.lt_def]; simp at h; omega
    · intro h
      refine ⟨fun d hd => ?_, ?_⟩
      · have hi' := cellIdx_eq hW
        have hne : d ≠ a.cellIdx := fun e => by rw [e] at hd; omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      · rw [OrderIso.lt_iff_lt, Fin.lt_def]
        rw [Fin.lt_def] at h; simp; omega

theorem termDen_of (y : B A gS) (a : AT) (j : PJ) (hy : y.1.1 = .pos a j) :
    Spec.TermDen y (mkT (mn A) (N0 gS) (colOf a j) y.1.2) := by
  have hd := dom_of gS y
  rw [hy] at hd
  have hvn := name_valid _ _ _ hd
  have hnum : Spec.NumVal y (N0 gS (colOf a j).b (mkName (mn A) (colOf a j).src y.1.2)) := by
    rw [N0_valid gS hvn]
    refine numVal_onehot gS (bitPos_bpEl gS _ _ hvn) fun b _ => ?_
    rw [bit_iff, hy]
    obtain ⟨⟨t, c⟩, hb⟩ := b
    constructor
    · intro h
      cases t <;> simp [BitS] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro h
      have := congrArg (fun z : B A gS => z.1) h
      simp only [bpEl, mkB, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rfl, rfl⟩
  unfold mkT
  have hiv : Spec.IsVar y ↔ (colOf a j).isVar = true := by
    rw [isVar_iff, hy]; rfl
  split_ifs with h
  · exact ⟨hiv.mpr h, hnum⟩
  · exact ⟨fun h' => h (hiv.mp h'), hnum⟩

theorem denotes_atm (a : AT) (c : Fin 4 → A) (hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a c) :
    Spec.Denotes (mkB gS (.atm a) c hv) (atomOf (mn A) (N0 gS) a c) := by
  have hpv : ValidName (Mc A) (mn A) (.pred a.pred) (zc (mn A)) := ⟨trivial, fun _ _ => rfl⟩
  constructor
  · show Spec.NumVal _ (N0 gS (.pred a.pred) (zc (mn A)))
    rw [N0_valid gS hpv]
    refine numVal_onehot gS (bitPos_bpEl gS _ _ hpv) fun b _ => ?_
    rw [bit_iff]
    obtain ⟨⟨t, c'⟩, hb⟩ := b
    constructor
    · intro h
      cases t <;> simp [BitS, mkB] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro h
      have := congrArg (fun z : B A gS => z.1) h
      simp only [bpEl, mkB, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rfl, rfl⟩
  · -- the arguments
    have hlen : (atomOf (mn A) (N0 gS) a c).args.length = nPos A a := by
      simp only [atomOf, List.length_append, List.length_ofFn, nPos]
      split_ifs <;> simp
    have henum := card_enum (fun y => Spec.Arg (mkB gS (.atm a) c hv) y) Spec.Lt
      (posEl gS a c hv) (arg_posEl gS a c hv) (lt_posEl gS a c hv)
    refine ⟨henum.1.trans hlen.symm, fun k hk => ⟨?_, ?_⟩⟩
    · exact ⟨posEl gS a c hv ⟨k, hlen ▸ hk⟩, (arg_posEl gS a c hv _).mpr ⟨_, rfl⟩,
        henum.2 ⟨k, hlen ▸ hk⟩⟩
    · intro p hp hr
      obtain ⟨i, rfl⟩ := (arg_posEl gS a c hv p).mp hp
      have hik : i.val = k := by
        have := henum.2 i
        unfold Spec.ArgRank at hr
        rw [← hr, ← this]
      subst hik
      unfold posEl
      split_ifs with h
      · have := termDen_of gS (mkB gS (.pos a (.fix ⟨i.val, by have := nFix_le a; omega⟩)) c
          ⟨h, hv⟩) a _ rfl
        convert this using 1
        simp only [atomOf, mkB]
        rw [List.getElem_append_left (by simp; exact h), List.getElem_ofFn]
        simp [colOf, h]
      · have hW := W_of_ge (A := A) (by omega) i.isLt
        have := termDen_of gS (mkB gS (.pos a .cell)
          (Function.update c a.cellIdx (ordE A ⟨i.val - a.pred.nFix,
            lt_card_of (by omega) i.isLt⟩)) (dom_cell gS hv hW _)) a .cell rfl
        convert this using 1
        have hge : a.pred.nFix ≤ i.val := by omega
        simp only [atomOf, mkB]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [hW, if_true, List.getElem_ofFn, List.length_ofFn]
        simp [colOf, hW]

theorem represents_inst : Spec.Represents (B A gS) (inst (Mc A) (mn A) (A ⊨ gS) (N0 gS)) := by
  constructor
  · intro t
    rw [mem_inst_lhs]
    constructor
    · rintro ⟨a, c, hv, hr, rfl⟩
      exact ⟨mkB gS (.atm a) c hv, (lhs_iff gS _).mpr hr, denotes_atm gS a c hv⟩
    · rintro ⟨x, hx, hd⟩
      rw [lhs_iff] at hx
      obtain ⟨⟨t', c⟩, hdom⟩ := x
      cases t' <;> simp [LhsS] at hx
      rename_i a
      have hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a c := dom_of gS ⟨(OT.atm a, c), hdom⟩
      exact ⟨a, c, hv, hx, Spec.denotes_unique (denotes_atm gS a c hv) hd⟩
  · intro t
    rw [mem_inst_rhs]
    constructor
    · rintro ⟨a, c, hv, hr, rfl⟩
      exact ⟨mkB gS (.atm a) c hv, (rhs_iff gS _).mpr hr, denotes_atm gS a c hv⟩
    · rintro ⟨x, hx, hd⟩
      rw [rhs_iff] at hx
      obtain ⟨⟨t', c⟩, hdom⟩ := x
      cases t' <;> simp [RhsS] at hx
      rename_i a
      have hv : ValidAtom (Mc A) (mn A) (A ⊨ gS) a c := dom_of gS ⟨(OT.atm a, c), hdom⟩
      exact ⟨a, c, hv, hx, Spec.denotes_unique (denotes_atm gS a c hv) hd⟩

end Rep

end Proof
