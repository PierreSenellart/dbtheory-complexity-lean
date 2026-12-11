import Proof.HardInterp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Decoding the numbers of the interpreted structure

On an input whose place-value order is linear, the input positions are enumerated in order
(`exists_binEnum`), the output positions are enumerated block by block (`eo`), and every
decoded number is the corresponding sum of place values (`natVal_decomp`).
-/

namespace CF.Hard

open FirstOrder Language Structure DescriptiveComplexity DescriptiveComplexity.IPRed HT

/-- Any linear order on the positions of a finite universe enumerates them in order. -/
theorem exists_binEnum {A : Type} [Finite A] {Le : A → A → Prop} {Posn : A → Prop}
    (hlin : IsLinOrd Le) : ∃ (N : ℕ) (e : Fin N → A), BinEnum Le Posn e := by
  classical
  let S := {a // Posn a}
  have : Fintype S := Fintype.ofFinite S
  have hS : IsLinOrd (fun a b : S => Le a.1 b.1) :=
    ⟨fun a => hlin.1 _, fun a b c => hlin.2.1 _ _ _,
      fun a b h1 h2 => Subtype.ext (hlin.2.2.1 _ _ h1 h2), fun a b => hlin.2.2.2 _ _⟩
  let _ : LinearOrder S := hS.toLinearOrder
  let iso := monoEquivOfFin S (k := Fintype.card S) rfl
  refine ⟨Fintype.card S, fun v => (iso v).1, ⟨?_, ?_, ?_⟩⟩
  · intro v v' h
    exact iso.injective (Subtype.ext h)
  · intro q
    constructor
    · intro hq
      exact ⟨iso.symm ⟨q, hq⟩, by simp⟩
    · rintro ⟨p, rfl⟩
      exact (iso p).2
  · intro p p'
    exact iso.le_iff_le

theorem sum_fin_ite_lt (N : ℕ) (f : Fin N → Prop) [DecidablePred f] :
    ∑ v : Fin N, (if f v then 2 ^ (v : ℕ) else 0) < 2 ^ N := by
  have h1 : ∑ v : Fin N, (if f v then 2 ^ (v : ℕ) else 0) ≤ ∑ v : Fin N, 2 ^ (v : ℕ) :=
    Finset.sum_le_sum fun v _ => by split_ifs <;> simp
  have h2 : ∑ v : Fin N, 2 ^ (v : ℕ) = 2 ^ N - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) N, Nat.geomSum_eq (le_refl 2) N]
    simp
  have h3 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  omega

section Elements

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A]

/-- An element of a singleton tag, on the minimum. -/
def sgl (t : HT k) (a₀ : A) (h : (domF k t).Realize (fun _ => a₀)) : Out k A :=
  ⟨(t, fun _ => a₀), h⟩

/-- An element of a tag, on a given input element. -/
def mkE (t : HT k) (a : A) (h : (domF k t).Realize (fun _ => a)) : Out k A :=
  ⟨(t, fun _ => a), h⟩

@[simp] theorem tg_mkE (t : HT k) (a : A) (h) : tg (mkE t a h) = t := rfl
@[simp] theorem el_mkE (t : HT k) (a : A) (h) : el (mkE t a h) = a := rfl

theorem dom_min {t : HT k} (ht : t ≠ HT.x) (htc : t ≠ HT.itC) (htp : t ≠ HT.prC)
    (hb0 : t ≠ HT.b0) (hb1 : t ≠ HT.b1) {a : A} (ha : IsBot a) :
    (domF k t).Realize (fun _ => a) := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact absurd rfl ‹_› | simpa [domF] using ha

theorem el_of_min {o : Out k A} (ht : tg o ≠ HT.itC) (htp : tg o ≠ HT.prC)
    (hb0 : tg o ≠ HT.b0) (hb1 : tg o ≠ HT.b1) {a₀ : A} (ha₀ : IsBot a₀) : el o = a₀ := by
  have hd := dom_iff o
  have hbot : IsBot (el o) := by
    rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      rw [hto] at hd ht htp hb0 hb1 <;> first | exact absurd rfl ‹_› | simp_all [domF]
  exact le_antisymm (hbot a₀) (ha₀ _)

theorem item_of_tg {o : Out k A} (h : tg o = HT.itC ∨ tg o = HT.prC) : BWItem (el o) := by
  have hd := dom_iff o
  rcases h with h | h <;> rw [h] at hd <;> simpa [domF] using hd

theorem posn_of_tg {o : Out k A} (h : tg o = HT.b0 ∨ tg o = HT.b1) : BWPosn (el o) := by
  have hd := dom_iff o
  rcases h with h | h <;> rw [h] at hd <;> simpa [domF] using hd

end Elements

/-! ### The setting: a linear input order, its enumeration, and the minimum -/

/-- The data fixed for the analysis of one input. -/
structure Setting (k : ℕ) (A : Type) [Language.binWeights.Structure A] [LinearOrder A] where
  /-- The number of input positions. -/
  P : ℕ
  /-- Their enumeration in the input order. -/
  ein : Fin P → A
  hein : BinEnum (BWLe (A := A)) BWPosn ein
  /-- The minimum of the ambient order. -/
  a₀ : A
  ha₀ : IsBot a₀
  hlin : IsLinOrd (BWLe (A := A))

namespace Setting

variable {k : ℕ} {A : Type} [Language.binWeights.Structure A] [LinearOrder A]
variable (S : Setting k A)

theorem posn_ein (v : Fin S.P) : BWPosn (S.ein v) := (S.hein.posn_iff _).mpr ⟨v, rfl⟩

theorem rank_lt {a : A} (ha : BWPosn a) : bitRank BWLe BWPosn a < S.P := by
  obtain ⟨v, rfl⟩ := (S.hein.posn_iff a).mp ha
  rw [S.hein.bitRank_eq]
  exact v.2

include S in
theorem le_iff_rank {a a' : A} (ha : BWPosn a) (ha' : BWPosn a') :
    BWLe a a' ↔ bitRank BWLe BWPosn a ≤ bitRank BWLe BWPosn a' := by
  obtain ⟨v, rfl⟩ := (S.hein.posn_iff a).mp ha
  obtain ⟨v', rfl⟩ := (S.hein.posn_iff a').mp ha'
  rw [S.hein.bitRank_eq, S.hein.bitRank_eq, S.hein.le_iff]
  rfl

/-- The constant positions. -/
def cPE (u : Fin (k + 2)) : Out k A :=
  sgl (HT.cP u) S.a₀ (dom_min (by simp) (by simp) (by simp) (by simp) (by simp) S.ha₀)
/-- The positions of block `b0`. -/
def b0E (v : Fin S.P) : Out k A := mkE HT.b0 (S.ein v) (by simpa [domF] using S.posn_ein v)
/-- The positions of block `b1`. -/
def b1E (v : Fin S.P) : Out k A := mkE HT.b1 (S.ein v) (by simpa [domF] using S.posn_ein v)
/-- The padding position. -/
def padE : Out k A := sgl HT.pad S.a₀ (dom_min (by simp) (by simp) (by simp) (by simp) (by simp) S.ha₀)
/-- The top position. -/
def topE : Out k A := sgl HT.top S.a₀ (dom_min (by simp) (by simp) (by simp) (by simp) (by simp) S.ha₀)

@[simp] theorem tg_cPE (u : Fin (k + 2)) : tg (S.cPE u) = HT.cP u := rfl
@[simp] theorem tg_b0E (v : Fin S.P) : tg (S.b0E v) = HT.b0 := rfl
@[simp] theorem tg_b1E (v : Fin S.P) : tg (S.b1E v) = HT.b1 := rfl
@[simp] theorem tg_padE : tg (S.padE (k := k)) = HT.pad := rfl
@[simp] theorem tg_topE : tg (S.topE (k := k)) = HT.top := rfl
@[simp] theorem el_cPE (u : Fin (k + 2)) : el (S.cPE u) = S.a₀ := rfl
@[simp] theorem el_b0E (v : Fin S.P) : el (S.b0E v) = S.ein v := rfl
@[simp] theorem el_b1E (v : Fin S.P) : el (S.b1E v) = S.ein v := rfl
@[simp] theorem el_padE : el (S.padE (k := k)) = S.a₀ := rfl
@[simp] theorem el_topE : el (S.topE (k := k)) = S.a₀ := rfl

/-- The number of output positions. -/
def Ntot (k : ℕ) (S : Setting k A) : ℕ := (k + 2) + S.P + S.P + 2

/-- The enumeration of the output positions, block by block. -/
def eo : Fin (Ntot k S) → Out k A :=
  Fin.append (Fin.append (Fin.append S.cPE S.b0E) S.b1E) ![S.padE, S.topE]

/-- The rank of an output position. -/
noncomputable def rk (o : Out k A) : ℕ :=
  match tg o with
  | HT.cP u => u
  | HT.b0 => k + 2 + bitRank BWLe BWPosn (el o)
  | HT.b1 => k + 2 + S.P + bitRank BWLe BWPosn (el o)
  | HT.pad => k + 2 + 2 * S.P
  | HT.top => k + 3 + 2 * S.P
  | _ => 0

theorem rk_eo (u : Fin (Ntot k S)) : S.rk (S.eo u) = u := by
  unfold eo Ntot at *
  refine Fin.addCases (fun u => ?_) (fun j => ?_) u
  · rw [Fin.append_left]
    refine Fin.addCases (fun u => ?_) (fun j => ?_) u
    · rw [Fin.append_left]
      refine Fin.addCases (fun u => ?_) (fun j => ?_) u
      · rw [Fin.append_left]
        simp [rk]
      · rw [Fin.append_right]
        simp [rk, S.hein.bitRank_eq]
    · rw [Fin.append_right]
      simp [rk, S.hein.bitRank_eq]
  · rw [Fin.append_right]
    fin_cases j
    · simp [rk]
      omega
    · simp [rk]
      omega

theorem eo_injective : Function.Injective S.eo := fun u u' h => by
  have := congrArg S.rk h
  rw [S.rk_eo, S.rk_eo] at this
  exact Fin.ext this

theorem exists_eo {o : Out k A} (ho : isBit (tg o) = true) : ∃ u, o = S.eo u := by
  unfold eo Ntot
  rcases hto : tg o with _ | _ | _ | _ | _ | _ | _ | _ | _ | u | _ | _ | _ | _ <;>
    rw [hto] at ho <;> simp [isBit] at ho
  · refine ⟨Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ u)), ?_⟩
    simp only [Fin.append_left]
    exact out_ext (by simp [hto]) (el_of_min (by simp [hto]) (by simp [hto]) (by simp [hto])
      (by simp [hto]) S.ha₀)
  · obtain ⟨v, hv⟩ := (S.hein.posn_iff (el o)).mp (posn_of_tg (Or.inl hto))
    refine ⟨Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ v)), ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    exact out_ext (by simp [hto]) (by simp [hv])
  · obtain ⟨v, hv⟩ := (S.hein.posn_iff (el o)).mp (posn_of_tg (Or.inr hto))
    refine ⟨Fin.castAdd _ (Fin.natAdd _ v), ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    exact out_ext (by simp [hto]) (by simp [hv])
  · refine ⟨Fin.natAdd _ 0, ?_⟩
    simp only [Fin.append_right]
    exact out_ext (by simp [hto]) (el_of_min (by simp [hto]) (by simp [hto]) (by simp [hto])
      (by simp [hto]) S.ha₀)
  · refine ⟨Fin.natAdd _ 1, ?_⟩
    simp only [Fin.append_right]
    exact out_ext (by simp [hto]) (el_of_min (by simp [hto]) (by simp [hto]) (by simp [hto])
      (by simp [hto]) S.ha₀)

theorem isBit_eo (u : Fin (Ntot k S)) : isBit (tg (S.eo u)) = true := by
  unfold eo Ntot at *
  refine Fin.addCases (fun u => ?_) (fun j => ?_) u
  · rw [Fin.append_left]
    refine Fin.addCases (fun u => ?_) (fun j => ?_) u
    · rw [Fin.append_left]
      refine Fin.addCases (fun u => ?_) (fun j => ?_) u
      · rw [Fin.append_left]; simp [isBit]
      · rw [Fin.append_right]; simp [isBit]
    · rw [Fin.append_right]; simp [isBit]
  · rw [Fin.append_right]
    fin_cases j <;> simp [isBit]

/-- The order of the output positions is the order of their ranks. -/
theorem cfLe_iff_rk {o o' : Out k A} (ho : isBit (tg o) = true) (ho' : isBit (tg o') = true) :
    Spec.CFLe o o' ↔ S.rk o ≤ S.rk o' := by
  obtain ⟨u, rfl⟩ := S.exists_eo ho
  obtain ⟨u', rfl⟩ := S.exists_eo ho'
  rw [S.rk_eo, S.rk_eo, cfLe_iff]
  -- reduce to the tags and the ranks of the enumerated elements
  have key : ∀ u : Fin (Ntot k S),
      (∃ c : Fin (k + 2), tg (S.eo u) = HT.cP c ∧ (u : ℕ) = c) ∨
      (tg (S.eo u) = HT.b0 ∧ BWPosn (el (S.eo u)) ∧
        (u : ℕ) = k + 2 + bitRank BWLe BWPosn (el (S.eo u)) ∧
        bitRank BWLe BWPosn (el (S.eo u)) < S.P) ∨
      (tg (S.eo u) = HT.b1 ∧ BWPosn (el (S.eo u)) ∧
        (u : ℕ) = k + 2 + S.P + bitRank BWLe BWPosn (el (S.eo u)) ∧
        bitRank BWLe BWPosn (el (S.eo u)) < S.P) ∨
      (tg (S.eo u) = HT.pad ∧ (u : ℕ) = k + 2 + 2 * S.P) ∨
      (tg (S.eo u) = HT.top ∧ (u : ℕ) = k + 3 + 2 * S.P) := by
    intro u
    have hr := S.rk_eo u
    have hb := S.isBit_eo u
    rcases hto : tg (S.eo u) with _ | _ | _ | _ | _ | _ | _ | _ | _ | c | _ | _ | _ | _ <;>
      rw [hto] at hb <;> simp [isBit] at hb <;> simp only [rk, hto] at hr
    · exact Or.inl ⟨c, rfl, hr.symm⟩
    · exact Or.inr (Or.inl ⟨rfl, posn_of_tg (Or.inl hto), hr.symm,
        S.rank_lt (posn_of_tg (Or.inl hto))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, posn_of_tg (Or.inr hto), hr.symm,
        S.rank_lt (posn_of_tg (Or.inr hto))⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hr.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hr.symm⟩)))
  have hlt : ∀ u : Fin (Ntot k S), tg (S.eo u) = HT.b0 ∨ tg (S.eo u) = HT.b1 →
      bitRank BWLe BWPosn (el (S.eo u)) < S.P := fun u h => S.rank_lt (posn_of_tg h)
  have hsame : ∀ u u' : Fin (Ntot k S), tg (S.eo u) = tg (S.eo u') →
      tg (S.eo u) ≠ HT.b0 → tg (S.eo u) ≠ HT.b1 → S.eo u = S.eo u' := by
    intro u u' h h0 h1
    have hi : ∀ w : Fin (Ntot k S), tg (S.eo w) ≠ HT.b0 → tg (S.eo w) ≠ HT.b1 →
        el (S.eo w) = S.a₀ := by
      intro w h0 h1
      have hb := S.isBit_eo w
      refine el_of_min ?_ ?_ h0 h1 S.ha₀ <;> intro hc <;> rw [hc] at hb <;> simp [isBit] at hb
    exact out_ext h ((hi u h0 h1).trans (hi u' (h ▸ h0) (h ▸ h1)).symm)
  simp only [S.isBit_eo, and_self, true_and]
  rcases key u with ⟨c, hc, hu⟩ | ⟨hc, hp, hu, hl⟩ | ⟨hc, hp, hu, hl⟩ | ⟨hc, hu⟩ | ⟨hc, hu⟩ <;>
    rcases key u' with ⟨c', hc', hu'⟩ | ⟨hc', hp', hu', hl'⟩ | ⟨hc', hp', hu', hl'⟩ | ⟨hc', hu'⟩ |
      ⟨hc', hu'⟩ <;>
    simp only [hc, hc', bitRk, isBlock, Bool.false_eq_true, false_implies, and_true,
      forall_const, true_implies, Fin.val_fin_lt] <;>
    first
    | omega
    | (rw [S.le_iff_rank hp hp']; omega)

theorem binEnum_eo : BinEnum (Spec.CFLe (A := Out k A)) Spec.CFBitpos S.eo where
  injective := S.eo_injective
  posn_iff q := by
    rw [cfBitpos_iff]
    constructor
    · exact S.exists_eo
    · rintro ⟨u, rfl⟩
      exact S.isBit_eo u
  le_iff p p' := by
    rw [S.cfLe_iff_rk (S.isBit_eo p) (S.isBit_eo p'), S.rk_eo, S.rk_eo]
    rfl

open Classical in
/-- **Decoding an output number**, block by block. -/
theorem natVal_decomp (b : Out k A → Prop) :
    Spec.natVal b = (∑ u : Fin (k + 2), if b (S.cPE u) then 2 ^ (u : ℕ) else 0) +
      2 ^ (k + 2) * (∑ v : Fin S.P, if b (S.b0E v) then 2 ^ (v : ℕ) else 0) +
      2 ^ (k + 2 + S.P) * (∑ v : Fin S.P, if b (S.b1E v) then 2 ^ (v : ℕ) else 0) +
      (if b S.padE then 2 ^ (k + 2 + S.P + S.P) else 0) +
      (if b S.topE then 2 ^ (k + 2 + S.P + S.P + 1) else 0) := by
  rw [Spec.natVal, S.binEnum_eo.binNum_eq_sum]
  unfold eo Ntot
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_two, Fin.coe_castAdd,
    Fin.coe_natAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    Finset.mul_sum, mul_ite, mul_zero, ← pow_add, add_zero]
  exact (add_assoc _ _ _).symm

open Classical in
/-- The value of an input bit pattern. -/
noncomputable def iv (f : A → Prop) : ℕ := ∑ v : Fin S.P, if f (S.ein v) then 2 ^ (v : ℕ) else 0

theorem binNum_eq_iv (f : A → Prop) : binNum BWLe BWPosn f = S.iv f := by
  classical
  rw [S.hein.binNum_eq_sum]
  rfl

theorem iv_lt (f : A → Prop) : S.iv f < 2 ^ S.P := by
  classical
  exact sum_fin_ite_lt _ _

end Setting

end CF.Hard
