import Problem
import Coding
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Bit-string encoding of the instances of the normal-bound problem

An instance `(n, DC, bNum, bDen)` of `Problem` is first mapped to plain data (`Spec.toRaw`):
the number `n` of variables, the list of degree constraints, each given by the characteristic
vectors (of length `n`) of `X` and `Y` and the two natural numbers `cNum`, `cDen`, and the two
natural numbers `bNum`, `bDen` of the threshold. This data is then encoded with the library's
framed encodings (`Turing.MultiTapeTM.encPair`, `Turing.MultiTapeTM.encList`): `n` in unary,
the characteristic vectors as themselves, and every other natural number in binary
(`Turing.MultiTapeTM.encNat`, least significant bit first).

`Spec.dec` decodes a bit string back to an instance: it splits the framed components
(`Spec.splitFrame`), splits the list of constraints into its framed elements (`Spec.frames`, a
recursion on a budget of `Coding.Budget`, with the length of the word plus one as budget), reads
the characteristic vectors back as sets (`Spec.setOfVec`) and the binary numbers back as
natural numbers (`Spec.natOfBits`). `Spec.dec_enc` shows that it inverts `Spec.enc`.

`MainStatement` states Theorem 1.4 of the paper: deciding `B ≤ DC[N_n]` is NP-hard.
-/

namespace Spec

open Turing.MultiTapeTM

/-- Plain data of a degree constraint: characteristic vectors of `X` and `Y`, then `cNum`,
`cDen`. -/
abbrev RawDC := List Bool × List Bool × ℕ × ℕ

/-- Plain data of an instance: `n`, the constraints, then `bNum`, `bDen`. -/
abbrev Raw := ℕ × List RawDC × ℕ × ℕ

/-- The characteristic vector of a set of variables: its `i`-th entry tells whether `i ∈ X`. -/
def charVec {n : ℕ} (X : Finset (Fin n)) : List Bool :=
  List.ofFn fun i => decide (i ∈ X)

/-- The plain data of a degree constraint. -/
def dcRaw {n : ℕ} (d : Problem.DegreeConstraint n) : RawDC :=
  (charVec d.X, charVec d.Y, d.cNum, d.cDen)

/-- The plain data of an instance. -/
def toRaw (I : Problem.Instance) : Raw :=
  (I.n, I.DC.map dcRaw, I.bNum, I.bDen)

/-- Encoding of the plain data of a degree constraint: the two characteristic vectors, framed,
then `cNum` (framed) and `cDen` in binary. -/
def encRawDC : RawDC ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encNat encNat))

/-- Encoding of the plain data of an instance: `n` in unary (framed), the framed list of framed
encoded constraints, then `bNum` (framed) and `bDen` in binary. -/
def encRaw : Raw ↪ List Bool :=
  encPair encUnary (encPair (encList encRawDC) (encPair encNat encNat))

theorem charVec_injective {n : ℕ} : Function.Injective (charVec (n := n)) := by
  intro X Y h
  have h' := List.ofFn_injective h
  ext i
  simpa using congrFun h' i

theorem dcRaw_injective {n : ℕ} : Function.Injective (dcRaw (n := n)) := by
  rintro ⟨X, Y, a, b⟩ ⟨X', Y', a', b'⟩ h
  simp only [dcRaw, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl, rfl⟩ := h
  rw [charVec_injective h1, charVec_injective h2]

theorem toRaw_injective : Function.Injective toRaw := by
  rintro ⟨n, DC, a, b⟩ ⟨n', DC', a', b'⟩ h
  simp only [toRaw, Prod.mk.injEq] at h
  obtain ⟨rfl, h, rfl, rfl⟩ := h
  rw [(List.map_injective_iff.mpr dcRaw_injective) h]

/-- The encoding of instances: `encRaw` applied to the plain data `toRaw`. -/
def enc : Problem.Instance ↪ List Bool :=
  (⟨toRaw, toRaw_injective⟩ : Problem.Instance ↪ Raw).trans encRaw

theorem length_charVec {n : ℕ} (X : Finset (Fin n)) : (charVec X).length = n := by
  simp [charVec]

theorem length_encNat (m : ℕ) : (encNat m).length = Nat.size m := by
  rw [encNat_apply, Nat.size_eq_bits_len]

theorem size_le_bitLength (m : ℕ) : Nat.size m ≤ Problem.bitLength m := by
  unfold Problem.bitLength
  have : Nat.size m ≤ Nat.log 2 m + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) m)
  omega

theorem bitLength_le_size (m : ℕ) : Problem.bitLength m ≤ Nat.size m + 1 := by
  unfold Problem.bitLength
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : Nat.log 2 m < Nat.size m := Nat.lt_size.mpr (Nat.pow_log_le_self 2 hm.ne')
    omega

theorem length_encRawDC {n : ℕ} (d : Problem.DegreeConstraint n) :
    (encRawDC (dcRaw d)).length = 4 * n + 3 + 2 * Nat.size d.cNum + Nat.size d.cDen := by
  simp only [encRawDC, dcRaw, length_encPair, encBits_apply, length_charVec, length_encNat]
  ring

theorem length_enc (I : Problem.Instance) :
    (enc I).length = 2 * I.n + 1 +
      (2 * (I.DC.map fun d => 2 * (encRawDC (dcRaw d)).length + 1).sum + 1 +
        (2 * Nat.size I.bNum + 1 + Nat.size I.bDen)) := by
  simp only [enc, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, encRaw, toRaw,
    length_encPair, encUnary_apply, List.length_replicate, length_encList,
    length_encNat, List.map_map]
  rfl

theorem one_le_dcSize {n : ℕ} (d : Problem.DegreeConstraint n) : 1 ≤ d.size := by
  unfold Problem.DegreeConstraint.size Problem.bitLength
  omega

theorem dcSize_le {n : ℕ} (d : Problem.DegreeConstraint n) :
    d.size ≤ 2 * (encRawDC (dcRaw d)).length + 1 := by
  rw [length_encRawDC]
  have hX : d.X.card ≤ n := by simpa using Finset.card_le_univ d.X
  have hY : d.Y.card ≤ n := by simpa using Finset.card_le_univ d.Y
  have h1 := bitLength_le_size d.cNum
  have h2 := bitLength_le_size d.cDen
  unfold Problem.DegreeConstraint.size
  omega

theorem encDC_le {n : ℕ} (d : Problem.DegreeConstraint n) :
    2 * (encRawDC (dcRaw d)).length + 1 ≤ (8 * n + 11) * d.size := by
  rw [length_encRawDC]
  have h1 := size_le_bitLength d.cNum
  have h2 := size_le_bitLength d.cDen
  have hs := one_le_dcSize d
  have : d.size ≥ Problem.bitLength d.cNum + Problem.bitLength d.cDen := by
    unfold Problem.DegreeConstraint.size; omega
  nlinarith

theorem enc_length_le : ∃ c d : ℕ, ∀ i, (enc i).length ≤ c * (Problem.size i + 1) ^ d := by
  refine ⟨30, 2, fun I => ?_⟩
  rw [length_enc]
  set S := (I.DC.map Problem.DegreeConstraint.size).sum with hS
  have hsum : (I.DC.map fun d => 2 * (encRawDC (dcRaw d)).length + 1).sum ≤
      (8 * I.n + 11) * S := by
    rw [hS, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun d _ => encDC_le d
  have h1 := size_le_bitLength I.bNum
  have h2 := size_le_bitLength I.bDen
  have hN : Problem.size I = I.n + S + Problem.bitLength I.bNum + Problem.bitLength I.bDen := rfl
  rw [hN]
  nlinarith

theorem size_le_enc : ∃ c d : ℕ, ∀ i, Problem.size i ≤ c * ((enc i).length + 1) ^ d := by
  refine ⟨1, 1, fun I => ?_⟩
  rw [pow_one, one_mul, length_enc]
  have hsum : (I.DC.map Problem.DegreeConstraint.size).sum ≤
      (I.DC.map fun d => 2 * (encRawDC (dcRaw d)).length + 1).sum :=
    List.sum_le_sum fun d _ => dcSize_le d
  have h1 := bitLength_le_size I.bNum
  have h2 := bitLength_le_size I.bDen
  unfold Problem.size
  omega

/-! ## The decoder -/

/-- The framed word at the start of `w` and what follows it, or `none` when `w` does not
start with a framed word. -/
def splitFrame : List Bool → Option (List Bool × List Bool)
  | false :: r => some ([], r)
  | true :: b :: r =>
    match splitFrame r with
    | some (u, v) => some (b :: u, v)
    | none => none
  | _ => none

/-- The natural number whose binary expansion, least significant bit first, is `w`. -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: w => Nat.bit b (natOfBits w)

/-- The set of variables whose characteristic vector is `v`. -/
def setOfVec (n : ℕ) (v : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => v.getD i.val false

/-- The list of the framed words of which `w` is the concatenation, as a recursion on a
budget. -/
def framesB (w : List Bool) : Coding.Budget (List (List Bool)) :=
  Coding.Budget.fix (fun rec w =>
    match w with
    | [] => pure []
    | b :: r => do
      let p ← Coding.Budget.ofOption (splitFrame (b :: r))
      let us ← rec p.2
      pure (p.1 :: us)) w

/-- The list of the framed words of which `w` is the concatenation, or `none`. -/
def frames (w : List Bool) : Option (List (List Bool)) :=
  Coding.Budget.run (framesB w) (w.length + 1)

/-- The degree constraint over `Fin n` encoded by `w` (`encRawDC ∘ dcRaw`), or `none`. -/
def decDC (n : ℕ) (w : List Bool) : Option (Problem.DegreeConstraint n) :=
  match splitFrame w with
  | none => none
  | some (xw, r) =>
    match splitFrame r with
    | none => none
    | some (yw, r') =>
      match splitFrame r' with
      | none => none
      | some (cw, dw) =>
        if xw.length = n ∧ yw.length = n then
          some ⟨setOfVec n xw, setOfVec n yw, natOfBits cw, natOfBits dw⟩
        else none

/-- The instance with `n` variables whose list of constraints is encoded by `dcw` and whose
threshold has numerator and denominator encoded by `aw` and `bw`, or `none`. -/
def decInst (n : ℕ) (dcw aw bw : List Bool) : Option Problem.Instance :=
  match frames dcw with
  | none => none
  | some fs =>
    match fs.mapM (decDC n) with
    | none => none
    | some dcs => some ⟨n, dcs, natOfBits aw, natOfBits bw⟩

/-- The instance encoded by `w`, or `none`. -/
def dec (w : List Bool) : Option Problem.Instance :=
  match splitFrame w with
  | none => none
  | some (nw, r) =>
    match splitFrame r with
    | none => none
    | some (dcw, r') =>
      match splitFrame r' with
      | none => none
      | some (aw, bw) => if nw.all id then decInst nw.length dcw aw bw else none

theorem splitFrame_frame_append (u v : List Bool) :
    splitFrame (frame u ++ v) = some (u, v) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [frame_cons, splitFrame, ih]

theorem natOfBits_bits (m : ℕ) : natOfBits m.bits = m := by
  induction m using Nat.binaryRec' with
  | zero => simp [natOfBits]
  | bit b k h ih => rw [Nat.bits_append_bit _ _ h, natOfBits, ih]

theorem setOfVec_charVec {n : ℕ} (X : Finset (Fin n)) : setOfVec n (charVec X) = X := by
  ext i
  simp [setOfVec, charVec, List.getD_eq_getElem?_getD]

theorem framesB_raw (l : List (List Bool)) :
    ∀ d m, l.length + 1 ≤ d → l.length + 1 ≤ m →
      (Coding.Budget.fixAux (fun rec w =>
        match w with
        | [] => pure []
        | b :: r => do
          let p ← Coding.Budget.ofOption (splitFrame (b :: r))
          let us ← rec p.2
          pure (p.1 :: us)) d (l.flatMap frame)).raw m = some (l, m - (l.length + 1)) := by
  induction l with
  | nil =>
    intro d m hd hm
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp
  | cons u l ih =>
    intro d m hd hm
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by simp at hd; omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    obtain ⟨b, r, hbr⟩ : ∃ b r, frame u ++ l.flatMap frame = b :: r := by
      cases h : frame u ++ l.flatMap frame with
      | nil => simp [frame] at h
      | cons b r => exact ⟨b, r, rfl⟩
    simp only [List.flatMap_cons, Coding.Budget.raw_fixAux_succ, List.length_cons] at hd hm ⊢
    rw [hbr]
    simp only [Coding.Budget.raw_bind, ← hbr, splitFrame_frame_append,
      Coding.Budget.raw_ofOption_some]
    rw [ih d m (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem length_le_flatMap_frame (l : List (List Bool)) : l.length ≤ (l.flatMap frame).length := by
  induction l with
  | nil => simp
  | cons u l ih => simp [frame]; omega

theorem frames_flatMap (l : List (List Bool)) : frames (l.flatMap frame) = some l := by
  have h := length_le_flatMap_frame l
  unfold frames framesB
  rw [Coding.Budget.run_eq_some, Coding.Budget.raw_fix]
  exact ⟨_, framesB_raw l _ _ (by omega) (by omega)⟩

theorem decDC_enc {n : ℕ} (d : Problem.DegreeConstraint n) :
    decDC n (encRawDC (dcRaw d)) = some d := by
  simp [encRawDC, dcRaw, decDC, splitFrame_frame_append, length_charVec,
    setOfVec_charVec, encNat_apply, natOfBits_bits]

theorem mapM_decDC {n : ℕ} (l : List (Problem.DegreeConstraint n)) :
    l.mapM (decDC n ∘ fun d => encRawDC (dcRaw d)) = some l := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [List.mapM_cons, decDC_enc, ih]

theorem dec_enc : ∀ i : Problem.Instance, dec (enc i) = some i := by
  rintro ⟨n, DC, a, b⟩
  have hl : encList encRawDC (DC.map dcRaw) =
      (DC.map fun d => encRawDC (dcRaw d)).flatMap frame := by
    simp [encList, List.flatMap_map, Function.comp_def]
  simp only [enc, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, encRaw, toRaw,
    encPair_apply, encUnary_apply, encNat_apply, dec, splitFrame_frame_append]
  rw [hl, List.length_replicate]
  simp [decInst, frames_flatMap, List.mapM_map, mapM_decDC, natOfBits_bits]

end Spec

/-- Theorem 1.4: deciding whether a threshold `B` is at most the normal bound `DC[N_n]` is
NP-hard, for instances encoded by `Spec.enc`. -/
def MainStatement : Prop := Cslib.Complexity.NPHard Spec.enc {i | Problem.IsYes i}
