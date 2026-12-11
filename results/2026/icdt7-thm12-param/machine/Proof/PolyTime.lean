import Proof.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-! # Polynomial-time certificates for the reduction and the recovery map -/

namespace Red

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL

theorem vs_poly : ComputableInPolyTime vs encCNF (encList encNat) := by
  unfold vs; fun_prop

theorem nv_poly : ComputableInPolyTime nv encCNF encUnary := by
  unfold nv; have := vs_poly; fun_prop

theorem nc_poly : ComputableInPolyTime nc encCNF encUnary := by
  unfold nc tw; have := nv_poly; fun_prop

theorem clauseEntry_poly : ComputableInPolyTime (fun p : (CNF ℕ × Clause ℕ) × ℕ => clauseEntry p.1.1 p.1.2 p.2)
    (encPair (encPair encCNF (encClause encNat)) encUnary) encBool := by
  unfold clauseEntry
  have := vs_poly; have := nv_poly
  fun_prop

theorem clauseRow_poly : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => clauseRow p.1 p.2)
    (encPair encCNF (encClause encNat)) (encList encBool) := by
  unfold clauseRow
  have := clauseEntry_poly; have := nc_poly
  fun_prop

theorem dRow_poly : ComputableInPolyTime dRow encCNF (encList encBool) := by
  unfold dRow; have := nc_poly; fun_prop

theorem varRow_poly : ComputableInPolyTime (fun p : CNF ℕ × ℕ => varRow p.1 p.2)
    (encPair encCNF encUnary) (encList encBool) := by
  unfold varRow; have := nc_poly; have := nv_poly; fun_prop

theorem gadRow_poly : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × (ℕ × Bool) => gadRow p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encCNF encUnary) (encPair encUnary encBool)) (encList encBool) := by
  unfold gadRow tw; have := nc_poly; have := nv_poly; fun_prop

theorem gadPair_poly : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => gadPair p.1.1 p.1.2 p.2)
    (encPair (encPair encCNF encUnary) encUnary) (encList (encList encBool)) := by
  have h := gadRow_poly
  have i1 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => ((p.1.1, p.1.2), (p.2, true)))
      (encPair (encPair encCNF encUnary) encUnary) (encPair (encPair encCNF encUnary) (encPair encUnary encBool)) := by
    fun_prop
  have i2 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => ((p.1.1, p.1.2), (p.2, false)))
      (encPair (encPair encCNF encUnary) encUnary) (encPair (encPair encCNF encUnary) (encPair encUnary encBool)) := by
    fun_prop
  have h1 := h.comp i1
  have h2 := h.comp i2
  simp only [Function.comp_def] at h1 h2
  exact ComputableInPolyTime.cons' h1 (ComputableInPolyTime.cons' h2 (ComputableInPolyTime.const []))

theorem gadRowsI_poly : ComputableInPolyTime (fun p : CNF ℕ × ℕ => gadRowsI p.1 p.2)
    (encPair encCNF encUnary) (encList (encList encBool)) := by
  have hn : ComputableInPolyTime (fun p : CNF ℕ × ℕ => tw p.1) (encPair encCNF encUnary) encUnary := by
    have h0 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => nv p.1) (encPair encCNF encUnary) encUnary :=
      nv_poly.comp (ComputableInPolyTime.fst encCNF encUnary)
    unfold tw; fun_prop
  have hl : ComputableInPolyTime (fun p : CNF ℕ × ℕ => List.range (tw p.1)) (encPair encCNF encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp hn
  have h : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => gadPair p.1.1 p.1.2 p.2)
    (encPair (encPair encCNF encUnary) encUnary) (encList (encList encBool)) := gadPair_poly
  exact ComputableInPolyTime.flatMapWithInput (γ := CNF ℕ × ℕ) (α := ℕ) (β := List Bool) (encA := encUnary) (encB := encList encBool)
    (encIn := encPair encCNF encUnary) (f := fun p => gadPair p.1 p.2) (list := fun p => List.range (tw p.1)) hl h

theorem gadRows_poly : ComputableInPolyTime gadRows encCNF (encList (encList encBool)) := by
  have h := gadRowsI_poly
  have hl : ComputableInPolyTime (fun φ => List.range (nv φ)) encCNF (encList encUnary) := by
    have := nv_poly; fun_prop
  exact ComputableInPolyTime.flatMapWithInput (γ := CNF ℕ) (α := ℕ) (β := List Bool) (encA := encUnary) (encB := encList encBool)
    (encIn := encCNF) (f := gadRowsI) (list := fun φ => List.range (nv φ)) hl h

theorem clauseRows_poly : ComputableInPolyTime clauseRows encCNF (encList (encList encBool)) := by
  unfold clauseRows
  have := clauseRow_poly; have := dRow_poly; have := varRow_poly; have := gadRows_poly; have := nv_poly
  fun_prop

theorem zeroRow_poly : ComputableInPolyTime zeroRow encCNF (encList encBool) := by
  unfold zeroRow; have := nc_poly; fun_prop

theorem matrix_poly (k : ℕ) : ComputableInPolyTime (matrix k) encCNF (encList (encList encBool)) := by
  unfold matrix
  have := clauseRows_poly; have := zeroRow_poly
  have h1 : ComputableInPolyTime (fun φ => List.replicate (k - 1) (zeroRow φ)) encCNF (encList (encList encBool)) := by
    fun_prop
  have h2 : ComputableInPolyTime (fun φ => clauseRows φ ++ [zeroRow φ]) encCNF (encList (encList encBool)) := by
    fun_prop
  fun_prop

theorem encBits_eq (l : List Bool) : Spec.encBits l = pairBits l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [Spec.encBits, pairBits, ih]

theorem encRows_eq (M : List (List Bool)) :
    Spec.encRows M = M.flatMap (fun row => pairBits row ++ [false, false]) ++ [false, true] := by
  induction M with
  | nil => rfl
  | cons r M ih => simp [Spec.encRows, Spec.encRow, ih, encBits_eq]

theorem enc_reduce (k : ℕ) (φ : CNF ℕ) : Spec.enc (reduce k φ) = flatEnc (matrix k φ) := by
  simp [Spec.enc, Spec.encode, reduce, flatEnc, encRows_eq, encBits_eq]

theorem pairBits_poly : ComputableInPolyTime pairBits (encList encBool) (encList encBool) := by
  unfold pairBits; fun_prop

theorem flatEnc_poly : ComputableInPolyTime flatEnc (encList (encList encBool)) (encList encBool) := by
  have hp := pairBits_poly
  have h1 : ComputableInPolyTime (fun M : List (List Bool) => M.flatMap (fun row => pairBits row ++ [false, false]))
      (encList (encList encBool)) (encList encBool) := by fun_prop
  have hb : ComputableInPolyTime (fun n : ℕ => n.bits) encNat (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.of_eq (encOut := encBits) fun _ => rfl)
  have h2 : ComputableInPolyTime (fun M : List (List Bool) => M.length.bits)
      (encList (encList encBool)) (encList encBool) :=
    hb.comp (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_list _))
  unfold flatEnc
  fun_prop

theorem reduce_poly (k : ℕ) : ComputableInPolyTime (reduce k) encCNF Spec.enc := by
  have h := (bits_encList_polyTime encBool).2.comp (flatEnc_poly.comp (matrix_poly k))
  exact h.of_enc_eq fun φ => by simp [enc_reduce]

theorem post_poly : ComputableInPolyTime post (encPair encCNF encNat) encNat := by
  unfold post
  apply ComputableInPolyTime.binary_mod'
  · fun_prop
  · have h0 := SharpSAT.computableInPolyTime_card_vars.comp (ComputableInPolyTime.fst encCNF encNat)
    have h1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.vars.toFinset.card + 1)
        (encPair encCNF encNat) encUnary := by fun_prop
    exact ComputableInPolyTime.binary_two_pow.comp h1

end Red
