import Proof.PolyBuild
import Proof.RatSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# The post-processing is computable in polynomial time

From the bits read from the oracle, the program decodes the `2 (N + 1)` Shapley values and
returns `∑_r κ_r (v_{2r+1} - v_{2r}) + [φ = []]`.
-/

namespace Problem

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Logic.PL Cslib.Complexity

theorem unpair_eq : Nat.unpair = fun n => if n - n.sqrt * n.sqrt < n.sqrt then
    (n - n.sqrt * n.sqrt, n.sqrt) else (n.sqrt, n - n.sqrt * n.sqrt - n.sqrt) := rfl

theorem computableInPolyTime_unpair : ComputableInPolyTime Nat.unpair encNat (encPair encNat encNat) := by
  have := binary_sqrt
  rw [unpair_eq]
  fun_prop

theorem decodeInt_eq (a : ℕ) :
    decodeInt a = if a.testBit 0 then -(((a + 1) / 2 : ℕ) : ℤ) else ((a / 2 : ℕ) : ℤ) := by
  unfold decodeInt
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

theorem computableInPolyTime_decodeInt : ComputableInPolyTime decodeInt encNat encIntBin := by
  have h2 : ComputableInPolyTime (fun _ : ℕ => (2 : ℕ)) encNat encNat := .const 2
  have h1 : ComputableInPolyTime (fun _ : ℕ => (1 : ℕ)) encNat encNat := .const 1
  have h0 : ComputableInPolyTime (fun _ : ℕ => (0 : ℕ)) encNat encUnary := .const 0
  have hd1 : ComputableInPolyTime (fun a : ℕ => (a + 1) / 2) encNat encNat :=
    binary_div' (by fun_prop) h2
  have hd2 : ComputableInPolyTime (fun a : ℕ => a / 2) encNat encNat := binary_div' id' h2
  have ht : ComputableInPolyTime (fun a : ℕ => a.testBit 0) encNat encBool :=
    binary_testBit id' h0
  have e : decodeInt = fun a => if a.testBit 0 then -(((a + 1) / 2 : ℕ) : ℤ) else ((a / 2 : ℕ) : ℤ) :=
    funext decodeInt_eq
  rw [e]
  fun_prop

theorem computableInPolyTime_decodeRat : ComputableInPolyTime decodeRat encNat encRat := by
  have hu := computableInPolyTime_unpair
  have hi := computableInPolyTime_decodeInt
  unfold decodeRat
  fun_prop

theorem computableInPolyTime_kappa :
    ComputableInPolyTime (fun p : ℕ × ℕ => kappa p.1 p.2) (encPair encUnary encUnary) encRat := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => lagNum p.1 p.2) (encPair encUnary encUnary)
      encIntBin := by
    unfold lagNum lagNodes; fun_prop
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ => lagDen p.1 p.2) (encPair encUnary encUnary)
      encIntBin := by
    unfold lagDen lagNodes; fun_prop
  have hf1 : ComputableInPolyTime (fun p : ℕ × ℕ => (((p.1 + p.2 + 1).factorial : ℕ) : ℚ))
      (encPair encUnary encUnary) encRat := by fun_prop
  have hf2 : ComputableInPolyTime (fun p : ℕ × ℕ => (((p.2.factorial * p.1.factorial : ℕ)) : ℚ))
      (encPair encUnary encUnary) encRat := by fun_prop
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ => ((-1 : ℚ) ^ p.1))
      (encPair encUnary encUnary) encRat := by
    have : ∀ p : ℕ × ℕ, ((-1 : ℚ) ^ p.1) = (((-1 : ℤ) ^ p.1 : ℤ) : ℚ) := fun p => by push_cast; rfl
    simp only [this]
    fun_prop
  have hq : ComputableInPolyTime (fun p : ℕ × ℕ => ((lagNum p.1 p.2 : ℚ) / (lagDen p.1 p.2 : ℚ)))
      (encPair encUnary encUnary) encRat := by fun_prop
  unfold kappa
  fun_prop

/-! ### The number of base facts and the bit budget -/

/-- The number `N` of base facts. -/
def Nof (φ : CNF ℕ) : ℕ := 6 * φ.vars.toFinset.card + φ.length

/-- The number of bits read per value. -/
def Bof (φ : CNF ℕ) : ℕ := bitsPer φ (Nof φ)

theorem computableInPolyTime_Nof : ComputableInPolyTime Nof encCNF encUnary := by
  have := SharpSAT.computableInPolyTime_card_vars
  unfold Nof
  fun_prop

theorem computableInPolyTime_Lmax :
    ComputableInPolyTime (fun φ => Lmax φ (Nof φ)) encCNF encUnary := by
  have := computableInPolyTime_Nof
  have := computableInPolyTime_xsOf
  have := computableInPolyTime_ybOf
  have := computableInPolyTime_gEdges
  unfold Lmax
  fun_prop

theorem computableInPolyTime_Vmax :
    ComputableInPolyTime (fun φ => Vmax φ (Nof φ) + 1) encCNF encNat := by
  have hN : ComputableInPolyTime (fun φ => Nof φ) encCNF encNat :=
    unary_to_binary.comp computableInPolyTime_Nof
  have hs : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.sum) encCNF encNat := by fun_prop
  have hl : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encNat := by fun_prop
  have h4 : ComputableInPolyTime (fun _ : CNF ℕ => (4 : ℕ)) encCNF encNat := .const 4
  have h9 : ComputableInPolyTime (fun _ : CNF ℕ => (9 : ℕ)) encCNF encNat := .const 9
  have hx : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.sum + φ.length + Nof φ) encCNF encNat :=
    binary_add' (binary_add' hs hl) hN
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => 4 * (φ.vars.sum + φ.length + Nof φ))
      encCNF encNat := binary_mul.comp (h4.prod hx)
  have h : (fun φ => Vmax φ (Nof φ) + 1) =
      fun φ : CNF ℕ => 4 * (φ.vars.sum + φ.length + Nof φ) + 9 := by
    funext φ; unfold Vmax; ring
  rw [h]
  exact binary_add' hm h9

theorem computableInPolyTime_Bof : ComputableInPolyTime Bof encCNF encUnary := by
  have hL := computableInPolyTime_Lmax
  have hS : ComputableInPolyTime (fun φ => (Vmax φ (Nof φ) + 1).size) encCNF encUnary :=
    binary_size.comp computableInPolyTime_Vmax
  have h : Bof = fun φ => 4 * (Lmax φ (Nof φ) + Lmax φ (Nof φ) + (Vmax φ (Nof φ) + 1).size + 4) ^ 2 :=
    rfl
  rw [h]
  fun_prop

/-! ### The post-processing -/

/-- The bits of the `c`-th value. -/
def chunk (B c : ℕ) (bits : List Bool) : List Bool := (bits.drop (c * B)).take B

/-- The `c`-th value. -/
def valOf (B c : ℕ) (bits : List Bool) : ℚ := decodeRat (ofBits (chunk B c bits))

/-- The combination of the values. -/
def postSum (φ : CNF ℕ) (bits : List Bool) : ℚ :=
  ((List.range (Nof φ + 1)).map fun r =>
      kappa (Nof φ) r * (valOf (Bof φ) (r + r + 1) bits - valOf (Bof φ) (r + r) bits)).sum +
    if φ.length = 0 then 1 else 0

/-- The output. -/
def post (p : CNF ℕ × List Bool) : ℕ := (postSum p.1 p.2).num.toNat

theorem computableInPolyTime_valOf :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => valOf q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encBits) encRat := by
  have hd := computableInPolyTime_decodeRat
  have hc : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => chunk q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encBits) encBits := by
    unfold chunk; fun_prop
  have ho : ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => ofBits (chunk q.1.1 q.1.2 q.2))
      (encPair (encPair encUnary encUnary) encBits) encNat := by fun_prop
  exact hd.comp ho

section Irred

attribute [local irreducible] kappa valOf Nof Bof

theorem computableInPolyTime_term :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      kappa q.1.1.1 q.2 * (valOf q.1.1.2 (q.2 + q.2 + 1) q.1.2 - valOf q.1.1.2 (q.2 + q.2) q.1.2))
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encRat := by
  have hk := computableInPolyTime_kappa
  have hv := computableInPolyTime_valOf
  have g1 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ => (q.1.1.1, q.2))
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary)
      (encPair encUnary encUnary) := by fun_prop
  have g2 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      ((q.1.1.2, q.2 + q.2 + 1), q.1.2))
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary)
      (encPair (encPair encUnary encUnary) encBits) := by fun_prop
  have g3 : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      ((q.1.1.2, q.2 + q.2), q.1.2))
      (encPair (encPair (encPair encUnary encUnary) encBits) encUnary)
      (encPair (encPair encUnary encUnary) encBits) := by fun_prop
  have hk' := hk.comp g1
  have hv1 := hv.comp g2
  have hv2 := hv.comp g3
  have hsub := rat_sub.comp (hv1.prod hv2)
  have hmul := rat_mul.comp (hk'.prod hsub)
  exact hmul

theorem computableInPolyTime_NB :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => ((Nof p.1, Bof p.1), p.2))
      (encPair encCNF encBits) (encPair (encPair encUnary encUnary) encBits) := by
  have hN := computableInPolyTime_Nof
  have hB := computableInPolyTime_Bof
  fun_prop

/-- The list of terms. -/
def termList (p : CNF ℕ × List Bool) : List ℚ :=
  (List.range (Nof p.1 + 1)).map fun r =>
    kappa (Nof p.1) r * (valOf (Bof p.1) (r + r + 1) p.2 - valOf (Bof p.1) (r + r) p.2)

theorem computableInPolyTime_termList :
    ComputableInPolyTime termList (encPair encCNF encBits) (encList encRat) := by
  have ht := computableInPolyTime_term
  have hNB := computableInPolyTime_NB
  have hg := (hNB.comp (fst (encPair encCNF encBits) encUnary)).prod
    (snd (encPair encCNF encBits) encUnary)
  have hc0 := ht.comp hg
  have hc : ComputableInPolyTime (fun q : (CNF ℕ × List Bool) × ℕ =>
      kappa (Nof q.1.1) q.2 * (valOf (Bof q.1.1) (q.2 + q.2 + 1) q.1.2 -
        valOf (Bof q.1.1) (q.2 + q.2) q.1.2))
      (encPair (encPair encCNF encBits) encUnary) encRat := hc0
  have hr : ComputableInPolyTime (fun p : CNF ℕ × List Bool => List.range (Nof p.1 + 1))
      (encPair encCNF encBits) (encList encUnary) := by
    have hN := computableInPolyTime_Nof
    fun_prop
  have hm := mapWithInput (f := fun (p : CNF ℕ × List Bool) (r : ℕ) =>
    kappa (Nof p.1) r * (valOf (Bof p.1) (r + r + 1) p.2 - valOf (Bof p.1) (r + r) p.2)) hr hc
  exact hm

theorem computableInPolyTime_ite_nil :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool => if p.1.length = 0 then (1 : ℚ) else 0)
      (encPair encCNF encBits) encRat := by
  have h1 : ComputableInPolyTime (fun _ : CNF ℕ × List Bool => (1 : ℚ)) (encPair encCNF encBits)
      encRat := .const 1
  fun_prop

theorem post_eq : post = fun p =>
    (((termList p).sum + (if p.1.length = 0 then (1 : ℚ) else 0)).num.toNat) := by
  funext p; rfl

attribute [local irreducible] termList

theorem computableInPolyTime_post : ComputableInPolyTime post (encPair encCNF encBits) encNat := by
  rw [post_eq]
  have h1 := rat_sum.comp computableInPolyTime_termList
  have h2 := rat_add.comp (h1.prod computableInPolyTime_ite_nil)
  have h3 := intBin_toNat.comp (rat_num.comp h2)
  exact h3

end Irred

end Problem
