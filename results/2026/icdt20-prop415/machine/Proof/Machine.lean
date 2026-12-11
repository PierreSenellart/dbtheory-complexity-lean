import Proof.Post
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Classes.SharpP.MetricOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

open Turing.MultiTapeTM Cslib.Logic.PL Cslib.Complexity Problem

namespace Reduction

theorem cp_varList : ComputableInPolyTime varList encCNF (encList encNat) := by
  unfold varList CNF.vars
  fun_prop

attribute [fun_prop] cp_varList

theorem cp_nv : ComputableInPolyTime nv encCNF encUnary := by
  unfold nv
  fun_prop

attribute [fun_prop] cp_nv

theorem cp_lit : ComputableInPolyTime (fun p : CNF ℕ × ℕ => lit p.1 p.2)
    (encPair encCNF encUnary) (encPair encNat encBool) := by
  unfold lit
  fun_prop

attribute [fun_prop] cp_lit

theorem cp_clauseNbrs : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => clauseNbrs p.1 p.2)
    (encPair encCNF (encList (encPair encNat encBool))) (encList encUnary) := by
  unfold clauseNbrs
  fun_prop

attribute [fun_prop] cp_clauseNbrs

theorem cp_mm : ComputableInPolyTime mm encCNF encUnary := by
  unfold mm
  fun_prop

theorem cp_ll : ComputableInPolyTime ll encCNF encUnary := by
  unfold ll
  fun_prop

attribute [fun_prop] cp_mm cp_ll

theorem cp_wList : ComputableInPolyTime wList encCNF (encList (encList encUnary)) := by
  unfold wList
  fun_prop

attribute [fun_prop] cp_wList

theorem cp_adjOf : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => adjOf p.1.1 p.1.2 p.2)
    (encPair (encPair encCNF encUnary) encUnary) encBool := by
  unfold adjOf
  fun_prop

attribute [fun_prop] cp_adjOf

theorem cp_nUo : ComputableInPolyTime nUo encCNF encUnary := by
  unfold nUo; fun_prop

theorem cp_nWo : ComputableInPolyTime nWo encCNF encUnary := by
  unfold nWo; fun_prop

attribute [fun_prop] cp_nUo cp_nWo

/-- Facts from sums. -/
def ofSum : ℕ ⊕ (ℕ × ℕ) ⊕ ℕ → Fact
  | .inl a => .R a
  | .inr (.inl (a, b)) => .S a b
  | .inr (.inr a) => .T a

theorem cp_ofSum : ComputableInPolyTime ofSum
    (encSum encNat (encSum (encPair encNat encNat) encNat)) Spec.encFact :=
  ComputableInPolyTime.of_eq fun y => by
    rcases y with a | (⟨a, b⟩ | a) <;> rfl

attribute [fun_prop] cp_ofSum

theorem cp_R : ComputableInPolyTime Fact.R encNat Spec.encFact := by
  have : ComputableInPolyTime (fun a : ℕ => ofSum (.inl a)) encNat Spec.encFact := by fun_prop
  exact this

theorem cp_T : ComputableInPolyTime Fact.T encNat Spec.encFact := by
  have : ComputableInPolyTime (fun a : ℕ => ofSum (.inr (.inr a))) encNat Spec.encFact := by
    fun_prop
  exact this

theorem cp_S : ComputableInPolyTime (fun p : ℕ × ℕ => Fact.S p.1 p.2)
    (encPair encNat encNat) Spec.encFact := by
  have : ComputableInPolyTime (fun p : ℕ × ℕ => ofSum (.inr (.inl p)))
      (encPair encNat encNat) Spec.encFact := by
    fun_prop
  exact this

theorem cp_cst : ComputableInPolyTime cst encUnary encNat := by
  unfold cst; fun_prop

attribute [fun_prop] cp_R cp_T cp_S cp_cst

attribute [local irreducible] nWo nUo mm ll nv wList varList adjOf cst

theorem cp_hEdge : ComputableInPolyTime
    (fun p : (CNF ℕ × ℕ) × ℕ => hEdge (nWo p.1.1) (adjOf p.1.1) p.1.2 p.2)
    (encPair (encPair encCNF encUnary) encUnary) encBool := by
  unfold hEdge
  have hs : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => p.1.2 - 1)
      (encPair (encPair encCNF encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' (by fun_prop) (ComputableInPolyTime.const 1)
  have h1 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => ((p.1.1, p.1.2 - 1), p.2))
      (encPair (encPair encCNF encUnary) encUnary) (encPair (encPair encCNF encUnary) encUnary) := by
    fun_prop
  have h : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => adjOf p.1.1 (p.1.2 - 1) p.2)
      (encPair (encPair encCNF encUnary) encUnary) encBool := cp_adjOf.comp h1
  have hz : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => decide (p.1.2 = 0))
      (encPair (encPair encCNF encUnary) encUnary) encBool := by
    fun_prop
  have h2 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => decide (nWo p.1.1 ≤ p.2))
      (encPair (encPair encCNF encUnary) encUnary) encBool := by
    fun_prop
  have h3 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ => decide (p.2 < nWo p.1.1))
      (encPair (encPair encCNF encUnary) encUnary) encBool := by
    fun_prop
  have := ComputableInPolyTime.ite' hz h2 (ComputableInPolyTime.bool_and' h3 h)
  simpa using this

attribute [fun_prop] cp_hEdge

theorem cp_sRow : ComputableInPolyTime
    (fun p : (CNF ℕ × ℕ) × ℕ => sRow (nWo p.1.1) p.1.2 (adjOf p.1.1) p.2)
    (encPair (encPair encCNF encUnary) encUnary) (encList Spec.encFact) := by
  unfold sRow
  have h : ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => !hEdge (nWo q.1.1.1) (adjOf q.1.1.1) q.1.2 q.2)
      (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encBool := by
    have h0 : ComputableInPolyTime (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => ((q.1.1.1, q.1.2), q.2))
        (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary)
        (encPair (encPair encCNF encUnary) encUnary) := by fun_prop
    have := cp_hEdge.comp h0
    fun_prop
  fun_prop

attribute [fun_prop] cp_sRow

theorem cp_factList : ComputableInPolyTime
    (fun p : CNF ℕ × ℕ => factList (nUo p.1) (nWo p.1) p.2 (adjOf p.1))
    (encPair encCNF encUnary) (encList Spec.encFact) := by
  unfold factList
  fun_prop

attribute [fun_prop] cp_factList

theorem cp_inst : ComputableInPolyTime (fun p : CNF ℕ × ℕ => inst p.1 p.2)
    (encPair encCNF encUnary) Spec.enc := by
  have h : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => (factList (nUo p.1) (nWo p.1) p.2 (adjOf p.1), alpha))
      (encPair encCNF encUnary) (encPair (encList Spec.encFact) Spec.encFact) := by
    fun_prop
  exact h.of_enc_eq fun p => enc_inst

attribute [fun_prop] cp_inst

theorem cp_mo : ComputableInPolyTime mo encCNF encUnary := by
  unfold mo; fun_prop

theorem cp_pb : ComputableInPolyTime pb encCNF encUnary := by
  unfold pb nb; fun_prop

attribute [fun_prop] cp_mo cp_pb

theorem cp_dbLen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => dbLen p.1 p.2)
    (encPair encCNF encUnary) encUnary := by
  unfold dbLen; fun_prop

attribute [fun_prop] cp_dbLen

theorem rat_natCast : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encNat encRat := by
  have h : ComputableInPolyTime (fun n : ℕ => ((n : ℤ) : ℚ)) encNat encRat := by fun_prop
  simpa using h

attribute [fun_prop] rat_natCast Cslib.LinearAlgebra.LinearSystemInput.enc_mk_polyTime
  Cslib.LinearAlgebra.RatTable.enc_mk_polyTime
  Cslib.LinearAlgebra.LinearSolveResult.enc_solution_polyTime
  Cslib.LinearAlgebra.ratSolve_computableInPolyTime

theorem cp_beta : ComputableInPolyTime (fun p : ℕ × ℕ => ShapleyComb.beta p.1 p.2)
    (encPair encUnary encUnary) encRat := by
  unfold ShapleyComb.beta
  fun_prop

attribute [fun_prop] cp_beta

theorem cp_sysOf : ComputableInPolyTime (fun p : ℕ × List ℚ => sysOf p.1 p.2)
    (encPair encUnary (encList encRat)) Cslib.LinearAlgebra.LinearSystemInput.enc := by
  unfold sysOf betaRows
  fun_prop

attribute [fun_prop] cp_sysOf

theorem cp_shOf : ComputableInPolyTime (fun p : (CNF ℕ × List ℕ) × ℕ => shOf p.1.1 p.1.2 p.2)
    (encPair (encPair encCNF (encList encNat)) encUnary) encRat := by
  unfold shOf
  fun_prop

theorem cp_shOf' {γ : Type} {enc : γ ↪ List Bool} {φ : γ → CNF ℕ} {vals : γ → List ℕ}
    {j : γ → ℕ} (h1 : ComputableInPolyTime φ enc encCNF)
    (h2 : ComputableInPolyTime vals enc (encList encNat))
    (h3 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => shOf (φ x) (vals x) (j x)) enc encRat := by
  have := cp_shOf.comp ((h1.prod h2).prod h3)
  simpa only [Function.comp_def] using this

attribute [fun_prop] cp_shOf'

attribute [local irreducible] shOf dbLen pb nb factList sysOf inst
  Cslib.LinearAlgebra.ratSolve

theorem cp_rhsOf : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => rhsOf p.1 p.2)
    (encPair encCNF (encList encNat)) (encList encRat) := by
  unfold rhsOf
  have hf : ComputableInPolyTime
      (fun q : (CNF ℕ × List ℕ) × ℕ => shOf q.1.1 q.1.2 (q.2 + 1) - shOf q.1.1 q.1.2 q.2)
      (encPair (encPair encCNF (encList encNat)) encUnary) encRat := by
    have h1 : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => shOf q.1.1 q.1.2 (q.2 + 1))
        (encPair (encPair encCNF (encList encNat)) encUnary) encRat := by
      fun_prop
    have h2 : ComputableInPolyTime (fun q : (CNF ℕ × List ℕ) × ℕ => shOf q.1.1 q.1.2 q.2)
        (encPair (encPair encCNF (encList encNat)) encUnary) encRat := cp_shOf
    exact ComputableInPolyTime.rat_sub' h1 h2
  have hl : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => List.range (nUo p.1 + nWo p.1 + 1))
      (encPair encCNF (encList encNat)) (encList encUnary) := by fun_prop
  exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id' hl

attribute [fun_prop] cp_rhsOf
attribute [local irreducible] rhsOf

theorem cp_isOf : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => isOf p.1 p.2)
    (encPair encCNF (encList encNat)) encNat := by
  unfold isOf
  have h1 : ComputableInPolyTime
      (fun p : CNF ℕ × List ℕ => sysOf (nUo p.1 + nWo p.1) (rhsOf p.1 p.2))
      (encPair encCNF (encList encNat)) Cslib.LinearAlgebra.LinearSystemInput.enc := by
    have h0 : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => (nUo p.1 + nWo p.1, rhsOf p.1 p.2))
        (encPair encCNF (encList encNat)) (encPair encUnary (encList encRat)) := by fun_prop
    have := cp_sysOf.comp h0
    simpa only [Function.comp_def] using this
  have h2 : ComputableInPolyTime (fun s : Cslib.LinearAlgebra.LinearSystemInput =>
      (((Cslib.LinearAlgebra.ratSolve s).solution.getD []).map fun q => q.num.toNat).sum)
      Cslib.LinearAlgebra.LinearSystemInput.enc encNat := by
    fun_prop
  have := h2.comp h1
  simpa only [Function.comp_def] using this

attribute [fun_prop] cp_isOf
attribute [local irreducible] isOf

theorem cp_postVals : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => postVals p.1 p.2)
    (encPair encCNF (encList encNat)) encNat := by
  unfold postVals
  have h1 : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => 2 ^ (mm p.1 * nv p.1))
      (encPair encCNF (encList encNat)) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  have h2 : ComputableInPolyTime (fun p : CNF ℕ × List ℕ => 2 ^ mm p.1)
      (encPair encCNF (encList encNat)) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_div' cp_isOf h1) h2
attribute [fun_prop] cp_postVals
attribute [local irreducible] postVals

/-! ### The oracle program -/

/-- Decoding the bits read: `pb φ` bits per query. -/
def decode (φ : CNF ℕ) (bits : List Bool) : List ℕ :=
  (List.range (mo φ + 2)).map fun j => ofBits ((bits.drop (j * pb φ)).take (pb φ))

theorem cp_decode : ComputableInPolyTime (fun q : CNF ℕ × List Bool => decode q.1 q.2)
    (encPair encCNF encBits) (encList encNat) := by
  unfold decode
  fun_prop

/-- The request for bit `i`: bit `i % pb φ` of the answer to query `i / pb φ`. -/
def req (φ : CNF ℕ) (i : ℕ) : List Bool :=
  encPair Spec.enc encNat (inst φ (i / pb φ), i % pb φ)

/-- The number of bits read. -/
def cnt (φ : CNF ℕ) : ℕ := (mo φ + 2) * pb φ

theorem cp_req : ComputableInPolyTime (fun p : CNF ℕ × ℕ => req p.1 p.2)
    (encPair encCNF encUnary) encBits := by
  unfold req
  have h1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (p.1, p.2 / pb p.1))
      (encPair encCNF encUnary) (encPair encCNF encUnary) := by fun_prop
  have h2 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => inst p.1 (p.2 / pb p.1))
      (encPair encCNF encUnary) Spec.enc := by
    have := cp_inst.comp h1
    simpa only [Function.comp_def] using this
  have h3 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 % pb p.1)
      (encPair encCNF encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (f := fun n : ℕ => n) (by fun_prop)
  exact ComputableInPolyTime.encoding_comp (h2.prod h3)

theorem cp_cnt : ComputableInPolyTime cnt encCNF encUnary := by
  unfold cnt; fun_prop

open Cslib.Probability in
/-- The oracle program computing `#SAT`. -/
def program (φ : CNF ℕ) : WordQueryComp Unit ℕ :=
  (fun bits => postVals φ (decode φ bits)) <$> readBitsProgram req cnt φ

theorem pb_pos (φ : CNF ℕ) : 0 < pb φ := by unfold pb; omega

theorem chunk_eq (φ : CNF ℕ) (g : Fin (cnt φ) → Bool)
    (hg : ∀ i : Fin (cnt φ), g i = (count (inst φ (i / pb φ))).testBit (i % pb φ))
    {j : ℕ} (hj : j < mo φ + 2) :
    ((List.ofFn g).drop (j * pb φ)).take (pb φ) =
      Cslib.BitString.lowBits (pb φ) (count (inst φ j)) := by
  have hP := pb_pos φ
  have hlen : (j + 1) * pb φ ≤ cnt φ := by
    unfold cnt; exact Nat.mul_le_mul_right _ (by omega)
  refine List.ext_getElem ?_ fun k h1 h2 => ?_
  · simp only [List.length_take, List.length_drop, List.length_ofFn, Cslib.BitString.lowBits,
      List.length_map, List.length_range]
    rw [add_mul, one_mul] at hlen
    omega
  · simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range] at h2 ⊢
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, hg]
    simp only
    have e1 : (j * pb φ + k) / pb φ = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt (by simpa using h2)]
      simp
    have e2 : (j * pb φ + k) % pb φ = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by simpa using h2)]
    rw [e1, e2]

theorem decode_eq (φ : CNF ℕ) (g : Fin (cnt φ) → Bool)
    (hg : ∀ i : Fin (cnt φ), g i = (count (inst φ (i / pb φ))).testBit (i % pb φ)) :
    decode φ (List.ofFn g) = (List.range (mo φ + 2)).map fun j => count (inst φ j) := by
  unfold decode
  refine List.map_congr_left fun j hj => ?_
  rw [chunk_eq φ g hg (List.mem_range.1 hj), ofBits_lowBits (count_inst_lt φ (List.mem_range.1 hj))]

open Cslib.Probability in
/-- **`#SAT` is computable in polynomial time with the bits of `count` as oracle.** -/
theorem sharpSAT_oracle :
    ComputableInPolyTimeWithOracle (bitGraph Spec.enc count) SharpSAT encCNF encNat := by
  refine ⟨program, ?_, fun φ => ?_⟩
  · have hread := isOraclePPTOn_readBitsProgram cp_req cp_cnt
    have hpost : ComputableInPolyTime (fun q : CNF ℕ × List Bool => postVals q.1 (decode q.1 q.2))
        (encPair encCNF encBits) encNat := by
      have h0 : ComputableInPolyTime (fun q : CNF ℕ × List Bool => (q.1, decode q.1 q.2))
          (encPair encCNF encBits) (encPair encCNF (encList encNat)) := by
        have := cp_decode
        fun_prop
      have := cp_postVals.comp h0
      simpa only [Function.comp_def] using this
    have := hread.map_with (f := fun φ bits => postVals φ (decode φ bits)) hpost
    simpa only [program, Cslib.OracleComp.interpret_map] using this
  · rw [program, Cslib.OracleComp.interpret_map, interpret_readBitsProgram]
    show postVals φ (decode φ (List.ofFn _)) = _
    rw [decode_eq, postVals_correct]
    intro i
    classical
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_iff]
    exact answersBits_bitGraph Spec.enc count _ _

end Reduction
