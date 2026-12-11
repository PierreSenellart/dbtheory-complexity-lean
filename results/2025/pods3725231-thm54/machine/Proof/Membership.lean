import Proof.VerPoly7
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.Closure

/-!
# Membership in `PSPACE`

Failing synchronous resets is a game of polynomially many moves: Savitch's midpoint game on the
words of the abstract graph. Its verifier is polynomial-time, so the complement of the problem,
restricted to well-formed instances, is in `PSPACE`.
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec Hard Cslib.Complexity Cslib.Reachability

theorem p_edgeW : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) =>
    edgeW p.1 p.2.1 p.2.2) (encPair encInstance (encPair encBits encBits)) encBool := by
  unfold edgeW
  have hT : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => p.1)
      (encPair encInstance (encPair encBits encBits)) encInstance := ComputableInPolyTime.fst _ _
  have ha : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => (p.1, p.2.1))
      (encPair encInstance (encPair encBits encBits)) encIW :=
    hT.prod ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hb : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => (p.1, p.2.2))
      (encPair encInstance (encPair encBits encBits)) encIW :=
    hT.prod ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hN : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => p.1.numClocks)
      (encPair encInstance (encPair encBits encBits)) encUnary := p_numClocks.comp hT
  have hD : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => DD p.1)
      (encPair encInstance (encPair encBits encBits)) encNat := p_DD.comp hT
  have hK : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => KK p.1)
      (encPair encInstance (encPair encBits encBits)) encNat := p_KK.comp hT
  have hn : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => slotNames p.1)
      (encPair encInstance (encPair encBits encBits)) (encList encNat) := p_slotNames.comp hT
  have ht : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) => p.1.trans)
      (encPair encInstance (encPair encBits encBits)) (encList encTransition) := p_trans.comp hT
  have hu0 := p_decodeW.comp ha
  have hv0 := p_decodeW.comp hb
  have hu : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) =>
      decodeW p.1 p.2.1) (encPair encInstance (encPair encBits encBits)) (encList encNat) := by
    simpa only [Function.comp_def] using hu0
  have hv : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool) =>
      decodeW p.1 p.2.2) (encPair encInstance (encPair encBits encBits)) (encList encNat) := by
    simpa only [Function.comp_def] using hv0
  exact c_edgeB hN hD hK hn ht hu hv

/-- The verifier: Savitch's midpoint game on the words of the abstract graph. -/
noncomputable def verif (x : Instance × List Bool) : Bool :=
  midpointGame (edgeW x.1) (nW x.1) (nW x.1) (startW x.1) (accW x.1) x.2

theorem p_verif : ComputableInPolyTime verif (encPair encInstance encBits) encBool := by
  have hT : ComputableInPolyTime (fun x : Instance × List Bool => x.1)
      (encPair encInstance encBits) encInstance := ComputableInPolyTime.fst _ _
  have hw0 := p_nW.comp hT
  have hw : ComputableInPolyTime (fun x : Instance × List Bool => nW x.1)
      (encPair encInstance encBits) encUnary := by simpa only [Function.comp_def] using hw0
  have hinit : ComputableInPolyTime (fun x : Instance × List Bool =>
      (startW x.1, accW x.1, x.2)) (encPair encInstance encBits)
      (encPair encBits (encPair encBits encBits)) :=
    (p_startW.comp hT).prod ((p_accW.comp hT).prod (ComputableInPolyTime.snd _ _))
  have hloop := ComputableInPolyTime.iterateWith_of_bounded_growth hw hw hinit
    computableInPolyTime_midpointStep
    (growth := fun x => 2 * nW x.1)
    (ComputableInPolyTime.polyBounded (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) hw)) fun x s => by
      unfold midpointStep
      split <;> simp only [length_encPair, encBits_apply, List.length_drop,
        Cslib.Reachability.midpointMoves, List.length_map, List.length_range] <;> omega
  have hfinal : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool × List Bool) =>
      decide (p.2.1 = p.2.2.1) || edgeW p.1 p.2.1 p.2.2.1)
      (encPair encInstance (encPair encBits (encPair encBits encBits))) encBool := by
    have h1 : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool × List Bool) =>
        p.2.1) (encPair encInstance (encPair encBits (encPair encBits encBits))) encBits :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have h2 : ComputableInPolyTime (fun p : Instance × (List Bool × List Bool × List Bool) =>
        p.2.2.1) (encPair encInstance (encPair encBits (encPair encBits encBits))) encBits :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have he := p_edgeW.comp ((ComputableInPolyTime.fst _ _).prod (h1.prod h2))
    exact cor (ComputableInPolyTime.decide_eq' h1 h2) he
  have := hfinal.comp (hT.prod hloop)
  convert this using 1
  funext x
  rw [verif, midpointGame_eq_iterate]
  rfl

/-- The game reads only its first moves. -/
theorem midpointGame_take' {edge : List Bool → List Bool → Bool} {w : ℕ} (i : ℕ)
    (u v z : List Bool) :
    midpointGame edge w i u v (z.take (2 * ((w + 1) * i))) = midpointGame edge w i u v z := by
  induction i generalizing u v z with
  | zero => rfl
  | succ i ih =>
    have hdrop : (z.take (2 * ((w + 1) * (i + 1)))).drop (2 * w + 2) =
        (z.drop (2 * w + 2)).take (2 * ((w + 1) * i)) := by
      rw [List.drop_take]
      congr 1
      ring_nf
      omega
    have hget : (z.take (2 * ((w + 1) * (i + 1)))).getD (2 * w + 1) false =
        z.getD (2 * w + 1) false := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_take_of_lt (by nlinarith)]
    have hmid : midpointMoves w (z.take (2 * ((w + 1) * (i + 1)))) = midpointMoves w z := by
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range] at hj
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by nlinarith)]
    simp only [midpointGame, hget, hmid, hdrop, ih]

/-- The number of rounds is polynomially bounded. -/
theorem exists_poly_rounds : ∃ p : Polynomial ℕ, ∀ T : Instance,
    (nW T + 1) * nW T ≤ p.eval (Spec.enc T).length := by
  have hr : ComputableInPolyTime (fun T : Instance => (nW T + 1) * nW T) Spec.enc encUnary := by
    rw [enc_eq_encInstance]
    have := p_nW
    fun_prop
  exact hr.polyBounded.exists_polynomial

/-- The game set. -/
noncomputable def gameSet (p : Polynomial ℕ) : Set Instance :=
  {T | Alternation true (List.replicate (2 * p.eval (Spec.enc T).length) 1)
    fun z => verif (T, z) = true}

theorem gameSet_mem_PSPACE (p : Polynomial ℕ) : gameSet p ∈ PSPACE Spec.enc := by
  refine IsGameVerifier.mem_PSPACE (V := verif) (p := p) ?_ (fun T => Iff.rfl)
  rw [enc_eq_encInstance]; exact p_verif

theorem mem_gameSet_iff {p : Polynomial ℕ}
    (hp : ∀ T : Instance, (nW T + 1) * nW T ≤ p.eval (Spec.enc T).length) {T : Instance}
    (hT : T.WellFormed) : T ∈ gameSet p ↔ JReach T := by
  have hle : 2 * ((nW T + 1) * nW T) ≤ 2 * p.eval (Spec.enc T).length :=
    Nat.mul_le_mul_left 2 (hp T)
  simp only [gameSet, Set.mem_setOf_eq]
  rw [← Nat.add_sub_cancel' hle, List.replicate_add, alternation_append_iff
    fun z => by rw [Cslib.Complexity.sum_replicate_one, verif, verif, midpointGame_take']]
  simp only [verif]
  rw [alternation_midpointGame_iff]
  exact reach_iff_jreach hT

end Memb
