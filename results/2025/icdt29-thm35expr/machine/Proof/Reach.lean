import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.Space.Closure

/-!
# Reachability over encoded states in polynomial space

A generic wrapper around Savitch's algorithm of the library: the vertices are the states of a
type `σ` with an encoding `encS` and a total decoder; a state `s` is stored as the bit string
`frame (encS s)` padded with `false` to a width `W`. The edge test decodes both endpoints and
runs a polynomial-time step test on the decoded states.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof

variable {γ π σ : Type} {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {encS : σ ↪ List Bool}

/-- The padded vertex of a state. -/
def padState (encS : σ ↪ List Bool) (W : ℕ) (s : σ) : List Bool :=
  frame (encS s) ++ List.replicate (W - (frame (encS s)).length) false

/-- Decoding a vertex. -/
def decState (D : Decoder encS) (u : List Bool) : σ := D.decode (unframe u)

theorem decState_padState (D : Decoder encS) (W : ℕ) (s : σ) :
    decState D (padState encS W s) = s := by
  simp [decState, padState, unframe_frame_append, D.decode_enc]

theorem length_padState (W : ℕ) (s : σ) (h : 2 * (encS s).length + 1 ≤ W) :
    (padState encS W s).length = W := by
  simp only [padState, List.length_append, length_frame, List.length_replicate]
  omega

/-- The edge test on vertices. -/
def bitEdge (D : Decoder encS) (step : π → σ → σ → Bool) (p : π) (u v : List Bool) : Bool :=
  step p (decState D u) (decState D v)

theorem reach_wrapper (D : Decoder encS) {step : π → σ → σ → Bool}
    (hstep : ComputableInPolyTime (fun q : π × σ × σ => step q.1 q.2.1 q.2.2)
      (encPair encP (encPair encS encS)) encBool)
    {par : γ → π} (hpar : ComputableInPolyTime par encIn encP)
    {W : γ → ℕ} (hW : ComputableInPolyTime W encIn encUnary)
    {src dst : γ → σ} (hsrc : ComputableInPolyTime src encIn encS)
    (hdst : ComputableInPolyTime dst encIn encS)
    (hsrcW : ∀ x, 2 * (encS (src x)).length + 1 ≤ W x)
    (hdstW : ∀ x, 2 * (encS (dst x)).length + 1 ≤ W x) :
    ∃ f : γ → Bool, {x | f x = true} ∈ PSPACE encIn ∧
      (∀ x, f x = true → Relation.ReflTransGen (fun s t => step (par x) s t = true)
        (src x) (dst x)) ∧
      (∀ x, Relation.ReflTransGen
        (fun s t => step (par x) s t = true ∧ 2 * (encS t).length + 1 ≤ W x)
        (src x) (dst x) → f x = true) := by
  have hencS : ComputableInPolyTime (fun s : σ => encS s) encS encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hdec : ComputableInPolyTime (decState D) encBits encS := by
    unfold decState
    have := D.computableInPolyTime
    polytime
  have hedge : ComputableInPolyTime
      (fun q : π × List Bool × List Bool => bitEdge D step q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encP) encBool := by
    unfold bitEdge
    have h1 : ComputableInPolyTime (fun q : π × List Bool × List Bool =>
        (q.1, decState D q.2.1, decState D q.2.2))
        (Cslib.Reachability.encEdgeArgs encP) (encPair encP (encPair encS encS)) := by
      unfold Cslib.Reachability.encEdgeArgs
      polytime
    exact hstep.comp h1
  have hpad : ComputableInPolyTime (fun p : ℕ × σ => padState encS p.1 p.2)
      (encPair encUnary encS) encBits := by
    unfold padState
    polytime
  have hin : ComputableInPolyTime
      (fun x => (par x, W x, W x, padState encS (W x) (src x), padState encS (W x) (dst x)))
      encIn (Cslib.Reachability.encArgs encP) := by
    unfold Cslib.Reachability.encArgs
    have h1 : ComputableInPolyTime (fun x => padState encS (W x) (src x)) encIn encBits :=
      hpad.comp (hW.prod hsrc)
    have h2 : ComputableInPolyTime (fun x => padState encS (W x) (dst x)) encIn encBits :=
      hpad.comp (hW.prod hdst)
    polytime
  obtain ⟨t, s, hs, hcomp⟩ := Cslib.Reachability.exists_polyBounded_space_savitch hedge hin
    (fun x => length_padState _ _ (hsrcW x)) (fun x => length_padState _ _ (hdstW x))
  refine ⟨_, mem_PSPACE_of_computableInTimeAndSpace hs hcomp fun _ => Iff.rfl, ?_, ?_⟩
  · intro x hx
    have hsW := length_padState _ _ (hsrcW x)
    have hdW := length_padState _ _ (hdstW x)
    have h := ((Cslib.Reachability.savitch_iff hsW hdW).1 hx).reflTransGen
    have := Relation.ReflTransGen.lift (decState D)
      (p := fun s t => step (par x) s t = true) (fun a b hab => hab.2.2) _ _ h
    simpa only [Function.onFun, decState_padState] using this
  · intro x hx
    have hsW := length_padState _ _ (hsrcW x)
    have hdW := length_padState _ _ (hdstW x)
    refine (Cslib.Reachability.savitch_iff hsW hdW).2 ?_
    have hfin : {u | Relation.ReflTransGen
        (fun a b : List Bool => a.length = W x ∧ b.length = W x ∧
          bitEdge D step (par x) a b = true)
        (padState encS (W x) (src x)) u}.encard ≤ 2 ^ W x + 1 := by
      have hsub : {u | Relation.ReflTransGen
          (fun a b : List Bool => a.length = W x ∧ b.length = W x ∧
            bitEdge D step (par x) a b = true)
          (padState encS (W x) (src x)) u} ⊆ {u : List Bool | u.length = W x} := by
        intro u hu
        induction hu with
        | refl => exact hsW
        | tail _ hbc _ => exact hbc.2.1
      refine (Set.encard_le_encard hsub).trans ?_
      have h2 : {u : List Bool | u.length = W x} ⊆
          ((Cslib.BitString.enumList (W x)).toFinset : Set (List Bool)) := by
        intro u hu
        simpa using hu
      refine (Set.encard_le_encard h2).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
      have := List.toFinset_card_le (Cslib.BitString.enumList (W x))
      rw [Cslib.BitString.length_enumList] at this
      exact_mod_cast this.trans (Nat.le_succ _)
    refine Relation.ReflTransGen.relatesWithinSteps_of_encard_le ?_ hfin
    have key : ∀ t, Relation.ReflTransGen
        (fun s t => step (par x) s t = true ∧ 2 * (encS t).length + 1 ≤ W x) (src x) t →
        2 * (encS t).length + 1 ≤ W x ∧ Relation.ReflTransGen
          (fun a b : List Bool => a.length = W x ∧ b.length = W x ∧
            bitEdge D step (par x) a b = true)
          (padState encS (W x) (src x)) (padState encS (W x) t) := by
      intro t ht
      induction ht with
      | refl => exact ⟨hsrcW x, .refl⟩
      | tail _ hbc ih =>
        refine ⟨hbc.2, ih.2.tail ⟨length_padState _ _ ih.1, length_padState _ _ hbc.2, ?_⟩⟩
        simp only [bitEdge, decState_padState, hbc.1]
    exact (key _ hx).2

end Proof
