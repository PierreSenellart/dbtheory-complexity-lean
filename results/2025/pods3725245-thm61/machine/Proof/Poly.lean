import Proof.Gadget
import Proof.Sort
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Polynomial-time computability of the reduction and of sorting
-/

namespace Res

open Problem Cslib.Complexity Turing.MultiTapeTM

set_option maxHeartbeats 2000000 in
theorem ltB_poly : ComputableInPolyTime (fun p : Fact × Fact => ltB p.1 p.2)
    (encPair Spec.encFact Spec.encFact) encBool := by
  unfold ltB Spec.encFact
  have h1 := ComputableInPolyTime.binary_lt'
    (input := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
    (left := fun p : Fact × Fact => p.1.1) (right := fun p => p.2.1) (by fun_prop) (by fun_prop)
  have h2 := ComputableInPolyTime.binary_lt'
    (input := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
    (left := fun p : Fact × Fact => p.1.2.1) (right := fun p => p.2.2.1) (by fun_prop) (by fun_prop)
  have h3 := ComputableInPolyTime.binary_lt'
    (input := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
    (left := fun p : Fact × Fact => p.1.2.2) (right := fun p => p.2.2.2) (by fun_prop) (by fun_prop)
  have e1 : ComputableInPolyTime (fun p : Fact × Fact => decide (p.1.1 = p.2.1))
      (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
      encBool := by fun_prop
  have e2 : ComputableInPolyTime (fun p : Fact × Fact => decide (p.1.2.1 = p.2.2.1))
      (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
      encBool := by fun_prop
  exact ComputableInPolyTime.bool_or' h1 (ComputableInPolyTime.bool_and' e1
    (ComputableInPolyTime.bool_or' h2 (ComputableInPolyTime.bool_and' e2 h3)))

@[fun_prop] theorem ltB_poly' {α : Type} {enc : α ↪ List Bool} {f g : α → Fact}
    (hf : ComputableInPolyTime f enc Spec.encFact) (hg : ComputableInPolyTime g enc Spec.encFact) :
    ComputableInPolyTime (fun a => ltB (f a) (g a)) enc encBool :=
  ltB_poly.comp (hf.prod hg)

set_option maxHeartbeats 2000000 in
/-- Sorting facts is polynomial-time. -/
theorem sortF_poly : ComputableInPolyTime sortF (encList Spec.encFact) (encList Spec.encFact) := by
  unfold sortF rsel rankOf
  fun_prop

namespace SG

variable (G : SG)

set_option maxHeartbeats 2000000 in
theorem nd_poly (n : ℕ) : ComputableInPolyTime (fun c : (ℕ × ℕ) × ℕ => G.nd c.1.1 c.1.2 c.2 n)
    (encPair (encPair encNat encNat) encNat) encNat := by
  by_cases h1 : n = G.sin
  · have e : (fun c : (ℕ × ℕ) × ℕ => G.nd c.1.1 c.1.2 c.2 n) = fun c => 4 * c.1.1 := by
      funext c; simp [nd, h1]
    rw [e]; fun_prop
  by_cases h2 : n = G.tin
  · have e : (fun c : (ℕ × ℕ) × ℕ => G.nd c.1.1 c.1.2 c.2 n) = fun c => 4 * c.1.1 + 1 := by
      funext c; unfold nd; rw [if_neg h1, if_pos h2]
    rw [e]; fun_prop
  by_cases h3 : n = G.sout
  · have e : (fun c : (ℕ × ℕ) × ℕ => G.nd c.1.1 c.1.2 c.2 n) = fun c => 4 * c.1.2 := by
      funext c; unfold nd; rw [if_neg h1, if_neg h2, if_pos h3]
    rw [e]; fun_prop
  by_cases h4 : n = G.tout
  · have e : (fun c : (ℕ × ℕ) × ℕ => G.nd c.1.1 c.1.2 c.2 n) = fun c => 4 * c.1.2 + 1 := by
      funext c; unfold nd; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    rw [e]; fun_prop
  have e : (fun c : (ℕ × ℕ) × ℕ => G.nd c.1.1 c.1.2 c.2 n) = fun c => 4 * (G.C * c.2 + n) + 2 := by
    funext c; unfold nd; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rw [e]; fun_prop

set_option maxHeartbeats 2000000 in
theorem img_poly (f : Fact) : ComputableInPolyTime (fun c : (ℕ × ℕ) × ℕ => G.img c f)
    (encPair (encPair encNat encNat) encNat) Spec.encFact := by
  have a1 := G.nd_poly f.1
  have a2 := G.nd_poly f.2.2
  unfold img Spec.encFact
  fun_prop

omit G in
theorem copies_poly : ComputableInPolyTime (fun x : VertexCoverInstance => copies x.graph)
    encVertexCoverInstance (encList (encPair (encPair encNat encNat) encNat)) := by
  have : (fun x : VertexCoverInstance => copies x.graph) =
      fun x => ((fe x.graph).zipIdx).map (fun p => (p.1, p.2)) := by
    funext x; simp [copies]
  rw [this]
  unfold fe
  fun_prop

set_option maxHeartbeats 2000000 in
theorem xi_poly : ComputableInPolyTime (fun x : VertexCoverInstance => G.xi x.graph)
    encVertexCoverInstance (encList Spec.encFact) := by
  have hc := copies_poly
  have hD : ComputableInPolyTime (fun c : (ℕ × ℕ) × ℕ => G.D.map (G.img c))
      (encPair (encPair encNat encNat) encNat) (encList Spec.encFact) :=
    ComputableInPolyTime.mapConst G.D (fun f _ => G.img_poly f)
  have hD' : ComputableInPolyTime
      (fun p : VertexCoverInstance × ((ℕ × ℕ) × ℕ) => G.D.map (G.img p.2))
      (encPair encVertexCoverInstance (encPair (encPair encNat encNat) encNat))
      (encList Spec.encFact) := hD.comp (ComputableInPolyTime.snd _ _)
  have hF := ComputableInPolyTime.flatMapWithInput (f := fun _ c => G.D.map (G.img c)) hc hD'
  have hV : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices.map G.vF)
      encVertexCoverInstance (encList Spec.encFact) := by
    unfold vF Spec.encFact; fun_prop
  unfold xi
  exact ComputableInPolyTime.listAppend' hV hF

end SG

end Res
