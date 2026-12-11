import Proof.CheckDef

/-!
# Polynomial-time certificates for the pieces of the verifier
-/

namespace Proof

open Problem Spec Turing.MultiTapeTM

abbrev encE : Entry ↪ List Bool := encPair encBits (encList (encList encTTok))
abbrev encSt : Stack ↪ List Bool := encList (encList (encList encTTok))

theorem encNat_bits : ComputableInPolyTime (fun n : ℕ => (encNat n : List Bool)) encNat encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem isIntB_polyTime : ComputableInPolyTime isIntB encBits encBool := by
  unfold isIntB; fun_prop
theorem isTreeB_polyTime : ComputableInPolyTime isTreeB encBits encBool := by
  unfold isTreeB; fun_prop
theorem isNodeB_polyTime : ComputableInPolyTime isNodeB encBits encBool := by
  unfold isNodeB; fun_prop
theorem isVarB_polyTime : ComputableInPolyTime isVarB encBits encBool := by
  unfold isVarB; fun_prop

theorem canonB_polyTime : ComputableInPolyTime canonB encBits encBool := by
  unfold canonB
  have h1 : ComputableInPolyTime (fun l : List Bool => l.drop 2) encBits encBits := by fun_prop
  have h2 : ComputableInPolyTime (fun l : List Bool => encNat (ofBits (l.drop 2))) encBits
      encBits :=
    encNat_bits.comp (ComputableInPolyTime.bitsToNat.comp h1)
  have h3 := ComputableInPolyTime.decide_eq' h2 h1
  fun_prop

theorem lookup_polyTime : ComputableInPolyTime (fun p : List Entry × List Bool => lookup p.1 p.2)
    (encPair (encList encE) encBits) (encList (encList encTTok)) := by
  unfold lookup
  fun_prop

theorem takeB_polyTime {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × List α => takeB p.1 p.2)
      (encPair encNat (encList e)) (encList e) := by
  unfold takeB
  have hz : ComputableInPolyTime (fun p : ℕ × List α => p.2.zipIdx)
      (encPair encNat (encList e)) (encList (encPair e encUnary)) :=
    (ComputableInPolyTime.zipIdx e).comp (ComputableInPolyTime.snd _ _)
  have ht : ComputableInPolyTime (fun q : (ℕ × List α) × (α × ℕ) => decide (q.2.2 < q.1.1))
      (encPair (encPair encNat (encList e)) (encPair e encUnary)) encBool := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List α) × (α × ℕ) => q.2.2)
        (encPair (encPair encNat (encList e)) (encPair e encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have h2 : ComputableInPolyTime (fun q : (ℕ × List α) × (α × ℕ) => q.1.1)
        (encPair (encPair encNat (encList e)) (encPair e encUnary)) encNat := by fun_prop
    exact ComputableInPolyTime.binary_lt' h1 h2
  have hf := ComputableInPolyTime.filterWithInput (test := fun p q => decide (q.2 < p.1)) hz ht
  exact ComputableInPolyTime.mapWithInput hf (by fun_prop)

theorem dropB_polyTime {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × List α => dropB p.1 p.2)
      (encPair encNat (encList e)) (encList e) := by
  unfold dropB
  have hz : ComputableInPolyTime (fun p : ℕ × List α => p.2.zipIdx)
      (encPair encNat (encList e)) (encList (encPair e encUnary)) :=
    (ComputableInPolyTime.zipIdx e).comp (ComputableInPolyTime.snd _ _)
  have ht : ComputableInPolyTime (fun q : (ℕ × List α) × (α × ℕ) => decide (q.1.1 ≤ q.2.2))
      (encPair (encPair encNat (encList e)) (encPair e encUnary)) encBool := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List α) × (α × ℕ) => q.2.2)
        (encPair (encPair encNat (encList e)) (encPair e encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have h2 : ComputableInPolyTime (fun q : (ℕ × List α) × (α × ℕ) => q.1.1)
        (encPair (encPair encNat (encList e)) (encPair e encUnary)) encNat := by fun_prop
    exact ComputableInPolyTime.binary_le' h2 h1
  have hf := ComputableInPolyTime.filterWithInput (test := fun p q => decide (p.1 ≤ q.2)) hz ht
  exact ComputableInPolyTime.mapWithInput hf (by fun_prop)

theorem nodeLabel_polyTime :
    ComputableInPolyTime (fun p : List Entry × List Bool => nodeLabel p.1 p.2)
      (encPair (encList encE) encBits) encNat := by
  unfold nodeLabel
  have h1 := isNodeB_polyTime.comp (ComputableInPolyTime.snd (encList encE) encBits)
  have h2 := lookup_polyTime
  have h3 : ComputableInPolyTime (fun p : List Entry × List Bool => p.2.drop 2)
      (encPair (encList encE) encBits) encBits := by fun_prop
  have h4 := ComputableInPolyTime.bitsToNat.comp h3
  fun_prop

theorem buildTree_polyTime :
    ComputableInPolyTime (fun p : ℕ × Stack => buildTree p.1 p.2)
      (encPair encNat encSt) (encList encTTok) := by
  unfold buildTree
  have h1 : ComputableInPolyTime (fun p : ℕ × Stack => p.2.flatten)
      (encPair encNat encSt) (encList (encList encTTok)) := by fun_prop
  have h2 : ComputableInPolyTime (fun p : ℕ × Stack => p.2.flatten.length)
      (encPair encNat encSt) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list _).comp h1)
  have h3 : ComputableInPolyTime (fun p : ℕ × Stack => p.2.flatten.flatten)
      (encPair encNat encSt) (encList encTTok) := (ComputableInPolyTime.flatten _).comp h1
  exact ComputableInPolyTime.cons' (ComputableInPolyTime.prod (by fun_prop) h2) h3

end Proof

namespace Proof

open Problem Spec Turing.MultiTapeTM

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem buildTree_polyTime' {f : γ → ℕ} {g : γ → Stack}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encSt) :
    ComputableInPolyTime (fun x => buildTree (f x) (g x)) encIn (encList encTTok) := by
  have h := ComputableInPolyTime.comp buildTree_polyTime (ComputableInPolyTime.prod hf hg)
  exact h

theorem nodeLabel_polyTime' {f : γ → List Entry} {g : γ → List Bool}
    (hf : ComputableInPolyTime f encIn (encList encE)) (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun x => nodeLabel (f x) (g x)) encIn encNat := by
  have h := ComputableInPolyTime.comp nodeLabel_polyTime (ComputableInPolyTime.prod hf hg)
  exact h

theorem lookup_polyTime' {f : γ → List Entry} {g : γ → List Bool}
    (hf : ComputableInPolyTime f encIn (encList encE)) (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun x => lookup (f x) (g x)) encIn (encList (encList encTTok)) := by
  have h := ComputableInPolyTime.comp lookup_polyTime (ComputableInPolyTime.prod hf hg)
  exact h

theorem takeB_polyTime' {α : Type} {e : α ↪ List Bool} {f : γ → ℕ} {g : γ → List α}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn (encList e)) :
    ComputableInPolyTime (fun x => takeB (f x) (g x)) encIn (encList e) := by
  have h := ComputableInPolyTime.comp (takeB_polyTime e) (ComputableInPolyTime.prod hf hg)
  exact h

theorem dropB_polyTime' {α : Type} {e : α ↪ List Bool} {f : γ → ℕ} {g : γ → List α}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn (encList e)) :
    ComputableInPolyTime (fun x => dropB (f x) (g x)) encIn (encList e) := by
  have h := ComputableInPolyTime.comp (dropB_polyTime e) (ComputableInPolyTime.prod hf hg)
  exact h

abbrev encIn3 : (List Entry × Stack) × PTok ↪ List Bool := encPair (encPair (encList encE) encSt) encPTok

theorem istep_polyTime : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok => istep p.1.1 p.1.2 p.2)
    encIn3 encSt := by
  unfold istep
  have hl : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok => p.2.1) encIn3 encBits := by fun_prop
  have hE : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok => p.1.1) encIn3 (encList encE) := by fun_prop
  have hst : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok => p.1.2) encIn3 encSt := by fun_prop
  have hk : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok => p.2.2) encIn3 encNat := by fun_prop
  have hlk := lookup_polyTime' hE hl
  have hc1 := isIntB_polyTime.comp hl
  have hc2 := isTreeB_polyTime.comp hl
  have hb1 : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok => lookup p.1.1 p.2.1 :: p.1.2) encIn3 encSt :=
    ComputableInPolyTime.cons' hlk hst
  have hb2 : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok => [(lookup p.1.1 p.2.1).headD [(0, 0)]] :: p.1.2) encIn3 encSt := by
    have h1 : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok =>
        (lookup p.1.1 p.2.1).headD [(0, 0)]) encIn3 (encList encTTok) :=
      ComputableInPolyTime.listHeadDWithInput (fallback := fun _ => [(0, 0)]) hlk
        (ComputableInPolyTime.const _)
    have h2 : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok =>
        [(lookup p.1.1 p.2.1).headD [(0, 0)]]) encIn3 (encList (encList encTTok)) :=
      ComputableInPolyTime.cons' (tail := fun _ => []) h1 (ComputableInPolyTime.const _)
    exact ComputableInPolyTime.cons' h2 hst
  have hb3 : ComputableInPolyTime (fun p : (List Entry × Stack) × PTok =>
      [buildTree (nodeLabel p.1.1 p.2.1) (takeB p.2.2 p.1.2)] :: dropB p.2.2 p.1.2) encIn3 encSt := by
    have g3 := buildTree_polyTime' (nodeLabel_polyTime' hE hl) (takeB_polyTime' hk hst)
    have g4 := dropB_polyTime' hk hst
    have g5 := ComputableInPolyTime.cons' (tail := fun _ => []) g3 (ComputableInPolyTime.const _)
    exact ComputableInPolyTime.cons' g5 g4
  exact ComputableInPolyTime.ite hc1 hb1 (ComputableInPolyTime.ite hc2 hb2 hb3)


end Proof
