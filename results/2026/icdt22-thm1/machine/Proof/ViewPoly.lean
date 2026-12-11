import Proof.RawEnc

/-!
# Polynomial time for the raw tuples of view automata
-/

namespace Proof

open Turing.MultiTapeTM CDFA

abbrev encT : ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat encNat)

theorem encTriple_polyTime : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => Spec.encTriple t)
    encT encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem viewTrans_polyTime {π : Type} {encP : π ↪ List Bool} (K size init : π → ℕ)
    (next : π → ℕ → ℕ → ℕ) (acc : π → ℕ → Bool)
    (hK : ComputableInPolyTime K encP encUnary) (hsize : ComputableInPolyTime size encP encUnary)
    (hinit : ComputableInPolyTime init encP encNat)
    (hnext : ComputableInPolyTime (fun q : π × ℕ × ℕ => next q.1 q.2.1 q.2.2)
      (encPair encP (encPair encNat encNat)) encNat)
    (hacc : ComputableInPolyTime (fun q : π × ℕ => acc q.1 q.2) (encPair encP encNat) encBool) :
    ComputableInPolyTime (fun q => viewTrans (K q) ⟨size q, init q, next q, acc q⟩) encP
      (encList encT) := by
  unfold viewTrans
  dsimp only
  have hhead : ComputableInPolyTime (fun q => ((0 : ℕ), K q, init q + 2)) encP encT :=
    (ComputableInPolyTime.const (encOut := encNat) 0).prod
      ((ComputableInPolyTime.unary_to_binary.comp hK).prod
        (ComputableInPolyTime.binary_add' hinit (ComputableInPolyTime.const 2)))
  have hg : ComputableInPolyTime (fun r : (π × ℕ) × ℕ => (r.1.2 + 2, r.2, next r.1.1 r.1.2 r.2 + 2))
      (encPair (encPair encP encUnary) encUnary) encT := by
    have h1 : ComputableInPolyTime (fun r : (π × ℕ) × ℕ => r.1.2)
        (encPair (encPair encP encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have h2 : ComputableInPolyTime (fun r : (π × ℕ) × ℕ => r.2)
        (encPair (encPair encP encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h0 : ComputableInPolyTime (fun r : (π × ℕ) × ℕ => r.1.1)
        (encPair (encPair encP encUnary) encUnary) encP :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.binary_add' h1 (ComputableInPolyTime.const 2)).prod
      (h2.prod (ComputableInPolyTime.binary_add' (hnext.comp (h0.prod (h1.prod h2)))
        (ComputableInPolyTime.const 2)))
  have hf : ComputableInPolyTime
      (fun p : π × ℕ => (List.range (K p.1)).map (fun a => (p.2 + 2, a, next p.1 p.2 a + 2)))
      (encPair encP encUnary) (encList encT) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hK.comp (ComputableInPolyTime.fst _ _))) hg
  have hmid := ComputableInPolyTime.flatMapWithInput
    (f := fun q m => (List.range (K q)).map (fun a => (m + 2, a, next q m a + 2)))
    (ComputableInPolyTime.range.comp hsize) hf
  have htest : ComputableInPolyTime (fun p : π × ℕ => !acc p.1 p.2) (encPair encP encUnary)
      encBool :=
    ComputableInPolyTime.bool_not.comp (hacc.comp ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))))
  have hfilt := ComputableInPolyTime.filterWithInput (test := fun q m => !acc q m)
    (ComputableInPolyTime.range.comp hsize) htest
  have hh : ComputableInPolyTime (fun r : π × ℕ => (r.2 + 2, K r.1 + 1, (1 : ℕ)))
      (encPair encP encUnary) encT :=
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.snd _ _)) (ComputableInPolyTime.const 2)).prod
      ((ComputableInPolyTime.binary_add' (ComputableInPolyTime.unary_to_binary.comp
        (hK.comp (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.const 1))
  have hlast := ComputableInPolyTime.mapWithInput (f := fun q m => (m + 2, K q + 1, (1 : ℕ)))
    hfilt hh
  exact ComputableInPolyTime.cons' hhead (ComputableInPolyTime.listAppend' hmid hlast)

theorem viewRaw_polyTime {π : Type} {encP : π ↪ List Bool} (K size init : π → ℕ)
    (next : π → ℕ → ℕ → ℕ) (acc : π → ℕ → Bool)
    (hK : ComputableInPolyTime K encP encUnary) (hsize : ComputableInPolyTime size encP encUnary)
    (hinit : ComputableInPolyTime init encP encNat)
    (hnext : ComputableInPolyTime (fun q : π × ℕ × ℕ => next q.1 q.2.1 q.2.2)
      (encPair encP (encPair encNat encNat)) encNat)
    (hacc : ComputableInPolyTime (fun q : π × ℕ => acc q.1 q.2) (encPair encP encNat) encBool) :
    ComputableInPolyTime (fun q => viewRaw (K q) ⟨size q, init q, next q, acc q⟩) encP
      rawAutEnc := by
  unfold viewRaw
  dsimp only
  have ht := viewTrans_polyTime K size init next acc hK hsize hinit hnext hacc
  exact (ComputableInPolyTime.unary_add' hsize (ComputableInPolyTime.const 2)).prod
    ((sortDedup_polyTime.comp ((ComputableInPolyTime.map encTriple_polyTime).comp ht)).prod
      ((ComputableInPolyTime.const _).prod (ComputableInPolyTime.const _)))

end Proof
