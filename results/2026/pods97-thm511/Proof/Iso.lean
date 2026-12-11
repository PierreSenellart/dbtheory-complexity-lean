import Spec

/-!
# Structures that are words

A structure over `Spec.L` whose order and letters are read off an injective key into a
linear order, together with the sorted list of all its keys, is isomorphic to the encoding
of any instance whose word is the list of the letters of the keys.
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

theorem fin2_eq {X : Type} (x : Fin 2 → X) : x = ![x 0, x 1] := by
  funext i; fin_cases i <;> rfl

theorem fin1_eq {X : Type} (x : Fin 1 → X) : x = ![x 0] := by
  funext i; fin_cases i; rfl

theorem iso_of_keys {X : Type} [L.Structure X] {K : Type} [LinearOrder K] (key : X → K)
    (hinj : Function.Injective key) (KS : List K) (hsort : KS.Pairwise (· < ·))
    (hmem : ∀ x, key x ∈ KS) (hsurj : ∀ k ∈ KS, ∃ x, key x = k)
    (letterK : K → Letter) (hlt : ∀ x y : X, SLt x y ↔ key x < key y)
    (hlet : ∀ ℓ (x : X), SLet ℓ x ↔ letterK (key x) = ℓ)
    (I : Problem.Instance) (hw : KS.map letterK = word I) :
    Nonempty (encoding.Univ I ≃[L] X) := by
  have hlen : KS.length = (word I).length := by rw [← hw, List.length_map]
  have hnd : KS.Nodup := hsort.nodup
  let f : Fin (word I).length → X := fun i =>
    Classical.choose (hsurj (KS[i.1]'(by rw [hlen]; exact i.2)) (List.getElem_mem _))
  have hf : ∀ i, key (f i) = KS[i.1]'(by rw [hlen]; exact i.2) := fun i =>
    Classical.choose_spec (hsurj (KS[i.1]'(by rw [hlen]; exact i.2)) (List.getElem_mem _))
  have hord : ∀ i j : Fin (word I).length, i < j ↔ key (f i) < key (f j) := by
    intro i j
    rw [hf, hf]
    have hp := List.pairwise_iff_getElem.mp hsort
    constructor
    · intro h
      exact hp _ _ _ _ h
    · intro h
      by_contra hc
      rcases lt_or_eq_of_le (not_lt.mp hc) with h' | h'
      · exact lt_asymm h (hp _ _ _ _ h')
      · subst h'
        exact lt_irrefl _ h
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      have := congrArg key h
      rw [hf, hf, hnd.getElem_inj_iff] at this
      exact Fin.ext this
    · intro x
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (hmem x)
      refine ⟨⟨i, by rw [← hlen]; exact hi⟩, hinj ?_⟩
      rw [hf]
      exact he
  let e := Equiv.ofBijective f hbij
  refine ⟨{ toEquiv := e
            map_fun' := fun g => isEmptyElim g
            map_rel' := fun {n} r x => ?_ }⟩
  cases r with
  | lt =>
    rw [fin2_eq x]
    have hc : e.toFun ∘ ![x 0, x 1] = ![f (x 0), f (x 1)] := by
      funext i; fin_cases i <;> rfl
    show RelMap ltSym (e.toFun ∘ ![x 0, x 1]) ↔ RelMap ltSym ![x 0, x 1]
    rw [hc]
    change SLt (f (x 0)) (f (x 1)) ↔ SLt (pt I (x 0)) (pt I (x 1))
    rw [hlt, enc_lt]
    exact (hord (ix I (x 0)) (ix I (x 1))).symm
  | letter ℓ =>
    rw [fin1_eq x]
    have hc : e.toFun ∘ ![x 0] = ![f (x 0)] := by
      funext i; fin_cases i; rfl
    show RelMap (letterSym ℓ) (e.toFun ∘ ![x 0]) ↔ RelMap (letterSym ℓ) ![x 0]
    rw [hc]
    change SLet ℓ (f (x 0)) ↔ SLet ℓ (pt I (x 0))
    rw [hlet, enc_let]
    have hi : (ix I (x 0)).1 < KS.length := by rw [hlen]; exact (ix I (x 0)).2
    have h1 : key (f (ix I (x 0))) = KS[(ix I (x 0)).1] := hf _
    have h2 : (word I).get (ix I (x 0)) = letterK (KS[(ix I (x 0)).1]) := by
      simp [← hw]
    change letterK (key (f (ix I (x 0)))) = ℓ ↔ (word I).get (ix I (x 0)) = ℓ
    rw [h1, h2]

/-- The restricted problem on a structure isomorphic to an encoding is the count. -/
theorem restrict_eq_count {X : Type} [L.Structure X] (I : Problem.Instance)
    (e : encoding.Univ I ≃[L] X) : (problem.restrict wfSentence) X = Problem.count I := by
  rw [← (problem.restrict wfSentence).iso_invariant e, faithful I]

end Spec
