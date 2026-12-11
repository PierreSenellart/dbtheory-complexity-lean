import Proof.Hard.Defs
import Proof.PolyFinset
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# The hardness reduction is polynomial-time
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Building blocks -/

theorem fact_mk {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ} {l : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat) (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (⟨p x, l x⟩ : Fact)) encIn Spec.encFact :=
  (ComputableInPolyTime.of_eq (fun _ => rfl) : ComputableInPolyTime
    (fun q : ℕ × List ℕ => (⟨q.1, q.2⟩ : Fact)) (encPair encNat (encList encNat)) Spec.encFact).comp
    (hp.prod hl)

theorem qc_polytime : ComputableInPolyTime qc encUnary encNat := by
  have h : ComputableInPolyTime (fun k : ℕ => 2 * k + 2) encUnary encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) ComputableInPolyTime.id') (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.unary_to_binary.comp h

theorem cc_polytime : ComputableInPolyTime cc encUnary encNat := by
  have h : ComputableInPolyTime (fun k : ℕ => 2 * k + 3) encUnary encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) ComputableInPolyTime.id') (ComputableInPolyTime.const 3)
  exact ComputableInPolyTime.unary_to_binary.comp h

theorem pow_half_polytime (a : ℕ) : ComputableInPolyTime (fun k : ℕ => 2 ^ (k / 2 + a))
    encUnary encNat :=
  ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_div_const 2) (ComputableInPolyTime.const a))

theorem qPair_polytime : ComputableInPolyTime qPair encUnary (encPair Spec.encFact encNat) := by
  have hpar : ComputableInPolyTime (fun k : ℕ => k % 2 == 0) encUnary encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_mod' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const 0)
  have hex : ComputableInPolyTime (fun k : ℕ => fEx (qc k)) encUnary Spec.encFact :=
    fact_mk (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.cons' qc_polytime (ComputableInPolyTime.const [0, 1]))
  have hun : ComputableInPolyTime (fun k : ℕ => fUn (qc k)) encUnary Spec.encFact :=
    fact_mk (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.cons' qc_polytime (ComputableInPolyTime.const [0, 1]))
  have h := (ComputableInPolyTime.ite' hpar hex hun).prod (pow_half_polytime 0)
  convert h using 2 with k
  simp [qPair]

theorem nPair_polytime : ComputableInPolyTime nPair encUnary (encPair Spec.encFact encNat) := by
  have hs : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have hf : ComputableInPolyTime (fun k : ℕ => fNx (qc k) (qc (k + 1))) encUnary Spec.encFact :=
    fact_mk (ComputableInPolyTime.const 5) (ComputableInPolyTime.cons' qc_polytime
      (ComputableInPolyTime.cons' (qc_polytime.comp hs) (ComputableInPolyTime.const [0, 1])))
  have hp : ComputableInPolyTime (fun k : ℕ => 2 ^ ((k + 1) / 2)) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp ((ComputableInPolyTime.unary_div_const 2).comp hs)
  exact hf.prod hp

abbrev encLit : Literal ℕ ↪ List Bool := encPair encNat encBool
abbrev encItem : Option (Literal ℕ) ↪ List Bool := encOption encLit

theorem items_polytime : ComputableInPolyTime items encCNF (encList encItem) := by
  have hc : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.map some ++ [none])
      (encPair encCNF (encList encLit)) (encList encItem) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.mapWithInput (f := fun _ l => some l) (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.optionSome encLit).comp (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.const [none])
  exact ComputableInPolyTime.flatMapWithInput (f := fun (_ : CNF ℕ) (c : Clause ℕ) =>
    c.map some ++ [none]) ComputableInPolyTime.id' hc

theorem lastIdx_eq : ∀ (L : List ℕ) (v : ℕ),
    lastIdx L v = (L.zipIdx.reverse.find? (fun e => decide (e.1 = v))).map Prod.snd
  | [], v => rfl
  | w :: L, v => by
    rw [lastIdx, lastIdx_eq L v, List.zipIdx_cons', List.reverse_cons, List.find?_append]
    rw [← List.map_reverse, List.find?_map]
    simp only [Function.comp_def, Prod.map_fst, id]
    rcases h : (L.zipIdx.reverse.find? fun e => decide (e.1 = v)) with _ | ⟨a, i⟩
    · simp only [h, Option.map_none, Option.none_or]
      by_cases hw : w = v <;> simp [hw]
    · simp [h]

theorem lastIdx_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ => lastIdx p.1 p.2)
    (encPair (encList encNat) encNat) (encOption encUnary) := by
  simp only [lastIdx_eq]
  have hl : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx.reverse)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.listReverse _).comp
      ((ComputableInPolyTime.zipIdx encNat).comp (ComputableInPolyTime.fst _ _))
  have ht : ComputableInPolyTime (fun q : (List ℕ × ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.1.2))
      (encPair (encPair (encList encNat) encNat) (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hf := ComputableInPolyTime.findWithInput (test := fun p e => decide (e.1 = p.2)) hl ht
  exact ComputableInPolyTime.optionMapWithInput (f := fun _ e => e.2) hf
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))

abbrev encX : List (ℕ × ℕ) × CNF ℕ ↪ List Bool := encPrenexCNF
abbrev encQ : (List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ) ↪ List Bool :=
  encPair encX (encPair encItem encUnary)
abbrev encFP : Fact × ℕ ↪ List Bool := encPair Spec.encFact encNat

theorem qs_polytime {γ : Type} {encIn : γ ↪ List Bool} {ps : γ → List (ℕ × ℕ)}
    (h : ComputableInPolyTime ps encIn (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x => qs (ps x)) encIn (encList encNat) := by
  unfold qs QBF.roundVars
  exact ComputableInPolyTime.flatMapWithInput (f := fun _ (p : ℕ × ℕ) => [p.1, p.2]) h
    (ComputableInPolyTime.cons' ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.cons' ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd _ _)) (ComputableInPolyTime.const [])))

theorem bitc_polytime : ComputableInPolyTime bitc encBool encNat := ComputableInPolyTime.of_finite _

theorem chainPair_polytime : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × CNF ℕ) ×
    (Option (Literal ℕ) × ℕ) => chainPair q.1.1 q.2) encQ (encOption encFP) := by
  have hlen : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ) =>
      q.1.1.length) encQ encUnary :=
    (ComputableInPolyTime.length_list _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have ht : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ) =>
      q.2.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have ht1 : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ) =>
      q.2.2 + 1) encQ encUnary :=
    ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
  have hfb : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ) =>
      some (fEn (cc q.2.2) (cc (q.2.2 + 1)), 2 ^ q.1.1.length)) encQ (encOption encFP) :=
    (ComputableInPolyTime.optionSome encFP).comp
      ((fact_mk (ComputableInPolyTime.const 8) (ComputableInPolyTime.cons' (cc_polytime.comp ht)
        (ComputableInPolyTime.cons' (cc_polytime.comp ht1) (ComputableInPolyTime.const [0, 1])))).prod
        (ComputableInPolyTime.binary_two_pow.comp hlen))
  -- the body, on `(q, l)`
  have hval : ComputableInPolyTime (fun r : ((List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ)) ×
      Literal ℕ => lastIdx (qs r.1.1.1) r.2.1) (encPair encQ encLit) (encOption encUnary) :=
    lastIdx_polytime.comp ((qs_polytime ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))).prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hR : ComputableInPolyTime (fun r : (((List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ)) ×
      Literal ℕ) × ℕ => r.1.1) (encPair (encPair encQ encLit) encUnary) encQ :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hL : ComputableInPolyTime (fun r : (((List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ)) ×
      Literal ℕ) × ℕ => r.1.2) (encPair (encPair encQ encLit) encUnary) encLit :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun r : (((List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ)) ×
      Literal ℕ) × ℕ => r.2) (encPair (encPair encQ encLit) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hf : ComputableInPolyTime (fun r : (((List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ)) ×
      Literal ℕ) × ℕ => (fLt (cc r.1.1.2.2) (qc r.2) (cc (r.1.1.2.2 + 1)) (bitc !r.1.2.2)
        (bitc r.1.2.2), 2 ^ (r.1.1.1.1.length + 1))) (encPair (encPair encQ encLit) encUnary)
        encFP := by
    refine (fact_mk (ComputableInPolyTime.const 7) ?_).prod ?_
    · refine ComputableInPolyTime.cons' (cc_polytime.comp (ht.comp hR)) ?_
      refine ComputableInPolyTime.cons' (qc_polytime.comp hk) ?_
      refine ComputableInPolyTime.cons' (cc_polytime.comp (ht1.comp hR)) ?_
      refine ComputableInPolyTime.cons' (bitc_polytime.comp (ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.snd _ _).comp hL))) ?_
      refine ComputableInPolyTime.cons' (bitc_polytime.comp ((ComputableInPolyTime.snd _ _).comp hL)) ?_
      exact ComputableInPolyTime.const [0, 1]
    · exact ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.unary_add' (hlen.comp hR) (ComputableInPolyTime.const 1))
  have hbody := ComputableInPolyTime.optionMapWithInput
    (f := fun (r : ((List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ)) × Literal ℕ) k =>
      (fLt (cc r.1.2.2) (qc k) (cc (r.1.2.2 + 1)) (bitc !r.2.2) (bitc r.2.2),
        2 ^ (r.1.1.1.length + 1))) hval hf
  have h := ComputableInPolyTime.optionElimWithInput (value := fun q => q.2.1)
    (body := fun (q : (List (ℕ × ℕ) × CNF ℕ) × (Option (Literal ℕ) × ℕ)) (l : Literal ℕ) =>
      (lastIdx (qs q.1.1) l.1).map fun k =>
        (fLt (cc q.2.2) (qc k) (cc (q.2.2 + 1)) (bitc !l.2) (bitc l.2), 2 ^ (q.1.1.length + 1)))
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) hfb hbody
  convert h using 2 with q
  obtain ⟨x, it, t⟩ := q
  cases it <;> rfl

theorem filterMap_eq {α β : Type} (f : α → Option β) (d : β) (l : List α) :
    l.filterMap f = ((l.map f).filter Option.isSome).map (fun o => o.getD d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, ih]
    cases h : f a <;> simp [h]

theorem chainPairs_polytime : ComputableInPolyTime
    (fun x : List (ℕ × ℕ) × CNF ℕ => (items x.2).zipIdx.filterMap (chainPair x.1))
    encX (encList encFP) := by
  simp only [filterMap_eq (chainPair _) ((⟨0, []⟩ : Fact), 0)]
  have hz : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => (items x.2).zipIdx) encX
      (encList (encPair encItem encUnary)) :=
    (ComputableInPolyTime.zipIdx encItem).comp (items_polytime.comp (ComputableInPolyTime.snd _ _))
  have hm := ComputableInPolyTime.mapWithInput (f := fun x it => chainPair x.1 it) hz
    chainPair_polytime
  have hfil := ComputableInPolyTime.filterWithInput (test := fun _ (o : Option (Fact × ℕ)) => o.isSome)
    hm (ComputableInPolyTime.optionIsSome (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.mapWithInput (f := fun _ (o : Option (Fact × ℕ)) => o.getD (⟨0, []⟩, 0))
    hfil (ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const _))

theorem pairs_polytime : ComputableInPolyTime pairs encX (encList encFP) := by
  have hlen : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => x.1.length) encX encUnary :=
    (ComputableInPolyTime.length_list _).comp (ComputableInPolyTime.fst _ _)
  have h2n : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => 2 * x.1.length) encX encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hlen
  have hA : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ =>
      (List.range (2 * x.1.length + 1)).map qPair) encX (encList encFP) :=
    ComputableInPolyTime.mapWithInput (f := fun _ k => qPair k)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' h2n (ComputableInPolyTime.const 1)))
      (qPair_polytime.comp (ComputableInPolyTime.snd _ _))
  have hB : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ =>
      (List.range (2 * x.1.length)).map nPair) encX (encList encFP) :=
    ComputableInPolyTime.mapWithInput (f := fun _ k => nPair k)
      (ComputableInPolyTime.range.comp h2n) (nPair_polytime.comp (ComputableInPolyTime.snd _ _))
  have hC : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ =>
      [(fLs (qc (2 * x.1.length)) (cc 0), 2 ^ x.1.length)]) encX (encList encFP) :=
    ComputableInPolyTime.cons' ((fact_mk (ComputableInPolyTime.const 6)
      (ComputableInPolyTime.cons' (qc_polytime.comp h2n) (ComputableInPolyTime.const _))).prod
      (ComputableInPolyTime.binary_two_pow.comp hlen)) (ComputableInPolyTime.const [])
  have hE : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ =>
      [(fFn (cc (items x.2).length), 2 ^ x.1.length)]) encX (encList encFP) :=
    ComputableInPolyTime.cons' ((fact_mk (ComputableInPolyTime.const 9)
      (ComputableInPolyTime.cons' (cc_polytime.comp ((ComputableInPolyTime.length_list _).comp
        (items_polytime.comp (ComputableInPolyTime.snd _ _)))) (ComputableInPolyTime.const _))).prod
      (ComputableInPolyTime.binary_two_pow.comp hlen)) (ComputableInPolyTime.const [])
  unfold pairs
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hA hB) hC)
      chainPairs_polytime) hE

/-- **The reduction is polynomial-time.** -/
theorem red_polytime : ComputableInPolyTime red encPrenexCNF Spec.enc := by
  have hdb := PF.toFinset_polytime Spec.encFact
    ((ComputableInPolyTime.mapWithInput (f := fun _ (p : Fact × ℕ) => p.1) pairs_polytime
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))))
  have hbag := PF.toFinset_polytime Spec.encBagPair pairs_polytime
  have htriple := hdb.prod ((ComputableInPolyTime.const (encOut := encList encNat) [qc 0]).prod hbag)
  have hmk : ComputableInPolyTime
      (fun t : Finset Fact × List ℕ × Finset (Fact × ℕ) => (⟨t.1, t.2.1, t.2.2⟩ : Instance))
      Spec.encFields Spec.enc := ComputableInPolyTime.of_eq (fun _ => rfl)
  have h := hmk.comp htriple
  have hred : red = (fun t : Finset Fact × List ℕ × Finset (Fact × ℕ) =>
      (⟨t.1, t.2.1, t.2.2⟩ : Instance)) ∘ (fun x => (((pairs x).map (fun p => p.1)).toFinset,
        [qc 0], (pairs x).toFinset)) := by
    funext x; rfl
  rw [hred]
  exact h

end Hard
