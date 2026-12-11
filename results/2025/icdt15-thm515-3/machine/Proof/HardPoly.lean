import Proof.HardR
import Proof.Enc
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Membership

/-!
# Hardness, part 5: the reduction is computable in polynomial time
-/

namespace Problem.Hard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime TQBF

theorem arity_pt : ComputableInPolyTime arity encKind encUnary := of_finite _

lemma arSum_eq (l : List Tok) :
    arSum l = l.countP (fun t => decide (1 ≤ arity t.1)) +
      l.countP (fun t => decide (2 ≤ arity t.1)) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [arSum_cons, List.countP_cons, List.countP_cons, ih]
    obtain ⟨k, v⟩ := t
    cases k <;> simp [arity] <;> omega

theorem arSum_pt : ComputableInPolyTime arSum (encList encToken) encUnary := by
  have h1 : ComputableInPolyTime (fun t : Tok => decide (1 ≤ arity t.1)) encToken encBool :=
    (of_finite (encIn := encKind) (encOut := encBool) fun k : QBF.Kind => decide (1 ≤ arity k)).comp
      (by fun_prop)
  have h2 : ComputableInPolyTime (fun t : Tok => decide (2 ≤ arity t.1)) encToken encBool :=
    (of_finite (encIn := encKind) (encOut := encBool) fun k : QBF.Kind => decide (2 ≤ arity k)).comp
      (by fun_prop)
  simp only [funext arSum_eq]
  have hc1 : ComputableInPolyTime (fun l : List Tok => l.countP fun t => decide (1 ≤ arity t.1))
      (encList encToken) encUnary :=
    countPWith (h1.comp (snd encBool encToken)) (const true) id'
  have hc2 : ComputableInPolyTime (fun l : List Tok => l.countP fun t => decide (2 ≤ arity t.1))
      (encList encToken) encUnary :=
    countPWith (h2.comp (snd encBool encToken)) (const true) id'
  exact unary_add' hc1 hc2

theorem subLen_pt : ComputableInPolyTime (fun p : List Tok × ℕ => subLen p.1 p.2)
    (encPair (encList encToken) encUnary) encUnary := by
  unfold subLen
  have ha := arSum_pt
  have htest : ComputableInPolyTime
      (fun q : (List Tok × ℕ) × ℕ => decide (1 ≤ q.2 ∧ q.2 = 1 + arSum ((q.1.1.drop q.1.2).take q.2)))
      (encPair (encPair (encList encToken) encUnary) encUnary) encBool := by
    fun_prop
  have hfind := findWith htest id' (list := fun p : List Tok × ℕ => List.range (p.1.length + 1))
    (by fun_prop)
  exact optionGetDWithInput hfind (const 0)

theorem mapPure {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encA encB)
    {list : γ → List α} (hl : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).map f) encIn (encList encB) :=
  mapWith (f := fun p : Bool × α => f p.2) (hf.comp (snd encBool encA))
    (const (encOut := encBool) true) hl

theorem flatMapPure {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encIn : γ ↪ List Bool} {f : α → List β} (hf : ComputableInPolyTime f encA (encList encB))
    {list : γ → List α} (hl : ComputableInPolyTime list encIn (encList encA)) :
    ComputableInPolyTime (fun x => (list x).flatMap f) encIn (encList encB) :=
  flatMapWith (f := fun p : Bool × α => f p.2) (hf.comp (snd encBool encA))
    (const (encOut := encBool) true) hl

abbrev encGIn : List Tok × (Tok × ℕ) ↪ List Bool :=
  encPair (encList encToken) (encPair encToken encUnary)

/-- Unary arithmetic expressions converted to binary. -/
theorem unaryNat_pt {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) : ComputableInPolyTime f enc encNat :=
  unary_to_binary.comp hf

theorem kArgs_pt : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) =>
    kArgs p.1 p.2.2 p.2.1.2 p.2.1.1) encGIn (encList encNat) := by
  have hk : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => p.2.2) encGIn encUnary := by
    fun_prop
  have hT : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => p.1) encGIn
    (encList encToken) := by fun_prop
  have hv : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => p.2.1.2) encGIn encNat := by
    fun_prop
  have hs : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => subLen p.1 (p.2.2 + 1))
      encGIn encUnary := subLen_pt.comp (hT.prod (unary_add' hk (const 1)))
  have h5 : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => 2 * p.2.2 + 5) encGIn encNat :=
    unaryNat_pt (unary_add' (unary_mul' (const 2) hk) (const 5))
  have hc : ComputableInPolyTime
      (fun p : List Tok × (Tok × ℕ) => 2 * (p.2.2 + 1 + subLen p.1 (p.2.2 + 1)) + 3)
      encGIn encNat :=
    unaryNat_pt (unary_add' (unary_mul' (const 2) (unary_add' (unary_add' hk (const 1)) hs))
      (const 3))
  have hvv : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => 2 * p.2.1.2 + 2) encGIn
      encNat := binary_add' (binary_mul.comp ((const 2).prod hv)) (const 2)
  refine finite_cases (tagEncoding := encKind) (tag := fun p : List Tok × (Tok × ℕ) => p.2.1.1)
    (branch := fun k p => kArgs p.1 p.2.2 p.2.1.2 k) (by fun_prop) fun k => ?_
  cases k <;> simp only [kArgs]
  · exact hvv.cons' (const [])
  · exact const []
  · exact const []
  · exact h5.cons' (const [])
  · exact h5.cons' (hc.cons' (const []))
  · exact h5.cons' (hc.cons' (const []))
  · exact const []
  · exact const []

theorem gAtom_pt : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => gAtom p.1 p.2)
    encGIn encRA := by
  have hk : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => p.2.2) encGIn encUnary := by
    fun_prop
  have h1 : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => 4 * p.2.2 + 4) encGIn encNat :=
    unaryNat_pt (unary_add' (unary_mul' (const 4) hk) (const 4))
  have h2 : ComputableInPolyTime (fun p : List Tok × (Tok × ℕ) => 2 * p.2.2 + 3) encGIn encNat :=
    unaryNat_pt (unary_add' (unary_mul' (const 2) hk) (const 3))
  exact h1.prod (h2.cons' kArgs_pt)

theorem gadget_pt : ComputableInPolyTime gadget (encList encToken) (encList encRA) := by
  unfold gadget
  have := gAtom_pt
  have hm : ComputableInPolyTime (fun T : List Tok => T.zipIdx.map (gAtom T))
      (encList encToken) (encList encRA) := mapWith gAtom_pt id' (by fun_prop)
  fun_prop

theorem table_pt : ComputableInPolyTime table encKind (encList (encList encNat)) := of_finite _

theorem n0Gates_pt : ComputableInPolyTime n0Gates (encList encToken) (encList encRA) := by
  unfold n0Gates
  have ht : ComputableInPolyTime (fun t : Tok × ℕ => table t.1.1) (encPair encToken encUnary)
      (encList (encList encNat)) := table_pt.comp (by fun_prop)
  have hf : ComputableInPolyTime (fun t : Tok × ℕ => (table t.1.1).map fun l => (4 * t.2 + 4, l))
      (encPair encToken encUnary) (encList encRA) := by
    have h4 : ComputableInPolyTime (fun t : Tok × ℕ => 4 * t.2 + 4) (encPair encToken encUnary)
        encNat := unaryNat_pt (unary_add' (unary_mul' (const 4) (by fun_prop)) (const 4))
    exact mapWith (f := fun q : ℕ × List ℕ => (q.1, q.2)) (by fun_prop) h4 ht
  exact flatMapPure hf (by fun_prop)

abbrev encTX : List Tok × List ℕ ↪ List Bool := encPair (encList encToken) (encList encNat)

theorem n0_pt : ComputableInPolyTime (fun p : List Tok × List ℕ => n0 p.1 p.2) encTX
    (encList encRA) := by
  unfold n0
  have := n0Gates_pt
  have h1 : ComputableInPolyTime (fun x : ℕ => (4 * x + 1, [1])) encNat encRA := by
    have : ComputableInPolyTime (fun x : ℕ => 4 * x + 1) encNat encNat :=
      binary_add' (binary_mul.comp ((const 4).prod id')) (const 1)
    exact this.prod (const _)
  have h2 : ComputableInPolyTime (fun x : ℕ => (4 * x + 2, [0])) encNat encRA := by
    have : ComputableInPolyTime (fun x : ℕ => 4 * x + 2) encNat encNat :=
      binary_add' (binary_mul.comp ((const 4).prod id')) (const 2)
    exact this.prod (const _)
  have hm1 : ComputableInPolyTime (fun p : List Tok × List ℕ => p.2.map fun x => (4 * x + 1, [1]))
      encTX (encList encRA) := mapPure h1 (by fun_prop)
  have hm2 : ComputableInPolyTime (fun p : List Tok × List ℕ => p.2.map fun x => (4 * x + 2, [0]))
      encTX (encList encRA) := mapPure h2 (by fun_prop)
  fun_prop

theorem tAtom_pt : ComputableInPolyTime tAtom encNat encRA := by
  unfold tAtom
  have h : ComputableInPolyTime (fun x : ℕ => 2 * x + 2) encNat encNat :=
    binary_add' (binary_mul.comp ((const 2).prod id')) (const 2)
  exact (binary_add' (binary_mul.comp ((const 4).prod id')) (const 1)).prod (h.cons' (const []))

theorem fAtom_pt : ComputableInPolyTime fAtom encNat encRA := by
  unfold fAtom
  have h : ComputableInPolyTime (fun x : ℕ => 2 * x + 2) encNat encNat :=
    binary_add' (binary_mul.comp ((const 2).prod id')) (const 2)
  exact (binary_add' (binary_mul.comp ((const 4).prod id')) (const 2)).prod (h.cons' (const []))

theorem pBase_pt : ComputableInPolyTime (fun p : List Tok × List ℕ => pBase p.1 p.2) encTX
    (encList encRA) := by
  unfold pBase
  have := gadget_pt
  have hm1 : ComputableInPolyTime (fun p : List Tok × List ℕ => p.2.map tAtom) encTX
      (encList encRA) := mapPure tAtom_pt (by fun_prop)
  have hm2 : ComputableInPolyTime (fun p : List Tok × List ℕ => p.2.map fAtom) encTX
      (encList encRA) := mapPure fAtom_pt (by fun_prop)
  fun_prop

theorem nBase_pt : ComputableInPolyTime (fun p : List Tok × List ℕ => nBase p.1 p.2) encTX
    (encList (encList encRA)) := by
  unfold nBase
  have hP := pBase_pt
  have hn0 := n0_pt
  have hG : ComputableInPolyTime (fun p : List Tok × List ℕ => gadget p.1) encTX (encList encRA) :=
    gadget_pt.comp (by fun_prop)
  have hfilt1 : ComputableInPolyTime (fun q : (List Tok × List ℕ) × RA =>
      (pBase q.1.1 q.1.2).filter (fun a => decide (a.1 ≠ q.2.1)))
      (encPair encTX encRA) (encList encRA) := by
    have hP' : ComputableInPolyTime (fun q : (List Tok × List ℕ) × RA => pBase q.1.1 q.1.2)
        (encPair encTX encRA) (encList encRA) := hP.comp (fst _ _)
    fun_prop
  have hfilt2 : ComputableInPolyTime (fun q : (List Tok × List ℕ) × ℕ =>
      (pBase q.1.1 q.1.2).filter (fun a => decide (a.1 ≠ 4 * q.2 + 1 ∧ a.1 ≠ 4 * q.2 + 2)))
      (encPair encTX encNat) (encList encRA) := by
    have hP' : ComputableInPolyTime (fun q : (List Tok × List ℕ) × ℕ => pBase q.1.1 q.1.2)
        (encPair encTX encNat) (encList encRA) := hP.comp (fst _ _)
    have h1 : ComputableInPolyTime (fun q : ((List Tok × List ℕ) × ℕ) × RA => 4 * q.1.2 + 1)
        (encPair (encPair encTX encNat) encRA) encNat :=
      binary_add' (binary_mul.comp ((const 4).prod (by fun_prop))) (const 1)
    have h2 : ComputableInPolyTime (fun q : ((List Tok × List ℕ) × ℕ) × RA => 4 * q.1.2 + 2)
        (encPair (encPair encTX encNat) encRA) encNat :=
      binary_add' (binary_mul.comp ((const 4).prod (by fun_prop))) (const 2)
    fun_prop
  have hm1 : ComputableInPolyTime (fun p : List Tok × List ℕ =>
      (gadget p.1).map (fun g => (pBase p.1 p.2).filter (fun a => decide (a.1 ≠ g.1))))
      encTX (encList (encList encRA)) := mapWith hfilt1 id' hG
  have hm2 : ComputableInPolyTime (fun p : List Tok × List ℕ =>
      p.2.map (fun x => (pBase p.1 p.2).filter (fun a => decide (a.1 ≠ 4 * x + 1 ∧ a.1 ≠ 4 * x + 2))))
      encTX (encList (encList encRA)) := mapWith hfilt2 id' (by fun_prop)
  fun_prop

theorem uAtoms_pt : ComputableInPolyTime uAtoms encUnary (encList encRA) := by
  unfold uAtoms
  have h : ComputableInPolyTime (fun m : ℕ => (4 * m + 3, [0])) encUnary encRA :=
    (unaryNat_pt (unary_add' (unary_mul' (const 4) id') (const 3))).prod (const _)
  exact mapPure h (by fun_prop)

def rawBuild (Pb : List RA) (Nb : List (List RA)) (d : ℕ) : RawInst :=
  (([], []), [(Pb ++ uAtoms (d + 1), [])],
    Nb.flatMap (fun N => (List.range (d + 1)).map fun l =>
      (N ++ (uAtoms (d + 1)).filter (fun a => decide (a.1 ≠ 4 * l + 3)), [])),
    ([], uAtoms (d + 1)))

lemma instOf_rawBuild (Pb : List RA) (Nb : List (List RA)) (d : ℕ) :
    instOf (rawBuild Pb Nb d) = buildInst Pb Nb d := by
  simp [instOf, rawBuild, buildInst, cqOf, exOf, qEmpty, List.map_flatMap, List.map_map,
    Function.comp_def]

abbrev encBIn : (List RA × List (List RA)) × ℕ ↪ List Bool :=
  encPair (encPair (encList encRA) (encList (encList encRA))) encUnary

theorem rawBuild_pt : ComputableInPolyTime (fun p : (List RA × List (List RA)) × ℕ =>
    rawBuild p.1.1 p.1.2 p.2) encBIn encRawInst := by
  unfold rawBuild
  have hU : ComputableInPolyTime (fun p : (List RA × List (List RA)) × ℕ => uAtoms (p.2 + 1))
      encBIn (encList encRA) := uAtoms_pt.comp (unary_add' (by fun_prop) (const 1))
  -- the negative examples
  have hstep : ComputableInPolyTime (fun q : ((List RA × List (List RA)) × ℕ) × List RA =>
      (List.range (q.1.2 + 1)).map fun l =>
        (q.2 ++ (uAtoms (q.1.2 + 1)).filter (fun a => decide (a.1 ≠ 4 * l + 3)), ([] : List ℕ)))
      (encPair encBIn (encList encRA)) (encList encRawEx) := by
    have hU' : ComputableInPolyTime (fun q : ((List RA × List (List RA)) × ℕ) × List RA =>
        uAtoms (q.1.2 + 1)) (encPair encBIn (encList encRA)) (encList encRA) := hU.comp (fst _ _)
    have hl : ComputableInPolyTime (fun r : (((List RA × List (List RA)) × ℕ) × List RA) × ℕ =>
        (r.1.2 ++ (uAtoms (r.1.1.2 + 1)).filter (fun a => decide (a.1 ≠ 4 * r.2 + 3)),
          ([] : List ℕ))) (encPair (encPair encBIn (encList encRA)) encUnary) encRawEx := by
      have hU'' : ComputableInPolyTime
          (fun r : (((List RA × List (List RA)) × ℕ) × List RA) × ℕ => uAtoms (r.1.1.2 + 1))
          (encPair (encPair encBIn (encList encRA)) encUnary) (encList encRA) := hU'.comp (fst _ _)
      have h4 : ComputableInPolyTime
          (fun r : ((((List RA × List (List RA)) × ℕ) × List RA) × ℕ) × RA => 4 * r.1.2 + 3)
          (encPair (encPair (encPair encBIn (encList encRA)) encUnary) encRA) encNat :=
        unaryNat_pt (unary_add' (unary_mul' (const 4) (by fun_prop)) (const 3))
      have hf : ComputableInPolyTime
          (fun r : (((List RA × List (List RA)) × ℕ) × List RA) × ℕ =>
            (uAtoms (r.1.1.2 + 1)).filter (fun a => decide (a.1 ≠ 4 * r.2 + 3)))
          (encPair (encPair encBIn (encList encRA)) encUnary) (encList encRA) := by
        fun_prop
      exact (listAppend' (by fun_prop) hf).prod (const _)
    exact mapWith hl id' (by fun_prop)
  have hneg : ComputableInPolyTime (fun p : (List RA × List (List RA)) × ℕ =>
      p.1.2.flatMap (fun N => (List.range (p.2 + 1)).map fun l =>
        (N ++ (uAtoms (p.2 + 1)).filter (fun a => decide (a.1 ≠ 4 * l + 3)), ([] : List ℕ))))
      encBIn (encList encRawEx) := flatMapWith hstep id' (by fun_prop)
  have hpos : ComputableInPolyTime (fun p : (List RA × List (List RA)) × ℕ =>
      [(p.1.1 ++ uAtoms (p.2 + 1), ([] : List ℕ))]) encBIn (encList encRawEx) :=
    ((listAppend' (by fun_prop) hU).prod (const _)).cons' (const [])
  exact (const _).prod (hpos.prod (hneg.prod ((const _).prod hU)))

def rawNoInst : RawInst := (([], []), [], [], ([0], []))

noncomputable def rawRed (a : PrenexQBF) : RawInst :=
  if a.WellFormed 2 then
    rawBuild (pBase a.matrix.tokens (xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
      (nBase a.matrix.tokens (xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
      (dBound a.matrix.tokens (xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
  else rawNoInst

lemma red_eq (a : PrenexQBF) : red a = instOf (rawRed a) := by
  unfold red rawRed
  split_ifs
  · rw [instOf_rawBuild]
  · rfl

theorem tokens_pt : ComputableInPolyTime QBF.tokens encQBF (encList encToken) :=
  of_eq fun _ => rfl

theorem rawRed_pt : ComputableInPolyTime rawRed encPrenexQBF encRawInst := by
  have hT : ComputableInPolyTime (fun a : PrenexQBF => a.matrix.tokens) encPrenexQBF
      (encList encToken) := tokens_pt.comp (encPrenexQBF_matrix_polyTime id')
  have hX : ComputableInPolyTime (fun a : PrenexQBF => a.blocks.getD 0 []) encPrenexQBF
      (encList encNat) := by fun_prop
  have hY : ComputableInPolyTime (fun a : PrenexQBF => a.blocks.getD 1 []) encPrenexQBF
      (encList encNat) := by fun_prop
  have hxc : ComputableInPolyTime (fun a : PrenexQBF => xc (a.blocks.getD 0 []) (a.blocks.getD 1 []))
      encPrenexQBF (encList encNat) := by
    unfold xc
    fun_prop
  have hTX : ComputableInPolyTime
      (fun a : PrenexQBF => (a.matrix.tokens, xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
      encPrenexQBF encTX := hT.prod hxc
  have hd : ComputableInPolyTime
      (fun a : PrenexQBF => dBound a.matrix.tokens (xc (a.blocks.getD 0 []) (a.blocks.getD 1 [])))
      encPrenexQBF encUnary := by
    unfold dBound
    fun_prop
  have hb := rawBuild_pt.comp (((pBase_pt.comp hTX).prod (nBase_pt.comp hTX)).prod hd)
  have hw := PrenexQBF.wellFormed_polyTime 2
  have := ite hw hb (const (encIn := encPrenexQBF) (encOut := encRawInst) rawNoInst)
  refine this.of_enc_eq fun a => ?_
  simp only [rawRed, Function.comp_def]
  by_cases h : a.WellFormed 2 <;> simp [h]

theorem red_polyTime : ComputableInPolyTime red encPrenexQBF Spec.enc := by
  have := instOf_polyTime.comp rawRed_pt
  simpa only [Function.comp_def, ← red_eq] using this

end Problem.Hard
