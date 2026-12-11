import Proof.ViewPoly

/-!
# The reduction is computable in polynomial time
-/

namespace Proof

open Turing.MultiTapeTM CDFA Cslib.Logic.PL Cslib.Complexity

abbrev encClause : Clause ℕ ↪ List Bool := encList (encPair encNat encBool)

/-- A number in unary and in binary. -/
abbrev encN2 : ℕ × ℕ ↪ List Bool := encPair encUnary encNat

/-! ## Literals and clauses -/

/-- `litAt` with the index clamped to the length of `vs`, so that it can be read in unary. -/
def litAt' (vs : List ℕ) (C : Clause ℕ) (j : ℕ) (c : Bool) : Bool :=
  C.any fun l => decide (j < vs.length) && decide (vs.getD (min j vs.length) 0 = l.1) &&
    !decide (l.1 ∈ vs.drop (min j vs.length + 1)) && (c == l.2)

theorem litAt'_eq (vs : List ℕ) (C : Clause ℕ) (j : ℕ) (c : Bool) :
    litAt' vs C j c = litAt vs C j c := by
  unfold litAt' litAt
  congr 1
  funext l
  by_cases hj : j < vs.length
  · rw [min_eq_left hj.le, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
    simp [hj]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hj]

theorem litAt_polyTime : ComputableInPolyTime (fun q : (List ℕ × Clause ℕ) × ℕ × Bool =>
    litAt q.1.1 q.1.2 q.2.1 q.2.2)
    (encPair (encPair (encList encNat) encClause) (encPair encNat encBool)) encBool := by
  simp only [← litAt'_eq]
  unfold litAt'
  apply ComputableInPolyTime.anyWithInput (list := fun q : (List ℕ × Clause ℕ) × ℕ × Bool => q.1.2)
  · exact (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  · have hvs : ComputableInPolyTime
        (fun p : ((List ℕ × Clause ℕ) × ℕ × Bool) × (ℕ × Bool) => p.1.1.1)
        (encPair (encPair (encPair (encList encNat) encClause) (encPair encNat encBool))
          (encPair encNat encBool)) (encList encNat) := by fun_prop
    have hj : ComputableInPolyTime
        (fun p : ((List ℕ × Clause ℕ) × ℕ × Bool) × (ℕ × Bool) => p.1.2.1)
        (encPair (encPair (encPair (encList encNat) encClause) (encPair encNat encBool))
          (encPair encNat encBool)) encNat := by fun_prop
    have hidx : ComputableInPolyTime (fun p : ((List ℕ × Clause ℕ) × ℕ × Bool) × (ℕ × Bool) =>
        min p.1.2.1 p.1.1.1.length)
        (encPair (encPair (encPair (encList encNat) encClause) (encPair encNat encBool))
          (encPair encNat encBool)) encUnary := by
      have := ComputableInPolyTime.binary_min_unary'
        ((ComputableInPolyTime.length_list encNat).comp hvs) hj
      simpa [min_comm] using this
    have h1 := ComputableInPolyTime.binary_lt' hj (ComputableInPolyTime.length_list_binary' hvs)
    have hget := ComputableInPolyTime.listGetDWithInput hvs hidx 0
    have hv : ComputableInPolyTime (fun p : ((List ℕ × Clause ℕ) × ℕ × Bool) × (ℕ × Bool) => p.2.1)
        (encPair (encPair (encPair (encList encNat) encClause) (encPair encNat encBool))
          (encPair encNat encBool)) encNat := by fun_prop
    have h2 := ComputableInPolyTime.decide_eq' hget hv
    have hdrop := ComputableInPolyTime.listDropWithInput hvs
      (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1))
    have h3 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_mem hdrop hv)
    have h4 : ComputableInPolyTime (fun p : ((List ℕ × Clause ℕ) × ℕ × Bool) × (ℕ × Bool) =>
        p.1.2.2 == p.2.2)
        (encPair (encPair (encPair (encList encNat) encClause) (encPair encNat encBool))
          (encPair encNat encBool)) encBool :=
      (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
        (fun r : Bool × Bool => r.1 == r.2)).comp
        (g := fun p : ((List ℕ × Clause ℕ) × ℕ × Bool) × (ℕ × Bool) => (p.1.2.2, p.2.2))
        (by fun_prop)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' h1 h2) h3) h4

theorem sat0_polyTime : ComputableInPolyTime (fun q : List ℕ × Clause ℕ => sat0 q.1 q.2)
    (encPair (encList encNat) encClause) encBool := by
  have : (fun q : List ℕ × Clause ℕ => sat0 q.1 q.2) =
      fun q => q.2.any fun l => !decide (l.1 ∈ q.1) && !l.2 := by
    funext q
    simp [sat0]
  rw [this]
  polytime

/-! ## The families of view automata -/

theorem fmt_family : ComputableInPolyTime
    (fun q : ℕ × ℕ => viewRaw (4 * q.1 + 1) ⟨2 * q.1 + 3, 0, (fmt q.2).next, (fmt q.2).acc⟩)
    encN2 rawAutEnc := by
  apply viewRaw_polyTime (encP := encN2)
  · exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.const 1)
  · exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 2) (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.const 3)
  · exact ComputableInPolyTime.const 0
  · simp only [fmt]
    ptime
  · simp only [fmt]
    ptime

theorem triv_family : ComputableInPolyTime
    (fun q : ℕ × ℕ => viewRaw (4 * q.1 + 1) ⟨1, 0, triv.next, triv.acc⟩)
    encN2 rawAutEnc := by
  apply viewRaw_polyTime (encP := encN2)
  · exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 4) (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.const 1)
  · exact ComputableInPolyTime.const 1
  · exact ComputableInPolyTime.const 0
  · simp only [triv]
    ptime
  · simp only [triv]
    ptime

theorem inc_family : ComputableInPolyTime
    (fun q : (ℕ × ℕ) × ℕ =>
      viewRaw (4 * q.1.1 + 1) ⟨10, 0, (incDFA q.1.2 q.2).next, (incDFA q.1.2 q.2).acc⟩)
    (encPair encN2 encNat) rawAutEnc := by
  apply viewRaw_polyTime (encP := encPair encN2 encNat)
  · exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 4) ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.const 1)
  · exact ComputableInPolyTime.const 10
  · exact ComputableInPolyTime.const 0
  · simp only [incDFA]
    ptime
  · simp only [incDFA]
    ptime

theorem ex_family : ComputableInPolyTime
    (fun q : (ℕ × ℕ) × ℕ =>
      viewRaw (4 * q.1.1 + 1) ⟨16, 0, (exDFA q.1.2 q.2).next, (exDFA q.1.2 q.2).acc⟩)
    (encPair encN2 encNat) rawAutEnc := by
  apply viewRaw_polyTime (encP := encPair encN2 encNat)
  · exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 4) ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.const 1)
  · exact ComputableInPolyTime.const 16
  · exact ComputableInPolyTime.const 0
  · simp only [exDFA]
    ptime
  · simp only [exDFA]
    ptime

abbrev encCl : (ℕ × ℕ) × List ℕ × Clause ℕ ↪ List Bool :=
  encPair encN2 (encPair (encList encNat) encClause)

theorem clause_family : ComputableInPolyTime
    (fun q : (ℕ × ℕ) × List ℕ × Clause ℕ =>
      viewRaw (4 * q.1.1 + 1) ⟨3, if sat0 q.2.1 q.2.2 then 1 else 0,
        (clauseDFA q.1.2 q.2.1 q.2.2).next, (clauseDFA q.1.2 q.2.1 q.2.2).acc⟩)
    encCl rawAutEnc := by
  have hsat : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ × Clause ℕ => sat0 q.2.1 q.2.2)
      encCl encBool :=
    sat0_polyTime.comp (ComputableInPolyTime.snd _ _)
  have hsat' : ComputableInPolyTime
      (fun a : ((ℕ × ℕ) × List ℕ × Clause ℕ) × ℕ × ℕ => sat0 a.1.2.1 a.1.2.2)
      (encPair encCl (encPair encNat encNat)) encBool :=
    hsat.comp (ComputableInPolyTime.fst _ _)
  have hlit : ComputableInPolyTime
      (fun a : ((ℕ × ℕ) × List ℕ × Clause ℕ) × ℕ × ℕ =>
        litAt a.1.2.1 a.1.2.2 (a.2.2 / 2) (decide (a.2.2 % 2 = 1)))
      (encPair encCl (encPair encNat encNat)) encBool := by
    have hargs : ComputableInPolyTime
        (fun a : ((ℕ × ℕ) × List ℕ × Clause ℕ) × ℕ × ℕ =>
          ((a.1.2.1, a.1.2.2), a.2.2 / 2, decide (a.2.2 % 2 = 1)))
        (encPair encCl (encPair encNat encNat))
        (encPair (encPair (encList encNat) encClause) (encPair encNat encBool)) := by
      refine ComputableInPolyTime.prod ?_ (ComputableInPolyTime.prod ?_ ?_)
      · exact (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      · ptime
      · ptime
    exact litAt_polyTime.comp hargs
  apply viewRaw_polyTime (encP := encCl)
  · exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 4) ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) (ComputableInPolyTime.const 1)
  · exact ComputableInPolyTime.const 3
  · ptime
    all_goals exact hsat
  · simp only [clauseDFA]
    ptime
    all_goals first | exact hlit | exact hsat'
  · simp only [clauseDFA]
    ptime

/-! ## The whole reduction -/

attribute [local irreducible] viewRaw in
theorem rawReduce_polyTime : ComputableInPolyTime rawReduce encPrenexCNF rawInstEnc := by
  have hps : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => x.1) encPrenexCNF
      (encList (encPair encNat encNat)) := ComputableInPolyTime.fst _ _
  have hlenU : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => x.1.length) encPrenexCNF
      encUnary := (ComputableInPolyTime.length_list _).comp hps
  have hn : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => (x.1.length, x.1.length))
      encPrenexCNF encN2 :=
    hlenU.prod (ComputableInPolyTime.length_list_binary' hps)
  have hvs : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => QBF.roundVars x.1)
      encPrenexCNF (encList encNat) := by
    unfold QBF.roundVars
    exact ComputableInPolyTime.flatMapWithInput (f := fun _ p => [p.1, p.2]) hps (by polytime)
  have hK : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => 4 * x.1.length + 1 + 2)
      encPrenexCNF encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hlenU)
      (ComputableInPolyTime.const 1)) (ComputableInPolyTime.const 2)
  have hf : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × CNF ℕ => viewRaw (4 * x.1.length + 1) (fmt x.1.length))
      encPrenexCNF rawAutEnc := fmt_family.comp hn
  have ht : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × CNF ℕ => viewRaw (4 * x.1.length + 1) triv)
      encPrenexCNF rawAutEnc := triv_family.comp hn
  have hc : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × CNF ℕ => x.2.map fun C =>
        viewRaw (4 * x.1.length + 1) (clauseDFA x.1.length (QBF.roundVars x.1) C))
      encPrenexCNF (encList rawAutEnc) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.snd _ _)
      (clause_family.comp ((hn.comp (ComputableInPolyTime.fst _ _)).prod
        ((hvs.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))))
  have hrange : ComputableInPolyTime (fun x : List (ℕ × ℕ) × CNF ℕ => List.range x.1.length)
      encPrenexCNF (encList encUnary) := ComputableInPolyTime.range.comp hlenU
  have hi : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × CNF ℕ => (List.range x.1.length).map fun i =>
        viewRaw (4 * x.1.length + 1) (incDFA x.1.length i))
      encPrenexCNF (encList rawAutEnc) :=
    ComputableInPolyTime.mapWithInput hrange
      (inc_family.comp ((hn.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))))
  have he : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × CNF ℕ => (List.range x.1.length).map fun i =>
        viewRaw (4 * x.1.length + 1) (exDFA x.1.length i))
      encPrenexCNF (encList rawAutEnc) :=
    ComputableInPolyTime.mapWithInput hrange
      (ex_family.comp ((hn.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))))
  have hall := hK.prod ((ComputableInPolyTime.cons' hf (ComputableInPolyTime.listAppend' hc
    (ComputableInPolyTime.listAppend' hi he))).prod ht)
  convert hall using 1
  funext x
  simp only [rawReduce, checks, List.map_cons, List.map_append, List.map_map, Function.comp_def]

theorem reduce_polyTime : ComputableInPolyTime reduce encPrenexCNF Spec.enc :=
  rawReduce_polyTime.of_enc_eq enc_reduce

end Proof
