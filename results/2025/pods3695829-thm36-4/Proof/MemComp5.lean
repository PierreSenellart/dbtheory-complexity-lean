import Proof.MemComp4

/-!
# From a yes-instance to a certificate: the kernel holds
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

open Classical

variable {q : Param} {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A] [Nonempty A]
  {ν : A → ℕ} {T : PTree}

section Main

variable (hT : PTree.IsUnambiguousProofTree q.query.program (dbR (rbOf q A) ν)
    ⟨q.query.answerPred, (readG (rbOf q A) ν).tuple⟩ T)
  (hν : Function.Injective ν) (hbag : BagSupportEq T (bagR (rbOf q A) ν))

include hT hν

/-- Unpacking a chosen rule instance. -/
theorem choice_cases {r : RI q} {z : Fin (nv q r) → A} (hz : ChoiceD T ν r z) :
    ∃ v : Node q A, ReachD T ν v.1 v.2 ∧ ∃ hR : RuleEx q (subOf T (factR ν v.1.1 v.2)),
      ∃ hr : hR.choose = r, hr ▸ zOf ν hR.choose_spec.choose hR.choose = z := by
  obtain ⟨v, hv, hR, hch⟩ := hz
  refine ⟨v, hv, hR, ?_⟩
  unfold chosenOf at hch
  rw [Sigma.mk.inj_iff] at hch
  obtain ⟨hr, hz'⟩ := hch
  refine ⟨hr, ?_⟩
  subst hr
  exact eq_of_heq hz'

theorem reach_ruleEx {P : II q} {x : Fin (ar q P.1) → A} (hv : ReachD T ν P x) :
    PTree.IsSubtree T (subOf T (factR ν P.1 x)) ∧ RuleEx q (subOf T (factR ν P.1 x)) := by
  obtain ⟨hsub, hlab⟩ := subOf_spec (T := T) hv
  exact ⟨hsub, ruleEx_of_sub hT hsub (by rw [hlab]; exact P.2)⟩

theorem child_of {S : PTree} (hR : RuleEx q S) (j : Fin (bl q hR.choose)) :
    ∃ c ∈ S.children, c.label = (atomAt q hR.choose j).ground hR.choose_spec.choose := by
  have hmem : (atomAt q hR.choose j).ground hR.choose_spec.choose ∈ S.children.map PTree.label :=
    hR.choose_spec.choose_spec.2.symm.subset (List.mem_map_of_mem (List.get_mem _ _))
  obtain ⟨c, hc, hcl⟩ := List.mem_map.mp hmem
  exact ⟨c, hc, hcl⟩

/-- The partial sums are bounded by the leaf counts. -/
theorem num_PSN (v : Node q A) (hv : ReachD T ν v.1 v.2)
    (hR : RuleEx q (subOf T (factR ν v.1.1 v.2))) (hbag : BagSupportEq T (bagR (rbOf q A) ν))
    (E : EI q) (y : Fin (ar q E.1) → A) (k : ℕ) (hk : k < bl q hR.choose) :
    num (OrdD A) (PSN T ν hR.choose k E (zOf ν hR.choose_spec.choose hR.choose) y) =
      ∑ i ∈ Finset.range (k + 1), (if h : i < bl q hR.choose then
        num (OrdD A) (TermD T ν hR.choose (zOf ν hR.choose_spec.choose hR.choose) E y ⟨i, h⟩)
        else 0) := by
  obtain ⟨hsub, -⟩ := reach_ruleEx hT hν hv
  have hlab := (subOf_spec (T := T) hv).2
  have htot := sum_termD hT hν hbag hsub (by rw [hlab]; exact v.1.2) hR E y
  have hle : ∑ i ∈ Finset.range (k + 1), (if h : i < bl q hR.choose then
      num (OrdD A) (TermD T ν hR.choose (zOf ν hR.choose_spec.choose hR.choose) E y ⟨i, h⟩)
      else 0) ≤ ∑ i ∈ Finset.range (bl q hR.choose), (if h : i < bl q hR.choose then
      num (OrdD A) (TermD T ν hR.choose (zOf ν hR.choose_spec.choose hR.choose) E y ⟨i, h⟩)
      else 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  unfold PSN
  rw [num_repr]
  have := leafCount_lt hT hν hbag hsub (factR ν E.1 y)
  omega

include hbag in
/-- **The certificate built from an unambiguous proof tree satisfies the kernel.** -/
theorem cert_rhoC (hval : ValidInput q.query (readG (rbOf q A) ν)) (hwf : ¬ InvalidS (q := q) A) :
    Cert (rhoC (q := q) T ν) where
  valid := hwf
  lin := lin_OrdD
  tupEx := fun j => (tup_unique hval j).imp fun _ h => h.1
  tupUniq := fun j y y' h1 h2 h3 h4 => by
    obtain ⟨t, -, hu⟩ := tup_unique hval j
    rw [hu y h1 h2, hu y' h3 h4]
  tupDom := tup_dom hν hval
  bagFact := bag_fact hν hval
  rkEx := fun p hp => ⟨(eA A).symm ⟨rankR (rbOf q A) p, rankR_lt p⟩, hp, by simp⟩
  rkUniq := fun p b b' h h' => (eA A).injective (Fin.ext (h.2.trans h'.2.symm))
  rkBij := fun p b hb => bijOK_D hb
  accBase := fun E x p hp w => by
    rw [gAcc_rhoC, addB_rhoC]
    exact accBaseD E x p hp w
  accStep := fun E x p p' hs => by
    have e1 : ∀ p, GAcc (rhoC (q := q) T ν) E x p = AccD E x p :=
      fun p => funext fun w => propext (gAcc_rhoC T ν E x p w)
    have e2 : AddB (rhoC (q := q) T ν) E x p' = AddD E x p' :=
      funext fun w => propext (addB_rhoC T ν E x p' w)
    have e3 : GAccC (rhoC (q := q) T ν) E x p' = AccCD E x p' :=
      funext fun w => propext (gAccC_rhoC T ν E x p' w)
    rw [e1, e1, e2, e3]
    exact accStepD E x p p' hs
  root := fun t ht => by
    have huniq : ∀ j y, ¬ Pos q y → TupS j y → y = t j := fun j y h1 h2 => by
      obtain ⟨t', -, hu⟩ := tup_unique hval j
      rw [hu y h1 h2, hu (t j) (ht j).1 (ht j).2]
    have htup := tuple_eq ν t ht huniq
    have hlabT : T.label = factR ν (Rq q).1 (t : Fin (ar q (Rq q).1) → A) := by
      rw [hT.1.1, htup]
      rfl
    refine ⟨⟨T, .refl T, hlabT⟩, fun E x hx p hp w => ?_⟩
    rw [show GCnt (rhoC T ν) (Rq q) E t x w ↔ CntD T ν (Rq q) E t x w from
      gCnt_rhoC T ν (Rq q) E t x w, gAcc_rhoC]
    unfold CntD AccD
    rw [SAcc_max E x p hp]
    have hN : ∀ f : Fact, f = T.label →
        (subOf T f).leafCount (factR ν E.1 x) = multR (rbOf q A) E.1 E.2 x := fun f hf => by
      rw [hf, leafCount_subOf hT (.refl T), leafCount_T_eq hν hbag E x hx]
    exact Iff.of_eq (congrArg (fun k => repr A k w) (hN _ hlabT.symm))
  reach := fun P x hv => by
    obtain ⟨-, hR⟩ := reach_ruleEx hT hν hv
    obtain ⟨hp, hg⟩ := chosen_head hT hν ⟨P, x⟩ hv hR
    exact ⟨hR.choose, hp, zOf ν hR.choose_spec.choose hR.choose, ⟨⟨P, x⟩, hv, hR, rfl⟩, hg⟩
  chDom := fun r z hz j i => by
    obtain ⟨v, hv, hR, hr, hz'⟩ := choice_cases hT hν hz
    subst hr
    obtain rfl : zOf ν hR.choose_spec.choose hR.choose = z := hz'
    obtain ⟨hsub, -⟩ := reach_ruleEx hT hν hv
    have hi : (i : ℕ) < (atomAt q hR.choose j).args.length := by
      rw [← ar_body]
      exact i.2
    unfold gr
    rw [List.getD_eq_getElem _ _ hi]
    exact (z_spec hT hν hsub hR (List.getElem_mem hi)).2
  chFact := fun r z hz j E hE => by
    obtain ⟨v, hv, hR, hr, hz'⟩ := choice_cases hT hν hz
    subst hr
    obtain rfl : zOf ν hR.choose_spec.choose hR.choose = z := hz'
    obtain ⟨hsub, -⟩ := reach_ruleEx hT hν hv
    obtain ⟨c, hc, hcl⟩ := child_of hT hν hR j
    have hcs : PTree.IsSubtree T c := ProofDC.PTree.isSubtree_trans hsub (isSubtree_of_mem hc)
    have hbg := body_ground hT hν hsub hR j
    have hpred : c.label.pred ∉ idbF q.query.program := by
      rw [hcl]
      change (atomAt q hR.choose j).pred ∉ _
      rw [hE]
      exact fun h => not_edb_of_idb q h E.2
    have hD := (ok_of_sub hT hcs).2.1 (children_nil_of_edb hT hcs hpred)
    obtain ⟨E', x', -, hf', he'⟩ := (mem_D ν).mp hD
    have he2 := he'.trans (hcl.trans hbg)
    obtain ⟨e, hee⟩ := E
    obtain ⟨e', hee'⟩ := E'
    simp only at hE
    subst hE
    have hp : e' = (atomAt q hR.choose j).pred := congrArg Fact.pred he2
    subst hp
    obtain ⟨-, rfl⟩ := factR_inj hν he2
    exact hf'
  chReach := fun r z hz j P hP => by
    obtain ⟨v, hv, hR, hr, hz'⟩ := choice_cases hT hν hz
    subst hr
    obtain rfl : zOf ν hR.choose_spec.choose hR.choose = z := hz'
    obtain ⟨hsub, -⟩ := reach_ruleEx hT hν hv
    obtain ⟨c, hc, hcl⟩ := child_of hT hν hR j
    have hcs : PTree.IsSubtree T c := ProofDC.PTree.isSubtree_trans hsub (isSubtree_of_mem hc)
    have hbg := body_ground hT hν hsub hR j
    refine ⟨c, hcs, hcl.trans (hbg.trans ?_)⟩
    obtain ⟨p, hp⟩ := P
    simp only at hP
    subst hP
    rfl
  chBefore := fun r z hz j P Q hP hQ => by
    obtain ⟨v, hv, hR, hr, hz'⟩ := choice_cases hT hν hz
    subst hr
    obtain rfl : zOf ν hR.choose_spec.choose hR.choose = z := hz'
    obtain ⟨hsub, -⟩ := reach_ruleEx hT hν hv
    obtain ⟨hp, hg⟩ := chosen_head hT hν v hv hR
    obtain ⟨c, hc, hcl⟩ := child_of hT hν hR j
    have hcs : PTree.IsSubtree T c := ProofDC.PTree.isSubtree_trans hsub (isSubtree_of_mem hc)
    have hbg := body_ground hT hν hsub hR j
    have hcP : c.label = factR ν P.1 (gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose)
        (atomAt q hR.choose j) (ar q P.1)) := by
      refine hcl.trans (hbg.trans ?_)
      obtain ⟨p, hp⟩ := P
      simp only at hP
      subst hP
      rfl
    have hQv : Q = v.1 := Subtype.ext (hQ.trans hp)
    subst hQv
    rw [gBefore_rhoC]
    refine ⟨⟨c, hcs, hcP⟩, by rw [hg]; exact hv, ?_⟩
    rw [hg, ← hcP, psize_subOf hT hcs]
    exact psize_lt_of_mem hc
  trans := fun P Q S x y z h1 h2 => by
    rw [gBefore_rhoC] at h1 h2 ⊢
    exact ⟨h1.1, h2.2.1, lt_trans h1.2.2 h2.2.2⟩
  irrefl := fun P x h => by
    rw [gBefore_rhoC] at h
    exact lt_irrefl _ h.2.2
  psBase := fun r z hz E x j hj0 w => by
    rw [gPS_rhoC, termB_rhoC]
    refine bits_of_num_eq lin_OrdD ?_ w
    unfold PSN
    rw [hj0, Finset.sum_range_one, dif_pos (by omega), num_repr (num_lt lin_OrdD _)]
    congr 3
    first
    | exact hj0.symm
    | exact Fin.ext hj0.symm
  psStep := fun r z hz E x j j' hj => by
    obtain ⟨v, hv, hR, hr, hz'⟩ := choice_cases hT hν hz
    subst hr
    obtain rfl : zOf ν hR.choose_spec.choose hR.choose = z := hz'
    have e1 : ∀ k : Fin (bl q hR.choose), GPS (rhoC (q := q) T ν) hR.choose k E
        (zOf ν hR.choose_spec.choose hR.choose) x =
        PSN T ν hR.choose k.1 E (zOf ν hR.choose_spec.choose hR.choose) x :=
      fun k => funext fun w => propext (gPS_rhoC T ν _ k E _ x w)
    have e3 : TermB (rhoC (q := q) T ν) hR.choose (zOf ν hR.choose_spec.choose hR.choose) E x j' =
        TermD T ν hR.choose (zOf ν hR.choose_spec.choose hR.choose) E x j' :=
      funext fun w => propext (termB_rhoC T ν _ _ E x j' w)
    have e4 : GPC (rhoC (q := q) T ν) hR.choose j' E (zOf ν hR.choose_spec.choose hR.choose) x =
        PCN T ν hR.choose j'.1 E (zOf ν hR.choose_spec.choose hR.choose) x :=
      funext fun w => propext (gPC_rhoC T ν _ j' E _ x w)
    rw [e1, e1, e3, e4]
    unfold PCN
    rw [show j'.1 - 1 = j.1 by omega, dif_pos j'.2]
    apply ripple_carryOf
    rw [num_PSN hT hν v hv hR hbag E x j'.1 j'.2, num_PSN hT hν v hv hR hbag E x j.1 j.2, hj,
      Finset.sum_range_succ (n := j.1 + 1), dif_pos (by omega)]
    congr 3
    first
    | exact hj.symm
    | exact Fin.ext hj.symm
    | omega
  psLast := fun r z hz E x j hj Q hQ w => by
    obtain ⟨v, hv, hR, hr, hz'⟩ := choice_cases hT hν hz
    subst hr
    obtain rfl : zOf ν hR.choose_spec.choose hR.choose = z := hz'
    obtain ⟨hsub, -⟩ := reach_ruleEx hT hν hv
    have hlab := (subOf_spec (T := T) hv).2
    obtain ⟨hp, hg⟩ := chosen_head hT hν v hv hR
    have hQv : Q = v.1 := Subtype.ext (hQ.trans hp)
    subst hQv
    rw [gCnt_rhoC, gPS_rhoC, hg]
    unfold CntD PSN
    rw [hj, sum_termD hT hν hbag hsub (by rw [hlab]; exact v.1.2) hR E x]

end Main

end ProofDC.Mem
