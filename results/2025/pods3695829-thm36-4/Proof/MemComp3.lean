import Proof.MemComp2

/-!
# From a yes-instance to a certificate: properties of the proof tree
-/

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

set_option linter.unusedSectionVars false

namespace ProofDC.Mem

open Classical

variable {q : Param} {A : Type} [(L q).Structure A] [Fintype A] [DecidableEq A] [Nonempty A]
  {ν : A → ℕ} {T : PTree}

theorem sum_map_eq_fin {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem isSubtree_of_mem {S c : PTree} (hc : c ∈ S.children) : PTree.IsSubtree S c := by
  obtain ⟨a, cs⟩ := S
  exact .child a cs c c hc (.refl c)

theorem subOf_spec {f : Fact} (h : ∃ S, PTree.IsSubtree T S ∧ S.label = f) :
    PTree.IsSubtree T (subOf T f) ∧ (subOf T f).label = f := by
  rw [subOf, dif_pos h]
  exact h.choose_spec

theorem leafCount_le_of_subtree {S : PTree} (h : PTree.IsSubtree T S) (α : Fact) :
    S.leafCount α ≤ T.leafCount α := by
  induction h with
  | refl => exact le_refl _
  | child a cs c t hc _ ih =>
    refine ih.trans ?_
    have hne : cs ≠ [] := List.ne_nil_of_mem hc
    rw [ProofDC.Hard.leafCount_node_cons a cs hne]
    exact List.le_sum_of_mem (List.mem_map_of_mem hc)

section Tree

variable (hT : PTree.IsUnambiguousProofTree q.query.program (dbR (rbOf q A) ν)
  ⟨q.query.answerPred, (readG (rbOf q A) ν).tuple⟩ T)
include hT

theorem ok_of_sub {S : PTree} (h : PTree.IsSubtree T S) :
    PTree.LocalOK q.query.program (dbR (rbOf q A) ν) S := hT.1.2 S h

theorem iso_of_sub {S S' : PTree} (h : PTree.IsSubtree T S) (h' : PTree.IsSubtree T S')
    (hl : S.label = S'.label) : PTree.Iso S S' := hT.2 S S' h h' hl

theorem leafCount_subOf {S : PTree} (h : PTree.IsSubtree T S) (α : Fact) :
    (subOf T S.label).leafCount α = S.leafCount α := by
  obtain ⟨h1, h2⟩ := subOf_spec (T := T) ⟨S, h, rfl⟩
  exact (ProofDC.PTree.Iso.leafCount_eq (iso_of_sub hT h1 h h2) α)

theorem psize_subOf {S : PTree} (h : PTree.IsSubtree T S) :
    ProofDC.PTree.psize (subOf T S.label) = ProofDC.PTree.psize S := by
  obtain ⟨h1, h2⟩ := subOf_spec (T := T) ⟨S, h, rfl⟩
  exact ProofDC.PTree.Iso.psize_eq _ _ (iso_of_sub hT h1 h h2)

/-- A subtree labelled by an intensional fact has children. -/
theorem children_ne_of_idb {S : PTree} (h : PTree.IsSubtree T S)
    (hp : S.label.pred ∈ idbF q.query.program) : S.children ≠ [] := by
  intro hnil
  have hmem := (ok_of_sub hT h).2.1 hnil
  obtain ⟨E, x, -, -, he⟩ := (mem_D ν).mp hmem
  have := congrArg Fact.pred he
  simp only [factR] at this
  exact not_edb_of_idb q hp (this ▸ E.2)

/-- A subtree labelled by an extensional fact is a leaf. -/
theorem children_nil_of_edb {S : PTree} (h : PTree.IsSubtree T S)
    (hp : S.label.pred ∉ idbF q.query.program) : S.children = [] := by
  by_contra hne
  obtain ⟨r, hr, g, hl, -⟩ := (ok_of_sub hT h).2.2 hne
  apply hp
  rw [hl]
  simp only [idbF, List.mem_toFinset, List.mem_map, Atom.ground]
  exact ⟨r, hr, rfl⟩

theorem ruleEx_of_sub {S : PTree} (h : PTree.IsSubtree T S)
    (hp : S.label.pred ∈ idbF q.query.program) : RuleEx q S := by
  obtain ⟨r, hr, g, hl, hperm⟩ := (ok_of_sub hT h).2.2 (children_ne_of_idb hT h hp)
  obtain ⟨ri, rfl⟩ := List.get_of_mem hr
  exact ⟨ri, g, hl, hperm⟩

/-! ## The chosen rule instance of a subtree -/

variable (hν : Function.Injective ν)
include hν

/-- The values of the variables of the body are constants of the active domain, named back. -/
theorem z_spec {S : PTree} (hS : PTree.IsSubtree T S) (hR : RuleEx q S) {w : ℕ}
    {j : Fin (bl q hR.choose)} (hw : w ∈ (atomAt q hR.choose j).args) :
    ν (zOf ν hR.choose_spec.choose hR.choose (toV q hR.choose w)) = hR.choose_spec.choose w ∧
      Dom q (zOf ν hR.choose_spec.choose hR.choose (toV q hR.choose w)) := by
  obtain ⟨hl, hperm⟩ := hR.choose_spec.choose_spec
  have hmem : (atomAt q hR.choose j).ground hR.choose_spec.choose ∈ S.children.map PTree.label :=
    hperm.symm.subset (List.mem_map_of_mem (List.get_mem _ _))
  obtain ⟨c, hc, hcl⟩ := List.mem_map.mp hmem
  have hcs : PTree.IsSubtree T c := ProofDC.PTree.isSubtree_trans hS (isSubtree_of_mem hc)
  have hdom : hR.choose_spec.choose w ∈ dom (dbR (rbOf q A) ν) := (ok_of_sub hT hcs).1.2 (hR.choose_spec.choose w) (by
    rw [hcl]
    exact List.mem_map_of_mem hw)
  obtain ⟨y, hy, hyw⟩ := (mem_dom ν).mp hdom
  have hv : ((toV q hR.choose w : Fin (nv q hR.choose)) : ℕ) = w :=
    toV_val q hR.choose (List.mem_flatMap.mpr ⟨_, atomAt_mem q hR.choose j, hw⟩)
  have hex : ∃ a, ν a = hR.choose_spec.choose (toV q hR.choose w : ℕ) := ⟨y, by rw [hv, hyw]⟩
  have hz : zOf ν hR.choose_spec.choose hR.choose (toV q hR.choose w) = hex.choose := by
    unfold zOf
    rw [dif_pos hex]
  rw [hz]
  have h1 : ν hex.choose = hR.choose_spec.choose w := by rw [hex.choose_spec, hv]
  refine ⟨h1, ?_⟩
  have : hex.choose = y := hν (h1.trans hyw.symm)
  rw [this]
  exact hy

theorem ground_eq_factR {S : PTree} (hS : PTree.IsSubtree T S) (hR : RuleEx q S)
    {a : Atom} (ha : a ∈ (rl q hR.choose).head :: (rl q hR.choose).body)
    (hvars : ∀ w ∈ a.args, ∃ j : Fin (bl q hR.choose), w ∈ (atomAt q hR.choose j).args) :
    a.ground hR.choose_spec.choose =
      factR ν a.pred (gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose) a (ar q a.pred)) := by
  rw [factR_gr q ν _ _ ha]
  simp only [Atom.ground, Fact.mk.injEq, true_and]
  refine List.map_congr_left fun w hw => ?_
  obtain ⟨j, hj⟩ := hvars w hw
  exact (z_spec hT hν hS hR hj).1.symm

theorem body_ground {S : PTree} (hS : PTree.IsSubtree T S) (hR : RuleEx q S)
    (j : Fin (bl q hR.choose)) :
    (atomAt q hR.choose j).ground hR.choose_spec.choose =
      factR ν (atomAt q hR.choose j).pred (gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose)
        (atomAt q hR.choose j) (ar q (atomAt q hR.choose j).pred)) :=
  ground_eq_factR hT hν hS hR (atomAt_mem q _ j) fun _ hw => ⟨j, hw⟩

theorem head_ground {S : PTree} (hS : PTree.IsSubtree T S) (hR : RuleEx q S) :
    (rl q hR.choose).head.ground hR.choose_spec.choose =
      factR ν (rl q hR.choose).head.pred (gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose)
        (rl q hR.choose).head (ar q (rl q hR.choose).head.pred)) := by
  refine ground_eq_factR hT hν hS hR (head_mem q _) fun w hw => ?_
  obtain ⟨b, hb, hwb⟩ := (q.wf.1.2 (rl q hR.choose) (List.get_mem _ _)).2 w hw
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  exact ⟨j, hwb⟩

theorem factR_eq_iff' {P P' m m' : ℕ} {x : Fin m → A} {x' : Fin m' → A}
    (h : factR ν P x = factR ν P' x') :
    P = P' ∧ ∀ i (hi : i < m) (hi' : i < m'), x ⟨i, hi⟩ = x' ⟨i, hi'⟩ := by
  simp only [factR, Fact.mk.injEq] at h
  refine ⟨h.1, fun i hi hi' => hν ?_⟩
  have := congrArg (fun l => l[i]?) h.2
  simpa [List.getElem?_ofFn, hi, hi'] using this

/-- The leaf counts of a subtree, through its chosen rule instance. -/
theorem leafCount_rule {S : PTree} (hS : PTree.IsSubtree T S)
    (hp : S.label.pred ∈ idbF q.query.program) (hR : RuleEx q S) (α : Fact) :
    S.leafCount α = (((rl q hR.choose).body.map (Atom.ground hR.choose_spec.choose)).map
      fun f => (subOf T f).leafCount α).sum := by
  obtain ⟨-, hperm⟩ := hR.choose_spec.choose_spec
  have hne := children_ne_of_idb hT hS hp
  obtain ⟨a, cs⟩ := S
  rw [ProofDC.Hard.leafCount_node_cons a cs hne]
  rw [← (hperm.map (fun f => (subOf T f).leafCount α)).sum_eq]
  change (cs.map _).sum = ((cs.map PTree.label).map _).sum
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  exact (leafCount_subOf hT (ProofDC.PTree.isSubtree_trans hS (.child a cs c c hc (.refl c))) α).symm

theorem chosen_head (v : Node q A) (hv : ReachD T ν v.1 v.2)
    (hR : RuleEx q (subOf T (factR ν v.1.1 v.2))) :
    (rl q hR.choose).head.pred = v.1.1 ∧
      gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose) (rl q hR.choose).head
        (ar q v.1.1) = v.2 := by
  obtain ⟨hsub, hlab⟩ := subOf_spec (T := T) hv
  have h1 := hlab.symm.trans (hR.choose_spec.choose_spec.1.trans (head_ground hT hν hsub hR))
  obtain ⟨hp, hx⟩ := factR_eq_iff' hT hν h1
  refine ⟨hp.symm, funext fun i => ?_⟩
  have := hx i i.2 (by rw [← hp]; exact i.2)
  rw [this]
  rfl

omit hT hν in
theorem leafCount_leafTree {S : PTree} (h : S.children = []) (α : Fact) :
    S.leafCount α = if S.label = α then 1 else 0 := by
  obtain ⟨a, cs⟩ := S
  change cs = [] at h
  subst h
  exact ProofDC.Hard.leafCount_leaf a α

variable (hbag : BagSupportEq T (bagR (rbOf q A) ν))
include hbag

theorem leafCount_T_lt (α : Fact) : T.leafCount α < 2 ^ nW A := by
  by_cases h0 : T.leafCount α = 0
  · rw [h0]
    exact Nat.two_pow_pos _
  · obtain ⟨k, hk⟩ := hbag.2 α h0
    rw [hbag.1 _ hk]
    obtain ⟨P, hP, x, -, -, -, rfl⟩ := (mem_bagR _ _).mp hk
    exact multR_lt ⟨P, hP⟩ x

theorem leafCount_lt {S : PTree} (hS : PTree.IsSubtree T S) (α : Fact) :
    S.leafCount α < 2 ^ nW A :=
  lt_of_le_of_lt (leafCount_le_of_subtree hS α) (leafCount_T_lt hT hν hbag α)

theorem num_termD {S : PTree} (hS : PTree.IsSubtree T S) (hR : RuleEx q S) (E : EI q)
    (y : Fin (ar q E.1) → A) (j : Fin (bl q hR.choose)) :
    num (OrdD A) (TermD T ν hR.choose (zOf ν hR.choose_spec.choose hR.choose) E y j) =
      (subOf T ((atomAt q hR.choose j).ground hR.choose_spec.choose)).leafCount
        (factR ν E.1 y) := by
  have hbg := body_ground hT hν hS hR j
  have hmem : (atomAt q hR.choose j).ground hR.choose_spec.choose ∈ S.children.map PTree.label :=
    hR.choose_spec.choose_spec.2.symm.subset (List.mem_map_of_mem (List.get_mem _ _))
  obtain ⟨c, hc, hcl⟩ := List.mem_map.mp hmem
  have hcs : PTree.IsSubtree T c := ProofDC.PTree.isSubtree_trans hS (isSubtree_of_mem hc)
  obtain ⟨hsub, hlab⟩ := subOf_spec (T := T) ⟨c, hcs, hcl⟩
  by_cases hj : (atomAt q hR.choose j).pred ∈ idbF q.query.program
  · rw [num_congr (s' := CntD T ν ⟨_, hj⟩ E (gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose)
      (atomAt q hR.choose j) _) y) (fun w => by
        unfold TermD
        constructor
        · rintro (⟨P, hP, h⟩ | ⟨hE, -, -⟩)
          · obtain rfl : P = ⟨_, hj⟩ := Subtype.ext hP.symm
            exact h
          · exact absurd (hE ▸ E.2) (not_edb_of_idb q hj)
        · intro h
          exact Or.inl ⟨⟨_, hj⟩, rfl, h⟩)]
    unfold CntD
    rw [num_repr (by rw [← hbg]; exact leafCount_lt hT hν hbag hsub _), hbg]
  · rw [num_congr (s' := fun w => ((atomAt q hR.choose j).pred = E.1 ∧
        gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose) (atomAt q hR.choose j) (ar q E.1) = y)
        ∧ minW (OrdD A) w) (fun w => by
      unfold TermD
      constructor
      · rintro (⟨P, hP, -⟩ | ⟨h1, h2, h3⟩)
        · exact absurd (hP ▸ P.2) hj
        · exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact Or.inr ⟨h1, h2, h3⟩), num_min_single lin_OrdD]
    have hnil := children_nil_of_edb hT hsub (by rw [hlab]; exact hj)
    rw [leafCount_leafTree hnil, hlab, hbg]
    obtain ⟨e, he⟩ := E
    have hiff : factR ν (atomAt q hR.choose j).pred (gr q hR.choose
        (zOf ν hR.choose_spec.choose hR.choose) (atomAt q hR.choose j)
        (ar q (atomAt q hR.choose j).pred)) = factR ν e y ↔
        ((atomAt q hR.choose j).pred = e ∧ gr q hR.choose (zOf ν hR.choose_spec.choose hR.choose)
          (atomAt q hR.choose j) (ar q e) = y) := by
      constructor
      · intro h
        have hp : (atomAt q hR.choose j).pred = e := congrArg Fact.pred h
        subst hp
        exact ⟨rfl, (factR_inj hν h).2⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    by_cases hc' : (atomAt q hR.choose j).pred = e ∧ gr q hR.choose
        (zOf ν hR.choose_spec.choose hR.choose) (atomAt q hR.choose j) (ar q e) = y
    · rw [if_pos (hiff.mpr hc'), if_pos hc']
    · rw [if_neg (fun h => hc' (hiff.mp h)), if_neg hc']

theorem sum_termD {S : PTree} (hS : PTree.IsSubtree T S)
    (hp : S.label.pred ∈ idbF q.query.program) (hR : RuleEx q S) (E : EI q)
    (y : Fin (ar q E.1) → A) :
    ∑ i ∈ Finset.range (bl q hR.choose), (if h : i < bl q hR.choose then
      num (OrdD A) (TermD T ν hR.choose (zOf ν hR.choose_spec.choose hR.choose) E y ⟨i, h⟩)
      else 0) = S.leafCount (factR ν E.1 y) := by
  rw [leafCount_rule hT hν hS hp hR, ← Fin.sum_univ_eq_sum_range (fun i => if h : i < bl q hR.choose then
      num (OrdD A) (TermD T ν hR.choose (zOf ν hR.choose_spec.choose hR.choose) E y ⟨i, h⟩)
      else 0)]
  simp only [Fin.is_lt, dite_true, Fin.eta]
  simp only [num_termD hT hν hbag hS hR E y]
  rw [List.map_map, sum_map_eq_fin]
  rfl

end Tree

end ProofDC.Mem
