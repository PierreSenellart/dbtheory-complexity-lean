import Spec

/-!
# Reading a well-formed presented structure

For a presented structure `S` whose order is the order of `Fin n` and which is well-formed,
the instance `decodeStd S` consists of the trees `tau` rooted at the four roots, where
`tau lab x = node (lab x) ((kids x).map (tau lab))`.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace PF

section Basic

variable (S : FinPresentation L)

/-- The child relation of a presented structure. -/
abbrev Ch (x y : Fin S.card) : Prop := R2 S tpChild x y = true

/-- The children of a node, in increasing order. -/
abbrev kids (x : Fin S.card) : List (Fin S.card) := childrenOf S x

theorem kids_pairwise (x : Fin S.card) : (kids S x).Pairwise (· < ·) :=
  (List.sortedLT_finRange _).pairwise.filter _

theorem mem_kids {x y : Fin S.card} : y ∈ kids S x ↔ Ch S x y := by
  simp [kids, childrenOf]

/-- The sort of an element. -/
def srtOf (x : Fin S.card) : Srt :=
  if R1 S tpBody x then .body else if R1 S tpHead x then .head
  else if R1 S tpSrc x then .src else if R1 S tpTgt x then .tgt else .pos

end Basic

/-- The facts that well-formedness gives on a presented structure ordered as `Fin n`. -/
structure WF (S : FinPresentation L) : Prop where
  std : StdOrd S
  body_iff : ∀ x, R1 S tpBody x = true ↔ srtOf S x = .body
  head_iff : ∀ x, R1 S tpHead x = true ↔ srtOf S x = .head
  src_iff : ∀ x, R1 S tpSrc x = true ↔ srtOf S x = .src
  tgt_iff : ∀ x, R1 S tpTgt x = true ↔ srtOf S x = .tgt
  pos_iff : ∀ x, R1 S tpPos x = true ↔ srtOf S x = .pos
  kind_iff : ∀ x, (srtOf S x = .body ∨ srtOf S x = .head) ↔
    (R1 S tpSym x = true ∨ R1 S tpNvar x = true ∨ R1 S tpTvar x = true ∨ R1 S tpIvar x = true)
  kind_sym : ∀ x, R1 S tpSym x = true →
    ¬ R1 S tpNvar x = true ∧ ¬ R1 S tpTvar x = true ∧ ¬ R1 S tpIvar x = true
  kind_nvar : ∀ x, R1 S tpNvar x = true → ¬ R1 S tpTvar x = true ∧ ¬ R1 S tpIvar x = true
  kind_tvar : ∀ x, R1 S tpTvar x = true → ¬ R1 S tpIvar x = true
  ch_lt : ∀ x y, Ch S x y → x < y
  ch_srt : ∀ x y, Ch S x y → srtOf S x = srtOf S y ∧ srtOf S x ≠ .pos
  par_uniq : ∀ x x' y, Ch S x y → Ch S x' y → x = x'
  root : ∀ s, s ≠ .pos → ∃ r, srtOf S r = s ∧ (∀ y, ¬ Ch S y r) ∧
    ∀ z, srtOf S z = s → (∀ y, ¬ Ch S y z) → z = r
  bit : ∀ x p, R2 S tpBit x p = true → srtOf S x ≠ .pos ∧ srtOf S p = .pos

set_option hygiene false in
/-- Unfold the realization of a sentence of the surface syntax. -/
local macro "wfs" : tactic => `(tactic| simp only [Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_iff, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.cons_zero, Fin.cons_one, fin_cons_two,
    Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi] at h2 h3 h4 h5 h6 h7 h8 h9 h10)

theorem wf_of (S : FinPresentation L) (hS : StdOrd S) (h : wellFormed (Fin S.card)) : WF S := by
  have h' := (realize_wfSentence (A := Fin S.card)).mp h
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'
  rw [wfSorts] at h2
  rw [wfKinds] at h3
  rw [wfChild] at h4
  rw [wfParent] at h5
  rw [wfRoot] at h6 h7 h8 h9
  rw [wfBit] at h10
  wfs
  have h2' : ∀ x, (R1 S tpBody x = true ∨ R1 S tpHead x = true ∨ R1 S tpSrc x = true ∨
      R1 S tpTgt x = true ∨ R1 S tpPos x = true) ∧
      (R1 S tpBody x = true → ¬ R1 S tpHead x = true ∧ ¬ R1 S tpSrc x = true ∧
        ¬ R1 S tpTgt x = true ∧ ¬ R1 S tpPos x = true) ∧
      (R1 S tpHead x = true → ¬ R1 S tpSrc x = true ∧ ¬ R1 S tpTgt x = true ∧
        ¬ R1 S tpPos x = true) ∧
      (R1 S tpSrc x = true → ¬ R1 S tpTgt x = true ∧ ¬ R1 S tpPos x = true) ∧
      (R1 S tpTgt x = true → ¬ R1 S tpPos x = true) := h2
  have hall : ∀ x, (R1 S tpBody x = true ↔ srtOf S x = .body) ∧
      (R1 S tpHead x = true ↔ srtOf S x = .head) ∧ (R1 S tpSrc x = true ↔ srtOf S x = .src) ∧
      (R1 S tpTgt x = true ↔ srtOf S x = .tgt) ∧ (R1 S tpPos x = true ↔ srtOf S x = .pos) := by
    intro x
    have := h2' x
    unfold srtOf
    revert this
    generalize R1 S tpBody x = a
    generalize R1 S tpHead x = b
    generalize R1 S tpSrc x = c
    generalize R1 S tpTgt x = d
    generalize R1 S tpPos x = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp
  have hB : ∀ x, R1 S tpBody x = true ↔ srtOf S x = .body := fun x => (hall x).1
  have hH : ∀ x, R1 S tpHead x = true ↔ srtOf S x = .head := fun x => (hall x).2.1
  have hSr : ∀ x, R1 S tpSrc x = true ↔ srtOf S x = .src := fun x => (hall x).2.2.1
  have hT : ∀ x, R1 S tpTgt x = true ↔ srtOf S x = .tgt := fun x => (hall x).2.2.2.1
  have hP : ∀ x, R1 S tpPos x = true ↔ srtOf S x = .pos := fun x => (hall x).2.2.2.2
  refine ⟨hS, hB, hH, hSr, hT, hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [← hB, ← hH]; exact (h3 x).1
  · intro x hx; exact (h3 x).2.1 hx
  · intro x hx; exact (h3 x).2.2.1 hx
  · intro x hx; exact (h3 x).2.2.2 hx
  · intro x y hxy
    have := (h4 x y hxy).1
    have h := hS x y
    change R2 S tpLt x y = true at this
    rw [h] at this; simpa using this
  · intro x y hxy
    obtain ⟨-, hp, hb, hh, hs, ht⟩ := h4 x y hxy
    change ¬ R1 S tpPos x = true at hp
    change (R1 S tpBody x = true ↔ R1 S tpBody y = true) at hb
    change (R1 S tpHead x = true ↔ R1 S tpHead y = true) at hh
    change (R1 S tpSrc x = true ↔ R1 S tpSrc y = true) at hs
    change (R1 S tpTgt x = true ↔ R1 S tpTgt y = true) at ht
    rw [hP] at hp
    refine ⟨?_, hp⟩
    clear h2 h2' h3 h4 h5 h6 h7 h8 h9 h10 hall
    have e1 := Bool.eq_iff_iff.mpr hb
    have e2 := Bool.eq_iff_iff.mpr hh
    have e3 := Bool.eq_iff_iff.mpr hs
    have e4 := Bool.eq_iff_iff.mpr ht
    unfold srtOf
    rw [e1, e2, e3, e4]
  · intro x x' y h1 h2; exact h5 x x' y ⟨h1, h2⟩
  · intro s hs
    have key : ∀ (K : L.Relations 1), (∀ x, R1 S K x = true ↔ srtOf S x = s) →
        (∃ a, RelMap K ![a] ∧ (∀ (a_1 : Fin S.card), ¬RelMap tpChild ![a_1, a]) ∧
          ∀ (a_1 : Fin S.card), (RelMap K ![a_1] ∧ ∀ (a : Fin S.card), ¬RelMap tpChild ![a, a_1]) →
            a_1 = a) →
        ∃ r, srtOf S r = s ∧ (∀ y, ¬ Ch S y r) ∧
          ∀ z, srtOf S z = s → (∀ y, ¬ Ch S y z) → z = r := by
      intro K hK ⟨r, h1, h2, h3⟩
      exact ⟨r, (hK r).mp h1, h2, fun z hz hz' => h3 z ⟨(hK z).mpr hz, hz'⟩⟩
    cases s with
    | body => exact key tpBody hB h6
    | head => exact key tpHead hH h7
    | src => exact key tpSrc hSr h8
    | tgt => exact key tpTgt hT h9
    | pos => exact absurd rfl hs
  · intro x p hxp
    obtain ⟨h1, h2⟩ := h10 x p hxp
    change ¬ R1 S tpPos x = true at h1
    change R1 S tpPos p = true at h2
    rw [hP] at h1 h2
    exact ⟨h1, h2⟩

/-! ### The tree rooted at an element -/

section Tau

variable (S : FinPresentation L)

/-- The tree rooted at an element, with labels `lab`; children that are not after their
parent are cut (this never happens on well-formed structures). -/
def tau {β : Type} (lab : Fin S.card → β) (x : Fin S.card) : OTree β :=
  .node (lab x) ((kids S x).attach.map fun c =>
    if h : x < c.1 then tau lab c.1 else .node (lab c.1) [])
termination_by S.card - x.val
decreasing_by
  have := c.1.isLt
  simp only [Fin.lt_def] at h
  omega

/-- The elements below an element (itself included), in preorder. -/
def desc (x : Fin S.card) : List (Fin S.card) :=
  x :: (kids S x).attach.flatMap fun c => if h : x < c.1 then desc c.1 else []
termination_by S.card - x.val
decreasing_by
  have := c.1.isLt
  simp only [Fin.lt_def] at h
  omega

variable {S}

theorem tau_eq (hw : WF S) {β : Type} (lab : Fin S.card → β) (x : Fin S.card) :
    tau S lab x = .node (lab x) ((kids S x).map (tau S lab)) := by
  rw [tau]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val (kids S x), List.map_map]
  apply List.map_congr_left
  intro c _
  rw [dif_pos (hw.ch_lt _ _ ((mem_kids S).mp c.2))]
  rfl

theorem desc_eq (hw : WF S) (x : Fin S.card) :
    desc S x = x :: (kids S x).flatMap (desc S) := by
  rw [desc]
  congr 1
  conv_rhs => rw [← List.attach_map_subtype_val (kids S x), List.flatMap_map]
  apply List.flatMap_congr
  intro c _
  rw [dif_pos (hw.ch_lt _ _ ((mem_kids S).mp c.2))]

theorem label_tau (hw : WF S) {β : Type} (lab : Fin S.card → β) (x : Fin S.card) :
    (tau S lab x).label = lab x := by
  rw [tau_eq hw]; rfl

theorem children_tau (hw : WF S) {β : Type} (lab : Fin S.card → β) (x : Fin S.card) :
    (tau S lab x).children = (kids S x).map (tau S lab) := by
  rw [tau_eq hw]; rfl

/-- Descendant-or-self. -/
abbrev Desc (S : FinPresentation L) : Fin S.card → Fin S.card → Prop :=
  Relation.ReflTransGen (Ch S)

theorem desc_le (hw : WF S) {x y : Fin S.card} (h : Desc S x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ h2 ih => exact le_trans ih (le_of_lt (hw.ch_lt _ _ h2))

theorem desc_srt (hw : WF S) {x y : Fin S.card} (h : Desc S x y) : srtOf S x = srtOf S y := by
  induction h with
  | refl => rfl
  | tail _ h2 ih => exact ih.trans (hw.ch_srt _ _ h2).1

theorem mem_desc (hw : WF S) : ∀ (x y : Fin S.card), y ∈ desc S x ↔ Desc S x y := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ x ih =>
    intro y
    rw [desc_eq hw, List.mem_cons, List.mem_flatMap]
    constructor
    · rintro (rfl | ⟨c, hc, hy⟩)
      · exact Relation.ReflTransGen.refl
      · have hc' := (mem_kids S).mp hc
        exact Relation.ReflTransGen.head hc' ((ih c (hw.ch_lt _ _ hc') y).mp hy)
    · intro h
      rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, hcy⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, (mem_kids S).mpr hc, (ih c (hw.ch_lt _ _ hc) y).mpr hcy⟩

/-- Two ancestors of a node are comparable. -/
theorem desc_total (hw : WF S) : ∀ (y a b : Fin S.card), Desc S a y → Desc S b y →
    Desc S a b ∨ Desc S b a := by
  intro y
  induction y using WellFounded.induction (r := fun a b : Fin S.card => a < b)
    Finite.to_wellFoundedLT with
  | _ y ih =>
    intro a b ha hb
    rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨z, hz, hzy⟩
    · exact Or.inr hb
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨z', hz', hzy'⟩
    · exact Or.inl ha
    have : z = z' := hw.par_uniq _ _ _ hzy hzy'
    subst this
    exact ih z (hw.ch_lt _ _ hzy) a b hz hz'

/-- Distinct siblings have disjoint sets of descendants. -/
theorem desc_disjoint (hw : WF S) {x c₁ c₂ y : Fin S.card} (h₁ : Ch S x c₁) (h₂ : Ch S x c₂)
    (hne : c₁ ≠ c₂) (hy₁ : Desc S c₁ y) (hy₂ : Desc S c₂ y) : False := by
  have key : ∀ a b, Ch S x a → Ch S x b → a ≠ b → Desc S a b → False := by
    intro a b ha hb hab h
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨z, hz, hzb⟩
    · exact hab rfl
    have : z = x := hw.par_uniq _ _ _ hzb hb
    subst this
    have h1 := desc_le hw hz
    have h2 := hw.ch_lt _ _ ha
    exact absurd h1 (not_le.mpr h2)
  rcases desc_total hw y c₁ c₂ hy₁ hy₂ with h | h
  · exact key c₁ c₂ h₁ h₂ hne h
  · exact key c₂ c₁ h₂ h₁ (Ne.symm hne) h

theorem desc_nodup (hw : WF S) : ∀ x : Fin S.card, (desc S x).Nodup := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ x ih =>
    rw [desc_eq hw, List.nodup_cons]
    constructor
    · rw [List.mem_flatMap]
      rintro ⟨c, hc, hx⟩
      have h1 := desc_le hw ((mem_desc hw c x).mp hx)
      have h2 := hw.ch_lt _ _ ((mem_kids S).mp hc)
      exact absurd h1 (not_le.mpr h2)
    · rw [List.nodup_flatMap]
      refine ⟨fun c hc => ih c (hw.ch_lt _ _ ((mem_kids S).mp hc)), ?_⟩
      refine List.Pairwise.imp_of_mem ?_ (kids_pairwise S x)
      intro a b ha hb hab
      rw [Function.onFun, List.disjoint_left]
      intro y hya hyb
      exact desc_disjoint hw ((mem_kids S).mp ha) ((mem_kids S).mp hb) (ne_of_lt hab)
        ((mem_desc hw a y).mp hya) ((mem_desc hw b y).mp hyb)

theorem nodes_tau (hw : WF S) {β : Type} (lab : Fin S.card → β) :
    ∀ x : Fin S.card, nodes (tau S lab x) = (desc S x).length := by
  intro x
  induction x using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ x ih =>
    rw [tau_eq hw, desc_eq hw, nodes, List.length_cons]
    have : ∀ l : List (Fin S.card), (∀ c ∈ l, x < c) →
        nodesL (l.map (tau S lab)) = (l.flatMap (desc S)).length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c l ihl =>
        rw [List.map_cons, nodesL, List.flatMap_cons, List.length_append,
          ih c (hl c (by simp)), ihl (fun d hd => hl d (by simp [hd]))]
    rw [this _ (fun c hc => hw.ch_lt _ _ ((mem_kids S).mp hc))]
    omega

theorem nodes_tau_le (hw : WF S) {β : Type} (lab : Fin S.card → β) (x : Fin S.card) :
    nodes (tau S lab x) ≤ S.card := by
  rw [nodes_tau hw]
  have := (desc_nodup hw x).length_le_card
  simpa using this

/-! ### `build` computes `tau` -/

theorem build_mapM (hw : WF S) {β : Type} (lab : Fin S.card → β) (k : ℕ)
    (ih : ∀ (x : Fin S.card) (m : ℕ), m ≤ k → nodes (tau S lab x) ≤ m →
      (Coding.Budget.fixAux (buildF S lab) k x).raw m = some (tau S lab x, m - nodes (tau S lab x))) :
    ∀ (l : List (Fin S.card)) (m : ℕ), m ≤ k → nodesL (l.map (tau S lab)) ≤ m →
      (l.mapM (Coding.Budget.fixAux (buildF S lab) k)).raw m =
        some (l.map (tau S lab), m - nodesL (l.map (tau S lab)))
  | [], m, _, _ => by simp [nodesL]
  | c :: l, m, hk, h => by
    rw [List.map_cons, nodesL] at h ⊢
    rw [List.mapM_cons]
    simp only [Coding.Budget.raw_bind, ih c m hk (by omega)]
    rw [build_mapM hw lab k ih l (m - nodes (tau S lab c)) (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure, Option.some.injEq, Prod.mk.injEq, true_and]
    omega

theorem build_raw (hw : WF S) {β : Type} (lab : Fin S.card → β) :
    ∀ (k : ℕ) (x : Fin S.card) (m : ℕ), m ≤ k → nodes (tau S lab x) ≤ m →
      (Coding.Budget.fixAux (buildF S lab) k x).raw m = some (tau S lab x, m - nodes (tau S lab x))
  | 0, x, m, hk, h => by have := nodes_pos (tau S lab x); omega
  | k + 1, x, m, hk, h => by
    have hp := nodes_pos (tau S lab x)
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Coding.Budget.raw_fixAux_succ]
    have hn := h
    rw [tau_eq hw, nodes] at hn
    show (do let ts ← (childrenOf S x).mapM (Coding.Budget.fixAux (buildF S lab) k)
             pure (OTree.node (lab x) ts) : Coding.Budget _).raw m = _
    rw [Coding.Budget.raw_bind,
      build_mapM hw lab k (fun x m h1 h2 => build_raw hw lab k x m h1 h2) (kids S x) m
        (by omega) (by omega)]
    simp only [Coding.Budget.raw_pure, Option.some.injEq]
    rw [tau_eq hw, nodes]
    simp only [Prod.mk.injEq, true_and]
    omega

theorem run_build (hw : WF S) {β : Type} (lab : Fin S.card → β) (x : Fin S.card) :
    Coding.Budget.run (build S lab x) S.card = some (tau S lab x) := by
  rw [build_eq, Coding.Budget.run, Coding.Budget.raw_fix,
    build_raw hw lab S.card x S.card le_rfl (nodes_tau_le hw lab x)]
  rfl

/-- The root of sort `s`. -/
theorem treeOf_eq (hw : WF S) (K : L.Relations 1) (s : Srt) (hs : s ≠ .pos)
    (hK : ∀ x, R1 S K x = true ↔ srtOf S x = s) {β : Type} (lab : Fin S.card → β) (dflt : β) :
    ∃ r, srtOf S r = s ∧ (∀ y, ¬ Ch S y r) ∧
      (∀ z, srtOf S z = s → (∀ y, ¬ Ch S y z) → z = r) ∧
      treeOf S K lab dflt = tau S lab r := by
  obtain ⟨r, hr1, hr2, hr3⟩ := hw.root s hs
  refine ⟨r, hr1, hr2, hr3, ?_⟩
  unfold treeOf
  rw [find?_eq_of_unique _ _ r (List.mem_finRange _)]
  · simp only
    rw [run_build hw]
    rfl
  · intro x
    unfold isRoot
    rw [Bool.and_eq_true, hK, List.all_eq_true]
    simp only [List.mem_finRange, true_implies, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      exact hr3 x h1 (fun y hy => by simp [Ch, h2 y] at hy)
    · rintro rfl
      exact ⟨hr1, fun y => by simpa [Ch] using hr2 y⟩

end Tau

/-! ### The decoded instance -/

/-- The four roots and the decoded instance. -/
structure Roots (S : FinPresentation L) where
  rB : Fin S.card
  rH : Fin S.card
  rS : Fin S.card
  rT : Fin S.card

/-- Root properties. -/
def IsRootOf (S : FinPresentation L) (s : Srt) (r : Fin S.card) : Prop :=
  srtOf S r = s ∧ (∀ y, ¬ Ch S y r) ∧ (∀ z, srtOf S z = s → (∀ y, ¬ Ch S y z) → z = r)

theorem decodeStd_eq (hw : WF S) : ∃ rB rH rS rT : Fin S.card,
    IsRootOf S .body rB ∧ IsRootOf S .head rH ∧ IsRootOf S .src rS ∧ IsRootOf S .tgt rT ∧
    decodeStd S = ⟨tau S (plabOf S) rB, tau S (plabOf S) rH, tau S (numOf S) rS,
      tau S (numOf S) rT⟩ := by
  obtain ⟨rB, h1, h2, h3, eB⟩ := treeOf_eq hw tpBody .body (by simp) hw.body_iff (plabOf S) (.sym 0)
  obtain ⟨rH, h4, h5, h6, eH⟩ := treeOf_eq hw tpHead .head (by simp) hw.head_iff (plabOf S) (.sym 0)
  obtain ⟨rS, h7, h8, h9, eS⟩ := treeOf_eq hw tpSrc .src (by simp) hw.src_iff (numOf S) 0
  obtain ⟨rT, h10, h11, h12, eT⟩ := treeOf_eq hw tpTgt .tgt (by simp) hw.tgt_iff (numOf S) 0
  refine ⟨rB, rH, rS, rT, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, ⟨h10, h11, h12⟩, ?_⟩
  unfold decodeStd
  rw [eB, eH, eS, eT]

/-! ### Numbers -/

theorem ofBits_inj : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length → ofBits l₁ = ofBits l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, b :: l₂, h, he => by
    simp only [ofBits] at he
    have hab : a = b := by
      cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at he
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    subst hab
    have : ofBits l₁ = ofBits l₂ := by
      cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false] at he <;> omega
    rw [ofBits_inj l₁ l₂ (by simpa using h) this]

theorem numOf_eq_iff (S : FinPresentation L) (x y : Fin S.card) :
    numOf S x = numOf S y ↔ ∀ p, R1 S tpPos p = true → (R2 S tpBit x p = R2 S tpBit y p) := by
  unfold numOf
  constructor
  · intro h p hp
    have := ofBits_inj _ _ (by simp) h
    have hp' : p ∈ positions S := by simp [positions, hp]
    exact List.map_inj_left.mp this p hp'
  · intro h
    congr 1
    apply List.map_congr_left
    intro p hp
    exact h p (by simpa [positions] using hp)

/-! ### Presenting a well-formed structure, and transport along the presentation -/

theorem present (B : Type) [L.Structure B] [Finite B] (hw : wellFormed B) :
    ∃ (S : FinPresentation L) (_ : B ≃[L] Fin S.card), WF S := by
  have := Fintype.ofFinite B
  let S₀ := FinPresentation.ofStructure (L := L) B
  let e₀ : B ≃[L] Fin S₀.card := FinPresentation.equivOfStructure B
  have hw₀ : wellFormed (Fin S₀.card) := (wellFormed.iso_invariant e₀).mp hw
  have hlin := linB_of_wf S₀ hw₀
  refine ⟨normalize S₀, (normalizeEquiv S₀ hlin).comp e₀, ?_⟩
  exact wf_of _ (stdOrd_normalize S₀ hlin)
    ((wellFormed.iso_invariant ((normalizeEquiv S₀ hlin).comp e₀)).mp hw)

section Transport

variable {S : FinPresentation L} {B : Type} [L.Structure B] (e : B ≃[L] Fin S.card)

theorem rel2 (r : L.Relations 2) (x y : B) : R2 S r (e x) (e y) = true ↔ RelMap r ![x, y] := by
  rw [R2_iff]
  have : (e ∘ ![x, y]) = ![e x, e y] := by funext j; fin_cases j <;> rfl
  rw [← this, e.map_rel]

theorem rel1 (r : L.Relations 1) (x : B) : R1 S r (e x) = true ↔ RelMap r ![x] := by
  change RelMap r ![e x] ↔ _
  have : (e ∘ ![x]) = ![e x] := by funext j; fin_cases j; rfl
  rw [← this, e.map_rel]

variable (hw : WF S)
include hw

theorem lt_iff (x y : B) : e x < e y ↔ RelMap tpLt ![x, y] := by
  rw [← rel2 e, hw.std]; simp

theorem map_eq_kids (x : B) (l : List B) (hl : l.Pairwise fun a b => RelMap tpLt ![a, b])
    (hm : ∀ y, y ∈ l ↔ RelMap tpChild ![x, y]) : l.map e = kids S (e x) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · rw [List.pairwise_map]
    exact hl.imp fun h => (lt_iff e hw _ _).mpr h
  · exact kids_pairwise S _
  · intro a
    rw [mem_kids, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (rel2 e tpChild x y).mpr ((hm y).mp hy)
    · intro h
      refine ⟨e.symm a, (hm _).mpr ?_, by simp⟩
      rw [← rel2 e tpChild]
      simpa using h

/-- A description of the trees of `B` by sorted lists of children is the tree `tau`. -/
theorem tau_transport {β : Type} (lab : Fin S.card → β) (T : B → OTree β)
    (hT : ∀ x, ∃ l : List B, l.Pairwise (fun a b => RelMap tpLt ![a, b]) ∧
      (∀ y, y ∈ l ↔ RelMap tpChild ![x, y]) ∧ T x = .node (lab (e x)) (l.map T)) :
    ∀ x, T x = tau S lab (e x) := by
  suffices h : ∀ a : Fin S.card, T (e.symm a) = tau S lab a by
    intro x; simpa using h (e x)
  intro a
  induction a using WellFounded.induction (r := fun a b : Fin S.card => b < a)
    Finite.to_wellFoundedGT with
  | _ a ih =>
    obtain ⟨l, hl, hm, hTx⟩ := hT (e.symm a)
    have hk := map_eq_kids e hw (e.symm a) l hl hm
    simp only [Language.Equiv.apply_symm_apply] at hk
    rw [hTx, tau_eq hw, ← hk, List.map_map]
    simp only [Language.Equiv.apply_symm_apply]
    congr 1
    apply List.map_congr_left
    intro y hy
    have hy' : e y ∈ kids S a := by rw [← hk]; exact List.mem_map_of_mem hy
    have := ih (e y) (hw.ch_lt _ _ ((mem_kids S).mp hy'))
    simpa using this

end Transport

end PF
