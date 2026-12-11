import Proof.Sound

/-! # Completeness of the check: an unambiguous proof tree yields a certificate -/

namespace Proof
open Problem Problem.PTree

theorem list_ext_getD {v w : List ℕ} (hl : v.length = w.length)
    (h : ∀ t, v.getD t 0 = w.getD t 0) : v = w := by
  apply List.ext_getElem hl
  intro t h1 h2
  have := h t
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

section Data
variable (prog : Program)

/-- A bound on the variables occurring in rule bodies. -/
def varBound : ℕ := (prog.rules.flatMap fun r => r.body.flatMap Atom.args).sum + 1

def bodyVars (r : Rule) : List ℕ := r.body.flatMap Atom.args

theorem lt_varBound {r : Rule} (hr : r ∈ prog.rules) {v : ℕ} (hv : v ∈ bodyVars r) :
    v < varBound prog := by
  unfold varBound
  have : v ∈ prog.rules.flatMap fun r => r.body.flatMap Atom.args :=
    List.mem_flatMap.2 ⟨r, hr, hv⟩
  have := List.le_sum_of_mem this
  omega

/-- The assignment `h` restricted to the body variables of `r`, as a list. -/
def hsOf (r : Rule) (h : ℕ → ℕ) : List ℕ :=
  (List.range (varBound prog)).map fun v => if v ∈ bodyVars r then h v else 0

theorem getD_hsOf {r : Rule} (hr : r ∈ prog.rules) {h : ℕ → ℕ} {v : ℕ} (hv : v ∈ bodyVars r) :
    (hsOf prog r h).getD v 0 = h v := by
  have hlt := lt_varBound prog hr hv
  rw [hsOf, List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp [hv]

theorem rground_hsOf {r : Rule} (hr : r ∈ prog.rules) {h : ℕ → ℕ} {a : Atom}
    (ha : ∀ v ∈ a.args, v ∈ bodyVars r) : rground (hsOf prog r h) a = raw (a.ground h) := by
  simp only [rground, raw, Atom.ground, Prod.mk.injEq, true_and]
  apply List.map_congr_left
  intro v hv
  exact getD_hsOf prog hr (ha v hv)

open Classical in
/-- The rule justifying the root of `S`, with its assignment (if any). -/
noncomputable def ruleData (S : Problem.PTree) : Rule × (ℕ → ℕ) :=
  if h : ∃ r ∈ prog.rules, ∃ hf : ℕ → ℕ, S.label = r.head.ground hf ∧
      (S.children.map label).Perm (r.body.map (Atom.ground hf)) then
    (h.choose, h.choose_spec.2.choose)
  else (⟨⟨0, []⟩, []⟩, id)

theorem ruleData_spec {S : Problem.PTree} (h : ∃ r ∈ prog.rules, ∃ hf : ℕ → ℕ,
    S.label = r.head.ground hf ∧ (S.children.map label).Perm (r.body.map (Atom.ground hf))) :
    (ruleData prog S).1 ∈ prog.rules ∧ S.label = (ruleData prog S).1.head.ground (ruleData prog S).2 ∧
      (S.children.map label).Perm ((ruleData prog S).1.body.map (Atom.ground (ruleData prog S).2)) := by
  unfold ruleData
  split
  · rename_i h'
    exact ⟨h'.choose_spec.1, h'.choose_spec.2.choose_spec⟩
  · contradiction

end Data

section Tree
variable (T : Problem.PTree)

/-- A chosen subtree of `T` with label `f`. -/
noncomputable def ch (f : Fact) : Problem.PTree :=
  ((PTree.subtrees T).find? fun S => decide (S.label = f)).getD T

theorem ch_spec {f : Fact} (hf : f ∈ (PTree.subtrees T).map label) :
    IsSubtree T (ch T f) ∧ (ch T f).label = f := by
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hf
  unfold ch
  cases hfind : (PTree.subtrees T).find? fun S' => decide (S'.label = S.label) with
  | none =>
    rw [List.find?_eq_none] at hfind
    exact absurd (by simp) (hfind S hS)
  | some S' =>
    have h1 := List.mem_of_find?_eq_some hfind
    have h2 := List.find?_some hfind
    simp only [decide_eq_true_eq] at h2
    exact ⟨(PTree.mem_subtrees_iff T S').1 h1, h2⟩

/-- The labels of `T`, without repetitions. -/
def labels0 : List Fact := ((PTree.subtrees T).map label).dedup

/-- The labels sorted by the size of their chosen subtrees. -/
noncomputable def labelsSorted : List Fact :=
  (labels0 T).mergeSort fun a b => decide (PTree.size (ch T a) ≤ PTree.size (ch T b))

theorem mem_labelsSorted {f : Fact} : f ∈ labelsSorted T ↔ f ∈ (PTree.subtrees T).map label := by
  rw [labelsSorted, (List.mergeSort_perm _ _).mem_iff, labels0, List.mem_dedup]

theorem nodup_labelsSorted : (labelsSorted T).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)

theorem sorted_labelsSorted : (labelsSorted T).Pairwise
    fun a b => PTree.size (ch T a) ≤ PTree.size (ch T b) := by
  have := List.pairwise_mergeSort (le := fun a b => decide (PTree.size (ch T a) ≤ PTree.size (ch T b)))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (labels0 T)
  simpa [labelsSorted] using this

theorem idx_lt_of_size_lt {i j : ℕ} (hi : i < (labelsSorted T).length) (hj : j < (labelsSorted T).length)
    (h : PTree.size (ch T (labelsSorted T)[i]) < PTree.size (ch T (labelsSorted T)[j])) : i < j := by
  by_contra hji
  push Not at hji
  rcases Nat.lt_or_eq_of_le hji with hlt | heq
  · have := List.pairwise_iff_getElem.1 (sorted_labelsSorted T) j i hj hi hlt
    omega
  · subst heq; omega

end Tree

section Cert
variable (q : Param) (i : Instance) (T : Problem.PTree)

/-- The leaf counts of the bag facts in the chosen subtree for `f`. -/
noncomputable def vv (f : Fact) : List ℕ :=
  (bagView i.bag).map fun p => (ch T f).leafCount (ofRaw p.1)

/-- The certificate entry for the label `f`. -/
noncomputable def entryOf (f : Fact) : Entry :=
  if (ch T f).children.isEmpty then (raw f, 0, [], vv i T f)
  else (raw f, q.query.program.rules.idxOf (ruleData q.query.program (ch T f)).1 + 1,
    hsOf q.query.program (ruleData q.query.program (ch T f)).1 (ruleData q.query.program (ch T f)).2,
    vv i T f)

noncomputable def cert : List Entry := (labelsSorted T).map (entryOf q i T)

theorem entryOf_fst (f : Fact) : (entryOf q i T f).1 = raw f := by
  unfold entryOf; split <;> rfl

theorem entryOf_v (f : Fact) : (entryOf q i T f).2.2.2 = vv i T f := by
  unfold entryOf; split <;> rfl

theorem cert_map_fst : (cert q i T).map Prod.fst = (labelsSorted T).map raw := by
  simp only [cert, List.map_map]
  apply List.map_congr_left
  intro f _
  exact entryOf_fst q i T f

theorem nodup_cert : ((cert q i T).map Prod.fst).Nodup := by
  rw [cert_map_fst]
  exact (nodup_labelsSorted T).map raw_injective

theorem vOf_cert {g : Fact} (hg : g ∈ (PTree.subtrees T).map label) :
    vOf (cert q i T) (raw g) = vv i T g := by
  rw [← mem_labelsSorted] at hg
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hg
  have hk' : k < (cert q i T).length := by simpa [cert] using hk
  have h1 : (cert q i T)[k].1 = raw (labelsSorted T)[k] := by
    simp [cert, entryOf_fst]
  rw [← h1, vOf_of_nodup (nodup_cert q i T) hk']
  simp [cert, entryOf_v]

theorem getD_vv {f : Fact} {t : ℕ} (ht : t < (bagView i.bag).length) :
    (vv i T f).getD t 0 = (ch T f).leafCount (ofRaw (bagView i.bag)[t].1) := by
  rw [vv, List.getD_eq_getElem _ _ (by simpa using ht)]
  simp

theorem length_vv (f : Fact) : (vv i T f).length = (bagView i.bag).length := by
  simp [vv]

variable {q i T}

theorem iso_ch (hT : ∀ S₁ S₂, IsSubtree T S₁ → IsSubtree T S₂ → S₁.label = S₂.label → Iso S₁ S₂)
    {S : Problem.PTree} (hS : IsSubtree T S) : Iso S (ch T S.label) := by
  have := ch_spec T (f := S.label) (List.mem_map.2 ⟨S, (PTree.mem_subtrees_iff T S).2 hS, rfl⟩)
  exact hT S _ hS this.1 this.2.symm

theorem label_mem_of_isSubtree {S : Problem.PTree} (hS : IsSubtree T S) :
    S.label ∈ (PTree.subtrees T).map label :=
  List.mem_map.2 ⟨S, (PTree.mem_subtrees_iff T S).2 hS, rfl⟩

theorem node_eq (S : Problem.PTree) : S = .node S.label S.children := by cases S; rfl

theorem complete_check (hval : ValidInput q.query i)
    (hT : IsUnambiguousProofTree q.query.program i.db ⟨q.query.answerPred, i.tuple⟩ T)
    (hbag : BagSupportEq T i.bag) : checkI q (i, cert q i T) = true := by
  obtain ⟨⟨hroot, hloc⟩, hun⟩ := hT
  have hwf := q.wf.1
  refine check_iff.2 ⟨(validB_iff q i).2 hval, nodup_cert q i T, fun j hj => ?_, ?_⟩
  · -- the entries
    simp only
    have hj' : j < (labelsSorted T).length := by simpa [cert] using hj
    have hcj : (cert q i T)[j] = entryOf q i T (labelsSorted T)[j] := by simp [cert]
    rw [hcj]
    set f := (labelsSorted T)[j] with hfdef
    have hf : f ∈ (PTree.subtrees T).map label := (mem_labelsSorted T).1 (List.getElem_mem _)
    obtain ⟨hsub, hlab⟩ := ch_spec T hf
    obtain ⟨⟨hsch, hdom⟩, hleaf, hrule⟩ := hloc _ hsub
    rw [hlab] at hsch hdom hleaf
    refine entOK_iff.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [entryOf_fst]; exact (factOverSch_iff (raw f)).1 (by simpa using hsch)
    · rw [entryOf_fst]; intro c hc
      exact inDom_iff.2 (hdom c hc)
    · rw [entryOf_v, length_vv]; rfl
    · by_cases hc : (ch T f).children = []
      · -- a leaf
        left
        have he : entryOf q i T f = (raw f, 0, [], vv i T f) := by
          simp [entryOf, hc]
        rw [he]
        refine ⟨rfl, leafOK_iff.2 ⟨mem_dbView.2 (by simpa using hleaf hc), ?_, ?_⟩⟩
        · have hS : ch T f = .node f [] := by rw [node_eq (ch T f), hlab, hc]
          have hmem : f ∈ T.leaves := PTree.leaves_subset_of_isSubtree hsub f
            (by rw [hS, Proof.PTree.leaves_node_nil]; simp)
          have hne : T.leafCount f ≠ 0 := Nat.pos_iff_ne_zero.1 (List.count_pos_iff.2 hmem)
          obtain ⟨k, hk⟩ := hbag.2 f hne
          exact ⟨(raw f, k), mem_bagView.2 (by simpa using hk), rfl⟩
        · simp only [vv]
          apply List.map_congr_left
          intro p _
          have hS : ch T f = .node f [] := by rw [node_eq (ch T f), hlab, hc]
          rw [hS, Proof.PTree.leafCount_node_nil]
          by_cases hp : p.1 = raw f
          · simp [hp]
          · have : ofRaw p.1 ≠ f := fun h => hp (by rw [← h, raw_ofRaw])
            simp [hp, this]
      · -- a rule
        right
        obtain ⟨hr, hhead, hperm⟩ := ruleData_spec q.query.program (hrule hc)
        set r := (ruleData q.query.program (ch T f)).1 with hrdef
        set hf' := (ruleData q.query.program (ch T f)).2 with hhdef
        have he : entryOf q i T f = (raw f, q.query.program.rules.idxOf r + 1,
            hsOf q.query.program r hf', vv i T f) := by
          simp [entryOf, hc, hrdef, hhdef]
        rw [he]
        have hidx : q.query.program.rules.idxOf r < q.query.program.rules.length :=
          List.idxOf_lt_length_of_mem hr
        refine ⟨r, ?_, by simp, ?_⟩
        · simp only [Nat.add_sub_cancel]
          rw [List.getElem?_eq_getElem hidx, List.getElem_idxOf]
        have hvars : ∀ a ∈ r.body, ∀ v ∈ a.args, v ∈ bodyVars r :=
          fun a ha v hv => List.mem_flatMap.2 ⟨a, ha, hv⟩
        -- children labels are labels of T, earlier in the order
        have hchild : ∀ a ∈ r.body, ∃ c ∈ (ch T f).children, c.label = a.ground hf' := by
          intro a ha
          have : a.ground hf' ∈ ((ch T f).children.map label) :=
            hperm.symm.subset (List.mem_map.2 ⟨a, ha, rfl⟩)
          obtain ⟨c, hc, hcl⟩ := List.mem_map.1 this
          exact ⟨c, hc, hcl⟩
        have hcsub : ∀ c ∈ (ch T f).children, IsSubtree T c := by
          intro c hc'
          apply PTree.isSubtree_trans hsub
          rw [node_eq (ch T f)]
          exact IsSubtree.child _ _ c c hc' (IsSubtree.refl c)
        refine ruleOK_iff.2 ⟨?_, ?_, ?_⟩
        · simp only
          rw [rground_hsOf q.query.program hr ?_, ← hhead, hlab]
          intro v hv
          obtain ⟨b, hb, hvb⟩ := (hwf.2 r hr).2 v hv
          exact List.mem_flatMap.2 ⟨b, hb, hvb⟩
        · intro a ha
          simp only
          rw [rground_hsOf q.query.program hr (hvars a ha)]
          obtain ⟨c, hc', hcl⟩ := hchild a ha
          have hcl' : c.label ∈ (PTree.subtrees T).map label := label_mem_of_isSubtree (hcsub c hc')
          rw [← mem_labelsSorted] at hcl'
          obtain ⟨k, hk, hkc⟩ := List.mem_iff_getElem.1 hcl'
          have hsize : PTree.size (ch T (labelsSorted T)[k]) < PTree.size (ch T f) := by
            rw [hkc, ← Proof.PTree.Iso.size_eq (iso_ch hun (hcsub c hc')), node_eq (ch T f)]
            exact PTree.size_lt_of_mem hc'
          have hkj := idx_lt_of_size_lt T hk hj' hsize
          refine ⟨(cert q i T)[k]'(by simpa [cert] using hk), mem_take_iff_lt.2 ⟨k, _, hkj, rfl⟩, ?_⟩
          simp [cert, entryOf_fst, hkc, hcl]
        · simp only
          have hvOf : ∀ a ∈ r.body, vOf (cert q i T) (rground (hsOf q.query.program r hf') a) =
              vv i T (a.ground hf') := by
            intro a ha
            rw [rground_hsOf q.query.program hr (hvars a ha)]
            obtain ⟨c, hc', hcl⟩ := hchild a ha
            rw [← hcl]; exact vOf_cert q i T (label_mem_of_isSubtree (hcsub c hc'))
          have hlen : ∀ a ∈ r.body, (vOf (cert q i T) (rground (hsOf q.query.program r hf') a)).length =
              (view i).2.2.length := by
            intro a ha; rw [hvOf a ha, length_vv]; rfl
          obtain ⟨hl1, hl2⟩ := sumBody_spec r.body hlen
          apply list_ext_getD (by rw [hl1, length_vv]; rfl)
          intro t
          rw [hl2]
          by_cases ht : t < (bagView i.bag).length
          · rw [getD_vv i T ht]
            have hne : (ch T f).children ≠ [] := hc
            rw [node_eq (ch T f), Proof.PTree.leafCount_node_of_ne hne]
            have step1 : ((ch T f).children.map fun c => c.leafCount (ofRaw (bagView i.bag)[t].1)) =
                ((ch T f).children.map label).map
                  (fun g => (ch T g).leafCount (ofRaw (bagView i.bag)[t].1)) := by
              rw [List.map_map]
              apply List.map_congr_left
              intro c hc'
              exact Proof.PTree.Iso.leafCount_eq (iso_ch hun (hcsub c hc')) _
            rw [step1, (hperm.map _).sum_eq, List.map_map]
            congr 1
            apply List.map_congr_left
            intro a ha
            simp only [Function.comp_apply]
            rw [hvOf a ha, getD_vv i T ht]
          · rw [List.getD_eq_default _ _ (by rw [length_vv]; omega)]
            symm
            apply List.sum_eq_zero
            intro n hn
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
            rw [List.getD_eq_default _ _ (by rw [hlen a ha]; simp only [view]; omega)]
  · -- the root
    refine rootB_iff.2 ⟨entryOf q i T ⟨q.query.answerPred, i.tuple⟩, ?_, ?_, ?_⟩
    · simp only [cert, List.mem_map]
      refine ⟨_, (mem_labelsSorted T).2 ?_, rfl⟩
      rw [← hroot]; exact label_mem_of_isSubtree (IsSubtree.refl T)
    · rw [entryOf_fst]; rfl
    · rw [entryOf_v]
      simp only [vv, view]
      apply List.map_congr_left
      intro p hp
      have hiso : Iso T (ch T ⟨q.query.answerPred, i.tuple⟩) := by
        have := iso_ch hun (IsSubtree.refl T); rwa [hroot] at this
      rw [← Proof.PTree.Iso.leafCount_eq hiso]
      exact hbag.1 _ (mem_bagView.1 hp)

end Cert

end Proof
