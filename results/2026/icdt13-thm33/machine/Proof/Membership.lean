import Proof.Rep
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure

/-!
# The FO(TC) sentence of a query and the membership of its evaluation problem in NL
-/

namespace Proof

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Operator Problem

/-- The state type of a content machine. -/
abbrev CMState {S : Type} (_ : CM S) : Type := S

/-- The states of the parser of instances. -/
abbrev IS : Type := CMState instM

/-- The padding of the word structures. -/
def cI : ℕ := Fintype.card IS + 1

/-- Tuple kinds. -/
def Kind.isTupB : Kind → Bool
  | .tupN | .tupE | .tupD => true
  | _ => false

theorem Kind.isTupB_iff (k : Kind) : k.isTupB = true ↔ k.isTupK := by
  cases k <;> simp [Kind.isTupB, Kind.isTupK]

section Tuple

/-- A tuple occurrence. -/
noncomputable def fTupK {α : Type} (x : α) : Fm α := fFirstK instM cI Kind.isTupB x

/-- The `j`-th component of the tuple. -/
noncomputable def fTupJ : ℕ → {α : Type} → α → Fm α
  | 0, _, x => fAnd (fTupK x) (fAll (fImp (fTupK none) (fLe (some x) none)))
  | j + 1, _, x => fEx (fAnd (fTupJ j none) (fNextFirst instM cI none (some x)))

variable {M : Ordered.Structure wordLang} {w : List Bool} {I : Instance}
  (h : EvCtx M w cI instM (occ I))
include h

theorem occAt_lt_iff {i j x y : ℕ} (hj : j < (occ I).length)
    (hx : OccAt (outsW instM w) (occ I) i x) (hy : OccAt (outsW instM w) (occ I) j y) :
    x < y ↔ i < j := by
  rw [IsEvAt.lt_iff hx hy]
  constructor
  · intro hlt
    by_contra hc
    have := offB_mono (f := blk) (l := occ I) (show j ≤ i by omega); omega
  · intro hlt; exact offB_strictMono hj hlt

theorem rl_tupK {α : Type} (v : α → Fin M.size) (x : α) :
    Rl M (fTupK x) v ↔ ∃ i, (graphOcc I.graph).length ≤ i ∧ i < (occ I).length ∧
      OccAt (outsW instM w) (occ I) i (v x).val := by
  rw [fTupK, rl_firstK_occ h]
  constructor
  · rintro ⟨i, hi, hx, hk⟩
    have hk' := (Kind.isTupB_iff _).mp hk
    exact ⟨i, occ_tup_index (List.getElem?_eq_getElem hi) hk', hi, hx⟩
  · rintro ⟨i, hgi, hi, hx⟩
    refine ⟨i, hi, hx, (Kind.isTupB_iff _).mpr ?_⟩
    have hj : i - (graphOcc I.graph).length < I.tuple.length := by
      rw [length_occ] at hi; omega
    have := occ_tup (I := I) hj
    rw [show (graphOcc I.graph).length + (i - (graphOcc I.graph).length) = i by omega,
      List.getElem?_eq_getElem hi, Option.some_inj] at this
    rw [this]; exact valOcc_fst _

theorem rl_tupJ (j : ℕ) : ∀ {α : Type} (v : α → Fin M.size) (x : α),
    Rl M (fTupJ j x) v ↔ j < I.tuple.length ∧
      OccAt (outsW instM w) (occ I) ((graphOcc I.graph).length + j) (v x).val := by
  have hlen := length_occ (I := I)
  induction j with
  | zero =>
    intro α v x
    simp only [fTupJ, rl_and, rl_all, rl_imp, rl_le, Option.elim, rl_tupK h, Nat.add_zero]
    constructor
    · rintro ⟨⟨i, hgi, hi, hx⟩, hmin⟩
      have hg : (graphOcc I.graph).length < (occ I).length := by omega
      obtain ⟨p, hp⟩ := occ_pos (m := instM) h hg
      have := hmin p ⟨_, le_rfl, hg, hp⟩
      have hi' : i ≤ (graphOcc I.graph).length := by
        by_contra hc
        have := (occAt_lt_iff h hi hp hx).mpr (by omega)
        exact absurd this (not_lt.mpr (Fin.le_def.mp ‹_›))
      have : i = (graphOcc I.graph).length := by omega
      subst this
      exact ⟨by omega, hx⟩
    · rintro ⟨hj, hx⟩
      refine ⟨⟨_, le_rfl, by omega, hx⟩, fun y ⟨i, hgi, hi, hy⟩ => ?_⟩
      rcases Nat.eq_or_lt_of_le hgi with heq | hlt
      · subst heq; exact le_of_eq (Fin.ext (OccAt.unique (m := instM) h hx hy))
      · exact le_of_lt (Fin.lt_def.mpr ((occAt_lt_iff h hi hx hy).mpr hlt))
  | succ j ih =>
    intro α v x
    simp only [fTupJ, rl_ex, rl_and, ih, Option.elim]
    constructor
    · rintro ⟨y, ⟨hj, hy⟩, hn⟩
      have hgj : (graphOcc I.graph).length + j < (occ I).length := by omega
      obtain ⟨hk, hx⟩ := (rl_nextFirst_occ h hgj _ none (some x) hy).mp hn
      exact ⟨by omega, by rw [← Nat.add_assoc]; exact hx⟩
    · rintro ⟨hj, hx⟩
      have hgj : (graphOcc I.graph).length + j < (occ I).length := by omega
      obtain ⟨p, hp⟩ := occ_pos (m := instM) h hgj
      refine ⟨p, ⟨by omega, hp⟩, (rl_nextFirst_occ h hgj _ none (some x) hp).mpr
        ⟨by omega, by rw [← Nat.add_assoc] at hx; exact hx⟩⟩

end Tuple

section Len

/-- The tuple has `K` components. -/
noncomputable def fLen (K : ℕ) : Fm Empty :=
  fAnd (if K = 0 then fTrue else fEx (fTupJ (K - 1) none)) (fNot (fEx (fTupJ K none)))

variable {M : Ordered.Structure wordLang} {w : List Bool} {I : Instance}
  (h : EvCtx M w cI instM (occ I))
include h

theorem rl_len (K : ℕ) (v : Empty → Fin M.size) : Rl M (fLen K) v ↔ I.tuple.length = K := by
  have hlen := length_occ (I := I)
  have hex : ∀ j, (∃ p : Fin M.size, j < I.tuple.length ∧
      OccAt (outsW instM w) (occ I) ((graphOcc I.graph).length + j) p.val) ↔
        j < I.tuple.length := by
    intro j
    constructor
    · rintro ⟨_, hj, _⟩; exact hj
    · intro hj
      obtain ⟨p, hp⟩ := occ_pos (m := instM) h (show (graphOcc I.graph).length + j <
        (occ I).length by omega)
      exact ⟨p, hj, hp⟩
  unfold fLen
  split
  · rename_i hK; subst hK
    simp only [rl_and, rl_true, rl_not, rl_ex, rl_tupJ h, Option.elim, hex, true_and]
    omega
  · rename_i hK
    simp only [rl_and, rl_not, rl_ex, rl_tupJ h, Option.elim, hex]
    omega

end Len

section WF

/-- An edge object. -/
noncomputable def fIsEdgeV {α : Type} (x : α) : Fm α :=
  fEx (fAnd (fFirstK instM cI (· == .edgeId) none) (fSameV instM cI none (some x)))

/-- Property occurrences. -/
noncomputable def fPropE {α : Type} (a b d : α) : Fm α :=
  fAnd (fFirstK instM cI (fun k => k == .propObjN || k == .propObjE) a)
    (fAnd (fNextFirst instM cI a b) (fNextFirst instM cI b d))

/-- Edges have nodes as endpoints. -/
noncomputable def wf1 : Fm Empty :=
  fAll (fAll (fAll (fImp (fEdgeV instM cI (some (some none)) (some none) none)
    (fAnd (fIsNodeV instM cI (some none)) (fIsNodeV instM cI none)))))

/-- `src` and `tgt` are functions. -/
noncomputable def wf2 : Fm Empty :=
  fAll (fAll (fAll (fAll (fAll (fAll (fImp
    (fAnd (fEdgeV instM cI (some (some (some (some (some none))))) (some (some (some (some none))))
      (some (some (some none))))
      (fAnd (fEdgeV instM cI (some (some none)) (some none) none)
        (fSameV instM cI (some (some (some (some (some none))))) (some (some none)))))
    (fAnd (fSameV instM cI (some (some (some (some none)))) (some none))
      (fSameV instM cI (some (some (some none))) none))))))))

/-- Properties and labels are on objects of the graph. -/
noncomputable def wf3 : Fm Empty :=
  fAll (fImp (fFirstK instM cI (fun k => k == .propObjN || k == .propObjE ||
      k == .labObjN || k == .labObjE) none)
    (fOr (fIsNodeV instM cI none) (fIsEdgeV none)))

/-- `prop` is a partial function. -/
noncomputable def wf4 : Fm Empty :=
  fAll (fAll (fAll (fAll (fAll (fAll (fImp
    (fAnd (fPropE (some (some (some (some (some none))))) (some (some (some (some none))))
      (some (some (some none))))
      (fAnd (fPropE (some (some none)) (some none) none)
        (fAnd (fSameV instM cI (some (some (some (some (some none))))) (some (some none)))
          (fNumEq instM cI (some (some (some (some none)))) (some none)))))
    (fNumEq instM cI (some (some (some none))) none)))))))

/-- Well-formedness of the graph. -/
noncomputable def fWF : Fm Empty := fAnd wf1 (fAnd wf2 (fAnd wf3 wf4))

variable {M : Ordered.Structure wordLang} {w : List Bool} {I : Instance}
  (h : EvCtx M w cI instM (occ I))
include h

theorem edge_pos {e s t : ℕ} (hst : (e, s, t) ∈ I.graph.edges) :
    ∃ x y z : Fin M.size, valAt instM w I x = some (.edge e) ∧
      valAt instM w I y = some (.node s) ∧ valAt instM w I z = some (.node t) := by
  obtain ⟨i, h0, h1, h2⟩ := occ_of_edge hst
  obtain ⟨hi, he0⟩ := getElem_of_getElem? h0
  obtain ⟨hi1, he1⟩ := getElem_of_getElem? h1
  obtain ⟨hi2, he2⟩ := getElem_of_getElem? h2
  obtain ⟨pa, ha⟩ := occ_pos (m := instM) h hi
  obtain ⟨pb, hb⟩ := occ_pos (m := instM) h hi1
  obtain ⟨pd, hd⟩ := occ_pos (m := instM) h hi2
  exact ⟨pa, pb, pd, by rw [valAt_eq hi ha, he0]; rfl, by rw [valAt_eq hi1 hb, he1]; rfl,
    by rw [valAt_eq hi2 hd, he2]; rfl⟩

theorem rl_isEdgeV {α : Type} (v : α → Fin M.size) (x : α) :
    Rl M (fIsEdgeV x) v ↔ ∃ e s t, (e, s, t) ∈ I.graph.edges ∧
      valAt instM w I (v x) = some (.edge e) := by
  simp only [fIsEdgeV, rl_ex, rl_and, rl_firstK_occ h, rl_sameV h, Option.elim]
  constructor
  · rintro ⟨a, ⟨i, hi, ha, hk⟩, b, hab, hxb⟩
    have hk' : (occ I)[i].1 = .edgeId := by simpa using hk
    have hocc : (occ I)[i]? = some (.edgeId, (occ I)[i].2) := by
      rw [List.getElem?_eq_getElem hi, ← hk']
    obtain ⟨s, t, hst, -, -⟩ := occ_edgeId hocc
    refine ⟨_, s, t, hst, ?_⟩
    rw [hxb, ← hab, valAt_eq hi ha, valOf_isE (by rw [hk']; rfl)]
  · rintro ⟨e, s, t, hst, hx⟩
    obtain ⟨i, hocc, -, -⟩ := occ_of_edge hst
    obtain ⟨hi, he⟩ := getElem_of_getElem? hocc
    obtain ⟨p, hp⟩ := occ_pos (m := instM) h hi
    refine ⟨p, ⟨i, hi, hp, by rw [he]; rfl⟩, _, ?_, hx⟩
    rw [valAt_eq hi hp, he]; rfl

theorem rl_wf1 (v : Empty → Fin M.size) :
    Rl M wf1 v ↔ ∀ e s t, (e, s, t) ∈ I.graph.edges → s ∈ I.graph.nodes ∧ t ∈ I.graph.nodes := by
  simp only [wf1, rl_all, rl_imp, rl_and, rl_edgeV h, rl_isNodeV h, Option.elim]
  constructor
  · intro H e s t hst
    obtain ⟨x, y, z, hx, hy, hz⟩ := edge_pos h hst
    obtain ⟨⟨n, hn, hyn⟩, ⟨n', hn', hzn⟩⟩ := H x y z ⟨e, s, t, hst, hx, hy, hz⟩
    rw [hy] at hyn; rw [hz] at hzn; cases hyn; cases hzn
    exact ⟨hn, hn'⟩
  · rintro H x y z ⟨e, s, t, hst, hx, hy, hz⟩
    exact ⟨⟨s, (H e s t hst).1, hy⟩, ⟨t, (H e s t hst).2, hz⟩⟩

theorem rl_wf2 (v : Empty → Fin M.size) :
    Rl M wf2 v ↔ ∀ e s t s' t', (e, s, t) ∈ I.graph.edges → (e, s', t') ∈ I.graph.edges →
      s = s' ∧ t = t' := by
  simp only [wf2, rl_all, rl_imp, rl_and, rl_edgeV h, rl_sameV h, Option.elim]
  constructor
  · intro H e s t s' t' h1 h2
    obtain ⟨x, y, z, hx, hy, hz⟩ := edge_pos h h1
    obtain ⟨x', y', z', hx', hy', hz'⟩ := edge_pos h h2
    obtain ⟨⟨c1, hc1, hc1'⟩, ⟨c2, hc2, hc2'⟩⟩ := H x y z x' y' z' ⟨⟨e, s, t, h1, hx, hy, hz⟩,
      ⟨e, s', t', h2, hx', hy', hz'⟩, _, hx, hx'⟩
    rw [hy] at hc1; rw [hy'] at hc1'; rw [hz] at hc2; rw [hz'] at hc2'
    cases hc1; cases hc2; simp at hc1' hc2'
    exact ⟨hc1'.symm, hc2'.symm⟩
  · rintro H x y z x' y' z' ⟨⟨e, s, t, h1, hx, hy, hz⟩, ⟨e', s', t', h2, hx', hy', hz'⟩,
      c, hc, hc'⟩
    rw [hx] at hc; rw [hx'] at hc'; cases hc; cases hc'
    obtain ⟨rfl, rfl⟩ := H _ s t s' t' h1 h2
    exact ⟨⟨_, hy, hy'⟩, ⟨_, hz, hz'⟩⟩

omit h in
theorem isObj_iff (o : Obj) (a : Option Value) (ha : a = some o.toValue) :
    ((∃ n ∈ I.graph.nodes, a = some (.node n)) ∨
      (∃ e s t, (e, s, t) ∈ I.graph.edges ∧ a = some (.edge e))) ↔ I.graph.IsObj o := by
  subst ha
  cases o with
  | node n => simp [Obj.toValue, Graph.IsObj]
  | edge e => simp [Obj.toValue, Graph.IsObj]

theorem rl_wf3 (v : Empty → Fin M.size) :
    Rl M wf3 v ↔ (∀ o k d, (o, k, d) ∈ I.graph.props → I.graph.IsObj o) ∧
      (∀ o l, (o, l) ∈ I.graph.labels → I.graph.IsObj o) := by
  simp only [wf3, rl_all, rl_imp, rl_or, rl_firstK_occ h, rl_isNodeV h, rl_isEdgeV h,
    Option.elim]
  constructor
  · intro H
    constructor
    · intro o k d hmem
      obtain ⟨i, h0, -, -⟩ := occ_of_prop hmem
      obtain ⟨hi, he⟩ := getElem_of_getElem? h0
      obtain ⟨p, hp⟩ := occ_pos (m := instM) h hi
      refine (isObj_iff o _ (by rw [valAt_eq hi hp, he, valOf_objOcc_prop])).mp
        (H p ⟨i, hi, hp, ?_⟩)
      rw [he]; rcases objOcc_fst Kind.propObjN Kind.propObjE o with e | e <;> simp [e]
    · intro o l hmem
      obtain ⟨i, h0, -⟩ := occ_of_label hmem
      obtain ⟨hi, he⟩ := getElem_of_getElem? h0
      obtain ⟨p, hp⟩ := occ_pos (m := instM) h hi
      refine (isObj_iff o _ (by rw [valAt_eq hi hp, he, valOf_objOcc_lab])).mp
        (H p ⟨i, hi, hp, ?_⟩)
      rw [he]; rcases objOcc_fst Kind.labObjN Kind.labObjE o with e | e <;> simp [e]
  · rintro ⟨Hp, Hl⟩ a ⟨i, hi, ha, hk⟩
    have hk' : (occ I)[i].1.isPropObjK ∨ (occ I)[i].1.isLabObjK := by
      revert hk; generalize (occ I)[i].1 = k
      cases k <;> simp [Kind.isPropObjK, Kind.isLabObjK]
    rcases hk' with hk' | hk'
    · obtain ⟨o, k, d, hmem, hoc, -, -⟩ := occ_propObj (List.getElem?_eq_getElem hi) hk'
      exact (isObj_iff o _ (by rw [valAt_eq hi ha, ← hoc, valOf_objOcc_prop])).mpr
        (Hp o k d hmem)
    · obtain ⟨o, l, hmem, hoc, -⟩ := occ_labObj (List.getElem?_eq_getElem hi) hk'
      exact (isObj_iff o _ (by rw [valAt_eq hi ha, ← hoc, valOf_objOcc_lab])).mpr
        (Hl o l hmem)

theorem rl_propE {α : Type} (v : α → Fin M.size) (a b d : α) :
    Rl M (fPropE a b d) v ↔ ∃ i, ∃ hi : i < (occ I).length,
      OccAt (outsW instM w) (occ I) i (v a).val ∧ (occ I)[i].1.isPropObjK ∧
      ∃ hi2 : i + 2 < (occ I).length, OccAt (outsW instM w) (occ I) (i + 1) (v b).val ∧
        OccAt (outsW instM w) (occ I) (i + 2) (v d).val := by
  simp only [fPropE, rl_and]
  constructor
  · rintro ⟨ha, hab, hbd⟩
    obtain ⟨i, hi, hai, hk⟩ := (rl_firstK_occ h _ _ a).mp ha
    obtain ⟨hi1, hbi⟩ := (rl_nextFirst_occ h hi _ a b hai).mp hab
    obtain ⟨hi2, hdi⟩ := (rl_nextFirst_occ h hi1 _ b d hbi).mp hbd
    exact ⟨i, hi, hai, by simpa [Kind.isPropObjK] using hk, hi2, hbi, hdi⟩
  · rintro ⟨i, hi, hai, hk, hi2, hbi, hdi⟩
    refine ⟨(rl_firstK_occ h _ _ a).mpr ⟨i, hi, hai, ?_⟩,
      (rl_nextFirst_occ h hi _ a b hai).mpr ⟨by omega, hbi⟩,
      (rl_nextFirst_occ h (by omega) _ b d hbi).mpr ⟨hi2, hdi⟩⟩
    simp only [Kind.isPropObjK] at hk
    rcases hk with e | e <;> simp [e]

theorem rl_wf4 (v : Empty → Fin M.size) :
    Rl M wf4 v ↔ ∀ o k d d', (o, k, d) ∈ I.graph.props → (o, k, d') ∈ I.graph.props →
      d = d' := by
  simp only [wf4, rl_all, rl_imp, rl_and, rl_propE h, rl_sameV h, Option.elim]
  constructor
  · intro H o k d d' h1 h2
    obtain ⟨i, a0, a1, a2⟩ := occ_of_prop h1
    obtain ⟨i', b0, b1, b2⟩ := occ_of_prop h2
    obtain ⟨hi, e0⟩ := getElem_of_getElem? a0
    obtain ⟨hi1, e1⟩ := getElem_of_getElem? a1
    obtain ⟨hi2, e2⟩ := getElem_of_getElem? a2
    obtain ⟨hi', f0⟩ := getElem_of_getElem? b0
    obtain ⟨hi1', f1⟩ := getElem_of_getElem? b1
    obtain ⟨hi2', f2⟩ := getElem_of_getElem? b2
    obtain ⟨pa, ha⟩ := occ_pos (m := instM) h hi
    obtain ⟨pb, hb⟩ := occ_pos (m := instM) h hi1
    obtain ⟨pd, hd⟩ := occ_pos (m := instM) h hi2
    obtain ⟨qa, ha'⟩ := occ_pos (m := instM) h hi'
    obtain ⟨qb, hb'⟩ := occ_pos (m := instM) h hi1'
    obtain ⟨qd, hd'⟩ := occ_pos (m := instM) h hi2'
    have hk : (occ I)[i].1.isPropObjK := by rw [e0]; exact objOcc_fst _ _ _
    have hk' : (occ I)[i'].1.isPropObjK := by rw [f0]; exact objOcc_fst _ _ _
    have := H pa pb pd qa qb qd ⟨⟨i, hi, ha, hk, hi2, hb, hd⟩, ⟨i', hi', ha', hk', hi2', hb', hd'⟩,
      ⟨_, by rw [valAt_eq hi ha, e0, valOf_objOcc_prop],
        by rw [valAt_eq hi' ha', f0, valOf_objOcc_prop]⟩,
      (rl_numEq_occ h hi1 hi1' _ (some (some (some (some none)))) (some none) hb hb').mpr
        (by rw [e1, f1])⟩
    have := (rl_numEq_occ h hi2 hi2' _ (some (some (some none))) none hd hd').mp this
    rw [e2, f2] at this
    exact this
  · rintro H a b d a' b' d' ⟨⟨i, hi, ha, hk, hi2, hb, hd⟩, ⟨i', hi', ha', hk', hi2', hb', hd'⟩,
      ⟨c, hc, hc'⟩, hbb⟩
    obtain ⟨o, k, e, hmem, hoc, h1, h2⟩ := occ_propObj (List.getElem?_eq_getElem hi) hk
    obtain ⟨o', k', e', hmem', hoc', h1', h2'⟩ := occ_propObj (List.getElem?_eq_getElem hi') hk'
    obtain ⟨hi1, e1⟩ := getElem_of_getElem? h1
    obtain ⟨hi1', f1⟩ := getElem_of_getElem? h1'
    obtain ⟨hi2x, e2⟩ := getElem_of_getElem? h2
    obtain ⟨hi2x', f2⟩ := getElem_of_getElem? h2'
    rw [valAt_eq hi ha, ← hoc, valOf_objOcc_prop] at hc
    rw [valAt_eq hi' ha', ← hoc', valOf_objOcc_prop] at hc'
    have hoo := Obj.toValue_injective (Option.some_inj.mp (hc.trans hc'.symm))
    subst hoo
    have hkk := (rl_numEq_occ h hi1 hi1' _ (some (some (some (some none)))) (some none) hb hb').mp
      hbb
    rw [e1, f1] at hkk
    simp only at hkk; subst hkk
    have := H o k e e' hmem hmem'
    exact (rl_numEq_occ h hi2 hi2' _ (some (some (some none))) none hd hd').mpr (by
      rw [e2, f2, this])

theorem rl_fWF (v : Empty → Fin M.size) : Rl M fWF v ↔ I.graph.WellFormed := by
  simp only [fWF, rl_and, rl_wf1 h, rl_wf2 h, rl_wf3 h, rl_wf4 h, Graph.WellFormed]
  constructor
  · rintro ⟨h1, h2, ⟨h3, h5⟩, h4⟩
    exact ⟨h1, fun e s t s' t' a b => h2 e s t s' t' a b, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun e s t s' t' a b => h2 e s t s' t' a b, ⟨h3, h5⟩, h4⟩

end WF

section Sentence

/-- The index of an attribute in a schema. -/
def attrIdx (S : List Attr) (a : Attr) : Empty ⊕ Fin (S.length + 1) :=
  .inr ⟨min (S.idxOf a) S.length, by omega⟩

/-- The candidate tuple, whose components are listed in the order of the schema, belongs to the
answer of `Q`. -/
noncomputable def memF (Q : Query) : Fm Empty :=
  exFin (Q.sch.length + 1)
    (fAnd (fBigAnd (List.range Q.sch.length) (fun j => fTupJ j
      (Sum.inr ⟨min j Q.sch.length, by omega⟩ : Empty ⊕ Fin (Q.sch.length + 1))))
      ((trQ (gfm instM cI) Q).relabel (attrIdx Q.sch)))

/-- **The FO(TC) sentence of the evaluation problem of `Q`.** -/
noncomputable def phiQ (Q : Query) : Fm Empty := fAnd fWF (fAnd (fLen Q.sch.length) (memF Q))

theorem tupleOf_apply (S : List Attr) (vals : List Value) (hlen : vals.length = S.length)
    (a : Attr) : tupleOf S vals a =
      if h : a ∈ S then some (vals[S.idxOf a]'(by
        rw [hlen]; exact List.idxOf_lt_length_iff.mpr h)) else none := by
  induction S generalizing vals with
  | nil => simp [tupleOf]
  | cons b S ih =>
    obtain ⟨v, vals, rfl⟩ : ∃ v vals', vals = v :: vals' := by
      cases vals with
      | nil => simp at hlen
      | cons v vals' => exact ⟨v, vals', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have := ih vals hlen
    simp only [tupleOf] at this ⊢
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hab : a = b
    · subst hab; simp
    · have : (a == b) = false := by simp [hab]
      rw [this]
      simp only
      rename_i hrec
      rw [hrec]
      simp [hab, List.idxOf_cons_ne _ (Ne.symm hab)]

variable {M : Ordered.Structure wordLang} {w : List Bool} {I : Instance}
  (h : EvCtx M w cI instM (occ I))
include h

theorem theRep_toGFm : (theRep h).toGFm = gfm instM cI := rfl

theorem tup_val {j : ℕ} (hj : j < I.tuple.length) {p : Fin M.size}
    (hp : OccAt (outsW instM w) (occ I) ((graphOcc I.graph).length + j) p.val) :
    valAt instM w I p = some I.tuple[j] := by
  have hi : (graphOcc I.graph).length + j < (occ I).length := by rw [length_occ]; omega
  rw [valAt_eq hi hp]
  have := occ_tup (I := I) hj
  rw [List.getElem?_eq_getElem hi, Option.some_inj] at this
  rw [this, valOf_valOcc]

theorem rl_memF (Q : Query) (hQ : Q.WellFormed) (hG : I.graph.WellFormed)
    (hlen : I.tuple.length = Q.sch.length) (v : Empty → Fin M.size) :
    Rl M (memF Q) v ↔ tupleOf Q.sch I.tuple ∈ Q.eval I.graph := by
  unfold memF
  rw [rl_exFin]
  simp only [rl_and, rl_bigAnd, List.mem_range, rl_relabel]
  have key : ∀ u : Fin (Q.sch.length + 1) → Fin M.size,
      (∀ j < Q.sch.length, Rl M (fTupJ j (Sum.inr ⟨min j Q.sch.length, by omega⟩ :
        Empty ⊕ Fin (Q.sch.length + 1))) (Sum.elim v u)) →
      tv (theRep h) (Sum.elim v u ∘ attrIdx Q.sch) Q.sch = tupleOf Q.sch I.tuple := by
    intro u hu
    funext a
    rw [tupleOf_apply _ _ hlen]
    simp only [tv]
    split
    · rename_i ha
      have hlt : Q.sch.idxOf a < Q.sch.length := List.idxOf_lt_length_iff.mpr ha
      have := (rl_tupJ h _ _ _).mp (hu _ hlt)
      simp only [Sum.elim_inr] at this
      simp only [Function.comp_apply, attrIdx, Sum.elim_inr]
      exact tup_val h (by omega) this.2
    · rfl
  constructor
  · rintro ⟨u, hu, hq⟩
    have := (rl_trQ (R := theRep h) hG Q hQ _).mp (by rw [theRep_toGFm]; exact hq)
    rwa [key u hu] at this
  · intro hmem
    have hpos : ∀ j, ∃ p : Fin M.size, j < I.tuple.length →
        OccAt (outsW instM w) (occ I) ((graphOcc I.graph).length + j) p.val := by
      intro j
      by_cases hj : j < I.tuple.length
      · obtain ⟨p, hp⟩ := occ_pos (m := instM) h (show (graphOcc I.graph).length + j <
          (occ I).length by rw [length_occ]; omega)
        exact ⟨p, fun _ => hp⟩
      · exact ⟨⟨0, by have := M.size_ge_two; omega⟩, fun h' => absurd h' hj⟩
    choose f hf using hpos
    have hu : ∀ j < Q.sch.length, Rl M (fTupJ j (Sum.inr ⟨min j Q.sch.length, by omega⟩ :
        Empty ⊕ Fin (Q.sch.length + 1))) (Sum.elim v (fun j => f j.val)) := by
      intro j hj
      rw [rl_tupJ h]
      simp only [Sum.elim_inr, Nat.min_eq_left hj.le]
      exact ⟨by omega, hf j (by omega)⟩
    refine ⟨fun j => f j.val, hu, ?_⟩
    rw [← theRep_toGFm h]
    exact (rl_trQ (R := theRep h) hG Q hQ _).mpr (by rw [key _ hu]; exact hmem)

theorem rl_phiQ (Q : Query) (hQ : Q.WellFormed) (v : Empty → Fin M.size) :
    Rl M (phiQ Q) v ↔ IsYes ⟨Q, hQ⟩ I := by
  unfold phiQ IsYes
  simp only [rl_and, rl_fWF h, rl_len h]
  constructor
  · rintro ⟨hG, hlen, hm⟩
    exact ⟨hG, hlen, (rl_memF h Q hQ hG hlen v).mp hm⟩
  · rintro ⟨hG, hlen, hm⟩
    exact ⟨hG, hlen, (rl_memF h Q hQ hG hlen v).mpr hm⟩

end Sentence

section Assembly

open Cslib.Logic.FO.Ordered

theorem cI_two : 2 ≤ cI := by
  have : 0 < Fintype.card IS := Fintype.card_pos_iff.mpr ⟨instM.init⟩
  unfold cI; omega

theorem wordStruct_two (I : Instance) : 2 ≤ (wordStruct cI (Spec.enc I)).1 := by
  have := cI_two; simp only [wordStruct]; omega

theorem bitB_decoded (w : List Bool) (hn : 2 ≤ (wordStruct cI w).1)
    (x : Fin (decoded wordVocab (wordStruct cI w) hn).size) (hx : x.val < w.length) :
    bitB (decoded wordVocab (wordStruct cI w) hn) x = w[x.val] := by
  have key : bitOf (decoded wordVocab (wordStruct cI w) hn) x ↔
      ((wordVocab.table (wordStruct cI w) ⟨1, WRel.bit⟩).getD
        (tupleIndex ![x]) false = true) := Vocabulary.relMap_decode (L := wordLang) wordVocab _
          WRel.bit ![x]
  have ht : wordVocab.table (wordStruct cI w) ⟨1, WRel.bit⟩ = w ++ List.replicate cI false := rfl
  have hi : tupleIndex ![x] = x.val := by simp [tupleIndex_apply]
  rw [ht, hi, List.getD_append _ _ _ _ hx, List.getD_eq_getElem _ _ hx] at key
  classical
  unfold bitB
  cases hw : w[x.val]
  · rw [hw] at key; exact decide_eq_false (fun hb => by simpa using key.mp hb)
  · rw [hw] at key; exact decide_eq_true (key.mpr rfl)

theorem evCtx_decoded (I : Instance) :
    EvCtx (decoded wordVocab (wordStruct cI (Spec.enc I)) (wordStruct_two I)) (Spec.enc I) cI
      instM (occ I) where
  word := {
    size_eq := rfl
    c_pos := by have := cI_two; omega
    bits := fun x hx => bitB_decoded _ _ x hx
    card_le := by
      show Fintype.card IS ≤ (Spec.enc I).length + cI
      unfold cI; omega }
  events := instM_outs I
  faithful := instM_faithful

/-- The ordered query defined by the sentence of `Q`. -/
def queryK (Q : Query) : Ordered.Query wordLang := {M | Rl M (phiQ Q) Empty.elim}

theorem mem_encodedLanguage_iff (q : Param) (I : Instance) :
    wordStruct cI (Spec.enc I) ∈ (queryK q.query).encodedLanguage wordVocab ↔ IsYes q I := by
  have hwf : wordVocab.WellFormed (wordStruct cI (Spec.enc I)) := by
    refine ⟨rfl, fun i => ?_⟩
    have hi : i.val = 0 := by have := i.isLt; change i.val < 1 at this; omega
    show ((wordStruct cI (Spec.enc I)).2.getD i.val []).length = _ ^ 1
    rw [hi]
    show (Spec.enc I ++ List.replicate cI false).length = ((Spec.enc I).length + cI) ^ 1
    simp
  simp only [Ordered.Query.encodedLanguage, Set.mem_setOf_eq]
  constructor
  · rintro ⟨-, hn, hK⟩
    have := (rl_phiQ (evCtx_decoded I) q.query q.wellFormed Empty.elim).mp hK
    exact this
  · intro hY
    exact ⟨hwf, wordStruct_two I, (rl_phiQ (evCtx_decoded I) q.query q.wellFormed Empty.elim).mpr
      hY⟩

theorem enc_ne_nil (I : Instance) : Spec.enc I ≠ [] := by
  intro h
  have : (Spec.enc I).length = 0 := by rw [h]; rfl
  rw [Spec.length_enc] at this
  omega

/-- **Membership**: the evaluation problem of every fixed query is in `NL`. -/
theorem isYes_mem_NL (q : Param) : {i | IsYes q i} ∈ Cslib.Complexity.NL Spec.enc := by
  have hK : (queryK q.query).encodedLanguage wordVocab ∈ Cslib.Complexity.NL encStructure :=
    TCDefinable.encodedLanguage_mem_NL ⟨phiQ q.query, fun M => Iff.rfl⟩ wordVocab
  refine Cslib.Complexity.LogSpaceReducible.mem_NL ⟨fun I => wordStruct cI (Spec.enc I),
    computableInLogSpace_wordStruct cI Spec.enc enc_ne_nil, fun I => ?_⟩ hK
  exact (mem_encodedLanguage_iff q I).symm

end Assembly

end Proof
