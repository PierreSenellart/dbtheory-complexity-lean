import Proof.MemExtract

open Turing.MultiTapeTM ComputableInPolyTime Problem

namespace ProofAux

def toL (i : Instance) : InL :=
  (i.db.sort (Spec.keyLE Spec.encFact), (i.tuple, i.bag.sort (Spec.keyLE Spec.encEntry)))

theorem toL_polyTime : ComputableInPolyTime toL Spec.enc encInL := of_eq fun _ => rfl

variable {Q : Param}

@[simp] theorem mem_toL_db {i : Instance} {f : Fact} : f ∈ (toL i).1 ↔ f ∈ i.db :=
  Finset.mem_sort _

@[simp] theorem mem_toL_bag {i : Instance} {p : Fact × ℕ} : p ∈ (toL i).2.2 ↔ p ∈ i.bag :=
  Finset.mem_sort _

@[simp] theorem toL_tuple (i : Instance) : (toL i).2.1 = i.tuple := rfl

theorem inDomB_iff {i : Instance} {c : ℕ} : inDomB (toL i).1 c = true ↔ InDom i.db c := by
  simp [inDomB, InDom, List.any_eq_true]

theorem isInt_iff {f : Fact} : isInt Q f = true ↔ IsIntensional Q.program f.pred :=
  isIntensionalB_iff

theorem mem_schPreds {p : ℕ} : p ∈ schPreds Q ↔ OccursIn Q.program p := by
  simp only [schPreds, OccursIn, List.mem_flatMap, List.mem_map]

theorem extTest_iff {f : Fact} :
    extTest Q f = true ↔ IsExtensional Q.program f.pred ∧ f.args.length = Q.ar f.pred := by
  simp only [extTest, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, extPreds,
    List.mem_filter, mem_schPreds, Bool.not_eq_true', IsExtensional]
  constructor
  · rintro ⟨p, ⟨hp, hi⟩, rfl, hl⟩
    refine ⟨⟨hp, fun h => ?_⟩, hl⟩
    rw [← isIntensionalB_iff, hi] at h; exact Bool.noConfusion h
  · rintro ⟨⟨hp, hi⟩, hl⟩
    refine ⟨f.pred, ⟨hp, ?_⟩, rfl, hl⟩
    cases h : isIntensionalB Q.program f.pred
    · rfl
    · exact absurd (isIntensionalB_iff.1 h) hi

theorem wfB_iff {i : Instance} : wfB Q (toL i) = true ↔ WellFormedInput Q i := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [mem_toL_db, mem_toL_bag, toL_tuple, inDomB_iff, extTest_iff, WellFormedInput]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, fun p hp => ⟨(h4 p hp).1, (h4 p hp).2⟩, fun α k k' hk hk' => ?_⟩
    rcases h5 _ hk _ hk' with h | h
    · exact absurd rfl h
    · exact h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun p hp => ⟨(h4 p hp).1, (h4 p hp).2⟩⟩, fun p hp q hq => ?_⟩
    by_cases h : p.1 = q.1
    · right; exact h5 p.1 p.2 q.2 hp (h ▸ hq)
    · left; exact h

theorem body_occurs {w : List Step} (hc : ChainP Q w) :
    ∀ s ∈ w, ∀ f ∈ s.2.2, LabelOccurs f (buildT Q w) := by
  induction w with
  | nil => intro s hs; simp at hs
  | cons s0 rest ih =>
    intro s hs f hf
    rcases List.mem_cons.1 hs with rfl | hs
    · have hlab := children_label s rest hc
      rw [← hlab] at hf
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hf
      exact .child _ _ c hcm (labelOccurs_self' c)
    · cases rest with
      | nil => simp at hs
      | cons u r =>
        simp only [ChainP] at hc
        have hu : u.2.1 ∈ s0.2.2.filter (isInt Q) := by rw [hc.1]; simp
        refine .child _ _ (buildT Q (u :: r)) ?_ (ih hc.2 s hs f hf)
        exact List.mem_map.2 ⟨u.2.1, (List.mem_filter.1 hu).1, by simp [(List.mem_filter.1 hu).2]⟩

theorem labelsW_occurs {w : List Step} (hc : ChainP Q w) :
    ∀ f ∈ labelsW w, LabelOccurs f (buildT Q w) := by
  intro f hf
  simp only [labelsW, List.mem_flatMap, List.mem_cons] at hf
  obtain ⟨s, hs, rfl | hf⟩ := hf
  · exact head_occurs hc s hs
  · exact body_occurs hc s hs f hf

theorem nonrec_nodup : ∀ {w : List Step}, ChainP Q w → NonRecursive (buildT Q w) →
    (w.map (·.2.1)).Nodup
  | [], _, _ => by simp
  | [s], _, _ => by simp
  | s :: u :: r, hc, hnr => by
    simp only [ChainP] at hc
    have hu : u.2.1 ∈ s.2.2.filter (isInt Q) := by rw [hc.1]; simp
    have hchild : buildT Q (u :: r) ∈ (s.2.2.map fun f => if isInt Q f then buildT Q (u :: r)
        else .node f []) :=
      List.mem_map.2 ⟨u.2.1, (List.mem_filter.1 hu).1, by simp [(List.mem_filter.1 hu).2]⟩
    cases hnr with
    | mk _ _ hno hrec =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, nonrec_nodup hc.2 (hrec _ hchild)⟩
      obtain ⟨t, ht, hte⟩ := List.mem_map.1 hmem
      exact hno _ hchild (hte ▸ head_occurs hc.2 t ht)

/-- The check on an instance and a spine. -/
def checkI (Q : Param) (p : Instance × List Step) : Bool := checkX Q (toL p.1, p.2)

theorem checkI_polyTime : ComputableInPolyTime (checkI Q) (encPair Spec.enc (encList encStep))
    encBool :=
  (checkX_polyTime Q).comp ((toL_polyTime.comp (fst _ _)).prod (snd _ _))

theorem checkI_sound {i : Instance} {w : List Step} (h : checkI Q (i, w) = true) : IsYes Q i := by
  simp only [checkI, checkX, Bool.and_eq_true] at h
  obtain ⟨hwf, hv⟩ := h
  simp only [validB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hv
  simp only [mem_toL_db, mem_toL_bag, toL_tuple, inDomB_iff] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hne, hhead⟩, hvalid⟩, hchain⟩, hdom⟩, hleaves⟩, hnd⟩, hbag1⟩, hbag2⟩ := hv
  have hch := (chainOK_iff hne).1 hchain
  refine ⟨wfB_iff.1 hwf, buildT Q w, ?_, sound_tree hne hvalid hch hdom hleaves,
    sound_nonrec hne hvalid hch hnd, ?_, ?_⟩
  · obtain ⟨s, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [label_buildT_cons]; simpa using hhead
  · intro α k hk
    rw [leaves_buildT_count α hne hvalid hch]
    exact hbag1 (α, k) hk
  · intro α hα
    rw [leaves_buildT_count α hne hvalid hch, List.count_eq_zero]
    intro hl
    obtain ⟨p, hp, rfl⟩ := hbag2 α hl
    exact hα p.2 hp

theorem checkI_complete {i : Instance} (h : IsYes Q i) :
    ∃ w : List Step, checkI Q (i, w) = true ∧
      (∀ s ∈ w, (∀ f ∈ s.2.1 :: s.2.2, InBase Q i.db f) ∧ stepValid Q s = true ∧
        s.1.length = (vars Q).length ∧ (∀ c ∈ s.1, c = 0 ∨ InDom i.db c)) ∧
      (w.map (·.2.1)).Nodup := by
  obtain ⟨hwf, T, hlab, hT, hNR, hbag1, hbag2⟩ := h
  have hD : ∀ f ∈ i.db, isInt Q f = false := fun f hf =>
    Bool.eq_false_iff.2 fun h => (hwf.1 f hf).1.2 (isInt_iff.1 h)
  have hroot : isInt Q T.label = true := by rw [hlab]; exact isInt_iff.2 Q.answer_intensional
  obtain ⟨w, hne, hb, hv, hch, hinfo⟩ := extract hD hT hroot
  subst hb
  have hnd := nonrec_nodup hch hNR
  have hInBase : ∀ f ∈ labelsW w, InBase Q i.db f := fun f hf =>
    inBase_of_labelOccurs hT f (labelsW_occurs hch f hf)
  refine ⟨w, ?_, fun s hs => ⟨fun f hf => hInBase f ?_, hv s hs, (hinfo s hs).1, (hinfo s hs).2⟩,
    hnd⟩
  swap
  · simp only [labelsW, List.mem_flatMap]; exact ⟨s, hs, hf⟩
  simp only [checkI, checkX, Bool.and_eq_true, wfB_iff.2 hwf, true_and]
  simp only [validB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  simp only [mem_toL_db, mem_toL_bag, toL_tuple, inDomB_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hne, ?_⟩, hv⟩, (chainOK_iff hne).2 hch⟩, fun f hf c hc => (hInBase f hf).2.2 c hc⟩,
    ?_⟩, hnd⟩, ?_⟩, ?_⟩
  · obtain ⟨s, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [label_buildT_cons] at hlab; simpa using hlab
  · intro f hf
    have : 0 < (buildT Q w).leaves.count f := by
      rw [leaves_buildT_count f hne hv hch]; exact List.count_pos_iff.2 hf
    exact mem_leaves_of_isProofTree hT f (List.count_pos_iff.1 this)
  · intro p hp
    rw [← leaves_buildT_count p.1 hne hv hch]
    exact hbag1 p.1 p.2 hp
  · intro f hf
    by_contra hno
    push_neg at hno
    have := hbag2 f (fun k hk => hno (f, k) hk rfl)
    rw [leaves_buildT_count f hne hv hch, List.count_eq_zero] at this
    exact this hf

end ProofAux
