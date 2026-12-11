import Proof.UpperBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Intermediate problems: answers, fitting, containment, cores, well-formedness
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Upper

open Problem Turing.MultiTapeTM Cslib.Complexity

attribute [fun_prop] Spec.encInstance_mk_polyTime Spec.encCQ_mk_polyTime
  Spec.encExample_mk_polyTime Spec.encCQ_answer_polyTime Spec.encCQ_body_polyTime
  Spec.encExample_facts_polyTime Spec.encExample_tuple_polyTime
  Spec.encInstance_query_polyTime Spec.encInstance_pos_polyTime Spec.encInstance_neg_polyTime
  Spec.encInstance_candidate_polyTime

/-! ## Answers -/

abbrev AnsIn := CQ × DataExample

abbrev encAnsIn : AnsIn ↪ List Bool := encPair Spec.encCQ Spec.encExample

def AnsSet : Set AnsIn := {y | Answers y.1 y.2.facts.toFinset y.2.tuple}

theorem ansSet_mem : AnsSet ∈ SigmaP 1 encAnsIn :=
  SigmaP_preimage (fun y : AnsIn => ((y.1.body, y.1.answer, y.2.facts, y.2.tuple) : HomIn))
    (by fun_prop) homSet_mem fun y => by
      simp only [AnsSet, HomSet, Set.mem_setOf_eq, answers_iff_isHom, canonicalFacts]

/-! ## Fitting -/

abbrev FitIn := CQ × List DataExample

abbrev encFitIn : FitIn ↪ List Bool := encPair Spec.encCQ (encList Spec.encExample)

def FitsPos : Set FitIn := {y | ∀ e ∈ y.2, Answers y.1 e.facts.toFinset e.tuple}

def FitsNeg : Set FitIn := {y | ∀ e ∈ y.2, ¬ Answers y.1 e.facts.toFinset e.tuple}

theorem forall_mem_iff_getD {γ : Type} (l : List γ) (d : γ) (P : γ → Prop) :
    (∀ e ∈ l, P e) ↔ ∀ i < l.length, P (l.getD i d) := by
  constructor
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := h i hi
    rwa [List.getD_eq_getElem _ _ hi] at this

theorem fitsPos_mem : FitsPos ∈ SigmaP 1 encFitIn := by
  have hB : {z : FitIn × ℕ | (z.1.1, z.1.2.getD z.2 ⟨[], []⟩) ∈ AnsSet} ∈
      SigmaP 1 (encPair encFitIn encUnary) :=
    SigmaP_preimage (fun z : FitIn × ℕ => ((z.1.1, z.1.2.getD z.2 ⟨[], []⟩) : AnsIn))
      (by fun_prop) ansSet_mem fun _ => Iff.rfl
  have := mem_SigmaP_of_forall_lt (N := fun y : FitIn => y.2.length) (by fun_prop) hB
  convert this using 1
  ext y
  exact forall_mem_iff_getD y.2 ⟨[], []⟩ _

theorem fitsNeg_mem : FitsNeg ∈ PiP 1 encFitIn := by
  have hB : {z : FitIn × ℕ | (z.1.1, z.1.2.getD z.2 ⟨[], []⟩) ∉ AnsSet} ∈
      PiP 1 (encPair encFitIn encUnary) :=
    PiP_preimage (fun z : FitIn × ℕ => ((z.1.1, z.1.2.getD z.2 ⟨[], []⟩) : AnsIn))
      (by fun_prop) (compl_mem_PiP_of_mem_SigmaP ansSet_mem) fun _ => Iff.rfl
  have := mem_PiP_of_forall_lt (N := fun y : FitIn => y.2.length) (by fun_prop) hB
  convert this using 1
  ext y
  exact forall_mem_iff_getD y.2 ⟨[], []⟩ _

/-! ## Containment -/

abbrev CQ2 := CQ × CQ

abbrev encCQ2 : CQ2 ↪ List Bool := encPair Spec.encCQ Spec.encCQ

def ContSet : Set CQ2 := {y | Contained y.1 y.2}

theorem contSet_mem : ContSet ∈ SigmaP 1 encCQ2 :=
  SigmaP_preimage (fun y : CQ2 => ((y.2.body, y.2.answer, y.1.body, y.1.answer) : HomIn))
    (by fun_prop) homSet_mem fun y => by
      simp only [ContSet, HomSet, Set.mem_setOf_eq, contained_iff, canonicalFacts]

/-! ## Cores of a CQ -/

abbrev CoreOfIn := CQ × List Atom

abbrev encCoreOfIn : CoreOfIn ↪ List Bool := encPair Spec.encCQ (encList Spec.encAtom)

def CoreOfSet : Set CoreOfIn := {y | IsCoreOf y.1 y.2.toFinset}

theorem isCoreOf_iff (q : CQ) (C : List Atom) :
    IsCoreOf q C.toFinset ↔ C.all (fun α => q.body.contains α) = true ∧
      (C, q.answer) ∈ CoreSet ∧ ((q.body, q.answer, C, q.answer) : HomIn) ∈ HomSet := by
  simp only [IsCoreOf, CoreSet, HomSet, Set.mem_setOf_eq, canonicalFacts, List.all_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨hsub, hcore, hh, -⟩
    exact ⟨fun α hα => List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hα)), hcore, hh⟩
  · rintro ⟨hsub, hcore, hh⟩
    have hsub' : C.toFinset ⊆ q.body.toFinset := fun α hα =>
      List.mem_toFinset.mpr (hsub α (List.mem_toFinset.mp hα))
    exact ⟨hsub', hcore, hh, id, IsHom.id_of_subset hsub'⟩

theorem coreOfSet_mem_SigmaP : CoreOfSet ∈ SigmaP 2 encCoreOfIn := by
  have h1 : {y : CoreOfIn | y.2.all (fun α => y.1.body.contains α) = true} ∈
      SigmaP 2 encCoreOfIn := mem_SigmaP_of_decide 2 _ (by polytime) fun _ => Iff.rfl
  have h2 : {y : CoreOfIn | (y.2, y.1.answer) ∈ CoreSet} ∈ SigmaP 2 encCoreOfIn :=
    SigmaP_of_PiP le_rfl (PiP_preimage (fun y : CoreOfIn => ((y.2, y.1.answer) : CoreIn))
      (by fun_prop) coreSet_mem fun _ => Iff.rfl)
  have h3 : {y : CoreOfIn | ((y.1.body, y.1.answer, y.2, y.1.answer) : HomIn) ∈ HomSet} ∈
      SigmaP 2 encCoreOfIn :=
    SigmaP_le (by norm_num) (SigmaP_preimage (fun y : CoreOfIn =>
      ((y.1.body, y.1.answer, y.2, y.1.answer) : HomIn)) (by fun_prop) homSet_mem fun _ => Iff.rfl)
  convert inter_mem_SigmaP h1 (inter_mem_SigmaP h2 h3) using 1
  ext y
  exact isCoreOf_iff y.1 y.2

theorem coreOfSet_mem_PiP : CoreOfSet ∈ PiP 2 encCoreOfIn := by
  have h1 : {y : CoreOfIn | y.2.all (fun α => y.1.body.contains α) = true} ∈
      PiP 2 encCoreOfIn := mem_PiP_of_decide 2 _ (by polytime) fun _ => Iff.rfl
  have h2 : {y : CoreOfIn | (y.2, y.1.answer) ∈ CoreSet} ∈ PiP 2 encCoreOfIn :=
    PiP_le (by norm_num) (PiP_preimage (fun y : CoreOfIn => ((y.2, y.1.answer) : CoreIn))
      (by fun_prop) coreSet_mem fun _ => Iff.rfl)
  have h3 : {y : CoreOfIn | ((y.1.body, y.1.answer, y.2, y.1.answer) : HomIn) ∈ HomSet} ∈
      PiP 2 encCoreOfIn :=
    PiP_of_SigmaP le_rfl (SigmaP_preimage (fun y : CoreOfIn =>
      ((y.1.body, y.1.answer, y.2, y.1.answer) : HomIn)) (by fun_prop) homSet_mem fun _ => Iff.rfl)
  convert inter_mem_PiP h1 (inter_mem_PiP h2 h3) using 1
  ext y
  exact isCoreOf_iff y.1 y.2

/-! ## Language and well-formedness -/

def annB (x : Instance) : List Atom :=
  x.query.body ++ (x.pos.map DataExample.facts).flatten ++ (x.neg.map DataExample.facts).flatten

def schemaB (x : Instance) : List (ℕ × ℕ) := (annB x).map fun α => (α.1, α.2.length)

theorem schemaB_eq (x : Instance) : schemaB x = schema x := rfl

def inLangB (x : Instance) (p : CQ) : Bool :=
  decide (p.answer.length = x.query.answer.length) &&
    (p.answer.eraseDupsBy (fun a b => decide (a = b)) == p.answer) &&
    p.answer.all (fun v => p.body.any fun α => α.2.contains v) &&
    p.body.all (fun α => (schemaB x).contains (α.1, α.2.length))

theorem eraseDupsBy_eq_self {l : List ℕ} :
    l.eraseDupsBy (fun a b => decide (a = b)) = l ↔ l.Nodup := by
  refine ⟨fun h => h ▸ List.nodup_eraseDupsBy_eq l, fun h => ?_⟩
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.nodup_cons] at h
    rw [List.eraseDupsBy_cons, List.filter_eq_self.2 (fun b hb => by
      rw [decide_eq_true_eq, decide_eq_false_iff_not]
      rintro rfl
      exact h.1 hb), ih h.2]

theorem inLangB_iff (x : Instance) (p : CQ) : inLangB x p = true ↔ InLanguage x p := by
  simp only [inLangB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, eraseDupsBy_eq_self,
    List.all_eq_true, List.any_eq_true, List.contains_iff_mem, schemaB_eq, InLanguage, IsCQ]
  tauto

/-- Two atoms with the same symbol have the same arity. -/
def pairOK (α β : Atom) : Bool := !(α.1 == β.1) || (α.2.length == β.2.length)

def wfB (x : Instance) : Bool :=
  inLangB x x.query &&
    (annB x).all (fun α => (annB x).all fun β => pairOK α β) &&
    (x.pos ++ x.neg).all (fun e => e.tuple.length == x.query.answer.length)

theorem wfB_iff (x : Instance) : wfB x = true ↔ WellFormed x := by
  simp only [wfB, pairOK, Bool.and_eq_true, inLangB_iff, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq, WellFormed]
  have : annB x = annotatedAtoms x := rfl
  rw [this]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun α hα β hβ he => (h2 α hα β hβ).resolve_left (not_not.mpr he), h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun α hα β hβ => ?_⟩, h3⟩
    by_cases he : α.1 = β.1
    · exact Or.inr (h2 α hα β hβ he)
    · exact Or.inl he

@[fun_prop] theorem inLangB_pt : ComputableInPolyTime (fun y : Instance × CQ => inLangB y.1 y.2)
    (encPair Spec.enc Spec.encCQ) encBool := by
  unfold inLangB schemaB annB Spec.enc
  polytime

@[fun_prop] theorem inLangB_comp {γ : Type} {encIn : γ ↪ List Bool} {x : γ → Instance}
    {p : γ → CQ} (hx : ComputableInPolyTime x encIn Spec.enc)
    (hp : ComputableInPolyTime p encIn Spec.encCQ) :
    ComputableInPolyTime (fun z => inLangB (x z) (p z)) encIn encBool :=
  inLangB_pt.comp (hx.prod hp)

@[fun_prop] theorem annB_pt : ComputableInPolyTime annB Spec.encInstance (encList Spec.encAtom) := by
  unfold annB
  polytime

theorem pairOK_pt : ComputableInPolyTime (fun p : Atom × Atom => pairOK p.1 p.2)
    (encPair Spec.encAtom Spec.encAtom) encBool := by
  unfold pairOK Spec.encAtom
  polytime

@[fun_prop] theorem pairOK_comp {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → Atom}
    (hf : ComputableInPolyTime f encIn Spec.encAtom) (hg : ComputableInPolyTime g encIn Spec.encAtom) :
    ComputableInPolyTime (fun x => pairOK (f x) (g x)) encIn encBool :=
  pairOK_pt.comp (hf.prod hg)

set_option maxHeartbeats 400000 in
theorem wfB_pt : ComputableInPolyTime wfB Spec.enc encBool := by
  have h1 : ComputableInPolyTime (fun x : Instance => inLangB x x.query) Spec.encInstance encBool :=
    inLangB_comp ComputableInPolyTime.id' (by fun_prop)
  have h2 : ComputableInPolyTime (fun x : Instance =>
      (annB x).all (fun α => (annB x).all fun β => pairOK α β)) Spec.encInstance encBool := by
    polytime
  have h3 : ComputableInPolyTime (fun x : Instance =>
      (x.pos ++ x.neg).all (fun e => e.tuple.length == x.query.answer.length))
      Spec.encInstance encBool := by
    polytime
  unfold wfB Spec.enc
  fun_prop

end Upper
