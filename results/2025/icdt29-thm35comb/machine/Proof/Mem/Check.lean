import Proof.Mem.Reach
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# Deciding well-formedness and linearity
-/

open Turing.MultiTapeTM Problem ProofBasic

namespace Mem

/-- A relation atom has a declared arity. -/
def atomArOk (P : Program) (a : Atom) : Bool :=
  (atomView a).elim (fun _ => true) (fun p => decide ((p.1, p.2.length) ∈ P.relations))

/-- A rule is well formed. -/
def ruleWF (P : Program) (r : Rule) : Bool :=
  decide ((r.headRel, r.headArgs.length) ∈ P.relations) && !r.body.isEmpty &&
    r.headArgs.all (fun x => decide (x ∈ r.bodyVars)) && r.body.all (atomArOk P)

/-- Decide `Program.WellFormedBoolean`. -/
def wfCheck (P : Program) : Bool :=
  decide (P.relations.map Prod.fst).Nodup && decide ((P.ans, 0) ∈ P.relations) &&
    P.rules.all (ruleWF P)

/-- A relation atom is mutually recursive with `H`. -/
def recB (P : Program) (H : ℕ) (a : Atom) : Bool :=
  (atomView a).elim (fun _ => false) (fun p => tReach P H p.1 && tReach P p.1 H)

/-- A rule is linear. -/
def ruleLin (P : Program) (r : Rule) : Bool :=
  (List.range r.body.length).all fun i => (List.range r.body.length).all fun j =>
    !(recB P r.headRel (r.body.getD i dfltAtom) && recB P r.headRel (r.body.getD j dfltAtom)) ||
      decide (i = j)

/-- Decide `Program.Linear`. -/
def linCheck (P : Program) : Bool := P.rules.all (ruleLin P)

variable {P : Program}

theorem atomArOk_iff {r : Rule} :
    r.body.all (atomArOk P) = true ↔ ∀ R ys, Atom.rel R ys ∈ r.body → P.HasArity R ys.length := by
  rw [List.all_eq_true]
  constructor
  · intro h R ys hR
    simpa [atomArOk, atomView, Program.HasArity] using h _ hR
  · intro h a ha
    cases a with
    | eq _ _ => rfl
    | rel R ys => simpa [atomArOk, atomView, Program.HasArity] using h R ys ha

theorem ruleWF_iff {r : Rule} : ruleWF P r = true ↔ r.WellFormed P := by
  unfold ruleWF Rule.WellFormed
  rw [Bool.and_eq_true, atomArOk_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, mem_bodyVars, Program.HasArity, ne_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem wfCheck_iff : wfCheck P = true ↔ P.WellFormedBoolean := by
  unfold wfCheck Program.WellFormedBoolean
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ruleWF_iff,
    Program.HasArity, and_assoc]

theorem recB_iff {H : ℕ} {a : Atom} : recB P H a = true ↔ P.IsRecursiveAtom H a := by
  cases a with
  | eq _ _ => simp [recB, atomView, Program.IsRecursiveAtom]
  | rel R ys =>
    simp [recB, atomView, Program.IsRecursiveAtom, Program.MutuallyRecursive, tReach_iff]

theorem ruleLin_iff {r : Rule} : ruleLin P r = true ↔ P.RuleLinear r := by
  unfold ruleLin Program.RuleLinear
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq]
  constructor
  · intro h i j hi hj hri hrj
    rcases h i hi j hj with (h' | h') | h'
    · rw [List.getD_eq_getElem _ _ hi, ← Bool.not_eq_true, recB_iff] at h'; exact absurd hri h'
    · rw [List.getD_eq_getElem _ _ hj, ← Bool.not_eq_true, recB_iff] at h'; exact absurd hrj h'
    · exact h'
  · intro h i hi j hj
    by_cases hri : recB P r.headRel (r.body.getD i dfltAtom) = true
    · by_cases hrj : recB P r.headRel (r.body.getD j dfltAtom) = true
      · rw [List.getD_eq_getElem _ _ hi, recB_iff] at hri
        rw [List.getD_eq_getElem _ _ hj, recB_iff] at hrj
        exact Or.inr (h i j hi hj hri hrj)
      · exact Or.inl (Or.inr (by simpa using hrj))
    · exact Or.inl (Or.inl (by simpa using hri))

theorem linCheck_iff : linCheck P = true ↔ P.Linear := by
  unfold linCheck Program.Linear
  simp only [List.all_eq_true, ruleLin_iff]

/-! ### Certificates -/

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem polyTime_wfCheck {P : γ → Program} (hP : ComputableInPolyTime P encIn Spec.encProgram) :
    ComputableInPolyTime (fun x => wfCheck (P x)) encIn encBool := by
  have hrel := polyTime_relations hP
  unfold wfCheck
  refine bool_and' (bool_and' (decide_nodup (mapWithInput hrel ((fst _ _).comp (snd _ _))))
    (decide_mem hrel ((polyTime_ans hP).prod (const 0)))) ?_
  refine allWithInput (polyTime_rules hP) ?_
  have hr : ComputableInPolyTime (fun p : γ × Rule => p.2) (encPair encIn Spec.encRule)
      Spec.encRule := snd _ _
  have hrel' := hrel.comp (fst encIn Spec.encRule)
  unfold ruleWF
  refine bool_and' (bool_and' (bool_and' ?_ ?_) ?_) ?_
  · exact decide_mem hrel' ((polyTime_headRel hr).prod
      (unary_to_binary.comp ((length_list _).comp (polyTime_headArgs hr))))
  · exact bool_not.comp ((listIsEmpty' Spec.encAtom).comp (polyTime_body hr))
  · exact allWithInput (polyTime_headArgs hr)
      (decide_mem (polyTime_bodyVars (hr.comp (fst _ _))) (snd _ _))
  · refine allWithInput (polyTime_body hr) ?_
    unfold atomArOk
    refine polyTime_sumElim (polyTime_atomView (snd _ _)) (const true) ?_
    exact decide_mem (hrel'.comp ((fst _ _).comp (fst _ _)))
      (((fst _ _).comp (snd _ _)).prod
        (unary_to_binary.comp ((length_list _).comp ((snd _ _).comp (snd _ _)))))

theorem polyTime_recB {P : γ → Program} {H : γ → ℕ} {a : γ → Atom}
    (hP : ComputableInPolyTime P encIn Spec.encProgram) (hH : ComputableInPolyTime H encIn encNat)
    (ha : ComputableInPolyTime a encIn Spec.encAtom) :
    ComputableInPolyTime (fun x => recB (P x) (H x) (a x)) encIn encBool := by
  unfold recB
  refine polyTime_sumElim (polyTime_atomView ha) (const false) ?_
  exact bool_and' (polyTime_tReach (hP.comp (fst _ _)) (hH.comp (fst _ _))
      ((fst _ _).comp (snd _ _)))
    (polyTime_tReach (hP.comp (fst _ _)) ((fst _ _).comp (snd _ _)) (hH.comp (fst _ _)))

theorem polyTime_linCheck {P : γ → Program} (hP : ComputableInPolyTime P encIn Spec.encProgram) :
    ComputableInPolyTime (fun x => linCheck (P x)) encIn encBool := by
  unfold linCheck
  refine allWithInput (polyTime_rules hP) ?_
  unfold ruleLin
  have hr : ComputableInPolyTime (fun p : γ × Rule => p.2) (encPair encIn Spec.encRule)
      Spec.encRule := snd _ _
  refine allWithInput (range.comp ((length_list _).comp (polyTime_body hr))) ?_
  refine allWithInput (range.comp ((length_list _).comp
    (polyTime_body (hr.comp (fst _ _))))) ?_
  have hr2 := hr.comp ((fst _ _).comp (fst (encPair (encPair encIn Spec.encRule) encUnary) encUnary))
  have hP2 := hP.comp ((fst _ _).comp ((fst _ _).comp
    (fst (encPair (encPair encIn Spec.encRule) encUnary) encUnary)))
  refine bool_or' (bool_not.comp (bool_and' ?_ ?_)) (decide_eq' ((snd _ _).comp (fst _ _)) (snd _ _))
  · exact polyTime_recB hP2 (polyTime_headRel hr2)
      (listGetDWithInput (polyTime_body hr2) ((snd _ _).comp (fst _ _)) dfltAtom)
  · exact polyTime_recB hP2 (polyTime_headRel hr2)
      (listGetDWithInput (polyTime_body hr2) (snd _ _) dfltAtom)

end Mem
