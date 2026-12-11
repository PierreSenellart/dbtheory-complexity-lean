import Proof.Rank

/-!
# The program read off a well-formed structure, element by element

`progA` is the program read off the canonical presentation, written with lists of elements
(`ordList`) and the functions `theF`; its names are ranks.
-/

open FirstOrder Language Structure DescriptiveComplexity Problem

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A] [Fintype A] [Nonempty A]

/-- The variable held by a position. -/
noncomputable def varOf (p : A) : A := theF (PosVar p)

/-- A pattern symbol read off a position. -/
noncomputable def readSymA (p : A) : Sym :=
  if ordList (PosVar p) = [] then .term (cntA (UnitOf · p)) else .var (rank (varOf p))

/-- An atom read off an element. -/
noncomputable def readAtomA (a : A) : Atom :=
  if IsEqAtom a then .eq (rank (theF (EqLhs a))) ((ordList (PosOf · a)).map readSymA)
  else .rel (rank (theF (AtomSym a))) ((ordList (PosOf · a)).map fun p => rank (varOf p))

/-- A rule read off an element. -/
noncomputable def readRuleA (r : A) : Rule :=
  ⟨rank (theF (HeadSym r)), (ordList (PosOf · r)).map (fun p => rank (varOf p)),
    (ordList (InBody · r)).map readAtomA⟩

variable (A) in
/-- The program read off the structure. -/
noncomputable def progA : Program :=
  ⟨rank (theF (IsUniv (A := A))),
    (ordList (IsDecl (A := A))).map (fun d => (rank (theF (DeclSym d)), cntA (UnitOf · d))),
    rank (theF (IsAns (A := A))), (ordList (IsRule (A := A))).map readRuleA⟩

section ReadN

variable (hw : WF A)
include hw

theorem tA_one (R : fcProgramRel 1) {i : ℕ} (hi : i < nA A) :
    tA A R ![i] = decide (@RelMap Language.fcProgram A _ _ R ![elemAt i]) := by
  rw [tA, ite_eq_left (fun j => by fin_cases j; exact hi)]
  congr 2
  funext j; fin_cases j; rfl

theorem tA_two (R : fcProgramRel 2) {i j : ℕ} (hi : i < nA A) (hj : j < nA A) :
    tA A R ![i, j] = decide (@RelMap Language.fcProgram A _ _ R ![elemAt i, elemAt j]) := by
  rw [tA, ite_eq_left (fun k => by fin_cases k; exacts [hi, hj])]
  congr 2
  funext k; fin_cases k <;> rfl

theorem tA_two_rank (R : fcProgramRel 2) (a : A) {j : ℕ} (hj : j < nA A) :
    tA A R ![rank a, j] = decide (@RelMap Language.fcProgram A _ _ R ![a, elemAt j]) := by
  rw [tA_two hw R (rank_lt_card hw a) hj, elemAt_rank hw]

theorem tA_two_rank' (R : fcProgramRel 2) (a : A) {j : ℕ} (hj : j < nA A) :
    tA A R ![j, rank a] = decide (@RelMap Language.fcProgram A _ _ R ![elemAt j, a]) := by
  rw [tA_two hw R hj (rank_lt_card hw a), elemAt_rank hw]

theorem tA_one_rank (R : fcProgramRel 1) (a : A) :
    tA A R ![rank a] = decide (@RelMap Language.fcProgram A _ _ R ![a]) := by
  rw [tA_one hw R (rank_lt_card hw a), elemAt_rank hw]

theorem readVar_eq (p : A) : Spec.readVar (nA A) (tA A) (rank p) = rank (varOf p) :=
  first_eq hw _ _ fun i hi => tA_two_rank hw _ p hi

theorem readSym_eq (p : A) : Spec.readSym (nA A) (tA A) (rank p) = readSymA p := by
  rw [Spec.readSym, readSymA, els_eq hw (PosVar p) _ fun i hi => tA_two_rank hw _ p hi,
    readVar_eq hw, cnt_eq hw (UnitOf · p) _ fun i hi => tA_two_rank' hw _ p hi]
  by_cases h : ordList (PosVar p) = []
  · simp [h]
  · simp [h]

theorem readAtom_eq (a : A) : Spec.readAtom (nA A) (tA A) (rank a) = readAtomA a := by
  rw [Spec.readAtom, readAtomA, tA_one_rank hw]
  rw [els_eq hw (PosOf · a) _ fun i hi => tA_two_rank' hw _ a hi,
    first_eq hw (EqLhs a) _ fun i hi => tA_two_rank hw _ a hi,
    first_eq hw (AtomSym a) _ fun i hi => tA_two_rank hw _ a hi, List.map_map, List.map_map]
  by_cases h : IsEqAtom a
  · simp only [show decide (@RelMap Language.fcProgram A _ _ fcpEqAtom ![a]) = true from
      decide_eq_true h, if_true, if_pos h]
    congr 1
    exact List.map_congr_left fun p _ => readSym_eq hw p
  · simp only [show decide (@RelMap Language.fcProgram A _ _ fcpEqAtom ![a]) = false from
      decide_eq_false h, if_neg h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact List.map_congr_left fun p _ => readVar_eq hw p

theorem readRule_eq (r : A) : Spec.readRule (nA A) (tA A) (rank r) = readRuleA r := by
  rw [Spec.readRule, readRuleA,
    els_eq hw (PosOf · r) _ fun i hi => tA_two_rank' hw _ r hi,
    els_eq hw (InBody · r) _ fun i hi => tA_two_rank' hw _ r hi,
    first_eq hw (HeadSym r) _ fun i hi => tA_two_rank hw _ r hi, List.map_map, List.map_map]
  congr 1
  · exact List.map_congr_left fun p _ => readVar_eq hw p
  · exact List.map_congr_left fun a _ => readAtom_eq hw a

theorem readN_eq : Spec.readN (nA A) (tA A) = progA A := by
  rw [Spec.readN, progA,
    first_eq hw IsUniv _ fun i hi => tA_one hw _ hi,
    first_eq hw IsAns _ fun i hi => tA_one hw _ hi,
    els_eq hw IsDecl _ fun i hi => tA_one hw _ hi,
    els_eq hw IsRule _ fun i hi => tA_one hw _ hi, List.map_map, List.map_map]
  congr 1
  · refine List.map_congr_left fun d _ => ?_
    simp only [Function.comp_apply]
    rw [first_eq hw (DeclSym d) _ fun i hi => tA_two_rank hw _ d hi,
      cnt_eq hw (UnitOf · d) _ fun i hi => tA_two_rank' hw _ d hi]
  · exact List.map_congr_left fun r _ => readRule_eq hw r

end ReadN

end FCProof
