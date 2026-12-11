import Proof.Prog

/-!
# Element-level semantics of a well-formed structure

The yes-instances of `Problem.IsYes` on the program read off a well-formed structure, stated
with the elements and relations of the structure: `DerivedA` (derivations), `BoolR` (the
program is Boolean), `LinR` (it is linear).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

open FirstOrder Language Structure DescriptiveComplexity Problem

namespace FCProof

open Classical

variable {A : Type} [Language.fcProgram.Structure A]

section WFLemmas

variable (hw : WF A)
include hw

theorem sort_excl {a : A} {i j : Fin 9} (hij : i ≠ j) (hi : RelMap (Spec.sortRel i) ![a])
    (hj : RelMap (Spec.sortRel j) ![a]) : False := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact hw.sorts_uniq a i j h ⟨hi, hj⟩
  · exact hw.sorts_uniq a j i h ⟨hj, hi⟩

theorem eq_not_rel {a : A} (h : IsEqAtom a) : ¬ IsRelAtom a := fun h' =>
  sort_excl hw (i := 6) (j := 7) (by decide) h h'

theorem rule_not_eq {a : A} (h : IsRule a) : ¬ IsEqAtom a := fun h' =>
  sort_excl hw (i := 5) (j := 6) (by decide) h h'

theorem rule_not_rel {a : A} (h : IsRule a) : ¬ IsRelAtom a := fun h' =>
  sort_excl hw (i := 5) (j := 7) (by decide) h h'

theorem decl_not_pos {a : A} (h : IsDecl a) : ¬ IsPos a := fun h' =>
  sort_excl hw (i := 3) (j := 8) (by decide) h h'

theorem unit_not_pos {a : A} (h : IsUnit a) : ¬ IsPos a := fun h' =>
  sort_excl hw (i := 4) (j := 8) (by decide) h h'

theorem var_not_sym {a : A} (h : IsVar a) : ¬ IsSym a := fun h' =>
  sort_excl hw (i := 0) (j := 1) (by decide) h h'

end WFLemmas

variable [Fintype A] [Nonempty A]

section TheF

variable (hw : WF A)
include hw

theorem theF_of_fun {P : A → Prop} (h : ∃ y, P y ∧ ∀ z, P z → z = y) {x : A} (hx : P x) :
    theF P = x := by
  obtain ⟨y, hy, hu⟩ := h
  rw [theF_unique hw hy hu, hu x hx]

theorem headSym_theF {r : A} (hr : IsRule r) : HeadSym r (theF (HeadSym r)) :=
  theF_spec hw (let ⟨y, hy, _⟩ := hw.fun_headSym r hr; ⟨y, hy⟩)

theorem theF_headSym {r s : A} (h : HeadSym r s) : theF (HeadSym r) = s :=
  theF_of_fun hw (hw.fun_headSym r (hw.typ_headSym r s h).1) h

theorem atomSym_theF {a : A} (ha : IsRelAtom a) : AtomSym a (theF (AtomSym a)) :=
  theF_spec hw (let ⟨y, hy, _⟩ := hw.fun_atomSym a ha; ⟨y, hy⟩)

theorem theF_atomSym {a s : A} (h : AtomSym a s) : theF (AtomSym a) = s :=
  theF_of_fun hw (hw.fun_atomSym a (hw.typ_atomSym a s h).1) h

theorem eqLhs_theF {a : A} (ha : IsEqAtom a) : EqLhs a (theF (EqLhs a)) :=
  theF_spec hw (let ⟨y, hy, _⟩ := hw.fun_eqLhs a ha; ⟨y, hy⟩)

theorem theF_eqLhs {a s : A} (h : EqLhs a s) : theF (EqLhs a) = s :=
  theF_of_fun hw (hw.fun_eqLhs a (hw.typ_eqLhs a s h).1) h

theorem declSym_theF {d : A} (hd : IsDecl d) : DeclSym d (theF (DeclSym d)) :=
  theF_spec hw (let ⟨y, hy, _⟩ := hw.fun_declSym d hd; ⟨y, hy⟩)

theorem theF_declSym {d s : A} (h : DeclSym d s) : theF (DeclSym d) = s :=
  theF_of_fun hw (hw.fun_declSym d (hw.typ_declSym d s h).1) h

theorem theF_posVar {p v : A} (h : PosVar p v) : varOf p = v :=
  theF_of_fun hw ⟨v, h, fun z hz => hw.pos_uniq p z v hz h⟩ h

theorem posVar_varOf {p : A} (h : ∃ v, PosVar p v) : PosVar p (varOf p) :=
  theF_spec hw h

theorem theF_univ {u : A} (h : IsUniv u) : theF IsUniv = u :=
  theF_of_fun hw hw.univ_ex h

theorem theF_ans {u : A} (h : IsAns u) : theF IsAns = u :=
  theF_of_fun hw hw.ans_ex h

theorem inBody_typ {a r : A} (h : InBody a r) : IsEqAtom a ∨ IsRelAtom a :=
  (hw.typ_inBody a r h).1

end TheF

/-! ### Derivations -/

/-- The positions of a rule head or of an atom, in order. -/
noncomputable def posL (o : A) : List A := ordList (PosOf · o)

/-- The tuple of values of the positions of `o` under `θ`. -/
noncomputable def argT (θ : A → List ℕ) (o : A) : List (List ℕ) :=
  (posL o).map fun p => θ (varOf p)

/-- The image of the pattern of an atom under `θ`. -/
noncomputable def imgA (θ : A → List ℕ) (a : A) : List ℕ :=
  (posL a).flatMap fun p => if ∃ v, PosVar p v then θ (varOf p) else [cntA (UnitOf · p)]

/-- Element-level derivations: `DerivedA w s t` says that the tuple `t` is in the relation of
the symbol element `s`. -/
inductive DerivedA (w : List ℕ) : A → List (List ℕ) → Prop
  | mk (r s : A) (hr : IsRule r) (hs : HeadSym r s) (θ : A → List ℕ)
      (hu : ∀ u, IsUniv u → θ u = w) (hf : ∀ v, θ v <:+: w)
      (heq : ∀ a, InBody a r → IsEqAtom a → ∀ x, EqLhs a x → θ x = imgA θ a)
      (hrel : ∀ a, InBody a r → IsRelAtom a → ∀ s', AtomSym a s' → DerivedA w s' (argT θ a)) :
      DerivedA w s (argT θ r)

/-- Extension of a substitution on elements to names. -/
noncomputable def extθ (θ : A → List ℕ) : ℕ → List ℕ :=
  fun m => if m < nA A then θ (elemAt m) else []

section DerivedEquiv

variable (hw : WF A)
include hw

theorem mem_rules_progA {ρ : Rule} : ρ ∈ (progA A).rules ↔ ∃ r : A, IsRule r ∧ ρ = readRuleA r := by
  simp only [progA, List.mem_map, mem_ordList hw]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩⟩

theorem mem_body {r : A} {φ : Atom} :
    φ ∈ (readRuleA r).body ↔ ∃ a, InBody a r ∧ φ = readAtomA a := by
  simp only [readRuleA, List.mem_map, mem_ordList hw]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

theorem readAtomA_eq_eq {a : A} {x : ℕ} {α : List Sym} (h : readAtomA a = .eq x α) :
    IsEqAtom a ∧ x = rank (theF (EqLhs a)) ∧ α = (posL a).map readSymA := by
  unfold readAtomA at h
  split at h
  · next he =>
    simp only [Atom.eq.injEq] at h
    exact ⟨he, h.1.symm, h.2.symm⟩
  · exact absurd h (by simp)

theorem readAtomA_eq_rel {a : A} {R : ℕ} {ys : List ℕ} (h : readAtomA a = .rel R ys) :
    ¬ IsEqAtom a ∧ R = rank (theF (AtomSym a)) ∧ ys = (posL a).map fun p => rank (varOf p) := by
  unfold readAtomA at h
  split at h
  · exact absurd h (by simp)
  · next he =>
    simp only [Atom.rel.injEq] at h
    exact ⟨he, h.1.symm, h.2.symm⟩

theorem readAtomA_of_eq {a : A} (h : IsEqAtom a) :
    readAtomA a = .eq (rank (theF (EqLhs a))) ((posL a).map readSymA) := by
  rw [readAtomA, if_pos h]; rfl

theorem readAtomA_of_rel {a : A} (h : IsRelAtom a) :
    readAtomA a = .rel (rank (theF (AtomSym a))) ((posL a).map fun p => rank (varOf p)) := by
  rw [readAtomA, if_neg (fun h' => eq_not_rel hw h' h)]; rfl

theorem readSymA_eq (p : A) : readSymA p =
    if ∃ v, PosVar p v then .var (rank (varOf p)) else .term (cntA (UnitOf · p)) := by
  rw [readSymA]
  by_cases h : ∃ v, PosVar p v
  · rw [if_pos h, if_neg]
    rw [ordList_eq_nil hw]
    push Not
    exact h
  · rw [if_neg h, if_pos]
    rw [ordList_eq_nil hw]
    push Not at h
    exact h

theorem applySubst_readSym (θ : ℕ → List ℕ) (a : A) :
    applySubst θ ((posL a).map readSymA) = imgA (θ ∘ rank) a := by
  rw [applySubst, imgA, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  rw [readSymA_eq hw]
  by_cases h : ∃ v, PosVar p v <;> simp [h, applySubst]

theorem headArgs_map (θ : ℕ → List ℕ) (r : A) :
    (readRuleA r).headArgs.map θ = argT (θ ∘ rank) r := by
  simp only [readRuleA, argT, List.map_map]
  rfl

theorem extθ_rank (θ : A → List ℕ) (a : A) : extθ θ (rank a) = θ a := by
  rw [extθ, if_pos (rank_lt_card hw a), elemAt_rank hw]

theorem extθ_comp (θ : A → List ℕ) : extθ θ ∘ rank = θ :=
  funext fun a => extθ_rank hw θ a

theorem derivedA_of_derived {w : List ℕ} {R : ℕ} {ts : List (List ℕ)}
    (h : Derived (progA A) w R ts) : ∃ s : A, rank s = R ∧ DerivedA w s ts := by
  induction h with
  | rule ρ hρ θ huniv hfactor heq hrelfactor hrel ih =>
    obtain ⟨r, hr, rfl⟩ := (mem_rules_progA hw).mp hρ
    refine ⟨theF (HeadSym r), rfl, ?_⟩
    rw [headArgs_map hw]
    refine DerivedA.mk r _ hr (headSym_theF hw hr) (θ ∘ rank) ?_ (fun v => hfactor _) ?_ ?_
    · intro u hu
      simp only [Function.comp_apply]
      rw [← theF_univ hw hu]
      exact huniv
    · intro a ha he x hx
      have hm := (mem_body hw).mpr ⟨a, ha, (readAtomA_of_eq hw he).symm⟩
      have := (heq _ _ hm).1
      rw [applySubst_readSym hw, theF_eqLhs hw hx] at this
      exact this
    · intro a ha hra s' hs'
      have hm := (mem_body hw).mpr ⟨a, ha, (readAtomA_of_rel hw hra).symm⟩
      obtain ⟨s, hs, hd⟩ := ih _ _ hm
      rw [theF_atomSym hw hs'] at hs
      rw [← rank_inj hw hs]
      have : (List.map (fun p => rank (varOf p)) (posL a)).map θ = argT (θ ∘ rank) a := by
        simp only [argT, List.map_map]; rfl
      rw [← this]
      exact hd

theorem derived_of_derivedA {w : List ℕ} {s : A} {ts : List (List ℕ)}
    (h : DerivedA w s ts) : Derived (progA A) w (rank s) ts := by
  induction h with
  | mk r s hr hs θ hu hf heq hrel ih =>
    have e1 := headArgs_map hw (extθ θ) r
    rw [extθ_comp hw θ] at e1
    rw [← e1, ← theF_headSym hw hs]
    refine Derived.rule (readRuleA r) ((mem_rules_progA hw).mpr ⟨r, hr, rfl⟩) (extθ θ) ?_ ?_ ?_ ?_ ?_
    · obtain ⟨u, hu', -⟩ := hw.univ_ex
      change extθ θ (rank (theF IsUniv)) = w
      rw [extθ_rank hw θ, theF_univ hw hu']
      exact hu u hu'
    · intro x
      unfold extθ
      split
      · exact hf _
      · exact List.nil_infix
    · intro x α hm
      obtain ⟨a, ha, he⟩ := (mem_body hw).mp hm
      obtain ⟨hea, rfl, rfl⟩ := readAtomA_eq_eq hw he.symm
      rw [applySubst_readSym hw, extθ_comp hw θ, extθ_rank hw θ]
      have := heq a ha hea _ (eqLhs_theF hw hea)
      refine ⟨this, hf _, this ▸ hf _⟩
    · intro R ys hm y _
      unfold extθ
      split
      · exact hf _
      · exact List.nil_infix
    · intro R ys hm
      obtain ⟨a, ha, he⟩ := (mem_body hw).mp hm
      obtain ⟨hea, rfl, rfl⟩ := readAtomA_eq_rel hw he.symm
      have hra : IsRelAtom a := (inBody_typ hw ha).resolve_left hea
      have := ih a ha hra _ (atomSym_theF hw hra)
      have e2 : (List.map (fun p => rank (varOf p)) (posL a)).map (extθ θ) = argT θ a := by
        simp only [argT, List.map_map, Function.comp_def, extθ_rank hw θ]
      rw [e2]
      exact this

theorem accepts_progA_iff (w : List ℕ) :
    Accepts (progA A) w ↔ ∃ s : A, IsAns s ∧ DerivedA w s [] := by
  constructor
  · intro h
    obtain ⟨s, hs, hd⟩ := derivedA_of_derived hw h
    obtain ⟨a, ha, -⟩ := hw.ans_ex
    refine ⟨s, ?_, hd⟩
    have : s = theF IsAns := rank_inj hw hs
    rw [this, theF_ans hw ha]
    exact ha
  · rintro ⟨s, hs, hd⟩
    have := derived_of_derivedA hw hd
    rwa [← theF_ans hw hs] at this

end DerivedEquiv

/-! ### Boolean programs -/

variable (A) in
/-- The program read off the structure is a Boolean program over `{0, …, k-1}`. -/
def BoolR (k : ℕ) : Prop :=
  (∀ d d' s : A, IsDecl d → IsDecl d' → DeclSym d s → DeclSym d' s → d = d') ∧
  (∃ d s : A, IsDecl d ∧ IsAns s ∧ DeclSym d s ∧ ∀ e, ¬ UnitOf e d) ∧
  ∀ r : A, IsRule r →
    (∃ d s, IsDecl d ∧ DeclSym d s ∧ HeadSym r s ∧ cntA (UnitOf · d) = cntA (PosOf · r)) ∧
    (∃ a, InBody a r) ∧
    (∀ p v, PosOf p r → PosVar p v →
      ∃ a, InBody a r ∧ (EqLhs a v ∨ ∃ p', PosOf p' a ∧ PosVar p' v)) ∧
    (∀ a, InBody a r → IsEqAtom a → ∀ p, PosOf p a → (∀ v, ¬ PosVar p v) →
      cntA (UnitOf · p) < k) ∧
    (∀ a, InBody a r → IsRelAtom a →
      ∃ d s, IsDecl d ∧ DeclSym d s ∧ AtomSym a s ∧ cntA (UnitOf · d) = cntA (PosOf · a))

section BoolEquiv

variable (hw : WF A)
include hw

theorem cntA_eq_zero {P : A → Prop} : cntA P = 0 ↔ ∀ a, ¬ P a := by
  rw [cntA, List.length_eq_zero_iff, ordList_eq_nil hw]

theorem mem_relations {R c : ℕ} : (R, c) ∈ (progA A).relations ↔
    ∃ d s : A, IsDecl d ∧ DeclSym d s ∧ rank s = R ∧ cntA (UnitOf · d) = c := by
  simp only [progA, List.mem_map, mem_ordList hw, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    exact ⟨d, _, hd, declSym_theF hw hd, h1, h2⟩
  · rintro ⟨d, s, hd, hs, h1, h2⟩
    exact ⟨d, hd, by rw [theF_declSym hw hs]; exact h1, h2⟩

theorem mem_posL {p o : A} : p ∈ posL o ↔ PosOf p o := mem_ordList hw

theorem mem_patVars_readSym {a : A} {x : ℕ} :
    x ∈ patVars ((posL a).map readSymA) ↔ ∃ p, PosOf p a ∧ (∃ v, PosVar p v) ∧ x = rank (varOf p) := by
  simp only [patVars, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨sy, ⟨p, hp, rfl⟩, h⟩
    rw [readSymA_eq hw] at h
    by_cases hv : ∃ v, PosVar p v
    · rw [if_pos hv] at h
      simp only [Option.some.injEq] at h
      exact ⟨p, (mem_posL hw).mp hp, hv, h.symm⟩
    · rw [if_neg hv] at h
      exact absurd h (by simp)
  · rintro ⟨p, hp, hv, rfl⟩
    refine ⟨_, ⟨p, (mem_posL hw).mpr hp, rfl⟩, ?_⟩
    rw [readSymA_eq hw, if_pos hv]

theorem mem_vars_readAtomA {a : A} {v : A} (ha : IsEqAtom a ∨ IsRelAtom a) :
    rank v ∈ (readAtomA a).vars ↔ EqLhs a v ∨ ∃ p', PosOf p' a ∧ PosVar p' v := by
  rcases ha with he | hr
  · rw [readAtomA_of_eq hw he]
    simp only [Atom.vars, List.mem_cons]
    rw [mem_patVars_readSym hw]
    constructor
    · rintro (h | ⟨p', hp', hv, h⟩)
      · left
        rw [rank_inj hw h]
        exact eqLhs_theF hw he
      · right
        refine ⟨p', hp', ?_⟩
        rw [rank_inj hw h]
        exact posVar_varOf hw hv
    · rintro (h | ⟨p', hp', hv⟩)
      · left; rw [theF_eqLhs hw h]
      · right
        exact ⟨p', hp', ⟨v, hv⟩, by rw [theF_posVar hw hv]⟩
  · rw [readAtomA_of_rel hw hr]
    simp only [Atom.vars, List.mem_map]
    constructor
    · rintro ⟨p', hp', h⟩
      right
      have hp'' := (mem_posL hw).mp hp'
      refine ⟨p', hp'', ?_⟩
      rw [← rank_inj hw h]
      exact posVar_varOf hw (hw.pos_var p' a hp'' (Or.inr hr))
    · rintro (h | ⟨p', hp', hv⟩)
      · exact absurd (hw.typ_eqLhs a v h).1 (fun h' => eq_not_rel hw h' hr)
      · exact ⟨p', (mem_posL hw).mpr hp', by rw [theF_posVar hw hv]⟩

theorem isBoolean_progA_iff (k : ℕ) : IsBooleanProgram k (progA A) ↔ BoolR A k := by
  unfold IsBooleanProgram BoolR
  apply and_congr
  · -- nodup
    have : (progA A).relations.map Prod.fst =
        (ordList (IsDecl (A := A))).map fun d => rank (theF (DeclSym d)) := by
      simp only [progA, List.map_map]; rfl
    rw [this, List.nodup_map_iff_inj_on (nodup_ordList hw _)]
    constructor
    · intro h d d' s hd hd' hs hs'
      refine h d ((mem_ordList hw).mpr hd) d' ((mem_ordList hw).mpr hd') ?_
      rw [theF_declSym hw hs, theF_declSym hw hs']
    · intro h d hd d' hd' he
      have hd := (mem_ordList hw).mp hd
      have hd' := (mem_ordList hw).mp hd'
      refine h d d' _ hd hd' (declSym_theF hw hd) ?_
      rw [rank_inj hw he]
      exact declSym_theF hw hd'
  apply and_congr
  · rw [mem_relations hw]
    constructor
    · rintro ⟨d, s, hd, hs, h1, h2⟩
      obtain ⟨a, ha, -⟩ := hw.ans_ex
      have : s = theF IsAns := rank_inj hw h1
      refine ⟨d, s, hd, ?_, hs, (cntA_eq_zero hw).mp h2⟩
      rw [this, theF_ans hw ha]; exact ha
    · rintro ⟨d, s, hd, ha, hs, h2⟩
      exact ⟨d, s, hd, hs, by change rank s = rank (theF IsAns); rw [theF_ans hw ha],
        (cntA_eq_zero hw).mpr h2⟩
  · constructor
    · intro h r hr
      obtain ⟨h1, h2, h3, h4⟩ := h _ ((mem_rules_progA hw).mpr ⟨r, hr, rfl⟩)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨d, s, hd, hs, e1, e2⟩ := (mem_relations hw).mp h1
        refine ⟨d, s, hd, hs, ?_, ?_⟩
        · have : s = theF (HeadSym r) := rank_inj hw e1
          rw [this]; exact headSym_theF hw hr
        · rw [e2]; simp [readRuleA, cntA, posL]
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h2
        simp only [readRuleA, List.mem_map, mem_ordList hw] at ha
        obtain ⟨a, ha, -⟩ := ha
        exact ⟨a, ha⟩
      · intro p v hp hv
        have hx : rank v ∈ (readRuleA r).headArgs := by
          simp only [readRuleA, List.mem_map, mem_ordList hw]
          exact ⟨p, hp, by rw [theF_posVar hw hv]⟩
        obtain ⟨φ, hφ, hxφ⟩ := h3 _ hx
        obtain ⟨a, ha, rfl⟩ := (mem_body hw).mp hφ
        exact ⟨a, ha, (mem_vars_readAtomA hw (inBody_typ hw ha)).mp hxφ⟩
      · intro a ha he p hp hnv
        have := h4 _ ((mem_body hw).mpr ⟨a, ha, rfl⟩)
        rw [readAtomA_of_eq hw he] at this
        apply this
        simp only [List.mem_map]
        refine ⟨p, (mem_posL hw).mpr hp, ?_⟩
        rw [readSymA_eq hw, if_neg (by push Not; exact hnv)]
      · intro a ha hra
        have := h4 _ ((mem_body hw).mpr ⟨a, ha, rfl⟩)
        rw [readAtomA_of_rel hw hra] at this
        obtain ⟨d, s, hd, hs, e1, e2⟩ := (mem_relations hw).mp this
        refine ⟨d, s, hd, hs, ?_, ?_⟩
        · have : s = theF (AtomSym a) := rank_inj hw e1
          rw [this]; exact atomSym_theF hw hra
        · rw [e2]; simp [cntA, posL]
    · intro h ρ hρ
      obtain ⟨r, hr, rfl⟩ := (mem_rules_progA hw).mp hρ
      obtain ⟨⟨d, s, hd, hs, hh, hc⟩, ⟨a0, ha0⟩, h3, h4, h5⟩ := h r hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine (mem_relations hw).mpr ⟨d, s, hd, hs, ?_, ?_⟩
        · simp only [readRuleA]; rw [theF_headSym hw hh]
        · rw [hc]; simp [readRuleA, cntA, posL]
      · intro h0
        have : a0 ∈ ordList (InBody · r) := (mem_ordList hw).mpr ha0
        simp only [readRuleA, List.map_eq_nil_iff] at h0
        rw [h0] at this
        simp at this
      · intro x hx
        simp only [readRuleA, List.mem_map, mem_ordList hw] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hv := posVar_varOf hw (hw.pos_var p r hp (Or.inl hr))
        obtain ⟨a, ha, h'⟩ := h3 p _ hp hv
        exact ⟨_, (mem_body hw).mpr ⟨a, ha, rfl⟩,
          (mem_vars_readAtomA hw (inBody_typ hw ha)).mpr h'⟩
      · intro φ hφ
        obtain ⟨a, ha, rfl⟩ := (mem_body hw).mp hφ
        rcases inBody_typ hw ha with he | hra
        · rw [readAtomA_of_eq hw he]
          intro c hc
          simp only [List.mem_map] at hc
          obtain ⟨p, hp, hpc⟩ := hc
          rw [readSymA_eq hw] at hpc
          split at hpc
          · exact absurd hpc (by simp)
          · next hnv =>
            simp only [Sym.term.injEq] at hpc
            rw [← hpc]
            push Not at hnv
            exact h4 a ha he p ((mem_posL hw).mp hp) hnv
        · rw [readAtomA_of_rel hw hra]
          obtain ⟨d, s, hd, hs, has, hc⟩ := h5 a ha hra
          refine (mem_relations hw).mpr ⟨d, s, hd, hs, by rw [theF_atomSym hw has], ?_⟩
          rw [hc]; simp [cntA, posL]

end BoolEquiv

/-! ### Linear programs -/

/-- The dependency relation between symbol elements. -/
def DepA (x y : A) : Prop :=
  ∃ r a : A, IsRule r ∧ HeadSym r x ∧ InBody a r ∧ IsRelAtom a ∧ AtomSym a y

/-- Mutual recursion between symbol elements. -/
def MR (x y : A) : Prop := Relation.TransGen DepA x y ∧ Relation.TransGen DepA y x

variable (A) in
/-- The program read off the structure is linear. -/
def LinR : Prop :=
  ∀ r a b h sa sb : A, IsRule r → InBody a r → InBody b r → a ≠ b → IsRelAtom a →
    IsRelAtom b → HeadSym r h → AtomSym a sa → AtomSym b sb → ¬ (MR h sa ∧ MR h sb)

section LinEquiv

variable (hw : WF A)
include hw

theorem dependsOn_progA {R R' : ℕ} :
    DependsOn (progA A) R R' ↔ ∃ x y : A, rank x = R ∧ rank y = R' ∧ DepA x y := by
  constructor
  · rintro ⟨ρ, hρ, hR, ys, hys⟩
    obtain ⟨r, hr, rfl⟩ := (mem_rules_progA hw).mp hρ
    obtain ⟨a, ha, he⟩ := (mem_body hw).mp hys
    obtain ⟨hne, rfl, -⟩ := readAtomA_eq_rel hw he.symm
    have hra := (inBody_typ hw ha).resolve_left hne
    exact ⟨_, _, hR, rfl, r, a, hr, headSym_theF hw hr, ha, hra, atomSym_theF hw hra⟩
  · rintro ⟨x, y, rfl, rfl, r, a, hr, hx, ha, hra, hy⟩
    refine ⟨readRuleA r, (mem_rules_progA hw).mpr ⟨r, hr, rfl⟩, ?_,
      (posL a).map fun p => rank (varOf p), (mem_body hw).mpr ⟨a, ha, ?_⟩⟩
    · simp only [readRuleA]; rw [theF_headSym hw hx]
    · rw [readAtomA_of_rel hw hra, theF_atomSym hw hy]

theorem transGen_progA {x y : A} :
    Relation.TransGen (DependsOn (progA A)) (rank x) (rank y) ↔ Relation.TransGen DepA x y := by
  constructor
  · intro h
    have key : ∀ R R', Relation.TransGen (DependsOn (progA A)) R R' →
        ∀ x y : A, rank x = R → rank y = R' → Relation.TransGen DepA x y := by
      intro R R' h
      induction h with
      | single hd =>
        intro x y hx hy
        obtain ⟨x', y', h1, h2, hd⟩ := (dependsOn_progA hw).mp hd
        rw [rank_inj hw (h1.trans hx.symm), rank_inj hw (h2.trans hy.symm)] at hd
        exact .single hd
      | tail _ hd ih =>
        intro x y hx hy
        obtain ⟨m', y', h1, h2, hd⟩ := (dependsOn_progA hw).mp hd
        rw [rank_inj hw (h2.trans hy.symm)] at hd
        exact .tail (ih x m' hx h1) hd
    exact key _ _ h x y rfl rfl
  · intro h
    induction h with
    | single hd => exact .single ((dependsOn_progA hw).mpr ⟨_, _, rfl, rfl, hd⟩)
    | tail _ hd ih => exact .tail ih ((dependsOn_progA hw).mpr ⟨_, _, rfl, rfl, hd⟩)

theorem mutRec_progA {x y : A} :
    MutuallyRecursive (progA A) (rank x) (rank y) ↔ MR x y := by
  rw [MutuallyRecursive, MR, transGen_progA hw, transGen_progA hw]

theorem isMutRec_readAtomA {r a : A} (hr : IsRule r) (ha : InBody a r) :
    (readAtomA a).IsMutRecWith (progA A) (readRuleA r).headRel ↔
      IsRelAtom a ∧ MR (theF (HeadSym r)) (theF (AtomSym a)) := by
  rcases inBody_typ hw ha with he | hra
  · rw [readAtomA_of_eq hw he]
    simp only [Atom.IsMutRecWith, false_iff]
    exact fun h => eq_not_rel hw he h.1
  · rw [readAtomA_of_rel hw hra]
    simp only [Atom.IsMutRecWith, readRuleA]
    rw [mutRec_progA hw]
    exact ⟨fun h => ⟨hra, h⟩, fun h => h.2⟩

theorem isLinear_progA_iff : IsLinear (progA A) ↔ LinR A := by
  constructor
  · intro h r a b hh sa sb hr ha hb hab hra hrb hhs has hbs hm
    have hl := h _ ((mem_rules_progA hw).mpr ⟨r, hr, rfl⟩)
    have hal : a ∈ ordList (InBody · r) := (mem_ordList hw).mpr ha
    have hbl : b ∈ ordList (InBody · r) := (mem_ordList hw).mpr hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hal
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbl
    have hi' : i < (readRuleA r).body.length := by simp [readRuleA, hi]
    have hj' : j < (readRuleA r).body.length := by simp [readRuleA, hj]
    have := hl i j hi' hj'
    simp only [readRuleA, List.getElem_map] at this
    rw [← theF_headSym hw hhs, ← theF_atomSym hw has, ← theF_atomSym hw hbs] at hm
    have e := this ((isMutRec_readAtomA hw hr ha).mpr ⟨hra, hm.1⟩)
      ((isMutRec_readAtomA hw hr hb).mpr ⟨hrb, hm.2⟩)
    exact hab (by subst e; rfl)
  · intro h ρ hρ
    obtain ⟨r, hr, rfl⟩ := (mem_rules_progA hw).mp hρ
    intro i j hi hj h1 h2
    have hi' : i < (ordList (InBody · r)).length := by simpa [readRuleA] using hi
    have hj' : j < (ordList (InBody · r)).length := by simpa [readRuleA] using hj
    simp only [readRuleA, List.getElem_map] at h1 h2
    have ha := (mem_ordList hw).mp (List.getElem_mem hi')
    have hb := (mem_ordList hw).mp (List.getElem_mem hj')
    have e1 := (isMutRec_readAtomA hw hr ha).mp h1
    have e2 := (isMutRec_readAtomA hw hr hb).mp h2
    by_contra hne
    have hne' : (ordList (InBody · r))[i] ≠ (ordList (InBody · r))[j] := fun he =>
      hne ((nodup_ordList hw _).getElem_inj_iff.mp he)
    exact h r _ _ _ _ _ hr ha hb hne' e1.1 e2.1 (headSym_theF hw hr) (atomSym_theF hw e1.1)
      (atomSym_theF hw e2.1) ⟨e1.2, e2.2⟩

end LinEquiv

/-! ### The yes-instances -/

variable (A) in
/-- The element-level yes-instances. -/
def ElemYes (q : Param) : Prop :=
  BoolR A q.alphabetSize ∧ LinR A ∧ ∃ s : A, IsAns s ∧ DerivedA q.w s []

theorem problem_iff_elemYes (hw : WF A) (q : Param) : Spec.problem q A ↔ ElemYes A q := by
  rw [problem_iff hw, readN_eq hw, IsYes, isBoolean_progA_iff hw, isLinear_progA_iff hw,
    accepts_progA_iff hw, ElemYes]

end FCProof
