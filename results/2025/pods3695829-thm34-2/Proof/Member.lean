import Proof.NonDer
import DescriptiveComplexity.ImmermanSzelepcsenyi

/-!
# Membership in NL (upper bound of Theorem 3.4, item 2)

By `WhyMin.holds_iff`, a well-formed structure is a yes-instance iff
`D' ⊆ D`, `R(t̄)` is derivable from `D'`, and for no `β ∈ D'` it is derivable from `D' \ {β}`.
The last condition, and the complement of the second, are SO-Krom definable
(`WhyMin.program_iff`); the second itself is then SO-Krom definable by Immerman–Szelepcsényi
(`DescriptiveComplexity.sigmaSOKromDefinable_compl_iff`).
-/

open Problem Spec Spec.Gen FirstOrder Language Structure DescriptiveComplexity

namespace WhyMin

variable (q : Param)

/-- The formula `cand P (x̄)`. -/
noncomputable def candF {γ : Type} (P : EdbT q) (g : Fin P.1.arity → γ) :
    ((L q).sum Language.order).Formula γ :=
  Relations.formula (Sum.inl (Rel.cand P.1 (mem_edbFinset.mp P.2)) :
    ((L q).sum Language.order).Relations P.1.arity) fun i => Term.var (g i)

/-- The formula `db P (x̄)`. -/
noncomputable def dbF {γ : Type} (P : EdbT q) (g : Fin P.1.arity → γ) :
    ((L q).sum Language.order).Formula γ :=
  Relations.formula (Sum.inl (Rel.db P.1 (mem_edbFinset.mp P.2)) :
    ((L q).sum Language.order).Relations P.1.arity) fun i => Term.var (g i)

variable {q}
variable {A : Type} [(L q).Structure A] [LinearOrder A]

theorem realize_candF {γ : Type} (P : EdbT q) (g : Fin P.1.arity → γ) (v : γ → A) :
    (candF q P g).Realize v ↔ RelMap (L := L q) (Rel.cand P.1 (mem_edbFinset.mp P.2)) (v ∘ g) := by
  unfold candF
  have := Formula.realize_rel (L := (L q).sum Language.order) (M := A) (v := v)
    (R := (Sum.inl (Rel.cand P.1 (mem_edbFinset.mp P.2)) :
      ((L q).sum Language.order).Relations P.1.arity)) (ts := fun i => Term.var (g i))
  rw [this]
  rfl

theorem realize_dbF {γ : Type} (P : EdbT q) (g : Fin P.1.arity → γ) (v : γ → A) :
    (dbF q P g).Realize v ↔ RelMap (L := L q) (Rel.db P.1 (mem_edbFinset.mp P.2)) (v ∘ g) := by
  unfold dbF
  have := Formula.realize_rel (L := (L q).sum Language.order) (M := A) (v := v)
    (R := (Sum.inl (Rel.db P.1 (mem_edbFinset.mp P.2)) :
      ((L q).sum Language.order).Relations P.1.arity)) (ts := fun i => Term.var (g i))
  rw [this]
  rfl

omit [LinearOrder A] in
theorem mem_atomsOf {r : (P : Pred) → P ∈ edb q.program → Rel q P.arity} {P : Pred}
    (hP : P ∈ edb q.program) (y : Fin P.arity → A) :
    (⟨P, List.ofFn y⟩ : Atom A) ∈ atomsOf (q := q) A r ↔ RelMap (L := L q) (r P hP) y := by
  constructor
  · rintro ⟨P', hP', x, hx, he⟩
    simp only [Atom.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have := List.ofFn_injective he
    subst this
    exact hx
  · intro h
    exact ⟨P, hP, y, h, rfl⟩

omit [LinearOrder A] in
theorem mem_atomsOf_iff {r : (P : Pred) → P ∈ edb q.program → Rel q P.arity} {f : Atom A} :
    f ∈ atomsOf (q := q) A r ↔ ∃ (P : EdbT q) (y : Fin P.1.arity → A),
      f = ⟨P.1, List.ofFn y⟩ ∧ RelMap (L := L q) (r P.1 (mem_edbFinset.mp P.2)) y := by
  constructor
  · rintro ⟨P, hP, x, hx, rfl⟩
    exact ⟨⟨P, mem_edbFinset.mpr hP⟩, x, rfl, hx⟩
  · rintro ⟨⟨P, hP⟩, y, rfl, h⟩
    exact ⟨P, _, y, h, rfl⟩

/-! ### No fact removed -/

variable (q) in
/-- The parameters for derivability from `D'`. -/
@[reducible] noncomputable def psU : PSpec q where
  J := Unit
  a _ := 0
  γ _ := ⊤
  μ _ P := candF q P Sum.inl

theorem sset_psU (z : Fin 0 → A) : Sset (psU q) () z = candOf (q := q) A := by
  ext f
  simp only [Sset, candOf, mem_atomsOf_iff]
  refine exists_congr fun P => exists_congr fun y => and_congr Iff.rfl ?_
  change (candF q P Sum.inl).Realize _ ↔ _
  rw [realize_candF]
  rfl

variable (q) in
/-- Non-derivability of the answer from `D'`, as a decision problem. -/
def nonDerU : DecisionProblem (L q) where
  Holds A _ := ∀ x : Fin q.answer.arity → A, (∀ i, TupAt i (x i)) →
    ¬ Der q.program (candOf (q := q) A) ⟨q.answer, List.ofFn x⟩
  iso_invariant := by
    have key : ∀ {A B : Type} [(L q).Structure A] [(L q).Structure B], (A ≃[L q] B) →
        (∀ x : Fin q.answer.arity → A, (∀ i, TupAt i (x i)) →
          ¬ Der q.program (candOf (q := q) A) ⟨q.answer, List.ofFn x⟩) →
        (∀ x : Fin q.answer.arity → B, (∀ i, TupAt i (x i)) →
          ¬ Der q.program (candOf (q := q) B) ⟨q.answer, List.ofFn x⟩) := by
      intro A B _ _ e h x hx hd
      refine h (e.symm ∘ x) (fun i => ?_) ?_
      · have := (tupAt_equiv e i (e.symm (x i))).mp
        simp only [Function.comp_apply]
        apply this
        simpa using hx i
      · have := hd.rename e.symm
        have h2 : candOf (q := q) A = renameAtom e.symm '' candOf (q := q) B :=
          atomsOf_equiv' e.symm Rel.cand
        rw [← h2] at this
        simpa [renameAtom, List.map_ofFn] using this
    intro A B _ _ e
    exact ⟨key e, key e.symm⟩

theorem nonDerU_sigmaSOKrom : SigmaSOKromDefinable (nonDerU q) := by
  refine ⟨block (psU q), kk (psU q), program (psU q), fun A _ _ _ _ => ?_⟩
  rw [program_iff]
  change (∀ x : Fin q.answer.arity → A, _) ↔ _
  constructor
  · intro h j z x _ hx
    rw [sset_psU]
    exact h x hx
  · intro h x hx
    have := h () (fun i => i.elim0) x (Formula.realize_top.mpr trivial) hx
    rwa [sset_psU] at this

/-- Derivability of the answer from `D'` is SO-Krom definable (Immerman–Szelepcsényi). -/
theorem kDef_der : KDef (L q) fun A _ _ => ∃ x : Fin q.answer.arity → A, (∀ i, TupAt i (x i)) ∧
    Der q.program (candOf (q := q) A) ⟨q.answer, List.ofFn x⟩ := by
  have h := (sigmaSOKromDefinable_compl_iff (nonDerU q)).mpr nonDerU_sigmaSOKrom
  refine KDef.congr (fun A _ _ _ _ => ?_) (kDef_of_sigmaSOKromDefinable h)
  change ¬ (∀ x : Fin q.answer.arity → A, _) ↔ _
  push Not
  rfl

/-! ### One fact removed -/

variable (q) in
/-- `x̄ = z̄`, for two tuples of the same length. -/
noncomputable def eqTupF {n m : ℕ} (h : n = m) : ((L q).sum Language.order).Formula (Fin n ⊕ Fin m) :=
  fInf ((List.finRange n).map fun i => Term.equal (Term.var (Sum.inl i))
    (Term.var (Sum.inr (Fin.cast h i))))

theorem realize_eqTupF {n m : ℕ} (h : n = m) (y : Fin n → A) (z : Fin m → A) :
    (eqTupF q h).Realize (Sum.elim y z) ↔ ∀ i, y i = z (Fin.cast h i) := by
  unfold eqTupF
  rw [realize_fInf]
  constructor
  · intro H i
    have := H _ (List.mem_map_of_mem (List.mem_finRange i))
    simpa using this
  · intro H φ hφ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hφ
    simpa using H i

variable (q) in
/-- The parameters for derivability from `D' \ {β}`, `β` ranging over `D'`. -/
@[reducible] noncomputable def psE : PSpec q where
  J := EdbT q
  a P := P.1.arity
  γ P := candF q P id
  μ P P' := candF q P' Sum.inl ⊓
    (if h : P'.1 = P.1 then ∼(eqTupF q (congrArg Pred.arity h)) else ⊤)

theorem sset_psE (P : EdbT q) (z : Fin P.1.arity → A) :
    Sset (psE q) P z = candOf (q := q) A \ {⟨P.1, List.ofFn z⟩} := by
  ext f
  simp only [Sset, Set.mem_diff, candOf, mem_atomsOf_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P', y, rfl, hμ⟩
    change (candF q P' Sum.inl ⊓ _).Realize _ at hμ
    rw [Formula.realize_inf, realize_candF] at hμ
    refine ⟨⟨P', y, rfl, hμ.1⟩, fun he => ?_⟩
    simp only [Atom.mk.injEq] at he
    obtain ⟨hp, hy⟩ := he
    have hμ2 := hμ.2
    rw [dif_pos hp, Formula.realize_not, realize_eqTupF] at hμ2
    obtain ⟨P', hP'⟩ := P'
    obtain ⟨P, hP⟩ := P
    simp only at hp hy hμ2
    subst hp
    exact hμ2 fun i => by
      have := congrArg (fun l => l[(i : ℕ)]?) hy
      simpa using this
  · rintro ⟨⟨P', y, rfl, hc⟩, hne⟩
    refine ⟨P', y, rfl, ?_⟩
    change (candF q P' Sum.inl ⊓ _).Realize _
    rw [Formula.realize_inf, realize_candF]
    refine ⟨hc, ?_⟩
    split
    · next hp =>
      rw [Formula.realize_not, realize_eqTupF]
      intro hyz
      apply hne
      obtain ⟨P', hP'⟩ := P'
      obtain ⟨P, hP⟩ := P
      simp only at hp hyz ⊢
      subst hp
      congr 1
      exact congrArg List.ofFn (funext hyz)
    · exact Formula.realize_top.mpr trivial

theorem kDef_nonDerE : KDef (L q) fun A _ _ => ∀ x : Fin q.answer.arity → A,
    (∀ i, TupAt i (x i)) → ∀ β ∈ candOf (q := q) A,
      ¬ Der q.program (candOf (q := q) A \ {β}) ⟨q.answer, List.ofFn x⟩ := by
  refine ⟨block (psE q), kk (psE q), program (psE q), fun A _ _ _ _ => ?_⟩
  rw [program_iff]
  constructor
  · intro h j z x hz hx
    rw [sset_psE]
    change (candF q j id).Realize z at hz
    rw [realize_candF] at hz
    exact h x hx _ ((mem_atomsOf (mem_edbFinset.mp j.2) z).mpr hz)
  · intro h x hx β hβ
    obtain ⟨P, y, rfl, hy⟩ := mem_atomsOf_iff.mp hβ
    have := h P y x (by change (candF q P id).Realize y; rw [realize_candF]; exact hy) hx
    rwa [sset_psE] at this

/-! ### `D' ⊆ D` -/

variable (q) in
/-- `D' ⊆ D`, as a sentence. -/
noncomputable def subSentence : ((L q).sum Language.order).Sentence :=
  BoundedFormula.iInf fun P : EdbT q =>
    Formula.iAlls (Fin P.1.arity) (candF q P Sum.inr ⟹ dbF q P Sum.inr)

theorem kDef_sub : KDef (L q) fun A _ _ => candOf (q := q) A ⊆ factsOf (q := q) A := by
  refine KDef.congr (fun A _ _ _ _ => ?_) (kDef_sentence (subSentence q))
  simp only [subSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iInf]
  constructor
  · intro h f hf
    obtain ⟨P, y, rfl, hy⟩ := mem_atomsOf_iff.mp hf
    have := h P
    change (Formula.iAlls _ _).Realize _ at this
    rw [Formula.realize_iAlls] at this
    have := this y
    rw [Formula.realize_imp, realize_candF, realize_dbF] at this
    exact (mem_atomsOf (mem_edbFinset.mp P.2) y).mpr (this hy)
  · intro h P
    change (Formula.iAlls _ _).Realize _
    rw [Formula.realize_iAlls]
    intro y
    rw [Formula.realize_imp, realize_candF, realize_dbF]
    intro hy
    exact (mem_atomsOf (mem_edbFinset.mp P.2) _).mp
      (h ((mem_atomsOf (mem_edbFinset.mp P.2) _).mpr hy))

/-! ### Well-formedness -/

omit [LinearOrder A] in
theorem realize_wf : A ⊨ wfSentence q ↔ (∀ a : A, ¬ IsJunk (q := q) a) ∧
    ∀ i : Fin q.answer.arity, ∃ a : A, TupAt i a ∧ ∀ b : A, TupAt i b → b = a := by
  have h1 : ∀ (a : A), (![a] : Fin 1 → A) = fun _ => a := fun a => by
    funext j; fin_cases j; rfl
  simp only [wfSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_iInf,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, Relations.boundedFormula₁,
    BoundedFormula.realize_rel, BoundedFormula.realize_bdEqual, IsJunk, TupAt, h1]
  simp [Fin.snoc]

/-! ### Assembly -/

theorem wf_problem_iff [Nonempty A] : (wellFormed q ⊓ problem q) A ↔
    ((A ⊨ wfSentence q ∧ candOf (q := q) A ⊆ factsOf (q := q) A) ∧
      ∃ x : Fin q.answer.arity → A, (∀ i, TupAt i (x i)) ∧
        Der q.program (candOf (q := q) A) ⟨q.answer, List.ofFn x⟩) ∧
      ∀ x : Fin q.answer.arity → A, (∀ i, TupAt i (x i)) → ∀ β ∈ candOf (q := q) A,
        ¬ Der q.program (candOf (q := q) A \ {β}) ⟨q.answer, List.ofFn x⟩ := by
  change A ⊨ wfSentence q ∧ Holds q A ↔ _
  rw [holds_iff]
  constructor
  · rintro ⟨hwf, x, hx, hsub, hder, hmin⟩
    refine ⟨⟨⟨hwf, hsub⟩, x, hx, hder⟩, fun x' hx' => ?_⟩
    have : x' = x := by
      funext i
      obtain ⟨a, -, ha⟩ := (realize_wf.mp hwf).2 i
      rw [ha _ (hx' i), ha _ (hx i)]
    rw [this]
    exact hmin
  · rintro ⟨⟨⟨hwf, hsub⟩, x, hx, hder⟩, hmin⟩
    exact ⟨hwf, x, hx, hsub, hder, hmin x hx⟩

/-- **Upper bound**: `WhyMinimal_PT[Q]` is in NL for every linear Datalog query `Q`. -/
theorem mem_NL : (wellFormed q ⊓ problem q) ∈ NL := by
  have h := (((kDef_sentence' (wfSentence q)).and kDef_sub).and kDef_der).and kDef_nonDerE
  exact KDef.congr (fun A _ _ _ _ => wf_problem_iff.symm) h

end WhyMin
