import Spec
import Proof.Counterexample.Words
import DescriptiveComplexity.Problems.Even
import DescriptiveComplexity.TransitiveClosureReductionStrict
import DescriptiveComplexity.RelComposition

/-!
# `MainStatement` is false

The query `(π, G)` of `Counterexample.Query` is a value of `Problem.Param` (it is vertically
unbounded by `Counterexample.verticallyUnbounded`), but its answering problem on well-formed
structures is defined by a single first-order sentence: `G(d)` is certain at `ℓ` iff
`∃ y, R(d, y) ∈ D_ℓ` and `P() ∈ D_ℓ`. A LOGSPACE-hard first-order definable problem would make
EVEN (which is FO(DTC)-definable) FO(≤)-definable, by pulling the sentence back along the
relativized reduction; this contradicts `DescriptiveComplexity.even_not_foDefinable`.
-/

namespace Counterexample

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The counterexample, as a value of the parameter type. -/
def q : Param :=
  ⟨query, wellFormed, isLinear, isMonadic, isConnected, isIDB_goal, verticallyUnbounded⟩

theorem hR : EDBArity q 1 2 :=
  ⟨⟨⟨r1, by simp [q, query, prog], atR, by simp [r1], rfl⟩, by
    change ¬ prog.IsIDB 1; rw [isIDB_iff]; omega⟩,
   ⟨r1, by simp [q, query, prog], atR, by simp [r1], rfl, rfl⟩⟩

theorem hP : EDBArity q 2 0 :=
  ⟨⟨⟨r1, by simp [q, query, prog], atP, by simp [r1], rfl⟩, by
    change ¬ prog.IsIDB 2; rw [isIDB_iff]; omega⟩,
   ⟨r1, by simp [q, query, prog], atP, by simp [r1], rfl, rfl⟩⟩

theorem edbArity_cases {R m : ℕ} (h : EDBArity q R m) : (R = 1 ∧ m = 2) ∨ (R = 2 ∧ m = 0) := by
  obtain ⟨⟨-, hI⟩, r, hr, a, ha, hRa, hm⟩ := h
  change r ∈ prog at hr
  change ¬ prog.IsIDB R at hI
  rw [isIDB_iff] at hI
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp only [r1, r2, List.mem_cons, List.not_mem_nil,
    or_false] at ha <;> rcases ha with rfl | rfl <;> simp [atR, atP, atG] at hRa hm <;> omega

/-- The symbol `fact R 2`. -/
abbrev factR : (L q).Relations 3 := factSym q 1 2 hR
/-- The symbol `fact P 0`. -/
abbrev factP : (L q).Relations 1 := factSym q 2 0 hP

/-- The first-order sentence defining the answering problem (on well-formed structures). -/
noncomputable def psi : (L q).Sentence :=
  fo% (∀ x, ¬ (badSym q)(x)) ∧ (∃ x y, (timeSym q)(x) ∧ (timeSym q)(y) ∧ ¬ x ≐ y) ∧
    (∃ l d, (nowSym q)(l) ∧ (timeSym q)(l) ∧ (ansSym q)(d) ∧ (objSym q)(d) ∧
      (∃ x u v, (timeSym q)(x) ∧ (objSym q)(u) ∧ (objSym q)(v) ∧ (factR)(x, u, v) ∧
        (d ≐ u ∨ d ≐ v)) ∧
      (∃ y, (objSym q)(y) ∧ (factR)(l, d, y)) ∧ (factP)(l))

variable {A : Type} [(L q).Structure A]

/-- The property defined by `psi`. -/
def PsiProp (A : Type) [(L q).Structure A] : Prop :=
  (∀ x : A, ¬ IsBad q x) ∧ (∃ x y : A, IsTime q x ∧ IsTime q y ∧ x ≠ y) ∧
  ∃ l d : A, IsNow q l ∧ IsTime q l ∧ IsAns q d ∧ IsObj q d ∧
    (∃ x u v : A, IsTime q x ∧ IsObj q u ∧ IsObj q v ∧ RelMap factR ![x, u, v] ∧
      (d = u ∨ d = v)) ∧
    (∃ y, IsObj q y ∧ RelMap factR ![l, d, y]) ∧ RelMap factP ![l]

theorem realize_psi : A ⊨ psi ↔ PsiProp A := by
  simp only [psi, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_rel₁, Formula.realize_rel, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr]
  simp only [PsiProp, IsTime, IsObj, IsBad, IsNow, IsAns]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h x => h fun _ => x, fun h i => h (i 0)⟩
  · constructor
    · rintro ⟨i, h1, h2, h3⟩; exact ⟨i 0, i 1, h1, h2, h3⟩
    · rintro ⟨x, y, h1, h2, h3⟩; exact ⟨![x, y], h1, h2, h3⟩
  · constructor
    · rintro ⟨i, h1, h2, h3, h4, ⟨j, k1, k2, k3, k4, k5⟩, ⟨j', k1', k2'⟩, h5⟩
      refine ⟨i 0, i 1, h1, h2, h3, h4, ⟨j 0, j 1, j 2, k1, k2, k3, ?_, k5⟩, ⟨j' 0, k1', ?_⟩, ?_⟩
      · convert k4 using 1; funext z; fin_cases z <;> rfl
      · convert k2' using 1; funext z; fin_cases z <;> rfl
      · exact h5
    · rintro ⟨l, d, h1, h2, h3, h4, ⟨x, u, v, k1, k2, k3, k4, k5⟩, ⟨y, k1', k2'⟩, h5⟩
      refine ⟨![l, d], h1, h2, h3, h4, ⟨![x, u, v], k1, k2, k3, ?_, k5⟩, ⟨![y], k1', ?_⟩, ?_⟩
      · convert k4 using 1; funext z; fin_cases z <;> rfl
      · convert k2' using 1; funext z; fin_cases z <;> rfl
      · exact h5

/-! ## The database of a structure, for this query -/

theorem facts_R (t : ℤ) (ds : List A) : Facts q A t 1 ds ↔
    ∃ x u v : A, IsTime q x ∧ (timeIdx q x : ℤ) = t ∧ IsObj q u ∧ IsObj q v ∧ ds = [u, v] ∧
      RelMap factR ![x, u, v] := by
  constructor
  · rintro ⟨x, hx, ht, hobj, m, h, xs, rfl, hrel⟩
    obtain ⟨-, rfl⟩ : m = 2 := by
      rcases edbArity_cases h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    refine ⟨x, xs 0, xs 1, hx, ht, hobj _ (by simp [List.ofFn_succ]),
      hobj _ (by simp [List.ofFn_succ]), by simp [List.ofFn_succ], ?_⟩
    convert hrel using 1
    funext i; fin_cases i <;> rfl
  · rintro ⟨x, u, v, hx, ht, hu, hv, rfl, hrel⟩
    refine ⟨x, hx, ht, ?_, 2, hR, ![u, v], by simp [List.ofFn_succ], ?_⟩
    · intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption
    · convert hrel using 1
      funext i; fin_cases i <;> rfl

theorem facts_P (t : ℤ) (ds : List A) : Facts q A t 2 ds ↔
    ∃ x : A, IsTime q x ∧ (timeIdx q x : ℤ) = t ∧ ds = [] ∧ RelMap factP ![x] := by
  constructor
  · rintro ⟨x, hx, ht, -, m, h, xs, rfl, hrel⟩
    obtain rfl : m = 0 := by
      rcases edbArity_cases h with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    refine ⟨x, hx, ht, by simp, ?_⟩
    convert hrel using 1
    funext i; fin_cases i; rfl
  · rintro ⟨x, hx, ht, rfl, hrel⟩
    refine ⟨x, hx, ht, by simp, 0, hP, ![], by simp, ?_⟩
    convert hrel using 1
    funext i; fin_cases i; rfl

theorem facts_cases {t : ℤ} {R : ℕ} {ds : List A} (h : Facts q A t R ds) : R = 1 ∨ R = 2 := by
  obtain ⟨-, -, -, -, m, hm, -⟩ := h
  rcases edbArity_cases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem inDom_iff (d : A) : InDom (Facts q A) d ↔
    ∃ x u v : A, IsTime q x ∧ IsObj q u ∧ IsObj q v ∧ RelMap factR ![x, u, v] ∧
      (d = u ∨ d = v) := by
  constructor
  · rintro ⟨t, R, ds, hF, hd⟩
    rcases facts_cases hF with rfl | rfl
    · obtain ⟨x, u, v, hx, -, hu, hv, rfl, hrel⟩ := (facts_R t ds).1 hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      exact ⟨x, u, v, hx, hu, hv, hrel, hd⟩
    · obtain ⟨x, -, -, rfl, -⟩ := (facts_P t ds).1 hF
      simp at hd
  · rintro ⟨x, u, v, hx, hu, hv, hrel, hd⟩
    refine ⟨timeIdx q x, 1, [u, v], (facts_R _ _).2 ⟨x, u, v, hx, rfl, hu, hv, rfl, hrel⟩, ?_⟩
    rcases hd with rfl | rfl <;> simp

/-- In a finite well-formed structure, the index of a time point determines it. -/
theorem timeIdx_inj [Finite A] (hW : WF q A) {x y : A} (hx : IsTime q x) (hy : IsTime q y)
    (h : timeIdx q x = timeIdx q y) : x = y := by
  obtain ⟨-, hbt, hirr, htr, htot, -⟩ := hW
  have key : ∀ x y : A, IsBefore q x y → timeIdx q x < timeIdx q y := by
    intro x y hxy
    unfold timeIdx
    change Set.ncard {u | IsTime q u ∧ IsBefore q u x} < Set.ncard {u | IsTime q u ∧ IsBefore q u y}
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun u hu => ⟨hu.1, htr _ _ _ hu.2 hxy⟩, fun hsub => ?_⟩
    have hxt : IsTime q x := (hbt x y hxy).1
    exact hirr x (hsub ⟨hxt, hxy⟩).2
  rcases htot x y hx hy with h' | h' | h'
  · exact h'
  · exact absurd h (Nat.ne_of_lt (key _ _ h'))
  · exact absurd h (Nat.ne_of_gt (key _ _ h'))

theorem holds_iff [Finite A] (hW : WF q A) : Spec.Holds q A ↔ PsiProp A := by
  unfold Spec.Holds PsiProp
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine exists_congr fun l => exists_congr fun d => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, hdom, hca⟩
    refine ⟨h1, h2, h3, h4, (inDom_iff d).1 hdom, ?_⟩
    obtain ⟨⟨y, hy⟩, hp⟩ := (certainAnswer_iff (Facts q A) _ d).1 hca
    obtain ⟨x, u, v, hx, ht, hu, hv, huv, hrel⟩ := (facts_R _ _).1 hy
    simp only [List.cons.injEq, and_true] at huv
    obtain ⟨hdu, hyv⟩ := huv
    rw [← hdu, ← hyv] at hrel
    rw [← hyv] at hv
    rw [timeIdx_inj hW hx h2 (by exact_mod_cast ht)] at hrel
    obtain ⟨x', hx', ht', -, hrel'⟩ := (facts_P _ _).1 hp
    rw [timeIdx_inj hW hx' h2 (by exact_mod_cast ht')] at hrel'
    exact ⟨⟨y, hv, hrel⟩, hrel'⟩
  · rintro ⟨h1, h2, h3, h4, hdom, ⟨y, hy, hrel⟩, hp⟩
    refine ⟨h1, h2, h3, h4, (inDom_iff d).2 hdom, ?_⟩
    refine (certainAnswer_iff (Facts q A) _ d).2 ⟨⟨y, ?_⟩, ?_⟩
    · exact (facts_R _ _).2 ⟨l, d, y, h2, rfl, h4, hy, rfl, hrel⟩
    · exact (facts_P _ _).2 ⟨l, h2, rfl, rfl, hp⟩

/-- The answering problem for `q`, on well-formed structures, is first-order definable. -/
theorem target_fo : ∀ (A : Type) [(L q).Structure A] [Finite A],
    (Spec.wellFormed q ⊓ Spec.problem q) A ↔ A ⊨ (wfSentence q ⊓ psi) := by
  intro A _ _
  rw [DecisionProblem.min_holds]
  change A ⊨ wfSentence q ∧ Spec.Holds q A ↔ _
  rw [show (A ⊨ (wfSentence q ⊓ psi)) ↔ (A ⊨ wfSentence q ∧ A ⊨ psi) from Formula.realize_inf,
    realize_psi]
  constructor
  · rintro ⟨hw, hh⟩
    exact ⟨hw, (holds_iff ((realize_wfSentence q).1 hw)).1 hh⟩
  · rintro ⟨hw, hh⟩
    exact ⟨hw, (holds_iff ((realize_wfSentence q).1 hw)).2 hh⟩

/-! ## A LOGSPACE-hard problem is not FO-definable -/

/-- Pulling a sentence back along a relativized ordered reduction. -/
theorem foDefinable_of_rel {L₁ L₂ : FirstOrder.Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {P : DecisionProblem L₁} {Q : DecisionProblem L₂} (f : P ≤ʳᶠᵒ[≤] Q) (φ : L₂.Sentence)
    (hφ : ∀ (B : Type) [L₂.Structure B] [Finite B], Q B ↔ B ⊨ φ) : FODefinable P := by
  let := f.tagFinite
  let I := f.toRelInterpretation
  let τ : (Empty ⊕ Fin 0) → f.Tag := fun b => b.elim Empty.elim Fin.elim0
  let g : (Empty ⊕ Fin 0) × Fin f.dim → Empty := fun p => p.1.elim id Fin.elim0
  refine ⟨(I.pullRel φ τ).relabel g, fun B _ _ _ _ => ?_⟩
  have hv : ∀ b, (I.domFormula (τ b)).Realize fun j => ((default : Empty → B) ∘ g) (b, j) :=
    fun b => b.elim Empty.elim Fin.elim0
  have := I.mapRel_finite B
  rw [f.correct B, hφ]
  change _ ↔ Formula.Realize ((I.pullRel φ τ).relabel g) default
  rw [Formula.realize_relabel, RelFOInterpretation.realize_pullRel I φ τ _ hv]
  have e1 : (I.liftEnvRel τ ((default : Empty → B) ∘ g) hv ∘ Sum.inl) = default :=
    Subsingleton.elim _ _
  have e2 : (I.liftEnvRel τ ((default : Empty → B) ∘ g) hv ∘ Sum.inr) = default :=
    Subsingleton.elim _ _
  rw [e1, e2]
  rfl

/-- **`MainStatement` is false.** -/
theorem not_mainStatement : ¬ MainStatement := by
  intro h
  have hH : CofinalHard (fun {L₀ : FirstOrder.Language.{0, 0}} [L₀.IsRelational] (P : DecisionProblem L₀) =>
      DTCDefinable P) (Spec.wellFormed q ⊓ Spec.problem q) := h q
  obtain ⟨f⟩ : Nonempty (EVEN ≤ʳᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q)) :=
    (cofinalHard_iff _ _).1 hH EVEN even_dtcDefinable
  exact even_not_foDefinable (foDefinable_of_rel f _ (target_fo))

end Counterexample
