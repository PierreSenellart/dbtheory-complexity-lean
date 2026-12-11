import Proof.Formulas
import DescriptiveComplexity.PSpaceCompl

/-!
# Membership in PSPACE

The complement of the answering problem is SO(TC)-definable: a structure is a
no-instance when it fails a first-order condition, or when a lasso walk exists
that describes a countermodel. PSPACE is closed under complement.
-/

namespace Mem

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

instance (q : PQ) : (L q).IsRelational := fun _ => (inferInstance : IsEmpty Empty)

variable (q : PQ)

/-- The base vocabulary with the order. -/
abbrev Lo : FirstOrder.Language.{0, 0} := (L q).sum Language.order
/-- One copy of the block. -/
abbrev L1 : FirstOrder.Language.{0, 0} := (Lo q).sum (blk q).lang
/-- Two copies of the block. -/
abbrev L2 : FirstOrder.Language.{0, 0} := (L1 q).sum (blk q).lang

/-- The symbols over one copy. -/
def S1 : Syms q (L1 q) := ⟨fun R => Sum.inl (Sum.inl R), fun i => Sum.inr ((⟨i, rfl⟩ : (blk q).lang.Relations ((blk q).arity i)))⟩
/-- The symbols of the first copy over two copies. -/
def S21 : Syms q (L2 q) :=
  ⟨fun R => Sum.inl (Sum.inl (Sum.inl R)), fun i => Sum.inl (Sum.inr ((⟨i, rfl⟩ : (blk q).lang.Relations ((blk q).arity i))))⟩
/-- The symbols of the second copy over two copies. -/
def S22 : Syms q (L2 q) :=
  ⟨fun R => Sum.inl (Sum.inl (Sum.inl R)), fun i => Sum.inr ((⟨i, rfl⟩ : (blk q).lang.Relations ((blk q).arity i)))⟩

variable {q} {A : Type} [(L q).Structure A] [LinearOrder A]

theorem reads1 (ρ : Asg q A) :
    letI := (blk q).structure₁ (L := Lo q) ρ
    Reads (S1 q) A ρ :=
  letI := (blk q).structure₁ (L := Lo q) ρ
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem reads21 (ρ σ : Asg q A) :
    letI := (blk q).structure₂ (L := Lo q) ρ σ
    Reads (S21 q) A ρ :=
  letI := (blk q).structure₂ (L := Lo q) ρ σ
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem reads22 (ρ σ : Asg q A) :
    letI := (blk q).structure₂ (L := Lo q) ρ σ
    Reads (S22 q) A σ :=
  letI := (blk q).structure₂ (L := Lo q) ρ σ
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

variable (q) (A) in
/-- The first-order reasons for a no-instance. -/
def Fail : Prop :=
  ¬ WF q A ∨ IsBad q A ∨ ¬ (∃ a b : A, IsTime q a ∧ IsTime q b ∧ a ≠ b) ∨
    ¬ (∃ a : A, IsTime q a ∧ IsNow q a) ∨
    ¬ (∃ tup : Fin (goalArity q.1) → A, ∀ i, IsGoal q i (tup i) ∧ (absTDB q A).dom (tup i))

variable (q) in
/-- The well-formedness sentence over one copy of the block. -/
noncomputable def wfLift : (L1 q).Sentence :=
  (LHom.sumInl : Lo q →ᴸ L1 q).onSentence ((LHom.sumInl : L q →ᴸ Lo q).onSentence (wfSentence q))

variable (q) in
/-- The first-order reasons for a no-instance, as a sentence. -/
noncomputable def failF : (L1 q).Sentence :=
  ∼(wfLift q) ⊔ (Relations.formula ((S1 q).B (badR q)) Fin.elim0 ⊔
    (∼(Formula.iExs (Fin 2) (Relations.formula₁ ((S1 q).B (timeR q)) (Term.var (Sum.inr 0)) ⊓
      (Relations.formula₁ ((S1 q).B (timeR q)) (Term.var (Sum.inr 1)) ⊓
        ∼(Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))))) ⊔
    (∼(Formula.iExs (Fin 1) (Relations.formula₁ ((S1 q).B (timeR q)) (Term.var (Sum.inr 0)) ⊓
      Relations.formula₁ ((S1 q).B (nowR q)) (Term.var (Sum.inr 0)))) ⊔
    ∼(Formula.iExs (Fin (goalArity q.1)) (Formula.iInf fun i =>
      Relations.formula₁ ((S1 q).B (goalR q i)) (Term.var (Sum.inr i)) ⊓
        domF (S1 q) (Sum.inr i))))))

theorem realize_wfLift (ρ : Asg q A) :
    @Sentence.Realize _ A ((blk q).structure₁ (L := Lo q) ρ) (wfLift q) ↔ WF q A := by
  letI := (blk q).structure ρ
  rw [wfLift, LHom.realize_onSentence, LHom.realize_onSentence]
  exact realize_wfSentence q A

theorem realize_failF (ρ : Asg q A) :
    @Sentence.Realize _ A ((blk q).structure₁ (L := Lo q) ρ) (failF q) ↔ Fail q A := by
  letI := (blk q).structure₁ (L := Lo q) ρ
  have hr := reads1 (q := q) ρ
  rw [failF, Sentence.Realize]
  simp only [Formula.realize_sup, Formula.realize_not, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_rel₁, Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, realize_domF (S1 q) hr, hr.hB]
  rw [← Sentence.Realize, realize_wfLift]
  unfold Fail
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · simp only [Formula.realize_rel, hr.hB]
    unfold IsBad
    exact iff_of_eq (congrArg _ (funext fun i => i.elim0))
  · refine not_congr ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y 0, y 1, h1, h2, h3⟩,
      fun ⟨a, b, h1, h2, h3⟩ => ⟨![a, b], h1, h2, h3⟩⟩
  · refine not_congr ⟨fun ⟨y, h1, h2⟩ => ⟨y 0, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨![a], h1, h2⟩⟩
  · rfl

variable (q) in
/-- **The SO(TC) specification of the no-instances.** -/
noncomputable def spec : SOTCSpec (L q) where
  B := blk q
  step := stepF (S21 q) (S22 q)
  src := failF q ⊔ srcF (S1 q)
  tgt := failF q ⊔ tgtF (S1 q)

section Main

variable [Finite A]

theorem spec_step_iff (hw : WF q A) (a0 : A) (ha0t : IsTime q a0) (ha0 : IsNow q a0)
    (tup : Fin (goalArity q.1) → A) (htup : ∀ i, IsGoal q i (tup i)) (ρ σ : Asg q A) :
    (spec q).Step ρ σ ↔ Shaped ρ ∧ Shaped σ ∧
      Walk.Step (dat q A (rank q a0) ⟨sG q, tup⟩) (absSt ρ) (absSt σ) := by
  letI := (blk q).structure₂ (L := Lo q) ρ σ
  exact realize_stepF (S21 q) hw (S22 q) (reads21 ρ σ) (reads22 ρ σ) a0 ha0t ha0 tup htup (default : Empty → A)

theorem spec_src_iff (hw : WF q A) (hF : ¬ Fail q A) (ℓ : ℕ) (g : At q.1 A) (ρ : Asg q A) :
    (spec q).IsSrc ρ ↔ Shaped ρ ∧ Walk.Src (dat q A ℓ g) (absSt ρ) := by
  have h1 := realize_failF (q := q) ρ
  letI := (blk q).structure₁ (L := Lo q) ρ
  have h2 := realize_srcF (S1 q) hw (reads1 ρ) ℓ g (default : Empty → A)
  change Formula.Realize (failF q ⊔ srcF (S1 q)) default ↔ _
  refine Formula.realize_sup.trans ((or_congr Iff.rfl h2).trans ?_)
  exact ⟨fun h => h.resolve_left (fun h' => hF (h1.mp h')), Or.inr⟩

theorem spec_tgt_iff (hw : WF q A) (hF : ¬ Fail q A) (ρ : Asg q A) :
    (spec q).IsTgt ρ ↔ Shaped ρ ∧ Walk.Tgt (absSt ρ) := by
  have h1 := realize_failF (q := q) ρ
  letI := (blk q).structure₁ (L := Lo q) ρ
  have h2 := realize_tgtF (S1 q) hw (reads1 ρ) (default : Empty → A)
  change Formula.Realize (failF q ⊔ tgtF (S1 q)) default ↔ _
  refine Formula.realize_sup.trans ((or_congr Iff.rfl h2).trans ?_)
  exact ⟨fun h => h.resolve_left (fun h' => hF (h1.mp h')), Or.inr⟩

theorem spec_accepts_of_fail (hF : Fail q A) : (spec q).Accepts A := by
  let ρ : Asg q A := fun _ _ => False
  have h1 := (realize_failF (q := q) ρ).mpr hF
  refine ⟨ρ, ρ, ?_, ?_, Relation.ReflTransGen.refl⟩
  · letI := (blk q).structure₁ (L := Lo q) ρ
    change Formula.Realize (failF q ⊔ srcF (S1 q)) default
    exact Formula.realize_sup.mpr (Or.inl h1)
  · letI := (blk q).structure₁ (L := Lo q) ρ
    change Formula.Realize (failF q ⊔ tgtF (S1 q)) default
    exact Formula.realize_sup.mpr (Or.inl h1)

/-- **The walk over assignments is the abstract walk.** -/
theorem spec_accepts_iff (hw : WF q A) (hF : ¬ Fail q A) (a0 : A) (ha0t : IsTime q a0)
    (ha0 : IsNow q a0) (tup : Fin (goalArity q.1) → A) (htup : ∀ i, IsGoal q i (tup i)) :
    (spec q).Accepts A ↔ ∃ s s', Walk.Src (dat q A (rank q a0) ⟨sG q, tup⟩) s ∧ Walk.Tgt s' ∧
      Relation.ReflTransGen (Walk.Step (dat q A (rank q a0) ⟨sG q, tup⟩)) s s' := by
  set d := dat q A (rank q a0) ⟨sG q, tup⟩ with hd
  have hstep := spec_step_iff hw a0 ha0t ha0 tup htup
  constructor
  · rintro ⟨ρ, σ, hsrc, htgt, hreach⟩
    refine ⟨absSt ρ, absSt σ, ((spec_src_iff hw hF _ _ ρ).mp hsrc).2,
      ((spec_tgt_iff hw hF σ).mp htgt).2, ?_⟩
    exact Relation.ReflTransGen.lift absSt (fun a b h => ((hstep a b).mp h).2.2) _ _ hreach
  · rintro ⟨s, s', hsrc, htgt, hreach⟩
    have hn : 0 < nT q A := by have := rank_lt_nT hw ha0t; omega
    let Valid : Walk.St (At q.1 A) (Wd q) → Prop := fun t => ∀ i, t.cur = some i → i < nT q A
    have hval : ∀ t t', Walk.Step d t t' → Valid t' := by
      intro t t' h i hi
      rcases h.2.2.2.2 with ⟨-, h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, j, -, ⟨-, hj, h⟩ | ⟨-, -, h⟩⟩ |
        ⟨-, h, -⟩ | ⟨-, -, h, -⟩
      · rw [h] at hi; cases hi
      · rw [h] at hi; cases hi
      · rw [h] at hi; cases hi; exact hn
      · rw [h] at hi; cases hi; exact hj
      · rw [h] at hi; cases hi
      · rw [h] at hi; cases hi
      · rw [h] at hi; cases hi
    have hvs : Valid s := fun i hi => by rw [hsrc.2.2.2.1] at hi; cases hi
    have key : ∀ t, Relation.ReflTransGen (Walk.Step d) s t →
        Relation.ReflTransGen (spec q).Step (conc s) (conc t) ∧ Valid t := by
      intro t ht
      induction ht with
      | refl => exact ⟨Relation.ReflTransGen.refl, hvs⟩
      | @tail t₁ t₂ _ h12 ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have hv2 := hval _ _ h12
        refine ⟨ih1.tail ((hstep _ _).mpr ⟨shaped_conc hw _, shaped_conc hw _, ?_⟩), hv2⟩
        rw [absSt_conc hw _ ih2, absSt_conc hw _ hv2]
        exact h12
    obtain ⟨hr, hv'⟩ := key s' hreach
    refine ⟨conc s, conc s', ?_, ?_, hr⟩
    · rw [spec_src_iff hw hF (rank q a0) ⟨sG q, tup⟩, absSt_conc hw _ hvs]
      exact ⟨shaped_conc hw _, hsrc⟩
    · rw [spec_tgt_iff hw hF, absSt_conc hw _ hv']
      exact ⟨shaped_conc hw _, htgt⟩

end Main

theorem absYes_iff (hw : WF q A) {a0 : A} (ha0t : IsTime q a0) (ha0 : IsNow q a0)
    {tup : Fin (goalArity q.1) → A} (htup : ∀ i, IsGoal q i (tup i)) :
    AbsYes q A ↔ ¬ IsBad q A ∧ (∃ a b : A, IsTime q a ∧ IsTime q b ∧ a ≠ b) ∧
      (∀ i, (absTDB q A).dom (tup i)) ∧ GCertain q.1 (absTDB q A) (rank q a0) (List.ofFn tup) := by
  constructor
  · rintro ⟨hb, h2, a, -, ha, t', hg, hd, hc⟩
    have e1 : a = a0 := hw.2.2.2.2.2.1 _ _ ⟨ha, ha0⟩
    have e2 : t' = tup := funext fun i => hw.2.2.2.2.2.2.2.1 i _ _ ⟨hg i, htup i⟩
    subst e1 e2
    exact ⟨hb, h2, hd, hc⟩
  · rintro ⟨hb, h2, hd, hc⟩
    exact ⟨hb, h2, a0, ha0t, ha0, tup, htup, hd, hc⟩

/-- **The no-instances are SO(TC)-definable.** -/
theorem sotc_compl (q : PQ) : SOTCDefinable (wellFormed q ⊓ problem q)ᶜ := by
  refine ⟨spec q, fun A _ _ _ _ => ?_⟩
  change ¬ (A ⊨ wfSentence q ∧ AbsYes q A) ↔ _
  refine (not_congr (and_congr (realize_wfSentence q A) Iff.rfl)).trans ?_
  by_cases hF : Fail q A
  · refine ⟨fun _ => spec_accepts_of_fail hF, fun _ => ?_⟩
    rintro ⟨hw, hb, h2, a, ha, hn, tup, hg, hd, -⟩
    rcases hF with h | h | h | h | h
    · exact h hw
    · exact hb h
    · exact h h2
    · exact h ⟨a, ha, hn⟩
    · exact h ⟨tup, fun i => ⟨hg i, hd i⟩⟩
  · have hF' := hF
    simp only [Fail, not_or, not_not] at hF'
    obtain ⟨hw, hb, h2, ⟨a0, ha0t, ha0⟩, ⟨tup, htup⟩⟩ := hF'
    rw [spec_accepts_iff hw hF a0 ha0t ha0 tup (fun i => (htup i).1)]
    have hDB : ∀ t a, (dat q A (rank q a0) ⟨sG q, tup⟩).DB t a →
        0 ≤ t ∧ t < (dat q A (rank q a0) ⟨sG q, tup⟩).n :=
      fun t a h => absFact_bound hw h
    rw [← Walk.good_iff_walk hDB (rank_lt_nT hw ha0t)]
    have := not_certain_iff (q := q.1) (absTDB q A) (nT q A) (rank q a0) (sG q) rfl q.2.2.2 tup
    refine Iff.trans ?_ this
    refine (not_congr (and_congr Iff.rfl (absYes_iff hw ha0t ha0 (fun i => (htup i).1)))).trans ?_
    constructor
    · intro h hc
      exact h ⟨hw, hb, h2, fun i => (htup i).2, hc⟩
    · rintro h ⟨-, -, -, -, hc⟩
      exact h hc

/-- **Answering a datalog^○◇ query is in PSPACE.** -/
theorem mem (p : Param) : (wellFormed p ⊓ problem p) ∈ PSPACE := by
  have h := SOTCDefinable.compl (sotc_compl p)
  rw [DecisionProblem.compl_compl] at h
  exact h

end Mem
