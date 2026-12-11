import Proof.MemCond
import DescriptiveComplexity.Difference

/-!
# Membership in DP

For every bound `b`, `wellFormed b ⊓ problem b` is the conjunction of a `Σ₁` sentence (the
well-formedness sentence, the first-order conditions, and guessed homomorphisms: `q'` to each
positive example, `q'` to `q`, and the product of `q` with the positive examples to `q'`)
and a `Π₁` sentence (no homomorphism from `q'` to a negative example).
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-! ## The blocks -/

/-- The relation variables of the `Σ₁` block. -/
inductive SIx (b : ℕ) : Type
  | hpos | hq | prod (k : Fin (b + 1))

/-- An injection into a finite type. -/
def SIx.toSum {b : ℕ} : SIx b → Option (Option (Fin (b + 1)))
  | .hpos => none
  | .hq => some none
  | .prod k => some (some k)

theorem SIx.toSum_injective {b : ℕ} : Function.Injective (SIx.toSum (b := b)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [SIx.toSum]

instance (b : ℕ) : Finite (SIx b) := Finite.of_injective _ SIx.toSum_injective

/-- The arities. -/
def SIx.arity {b : ℕ} : SIx b → ℕ
  | .hpos => 3
  | .hq => 2
  | .prod k => k + 2

/-- The `Σ₁` block. -/
def BS (b : ℕ) : SOBlock where
  ι := SIx b
  arity := SIx.arity

/-- The `Π₁` block: one ternary relation variable. -/
def BT : SOBlock where
  ι := Unit
  arity := fun _ => 3

/-- The language of the `Σ₁` kernel. -/
abbrev LS (b : Problem.Param) : FirstOrder.Language.{0, 0} := (L b).sum (BS b).lang

/-- The language of the `Π₁` kernel. -/
abbrev LT (b : Problem.Param) : FirstOrder.Language.{0, 0} := (L b).sum BT.lang

/-- The base symbols in the `Σ₁` language. -/
def ιS {b : Problem.Param} {n : ℕ} (R : Rel n) : (LS b).Relations n := Sum.inl R

/-- The base symbols in the `Π₁` language. -/
def ιT {b : Problem.Param} {n : ℕ} (R : Rel n) : (LT b).Relations n := Sum.inl R

/-- The symbol of a relation variable of the `Σ₁` block. -/
def sSym {b : Problem.Param} (i : SIx b) : (LS b).Relations i.arity := Sum.inr ⟨i, rfl⟩

/-- The symbol of the guessed homomorphisms to positive examples. -/
def sHpos {b : Problem.Param} : (LS b).Relations 3 := Sum.inr ⟨.hpos, rfl⟩

/-- The symbol of the guessed homomorphism to `q`. -/
def sHq {b : Problem.Param} : (LS b).Relations 2 := Sum.inr ⟨.hq, rfl⟩

/-- The symbol of the guessed homomorphism from the product with `k` examples. -/
def sProd {b : Problem.Param} (k : Fin (b + 1)) : (LS b).Relations ((k : ℕ) + 1 + 1) :=
  Sum.inr ⟨.prod k, rfl⟩

/-- The symbol of the relation variable of the `Π₁` block. -/
def tSym {b : Problem.Param} : (LT b).Relations 3 := Sum.inr ⟨(), rfl⟩

/-! ## Builders for the relation variables -/

section Vars

variable {b : Problem.Param}

/-- The guessed homomorphism to a positive example `c`. -/
def hposB {β : Type} (c a f : β) : (LS b).Formula β := rel3 sHpos c a f

/-- The guessed homomorphism to `q`. -/
def hqB {β : Type} (_c a f : β) : (LS b).Formula β := rel2 sHq a f

/-- The guessed homomorphism to a negative example `c`. -/
def hnegB {β : Type} (c a f : β) : (LT b).Formula β := rel3 tSym c a f

/-- The guessed homomorphism from the product. -/
def prodB (k : Fin (b + 1)) : FB (LS b) k := fun {β} a fv a' =>
  Relations.formula (sProd k)
    (Matrix.vecCons (Term.var a) (Fin.snoc (fun i => Term.var (fv i)) (Term.var a')))

end Vars

/-! ## The sentences -/

section Sentences

variable (b : Problem.Param)

/-- Pairs of numbers of positive and negative examples. -/
def KK : Type := {p : Fin (b + 1) × Fin (b + 1) // (p.1 : ℕ) + p.2 ≤ b}

instance : Finite (KK b) := Subtype.finite

/-- The first-order conditions, as a formula with a dummy free variable. -/
noncomputable def condsF {β : Type} (x : β) : (LS b).Formula β :=
  safeF (rdQ ιS true) x ⊓ safeF (rdQ ιS false) x ⊓ tlEqF (rdQ ιS false) (rdQ ιS true) x x ⊓
  (Formula.iInf fun p : Bool =>
    Formula.iAlls Unit ((rel1 (ιS (Rel.ex p)) (Sum.inr ())).imp
      (tlEqF (rdE ιS p) (rdQ ιS true) (Sum.inr ()) (Sum.inr ()) ⊓
        adomF (rdE ιS p) (Sum.inr ())))) ⊓
  Formula.iAlls Unit (((rdQ ιS false).T (Sum.inr ()) (Sum.inr ())).imp
    (Formula.iExs Unit (((rdQ ιS true).T (Sum.inr ()) (Sum.inr ())) ⊓
        sameSymF (rdQ ιS false) (rdQ ιS true) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
          (Sum.inr ()) (Sum.inr ())) ⊔
      Formula.iSup fun p : Bool => Formula.iExs (Fin 2)
        (rel1 (ιS (Rel.ex p)) (Sum.inr 0) ⊓ (rdE ιS p).T (Sum.inr 0) (Sum.inr 1) ⊓
          sameSymF (rdQ ιS false) (rdE ιS p) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
            (Sum.inr 0) (Sum.inr 1))))

/-- The `Σ₁` kernel. -/
noncomputable def phi : (LS b).Sentence :=
  LHom.sumInl.onSentence (wfSentence b) ⊓
  Formula.iAlls Unit (condsF b (Sum.inr ())) ⊓
  Formula.iAlls Unit ((rel1 (ιS (Rel.ex true)) (Sum.inr ())).imp
    (kernelF (rdQ ιS false) (rdE ιS true) hposB (Sum.inr ()) (Sum.inr ()))) ⊓
  Formula.iAlls Unit (kernelF (rdQ ιS false) (rdQ ιS true) hqB (Sum.inr ()) (Sum.inr ())) ⊓
  Formula.iSup fun p : KK b => Formula.iExs (Fin p.1.1 ⊕ Fin p.1.2)
    (coverF (fun x => rel1 (ιS (Rel.ex true)) x) (fun i => Sum.inr (Sum.inl i)) ⊓
      coverF (fun x => rel1 (ιS (Rel.ex false)) x) (fun i => Sum.inr (Sum.inr i)) ⊓
      pkernelF (rdQ ιS true) (rdQ ιS false) (rdE ιS true) (prodB p.1.1)
        (fun i => Sum.inr (Sum.inl i)))

/-- The `Π₁` kernel. -/
noncomputable def psi : (LT b).Sentence :=
  ∼(LHom.sumInl.onSentence (wfSentence b)) ⊔
  Formula.iAlls Unit ((rel1 (ιT (Rel.ex false)) (Sum.inr ())).imp
    ∼(kernelF (rdQ ιT false) (rdE ιT false) hnegB (Sum.inr ()) (Sum.inr ())))

end Sentences

/-! ## Realization -/

section Realize

variable {b : Problem.Param} {A : Type} [(L b).Structure A]

/-- The `Σ₁` language structure given by an assignment. -/
abbrev instS (ρ : (BS b).Assignment A) : (LS b).Structure A :=
  @sumStructure (L b) (BS b).lang A _ ((BS b).structure ρ)

variable (b) in
/-- The `Π₁` language structure given by an assignment. -/
abbrev instT (ρ : BT.Assignment A) : (LT b).Structure A :=
  @sumStructure (L b) BT.lang A _ (BT.structure ρ)

section S

variable (ρ : (BS b).Assignment A)

theorem relMap_ιS {n : ℕ} (R : Rel n) (xs : Fin n → A) :
    @RelMap (LS b) A (instS ρ) n (ιS R) xs ↔ RelMap (L := L b) R xs := Iff.rfl

theorem relMap_sSym (i : SIx b) (xs : Fin i.arity → A) :
    @RelMap (LS b) A (instS ρ) _ (sSym i) xs ↔ ρ i xs := Iff.rfl

theorem rdQS_realizes (s : Bool) :
    @RdF.Realizes _ (rdQ ιS s) A (instS ρ) (fun _ => rQ b s) :=
  @rdQ_realizes b _ ιS A _ (instS ρ) (relMap_ιS ρ) s

theorem rdES_realizes (p : Bool) :
    @RdF.Realizes _ (rdE ιS p) A (instS ρ) (fun e => rE b p e) :=
  @rdE_realizes b _ ιS A _ (instS ρ) (relMap_ιS ρ) p

theorem realize_hposB {β : Type} (v : β → A) (c a f : β) :
    @Formula.Realize (LS b) A (instS ρ) β (hposB c a f) v ↔ ρ .hpos ![v c, v a, v f] := by
  letI := instS ρ
  unfold hposB
  rw [realize_rel3]
  rfl

theorem realize_hqB {β : Type} (v : β → A) (c a f : β) :
    @Formula.Realize (LS b) A (instS ρ) β (hqB c a f) v ↔ ρ .hq ![v a, v f] := by
  letI := instS ρ
  unfold hqB
  rw [realize_rel2]
  rfl

/-- The guessed homomorphism from the product, read. -/
def Fs (k : Fin (b + 1)) (a : A) (fv : Fin k → A) (a' : A) : Prop :=
  @RelMap (LS b) A (instS ρ) _ (sProd k) (Matrix.vecCons a (Fin.snoc fv a'))

theorem realize_prodB (k : Fin (b + 1)) {β : Type} (v : β → A) (a : β) (fv : Fin k → β) (a' : β) :
    @Formula.Realize (LS b) A (instS ρ) β (prodB k a fv a') v ↔ Fs ρ k (v a) (v ∘ fv) (v a') := by
  letI := instS ρ
  unfold prodB Fs
  rw [Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · simp only [Matrix.cons_val_succ]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]

theorem realize_condsF {β : Type} (v : β → A) (x : β) :
    @Formula.Realize (LS b) A (instS ρ) β (condsF b x) v ↔ CondsFO b A := by
  letI := instS ρ
  have hq := rdQS_realizes ρ
  have he := rdES_realizes ρ
  simp only [condsF, CondsFO, SymP, ExP, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup,
    Formula.realize_iSup, realize_safeF (hq true), realize_safeF (hq false),
    realize_tlEqF (hq false) (hq true), realize_tlEqF (he _) (hq true), realize_adomF (he _),
    realize_sameSymF (hq false) (hq true), realize_sameSymF (hq false) (he _),
    (hq true).T, (hq false).T, (he _).T, realize_rel1, relMap_ιS, forall_unit_fun,
    exists_unit_fun, Sum.elim_inl, Sum.elim_inr, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi,
    Fin.cons_zero, Fin.cons_one, and_assoc]

theorem realize_exS (p : Bool) {β : Type} (v : β → A) (x : β) :
    @Formula.Realize (LS b) A (instS ρ) β (rel1 (ιS (Rel.ex p)) x) v ↔ ExP b p (v x) := by
  letI := instS ρ
  rw [realize_rel1]
  rfl

theorem realize_phi [Nonempty A] :
    @Sentence.Realize (LS b) A (instS ρ) (phi b) ↔
      A ⊨ wfSentence b ∧ CondsFO b A ∧
      (∀ e : A, ExP b true e → Kernel (rQ b false) (rE b true e) (fun a f => ρ .hpos ![e, a, f])) ∧
      Kernel (rQ b false : Rd A) (rQ b true) (fun a f => ρ .hq ![a, f]) ∧
      ∃ p : KK b, ∃ (ev : Fin p.1.1 → A) (ev' : Fin p.1.2 → A),
        ((∀ i, ExP b true (ev i)) ∧ ∀ x, ExP b true x → ∃ i, x = ev i) ∧
        ((∀ i, ExP b false (ev' i)) ∧ ∀ x, ExP b false x → ∃ i, x = ev' i) ∧
        PKernel (rQ b true) (rQ b false) (fun i => rE b true (ev i)) (Fs ρ p.1.1) := by
  letI := instS ρ
  have hq := rdQS_realizes ρ
  have he := rdES_realizes ρ
  have hwf : A ⊨ LHom.sumInl.onSentence (wfSentence b) ↔ A ⊨ wfSentence b :=
    LHom.realize_onSentence A (LHom.sumInl : L b →ᴸ LS b) (wfSentence b)
  unfold phi
  simp only [Sentence.Realize] at hwf ⊢
  simp only [Formula.realize_inf, hwf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iSup, Formula.realize_iExs, realize_condsF, realize_rel1, relMap_ιS,
    realize_kernelF _ _ _ _ (hq false) (he true) (fun {β} c a f => hposB c a f)
      (fun c a f => ρ .hpos ![c, a, f]) (realize_hposB ρ),
    realize_kernelF _ _ _ _ (hq false) (hq true) (fun {β} c a f => hqB c a f)
      (fun _ a f => ρ .hq ![a, f]) (realize_hqB ρ),
    realize_coverF (fun x => rel1 (ιS (Rel.ex true)) x) (ExP b true) (realize_exS ρ true),
    realize_coverF (fun x => rel1 (ιS (Rel.ex false)) x) (ExP b false) (realize_exS ρ false),
    realize_pkernelF _ _ _ _ _ _ (hq true) (hq false) (he true) _ _ (realize_prodB ρ _),
    forall_unit_fun, exists_sum_fun, Sum.elim_inl, Sum.elim_inr, and_assoc]
  simp only [forall_const, ExP]

end S

section T

variable (ρ : BT.Assignment A)

theorem relMap_ιT {n : ℕ} (R : Rel n) (xs : Fin n → A) :
    @RelMap (LT b) A (instT b ρ) n (ιT R) xs ↔ RelMap (L := L b) R xs := Iff.rfl

theorem rdQT_realizes (s : Bool) :
    @RdF.Realizes _ (rdQ ιT s) A (instT b ρ) (fun _ => rQ b s) :=
  @rdQ_realizes b _ ιT A _ (instT b ρ) (relMap_ιT ρ) s

theorem rdET_realizes (p : Bool) :
    @RdF.Realizes _ (rdE ιT p) A (instT b ρ) (fun e => rE b p e) :=
  @rdE_realizes b _ ιT A _ (instT b ρ) (relMap_ιT ρ) p

theorem realize_hnegB {β : Type} (v : β → A) (c a f : β) :
    @Formula.Realize (LT b) A (instT b ρ) β (hnegB c a f) v ↔ ρ () ![v c, v a, v f] := by
  letI := instT b ρ
  unfold hnegB
  rw [realize_rel3]
  rfl

theorem realize_exT (p : Bool) {β : Type} (v : β → A) (x : β) :
    @Formula.Realize (LT b) A (instT b ρ) β (rel1 (ιT (Rel.ex p)) x) v ↔ ExP b p (v x) := by
  letI := instT b ρ
  rw [realize_rel1]
  rfl

theorem realize_psi :
    @Sentence.Realize (LT b) A (instT b ρ) (psi b) ↔
      ¬ A ⊨ wfSentence b ∨
      ∀ e : A, ExP b false e → ¬ Kernel (rQ b false) (rE b false e) (fun a f => ρ () ![e, a, f]) := by
  letI := instT b ρ
  have hq := rdQT_realizes (b := b) ρ
  have he := rdET_realizes (b := b) ρ
  have hwf : A ⊨ LHom.sumInl.onSentence (wfSentence b) ↔ A ⊨ wfSentence b :=
    LHom.realize_onSentence A (LHom.sumInl : L b →ᴸ LT b) (wfSentence b)
  unfold psi
  simp only [Sentence.Realize] at hwf ⊢
  simp only [Formula.realize_sup, Formula.realize_not, hwf, Formula.realize_iAlls,
    Formula.realize_imp, realize_exT ρ,
    realize_kernelF _ _ _ _ (hq false) (he false) (fun {β} c a f => hnegB c a f)
      (fun c a f => ρ () ![c, a, f]) (realize_hnegB ρ),
    forall_unit_fun, Sum.elim_inr]

end T

end Realize

/-! ## Membership -/

section Mem

variable {b : Problem.Param}

/-- The problem defined by the `Σ₁` sentence. -/
def probS (b : Problem.Param) : DecisionProblem (L b) where
  Holds A _ := SORealize (L b) A [BS b] (phi b) true
  iso_invariant e := sorealize_iso e _ _ _

/-- The problem defined by the `Π₁` sentence. -/
def probT (b : Problem.Param) : DecisionProblem (L b) where
  Holds A _ := SORealize (L b) A [BT] (psi b) false
  iso_invariant e := sorealize_iso e _ _ _

variable {A : Type} [(L b).Structure A] [Finite A] [Nonempty A]

theorem probT_iff : probT b A ↔ (A ⊨ wfSentence b → CondsN b A) := by
  change (∀ ρ : BT.Assignment A, @Sentence.Realize (LT b) A (instT b ρ) (psi b)) ↔ _
  simp only [realize_psi]
  constructor
  · intro h hw e he ⟨H, hH⟩
    rcases h (fun (_ : Unit) (w : Fin 3 → A) => H (w 1) (w 2)) with h | h
    · exact h hw
    · exact h e he hH
  · intro h ρ
    by_cases hw : A ⊨ wfSentence b
    · exact Or.inr fun e he hk => h hw e he ⟨_, hk⟩
    · exact Or.inl hw

theorem probS_iff : probS b A ↔ (A ⊨ wfSentence b ∧ CondsS b A) := by
  change (∃ ρ : (BS b).Assignment A, @Sentence.Realize (LS b) A (instS ρ) (phi b)) ↔ _
  simp only [realize_phi]
  constructor
  · rintro ⟨ρ, hw, hc, hpos, hq, p, ev, ev', hc1, hc2, hF⟩
    exact ⟨hw, hc, ⟨p.1.1, p.1.2, p.2, ev, hc1, ev', hc2, _, hF⟩, fun e he => ⟨_, hpos e he⟩,
      ⟨_, hq⟩⟩
  · rintro ⟨hw, hc, ⟨k1, k2, hk, ev, hc1, ev', hc2, F, hF⟩, hpos, ⟨Hq, hHq⟩⟩
    classical
    let Hp : A → A → A → Prop := fun e =>
      if h : ExP b true e then Classical.choose (hpos e h) else fun _ _ => False
    have hHp : ∀ e, ExP b true e → Kernel (rQ b false) (rE b true e) (Hp e) := by
      intro e he
      simp only [Hp, dif_pos he]
      exact Classical.choose_spec (hpos e he)
    have hk1 : k1 < b + 1 := by omega
    have hk2 : k2 < b + 1 := by omega
    let G : (k : Fin (b + 1)) → A → (Fin k → A) → A → Prop := fun k a fv a' =>
      ∃ h : (k : ℕ) = k1, F a (fun i => fv (Fin.cast h.symm i)) a'
    let ρ : (BS b).Assignment A := fun i => match i with
      | .hpos => fun w => Hp (w ⟨0, by simp [BS, SIx.arity]⟩) (w ⟨1, by simp [BS, SIx.arity]⟩)
          (w ⟨2, by simp [BS, SIx.arity]⟩)
      | .hq => fun w => Hq (w ⟨0, by simp [BS, SIx.arity]⟩) (w ⟨1, by simp [BS, SIx.arity]⟩)
      | .prod k => fun w => G k (w ⟨0, by simp [BS, SIx.arity]⟩)
          (fun i => w ⟨i + 1, by simp only [BS, SIx.arity]; omega⟩)
          (w ⟨k + 1, by simp [BS, SIx.arity]⟩)
    have hFs : Fs ρ ⟨k1, hk1⟩ = F := by
      funext a fv a'
      apply propext
      have e1 : Fs ρ ⟨k1, hk1⟩ a fv a' ↔ G ⟨k1, hk1⟩ a
          (fun i => (Fin.snoc fv a' : Fin (k1 + 1) → A)
            ⟨i.val, by have := i.isLt; simp only at this; omega⟩)
          ((Fin.snoc fv a' : Fin (k1 + 1) → A) ⟨k1, by omega⟩) := Iff.rfl
      rw [e1]
      simp only [G, exists_prop_of_true rfl]
      have h1 : (fun i : Fin k1 => (Fin.snoc fv a' : Fin (k1 + 1) → A)
          ⟨(Fin.cast rfl i : Fin k1), by omega⟩) = fv := by
        funext i
        simp [Fin.snoc, i.isLt]
      have h2 : (Fin.snoc fv a' : Fin (k1 + 1) → A) ⟨k1, by omega⟩ = a' := by
        simp [Fin.snoc]
      rw [h1, h2]
    refine ⟨ρ, hw, hc, hHp, hHq, ⟨(⟨k1, hk1⟩, ⟨k2, hk2⟩), hk⟩, ev, ev', hc1, hc2, ?_⟩
    rw [hFs]
    exact hF

end Mem

/-- **Membership in DP**, for every bound. -/
theorem mem_DP (b : Problem.Param) : (wellFormed b ⊓ problem b) ∈ DP := by
  rw [mem_DP_iff]
  refine ⟨probS b, probT b, ⟨[BS b], rfl, phi b, fun A _ _ _ => Iff.rfl⟩,
    ⟨[BT], rfl, psi b, fun A _ _ _ => Iff.rfl⟩, ?_⟩
  intro A _ _ _
  rw [DecisionProblem.min_holds, probS_iff, probT_iff]
  change A ⊨ wfSentence b ∧ (Finite A ∧ Problem.IsYes b (readInst b A)) ↔ _
  constructor
  · rintro ⟨hw, -, hy⟩
    have hp := wfProps_of hw
    rw [readInst_eq hp.lin, isYes_iff hp] at hy
    exact ⟨⟨hw, hy.1⟩, fun _ => hy.2⟩
  · rintro ⟨⟨hw, hs⟩, ht⟩
    have hp := wfProps_of hw
    refine ⟨hw, inferInstance, ?_⟩
    rw [readInst_eq hp.lin, isYes_iff hp]
    exact ⟨hs, ht hw⟩

end Spec
