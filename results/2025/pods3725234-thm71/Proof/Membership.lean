import Proof.Classif
import DescriptiveComplexity.Block
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Numbers.Unary

/-!
# `k-Counterfactual Explanation({0,1}, D_H)` is in NP

An existential second-order definition. The block guesses the candidate `y`; for each
of `z = x̄` and `z = y` a binary relation `L_z` meant to be `dist z a ≤ dist z b`,
together with witnesses that it is correct (an injection of the coordinates where `a`
differs from `z` into those where `b` does, or, when `L_z(a, b)` fails, such an
injection missing a point); and an injection proving the distance bound. Given correct
comparisons, the classifier is first-order, `k` being fixed.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The existential block. -/
fo_block cfGuess over Language.counterfactual cf into cfSOLang with g where
  /-- The candidate vector `y`. -/
  y : 1
  /-- Comparison of distances from `x̄`. -/
  lx : 2
  /-- Comparison of distances from `y`. -/
  ly : 2
  /-- Witnesses of the `lx` comparisons. -/
  fx : 4
  /-- Witnesses of the failed `lx` comparisons. -/
  gx : 4
  /-- Witnesses of the `ly` comparisons. -/
  fy : 4
  /-- Witnesses of the failed `ly` comparisons. -/
  gy : 4
  /-- Witness of the distance bound. -/
  hd : 2

/-! ### Semantic side -/

section Sem

variable {A : Type}

/-- `F` is (the graph of) an injection of `P` into `Q`. -/
def InjW (F : A → A → Prop) (P Q : A → Prop) : Prop :=
  (∀ p, P p → ∃ q, F p q ∧ Q q) ∧ ∀ p p' q, F p q → F p' q → p = p'

theorem exists_injW_iff [Finite A] (P Q : A → Prop) :
    (∃ F, InjW F P Q) ↔ {a | P a}.ncard ≤ {a | Q a}.ncard := by
  rw [← nonempty_embedding_iff_ncard_le]
  constructor
  · rintro ⟨F, h1, h2⟩
    choose f hf1 hf2 using fun x : {x // P x} => h1 x.1 x.2
    refine ⟨⟨fun x => ⟨f x, hf2 x⟩, fun x x' h => ?_⟩⟩
    have hv : f x = f x' := congrArg Subtype.val h
    exact Subtype.ext (h2 x.1 x'.1 (f x) (hf1 x) (by rw [hv]; exact hf1 x'))
  · rintro ⟨e⟩
    refine ⟨fun p q => ∃ hp : P p, (e ⟨p, hp⟩).1 = q, fun p hp => ⟨_, ⟨hp, rfl⟩, (e _).2⟩, ?_⟩
    rintro p p' q ⟨hp, rfl⟩ ⟨hp', h⟩
    exact (congrArg Subtype.val (e.injective (Subtype.ext h))).symm

/-- Correctness witnesses for a comparison relation `Le` of the sizes of the sets
`D a`. -/
def CorrS (D : A → A → Prop) (Le : A → A → Prop) (F G : A → A → A → A → Prop) : Prop :=
  ∀ a b, (Le a b → InjW (F a b) (D a) (D b)) ∧
    (¬Le a b → ∃ p0, D a p0 ∧ InjW (G a b) (D b) (fun q => D a q ∧ q ≠ p0))

theorem CorrS.le_iff [Finite A] {D : A → A → Prop} {Le : A → A → Prop}
    {F G : A → A → A → A → Prop} (h : CorrS D Le F G) (a b : A) :
    Le a b ↔ {p | D a p}.ncard ≤ {p | D b p}.ncard := by
  constructor
  · intro hl
    exact (exists_injW_iff _ _).mp ⟨_, (h a b).1 hl⟩
  · intro hle
    by_contra hl
    obtain ⟨p0, hp0, hinj⟩ := (h a b).2 hl
    have h1 := (exists_injW_iff _ _).mp ⟨_, hinj⟩
    have h2 : {q | D a q ∧ q ≠ p0} = {q | D a q} \ {p0} := by
      ext q; simp
    rw [h2, Set.ncard_sdiff_singleton_of_mem hp0] at h1
    have h3 : 0 < {q | D a q}.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨p0, hp0⟩
    omega

theorem exists_corrS [Finite A] (D : A → A → Prop) :
    ∃ F G, CorrS D (fun a b => {p | D a p}.ncard ≤ {p | D b p}.ncard) F G := by
  classical
  have hF : ∀ a b, ∃ F, {p | D a p}.ncard ≤ {p | D b p}.ncard → InjW F (D a) (D b) := by
    intro a b
    by_cases hl : {p | D a p}.ncard ≤ {p | D b p}.ncard
    · obtain ⟨F, hF⟩ := (exists_injW_iff _ _).mpr hl
      exact ⟨F, fun _ => hF⟩
    · exact ⟨fun _ _ => True, fun h => absurd h hl⟩
  have hG : ∀ a b, ∃ G, ¬{p | D a p}.ncard ≤ {p | D b p}.ncard →
      ∃ p0, D a p0 ∧ InjW G (D b) (fun q => D a q ∧ q ≠ p0) := by
    intro a b
    by_cases hl : {p | D a p}.ncard ≤ {p | D b p}.ncard
    · exact ⟨fun _ _ => True, fun h => absurd hl h⟩
    · push Not at hl
      have hpos : 0 < {p | D a p}.ncard := lt_of_le_of_lt (Nat.zero_le _) hl
      obtain ⟨p0, hp0⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      have h2 : {q | D a q ∧ q ≠ p0} = {q | D a q} \ {p0} := by
        ext q; simp
      have : {p | D b p}.ncard ≤ {q | D a q ∧ q ≠ p0}.ncard := by
        rw [h2, Set.ncard_sdiff_singleton_of_mem hp0]
        omega
      obtain ⟨G, hG⟩ := (exists_injW_iff _ _).mpr this
      exact ⟨G, fun _ => ⟨p0, hp0, hG⟩⟩
  choose F hF using hF
  choose G hG using hG
  exact ⟨F, G, fun a b => ⟨hF a b, hG a b⟩⟩

/-- The classifier in terms of a comparison relation, read on `k`-tuples. -/
def ClassR (r : Rels A) (k : ℕ) (Le : A → A → Prop) : Prop :=
  ∃ t : Fin k → A, (∀ i j, i ≠ j → t i ≠ t j) ∧ (∀ i, r.IsVec (t i)) ∧
    (∃ S : Finset (Fin k), k < 2 * S.card ∧ ∀ i ∈ S, r.plus (t i)) ∧
    ∀ i u, r.IsVec u → (∀ j, u ≠ t j) → Le (t i) u

theorem classR_iff [Finite A] (r : Rels A) (k : ℕ) (d : A → ℕ) :
    ClassR r k (fun a b => d a ≤ d b) ↔ ClassifD r k d := by
  classical
  constructor
  · rintro ⟨t, hinj, hvec, ⟨S, hS, hSp⟩, hnear⟩
    have ht : Function.Injective t := fun i j h => by
      by_contra hij; exact hinj i j hij h
    refine ⟨fun a => ∃ i, t i = a, ?_, ?_, ?_, ?_⟩
    · rintro a ⟨i, rfl⟩; exact hvec i
    · change (Set.range t).ncard = k
      rw [Set.ncard_range_of_injective ht, Nat.card_eq_fintype_card, Fintype.card_fin]
    · have hsub : t '' (S : Set (Fin k)) ⊆ {a | (∃ i, t i = a) ∧ r.plus a} := by
        rintro a ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hSp i hi⟩
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ ht, Set.ncard_coe_finset] at this
      change k < 2 * {a | (∃ i, t i = a) ∧ r.plus a}.ncard
      omega
    · rintro a ⟨i, rfl⟩ u hu hnu
      exact hnear i u hu fun j h => hnu ⟨j, h.symm⟩
  · rintro ⟨T, hTV, hTc, hmaj, hd⟩
    have hfin : {a | T a}.Finite := Set.toFinite _
    have hcard : Nat.card {a // T a} = k := by
      rw [← hTc]; exact (Nat.card_coe_set_eq _)
    let e : Fin k ≃ {a // T a} := (Finite.equivFinOfCardEq hcard).symm
    let t : Fin k → A := fun i => (e i).1
    have ht : Function.Injective t := fun i j h => e.injective (Subtype.ext h)
    have hmemT : ∀ a, T a ↔ ∃ i, t i = a := by
      intro a
      constructor
      · intro ha; exact ⟨e.symm ⟨a, ha⟩, by simp [t]⟩
      · rintro ⟨i, rfl⟩; exact (e i).2
    refine ⟨t, fun i j hij h => hij (ht h), fun i => hTV _ (e i).2,
      ⟨Finset.univ.filter fun i => r.plus (t i), ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩, ?_⟩
    · have hset : {a | T a ∧ r.plus a} = t '' ↑(Finset.univ.filter fun i => r.plus (t i)) := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
        rw [hmemT]
        constructor
        · rintro ⟨⟨i, rfl⟩, hp⟩; exact ⟨i, hp, rfl⟩
        · rintro ⟨i, hp, rfl⟩; exact ⟨⟨i, rfl⟩, hp⟩
      rw [hset, Set.ncard_image_of_injective _ ht, Set.ncard_coe_finset] at hmaj
      exact hmaj
    · intro i u hu hnu
      exact hd (t i) (e i).2 u hu fun h => by
        obtain ⟨j, hj⟩ := (hmemT u).mp h
        exact hnu j hj.symm

end Sem

/-! ### The kernel -/

section Kernel

variable {γ : Type}

/-- `x̄` at a coordinate. -/
noncomputable def xzf (v : γ) : cfSOLang.Formula γ := Relations.formula₁ gXoneSym (Term.var v)

/-- `y` at a coordinate. -/
noncomputable def yzf (v : γ) : cfSOLang.Formula γ := Relations.formula₁ gYSym (Term.var v)

/-- `p` is a coordinate where the vector `a` differs from `z`. -/
noncomputable def DF (zf : ∀ {γ : Type}, γ → cfSOLang.Formula γ) (a p : γ) : cfSOLang.Formula γ :=
  fo%[a, p] gPosSym(p) ∧ ¬(gOneSym(a, p) ↔ zf⟨p⟩)

/-- The comparison `Le` is witnessed correct by `F` and `G`. -/
noncomputable def corrF (zf : ∀ {γ : Type}, γ → cfSOLang.Formula γ)
    (Le : cfSOLang.Relations 2) (F G : cfSOLang.Relations 4) : cfSOLang.Sentence :=
  fo% ∀ a b, ((Le)(a, b) → (∀ p, (DF zf)⟨a, p⟩ → ∃ q, (F)(a, b, p, q) ∧ (DF zf)⟨b, q⟩) ∧
      (∀ p p' q, (F)(a, b, p, q) ∧ (F)(a, b, p', q) → p ≐ p')) ∧
    (¬ (Le)(a, b) → ∃ p0, (DF zf)⟨a, p0⟩ ∧
      (∀ p, (DF zf)⟨b, p⟩ → ∃ q, (G)(a, b, p, q) ∧ (DF zf)⟨a, q⟩ ∧ ¬ q ≐ p0) ∧
      (∀ p p' q, (G)(a, b, p, q) ∧ (G)(a, b, p', q) → p ≐ p'))

/-- The distance bound is witnessed by the injection `hd`. -/
noncomputable def boundF : cfSOLang.Sentence :=
  fo% (∀ p, gPosSym(p) ∧ ¬(gXoneSym(p) ↔ gYSym(p)) → ∃ q, gHdSym(p, q) ∧ gPosSym(q) ∧ gEllSym(q)) ∧
    (∀ p p' q, gHdSym(p, q) ∧ gHdSym(p', q) → p ≐ p')

/-- Equality. -/
noncomputable def eqA (x y : γ) : cfSOLang.Formula γ := Term.equal (Term.var x) (Term.var y)

/-- `S⁺`. -/
noncomputable def plusA (x : γ) : cfSOLang.Formula γ := Relations.formula₁ gPlusSym (Term.var x)

/-- Vector elements. -/
noncomputable def vecA (x : γ) : cfSOLang.Formula γ :=
  plusA x ⊔ Relations.formula₁ gMinusSym (Term.var x)

/-- The classifier, for the comparison relation `Le`: some `k` distinct vectors, a
strict majority of them positive, are `Le`-below every other vector. -/
noncomputable def classF (k : ℕ) (Le : cfSOLang.Relations 2) : cfSOLang.Sentence :=
  Formula.iExs (Fin k) (
    (Formula.iInf fun ij : {ij : Fin k × Fin k // ij.1 ≠ ij.2} =>
        ∼(eqA (Sum.inr ij.1.1 : Empty ⊕ Fin k) (Sum.inr ij.1.2))) ⊓
      (Formula.iInf fun i : Fin k => vecA (Sum.inr i : Empty ⊕ Fin k)) ⊓
      (Formula.iSup fun S : {S : Finset (Fin k) // k < 2 * S.card} =>
        Formula.iInf fun i : {i // i ∈ S.1} => plusA (Sum.inr i.1 : Empty ⊕ Fin k)) ⊓
      (Formula.iInf fun i : Fin k => Formula.iAlls Unit
        ((vecA (Sum.inr () : (Empty ⊕ Fin k) ⊕ Unit) ⊓
          Formula.iInf (fun j : Fin k => ∼(eqA (Sum.inr ()) (Sum.inl (Sum.inr j))))).imp
          (Relations.formula₂ Le (Term.var (Sum.inl (Sum.inr i))) (Term.var (Sum.inr ()))))))

/-- The kernel of the definition, for `k`. -/
noncomputable def kernel (k : ℕ) : cfSOLang.Sentence :=
  corrF xzf gLxSym gFxSym gGxSym ⊓ corrF yzf gLySym gFySym gGySym ⊓ boundF ⊓
    ∼((classF k gLxSym).iff (classF k gLySym))

end Kernel

/-! ### Realization -/

section Realize

variable {M : Type} [cfSOLang.Structure M]

theorem realize_corrF (zf : ∀ {γ : Type}, γ → cfSOLang.Formula γ) (Z : M → Prop)
    (hz : ∀ {γ : Type} (v : γ → M) (x : γ), (zf x).Realize v ↔ Z (v x))
    (Le : cfSOLang.Relations 2) (F G : cfSOLang.Relations 4) :
    M ⊨ corrF zf Le F G ↔ CorrS (fun a p => RelMap gPosSym ![p] ∧ ¬(RelMap gOneSym ![a, p] ↔ Z p))
      (fun a b => RelMap Le ![a, b]) (fun a b p q => RelMap F ![a, b, p, q])
      (fun a b p q => RelMap G ![a, b, p, q]) := by
  simp only [corrF, DF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_iff,
    Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₄, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, hz, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, CorrS, InjW]
  have h2 : ∀ a b c : M,
      ((Fin.cons a (Fin.cons b (Fin.cons c (finZeroElim : Fin 0 → M))) : Fin 3 → M) 2) = c :=
    fun _ _ _ => rfl
  simp only [h2, and_imp, ne_eq]

theorem realize_boundF : M ⊨ boundF ↔ InjW (fun p q : M => RelMap gHdSym ![p, q])
    (fun p : M => RelMap gPosSym ![p] ∧ ¬(RelMap gXoneSym ![p] ↔ RelMap gYSym ![p]))
    (fun q : M => RelMap gPosSym ![q] ∧ RelMap gEllSym ![q]) := by
  simp only [boundF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_not, Formula.realize_iff,
    Formula.realize_rel₁, Formula.realize_rel₂, Formula.realize_equal,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ_pi,
    Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero,
    Fin.cons_one, InjW]
  have h2 : ∀ a b c : M,
      ((Fin.cons a (Fin.cons b (Fin.cons c (finZeroElim : Fin 0 → M))) : Fin 3 → M) 2) = c :=
    fun _ _ _ => rfl
  simp only [h2, and_imp]

theorem realize_classF (k : ℕ) (Le : cfSOLang.Relations 2) :
    M ⊨ classF k Le ↔ ∃ t : Fin k → M, (∀ i j, i ≠ j → t i ≠ t j) ∧
      (∀ i, RelMap gPlusSym ![t i] ∨ RelMap gMinusSym ![t i]) ∧
      (∃ S : Finset (Fin k), k < 2 * S.card ∧ ∀ i ∈ S, RelMap gPlusSym ![t i]) ∧
      ∀ i u, (RelMap gPlusSym ![u] ∨ RelMap gMinusSym ![u]) → (∀ j, u ≠ t j) →
        RelMap Le ![t i, u] := by
  simp only [classF, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_iSup, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, eqA, plusA, vecA, Formula.realize_sup, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨t, ⟨⟨h1, h2⟩, ⟨S, hS⟩⟩, h4⟩
    refine ⟨t, fun i j hij => h1 ⟨(i, j), hij⟩, h2, ⟨S.1, S.2, fun i hi => hS ⟨i, hi⟩⟩, ?_⟩
    intro i u hu hne
    exact h4 i (fun _ => u) ⟨hu, fun j => hne j⟩
  · rintro ⟨t, h1, h2, ⟨S, hS, hSp⟩, h4⟩
    refine ⟨t, ⟨⟨fun ij => h1 _ _ ij.2, h2⟩, ⟨⟨S, hS⟩, fun i => hSp i.1 i.2⟩⟩, ?_⟩
    rintro i u ⟨hu, hne⟩
    exact h4 i (u ()) hu hne

theorem realize_kernel (k : ℕ) : M ⊨ kernel k ↔
    ((M ⊨ corrF xzf gLxSym gFxSym gGxSym ∧ M ⊨ corrF yzf gLySym gFySym gGySym) ∧ M ⊨ boundF) ∧
      ¬((M ⊨ classF k gLxSym) ↔ (M ⊨ classF k gLySym)) := by
  simp only [kernel, Sentence.Realize, Formula.realize_inf, Formula.realize_not,
    Formula.realize_iff]

theorem realize_xzf {γ : Type} (v : γ → M) (x : γ) :
    (xzf x).Realize v ↔ RelMap gXoneSym ![v x] := by
  rw [xzf, Formula.realize_rel₁]; rfl

theorem realize_yzf {γ : Type} (v : γ → M) (x : γ) :
    (yzf x).Realize v ↔ RelMap gYSym ![v x] := by
  rw [yzf, Formula.realize_rel₁]; rfl

end Realize

/-! ### The definition -/

/-- **Membership**: the problem is `Σ₁`-definable. -/
theorem problem_sigmaSODefinable (q : Problem.Param) : SigmaSODefinable 1 (Spec.problem q) := by
  refine ⟨[cfGuess], rfl, kernel q.1, ?_⟩
  intro A _ _ _
  change (relsOf A).Yes q.1 ↔ ∃ ρ : cfGuess.Assignment A,
    @Sentence.Realize cfSOLang A (@sumStructure _ _ A _ (cfGuess.structure ρ)) (kernel q.1)
  set r := relsOf A with hr
  constructor
  · rintro ⟨_, y, hne, hle⟩
    obtain ⟨FX, GX, hX⟩ := exists_corrS (fun a p => r.pos p ∧ ¬(r.one a p ↔ r.xone p))
    obtain ⟨FY, GY, hY⟩ := exists_corrS (fun a p => r.pos p ∧ ¬(r.one a p ↔ y p))
    obtain ⟨H, hH⟩ := (exists_injW_iff _ _).mpr hle
    let ρ : cfGuess.Assignment A := fun i => match i with
      | .y => fun w : Fin 1 → A => y (w 0)
      | .lx => fun w : Fin 2 → A => r.dist r.xone (w 0) ≤ r.dist r.xone (w 1)
      | .ly => fun w : Fin 2 → A => r.dist y (w 0) ≤ r.dist y (w 1)
      | .fx => fun w : Fin 4 → A => FX (w 0) (w 1) (w 2) (w 3)
      | .gx => fun w : Fin 4 → A => GX (w 0) (w 1) (w 2) (w 3)
      | .fy => fun w : Fin 4 → A => FY (w 0) (w 1) (w 2) (w 3)
      | .gy => fun w : Fin 4 → A => GY (w 0) (w 1) (w 2) (w 3)
      | .hd => fun w : Fin 2 → A => H (w 0) (w 1)
    refine ⟨ρ, ?_⟩
    let _ : cfSOLang.Structure A := @sumStructure _ _ A _ (cfGuess.structure ρ)
    rw [realize_kernel, realize_corrF xzf (fun p => RelMap gXoneSym ![p]) (fun v x => realize_xzf v x),
      realize_corrF yzf (fun p => RelMap gYSym ![p]) (fun v x => realize_yzf v x),
      realize_boundF, realize_classF, realize_classF]
    refine ⟨⟨⟨hX, hY⟩, hH⟩, ?_⟩
    have e1 := classR_iff r q.1 (r.dist r.xone)
    have e2 := classR_iff r q.1 (r.dist y)
    rw [← classif_eq] at e1 e2
    exact fun h => hne (e1.symm.trans (h.trans e2))
  · rintro ⟨ρ, hρ⟩
    let _ : cfSOLang.Structure A := @sumStructure _ _ A _ (cfGuess.structure ρ)
    rw [realize_kernel, realize_corrF xzf (fun p => RelMap gXoneSym ![p]) (fun v x => realize_xzf v x),
      realize_corrF yzf (fun p => RelMap gYSym ![p]) (fun v x => realize_yzf v x),
      realize_boundF, realize_classF, realize_classF] at hρ
    obtain ⟨⟨⟨hX, hY⟩, hH⟩, hcl⟩ := hρ
    let y : A → Prop := fun p => ρ .y ![p]
    have hX' : CorrS (fun a p => r.pos p ∧ ¬(r.one a p ↔ r.xone p))
        (fun a b => ρ .lx ![a, b]) (fun a b p q => ρ .fx ![a, b, p, q])
        (fun a b p q => ρ .gx ![a, b, p, q]) := hX
    have hY' : CorrS (fun a p => r.pos p ∧ ¬(r.one a p ↔ y p))
        (fun a b => ρ .ly ![a, b]) (fun a b p q => ρ .fy ![a, b, p, q])
        (fun a b p q => ρ .gy ![a, b, p, q]) := hY
    have hlx : (fun a b => ρ .lx ![a, b]) = fun a b => r.dist r.xone a ≤ r.dist r.xone b := by
      funext a b; exact propext (hX'.le_iff a b)
    have hly : (fun a b => ρ .ly ![a, b]) = fun a b => r.dist y a ≤ r.dist y b := by
      funext a b; exact propext (hY'.le_iff a b)
    have hcl' : ¬(ClassR r q.1 (fun a b => ρ .lx ![a, b]) ↔
        ClassR r q.1 (fun a b => ρ .ly ![a, b])) := hcl
    rw [hlx, hly, classR_iff, classR_iff, ← classif_eq, ← classif_eq] at hcl'
    have hH' : InjW (fun p q => ρ .hd ![p, q]) (fun p => r.pos p ∧ ¬(r.xone p ↔ y p))
        (fun q => r.pos q ∧ r.ell q) := hH
    exact ⟨inferInstance, y, hcl', (exists_injW_iff _ _).mp ⟨_, hH'⟩⟩

end Proof
