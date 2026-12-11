import Proof.Cert
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy

/-!
# `MA^PJ_bound` is in NP

The membership half of Theorem 4.6, item 1, for every schema `Σ`. NP is defined
in the library as `Σ₁` second-order definability, so we exhibit an existential
second-order sentence: one block guessing

* a binary relation `G`, the graph of the valuation `g : A → A` of the query
  variables (by `Proof.holds_iff_cert`, no fresh constant is needed), and
* for each relation symbol `R` of `Σ`, a relation `Φ_R` of arity `arity(R) + 1`
  assigning a marked element to each body atom over `R` whose image is missing
  from the database, injectively on the images,

and a first-order kernel checking that `G` is the graph of a function, that it
satisfies the head constraints, that every missing atom has a marked element,
and the injectivity.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

open Spec Problem

variable (q : Param)

/-- The arities of the relation variables of the block. -/
def blkArity : Option (Fin q.arities.length) → ℕ
  | none => 2
  | some R => arity q R + 1

/-- The existential block: `none` is the graph of the valuation, `some R` the
assignment of missing atoms over `R` to marked elements. -/
def blk : SOBlock where
  ι := Option (Fin q.arities.length)
  arity := blkArity q

/-- The language of the kernel. -/
abbrev KL : FirstOrder.Language.{0, 0} := (L q).sum (blk q).lang

variable {q}

/-- The graph of the valuation. -/
def gS : (KL q).Relations 2 := Sum.inr ⟨none, rfl⟩

/-- The assignment of missing atoms over `R` to marked elements. -/
def phiS (R : Fin q.arities.length) : (KL q).Relations (arity q R + 1) :=
  Sum.inr ⟨some R, rfl⟩

/-- The symbol `atom R`, lifted to the kernel language. -/
def atomS (R : Fin q.arities.length) : (KL q).Relations (arity q R) := Sum.inl (atomSym R)
/-- The symbol `fact R`, lifted to the kernel language. -/
def factS (R : Fin q.arities.length) : (KL q).Relations (arity q R) := Sum.inl (factSym R)
/-- The symbol `ans`, lifted to the kernel language. -/
def ansS : (KL q).Relations 2 := Sum.inl ansSym
/-- The symbol `bound`, lifted to the kernel language. -/
def boundS : (KL q).Relations 1 := Sum.inl boundSym

/-- `G(x, c)`. -/
def gF {α : Type} (x c : α) : (KL q).Formula α := gS.formula₂ (Term.var x) (Term.var c)

/-- `Φ_R(y, b)`. -/
def phiF {α : Type} (R : Fin q.arities.length) (ys : Fin (arity q R) → α)
    (b : α) : (KL q).Formula α :=
  (phiS R).formula fun i => Term.var (Fin.snoc (α := fun _ => α) ys b i)

open Term

/-- `G` is total. -/
noncomputable def kTot : (KL q).Sentence :=
  Formula.iAlls (Fin 1) (Formula.iExs (Fin 1) (gF (Sum.inl (Sum.inr 0)) (Sum.inr 0)))

/-- `G` is functional. -/
noncomputable def kFun : (KL q).Sentence :=
  Formula.iAlls (Fin 3)
    ((gF (Sum.inr 0) (Sum.inr 1) ⊓ gF (Sum.inr 0) (Sum.inr 2)) ⟹
      Term.equal (var (Sum.inr 1)) (var (Sum.inr 2)))

/-- The valuation satisfies the head constraints. -/
noncomputable def kHead : (KL q).Sentence :=
  Formula.iAlls (Fin 2)
    (ansS.formula₂ (var (Sum.inr 0)) (var (Sum.inr 1)) ⟹ gF (Sum.inr 0) (Sum.inr 1))

/-- Every atom over `R` whose image is missing is assigned a marked element. -/
noncomputable def kMiss (R : Fin q.arities.length) : (KL q).Sentence :=
  Formula.iAlls (Fin (arity q R) ⊕ Fin (arity q R))
    ((((atomS R).formula (fun i => var (Sum.inr (Sum.inl i))) ⊓
      Formula.iInf (fun i => gF (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr i)))) ⊓
      ∼ ((factS R).formula (fun i => var (Sum.inr (Sum.inr i))))) ⟹
      Formula.iExs (Fin 1) (boundS.formula₁ (var (Sum.inr 0)) ⊓
        phiF R (fun i => Sum.inl (Sum.inr (Sum.inl i))) (Sum.inr 0)))

/-- Two atoms sharing a marked element have the same image. -/
noncomputable def kInj (R R' : Fin q.arities.length) : (KL q).Sentence :=
  Formula.iAlls ((Fin (arity q R) ⊕ Fin (arity q R')) ⊕ Fin 1)
    ((phiF R (fun i => Sum.inr (Sum.inl (Sum.inl i))) (Sum.inr (Sum.inr 0)) ⊓
      phiF R' (fun i => Sum.inr (Sum.inl (Sum.inr i))) (Sum.inr (Sum.inr 0))) ⟹
     if R = R' then
       Formula.iInf (fun p : Fin (arity q R) × Fin (arity q R') =>
        if (p.1 : ℕ) = p.2 then
          Formula.iExs (Fin 1)
            (gF (Sum.inl (Sum.inr (Sum.inl (Sum.inl p.1)))) (Sum.inr 0) ⊓
              gF (Sum.inl (Sum.inr (Sum.inl (Sum.inr p.2)))) (Sum.inr 0))
        else ⊤)
     else ⊥)

/-- The kernel. -/
noncomputable def kernel : (KL q).Sentence :=
  kTot ⊓ kFun ⊓ kHead ⊓ Formula.iInf (fun R => kMiss R) ⊓
    Formula.iInf (fun p : Fin q.arities.length × Fin q.arities.length => kInj p.1 p.2)

/-! ### Realization -/

variable {A : Type} [(L q).Structure A] (ρ : (blk q).Assignment A)

/-- Realization under an assignment of the block. -/
abbrev KRealize (φ : (KL q).Sentence) : Prop :=
  @Sentence.Realize (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) φ

/-- `G x c` under `ρ`. -/
def Gr (x c : A) : Prop := ρ none ![x, c]

/-- `Φ_R y b` under `ρ`. -/
def Phr (R : Fin q.arities.length) (y : Fin (arity q R) → A) (b : A) : Prop :=
  ρ (some R) (Fin.snoc (α := fun _ => A) y b)

section RelMaps
variable {n : ℕ}

theorem relMap_atomS (R : Fin q.arities.length) (w : Fin (arity q R) → A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) _ (atomS R) w ↔
      RelMap (atomSym R) w := Iff.rfl

theorem relMap_factS (R : Fin q.arities.length) (w : Fin (arity q R) → A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) _ (factS R) w ↔
      RelMap (factSym R) w := Iff.rfl

theorem relMap_ansS (w : Fin 2 → A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) _ ansS w ↔
      RelMap (ansSym (q := q)) w := Iff.rfl

theorem relMap_boundS (w : Fin 1 → A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) _ boundS w ↔
      RelMap (boundSym (q := q)) w := Iff.rfl

end RelMaps

section
variable {α : Type} (v : α → A)

theorem realize_gF (x c : α) :
    @Formula.Realize (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) α (gF x c) v ↔
      Gr ρ (v x) (v c) := by
  let := (blk q).structure ρ
  unfold gF
  rw [Formula.realize_rel₂]
  exact Iff.rfl

theorem realize_phiF (R : Fin q.arities.length) (ys : Fin (arity q R) → α) (b : α) :
    @Formula.Realize (KL q) A (@sumStructure _ _ A _ ((blk q).structure ρ)) α (phiF R ys b) v ↔
      Phr ρ R (fun i => v (ys i)) (v b) := by
  let := (blk q).structure ρ
  unfold phiF
  rw [Formula.realize_rel]
  unfold Phr
  have : (fun i => v (Fin.snoc (α := fun _ => α) ys b i)) =
      Fin.snoc (α := fun _ => A) (fun i => v (ys i)) (v b) :=
    Fin.comp_snoc v ys b
  simp only [Term.realize_var]
  rw [this]
  exact Iff.rfl

end

theorem realize_kTot : KRealize ρ kTot ↔ ∀ x : A, ∃ c, Gr ρ x c := by
  let := (blk q).structure ρ
  unfold KRealize kTot
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs, realize_gF,
    Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h x
    obtain ⟨c, hc⟩ := h (fun _ => x)
    exact ⟨c 0, hc⟩
  · intro h i
    obtain ⟨c, hc⟩ := h (i 0)
    exact ⟨fun _ => c, hc⟩

theorem realize_kFun : KRealize ρ kFun ↔ ∀ x c c' : A, Gr ρ x c → Gr ρ x c' → c = c' := by
  let := (blk q).structure ρ
  unfold KRealize kFun
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    realize_gF, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  constructor
  · intro h x c c' h1 h2
    exact h ![x, c, c'] ⟨h1, h2⟩
  · intro h i hi
    exact h (i 0) (i 1) (i 2) hi.1 hi.2

theorem realize_kHead : KRealize ρ kHead ↔
    ∀ x c : A, RelMap (ansSym (q := q)) ![x, c] → Gr ρ x c := by
  let := (blk q).structure ρ
  unfold KRealize kHead
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₂,
    realize_gF, Term.realize_var, Sum.elim_inr, relMap_ansS]
  constructor
  · intro h x c hxc
    exact h ![x, c] hxc
  · intro h i hi
    exact h (i 0) (i 1) hi

theorem realize_kMiss (R : Fin q.arities.length) : KRealize ρ (kMiss R) ↔
    ∀ (y c : Fin (arity q R) → A), RelMap (atomSym R) y → (∀ i, Gr ρ (y i) (c i)) →
      ¬ RelMap (factSym R) c → ∃ b, RelMap (boundSym (q := q)) ![b] ∧ Phr ρ R y b := by
  let := (blk q).structure ρ
  unfold KRealize kMiss
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_not, Formula.realize_rel, Formula.realize_rel₁,
    Formula.realize_iExs, realize_gF, realize_phiF, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    relMap_atomS, relMap_factS, relMap_boundS]
  constructor
  · intro h y c hy hc hf
    obtain ⟨b, hb1, hb2⟩ := h (Sum.elim y c) ⟨⟨hy, hc⟩, hf⟩
    exact ⟨b 0, hb1, hb2⟩
  · intro h i hi
    obtain ⟨b, hb1, hb2⟩ := h (fun j => i (Sum.inl j)) (fun j => i (Sum.inr j)) hi.1.1 hi.1.2 hi.2
    exact ⟨fun _ => b, hb1, hb2⟩

theorem realize_kInj (R R' : Fin q.arities.length) : KRealize ρ (kInj R R') ↔
    ∀ (y : Fin (arity q R) → A) (y' : Fin (arity q R') → A) (b : A),
      Phr ρ R y b → Phr ρ R' y' b → R = R' ∧
        ∀ (i : Fin (arity q R)) (j : Fin (arity q R')), (i : ℕ) = j →
          ∃ c, Gr ρ (y i) c ∧ Gr ρ (y' j) c := by
  let := (blk q).structure ρ
  unfold KRealize kInj
  by_cases hR : R = R'
  · subst hR
    simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
      realize_phiF, Sum.elim_inr, ↓reduceIte, Formula.realize_iInf, true_and]
    constructor
    · intro h y y' b h1 h2 i j hij
      have := h (Sum.elim (Sum.elim y y') (fun _ => b)) ⟨h1, h2⟩ (i, j)
      simp only [hij, ↓reduceIte, Formula.realize_iExs, Formula.realize_inf, realize_gF,
        Sum.elim_inr, Sum.elim_inl] at this
      obtain ⟨c, hc1, hc2⟩ := this
      exact ⟨c 0, hc1, hc2⟩
    · intro h v hv p
      obtain ⟨i, j⟩ := p
      by_cases hij : (i : ℕ) = j
      · simp only [hij, ↓reduceIte, Formula.realize_iExs, Formula.realize_inf, realize_gF,
          Sum.elim_inr, Sum.elim_inl]
        obtain ⟨c, hc1, hc2⟩ := h _ _ _ hv.1 hv.2 i j hij
        exact ⟨fun _ => c, hc1, hc2⟩
      · simp only [hij, ↓reduceIte]
        exact BoundedFormula.realize_top.mpr trivial
  · simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
      realize_phiF, Sum.elim_inr, hR, ↓reduceIte, Formula.realize_bot, false_and,
      imp_false, not_and]
    constructor
    · intro h y y' b h1 h2
      exact absurd h2 (h (Sum.elim (Sum.elim y y') (fun _ => b)) h1)
    · intro h v h1 h2
      exact h _ _ _ h1 h2

theorem realize_kernel : KRealize ρ kernel ↔
    (∀ x : A, ∃ c, Gr ρ x c) ∧ (∀ x c c' : A, Gr ρ x c → Gr ρ x c' → c = c') ∧
    (∀ x c : A, RelMap (ansSym (q := q)) ![x, c] → Gr ρ x c) ∧
    (∀ R (y c : Fin (arity q R) → A), RelMap (atomSym R) y → (∀ i, Gr ρ (y i) (c i)) →
      ¬ RelMap (factSym R) c → ∃ b, RelMap (boundSym (q := q)) ![b] ∧ Phr ρ R y b) ∧
    (∀ R R' (y : Fin (arity q R) → A) (y' : Fin (arity q R') → A) (b : A),
      Phr ρ R y b → Phr ρ R' y' b → R = R' ∧
        ∀ (i : Fin (arity q R)) (j : Fin (arity q R')), (i : ℕ) = j →
          ∃ c, Gr ρ (y i) c ∧ Gr ρ (y' j) c) := by
  have e1 : KRealize ρ kernel ↔ KRealize ρ kTot ∧ KRealize ρ kFun ∧ KRealize ρ kHead ∧
      (∀ R, KRealize ρ (kMiss R)) ∧
      (∀ p : Fin q.arities.length × Fin q.arities.length, KRealize ρ (kInj p.1 p.2)) := by
    let := (blk q).structure ρ
    simp only [KRealize, kernel, Sentence.Realize, Formula.realize_inf, Formula.realize_iInf,
      and_assoc]
  rw [e1, realize_kTot, realize_kFun, realize_kHead]
  simp only [realize_kMiss, realize_kInj, Prod.forall]

variable (q) in
/-- **`MA^PJ_bound` is `Σ₁`-definable.** -/
theorem problem_sigmaSODefinable : SigmaSODefinable 1 (problem q) := by
  refine ⟨[blk q], rfl, kernel, ?_⟩
  intro A _ _ _
  change Holds q A ↔ ∃ ρ : (blk q).Assignment A, KRealize ρ kernel
  rw [holds_iff_cert]
  constructor
  · rintro ⟨g, Φ, hhead, hmiss, hinj⟩
    let ρ : (blk q).Assignment A := fun i => match i with
      | none => fun (w : Fin 2 → A) => g (w 0) = w 1
      | some R => fun (w : Fin (arity q R + 1) → A) => Φ R (Fin.init w) (w (Fin.last _))
    have hG : ∀ x c, Gr ρ x c ↔ g x = c := fun x c => Iff.rfl
    have hP : ∀ R y b, Phr ρ R y b ↔ Φ R y b := by
      intro R y b
      change Φ R (Fin.init (Fin.snoc (α := fun _ => A) y b))
        (Fin.snoc (α := fun _ => A) y b (Fin.last _)) ↔ _
      rw [Fin.init_snoc, Fin.snoc_last]
    refine ⟨ρ, (realize_kernel ρ).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x
      exact ⟨g x, (hG _ _).mpr rfl⟩
    · intro x c c' h1 h2
      rw [hG] at h1 h2
      rw [← h1, ← h2]
    · intro x c h
      exact (hG _ _).mpr (hhead x c h)
    · intro R y c hy hc hf
      have : g ∘ y = c := funext fun i => (hG _ _).mp (hc i)
      obtain ⟨b, hb, hΦ⟩ := hmiss R y hy (this ▸ hf)
      exact ⟨b, hb, (hP _ _ _).mpr hΦ⟩
    · intro R R' y y' b h1 h2
      obtain ⟨hRR, hyy⟩ := hinj R R' y y' b ((hP _ _ _).mp h1) ((hP _ _ _).mp h2)
      exact ⟨hRR, fun i j hij => ⟨g (y i), (hG _ _).mpr rfl, (hG _ _).mpr (hyy i j hij).symm⟩⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨htot, hfun, hhead, hmiss, hinj⟩ := (realize_kernel ρ).mp hρ
    choose g hg using htot
    have hG : ∀ x c, Gr ρ x c ↔ g x = c :=
      fun x c => ⟨fun h => hfun _ _ _ (hg x) h, fun h => h ▸ hg x⟩
    refine ⟨g, Phr ρ, fun x c h => (hG _ _).mp (hhead x c h),
      fun R y hy hf => hmiss R y (g ∘ y) hy (fun i => hg _) hf, fun R R' y y' b h1 h2 => ?_⟩
    obtain ⟨hRR, hyy⟩ := hinj R R' y y' b h1 h2
    refine ⟨hRR, fun i j hij => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := hyy i j hij
    rw [(hG _ _).mp hc1, (hG _ _).mp hc2]

/-- **`MA^PJ_bound` is in NP**, on well-formed structures, for every schema. -/
theorem mem_NP (q : Param) : (wellFormed q ⊓ problem q) ∈ NP :=
  (problem_sigmaSODefinable q).inf_ofSentence (wfSentence q)

end Proof
