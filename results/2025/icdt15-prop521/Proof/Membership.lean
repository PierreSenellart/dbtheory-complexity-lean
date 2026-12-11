import Proof.Rel
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.SecondOrderLift
import DescriptiveComplexity.Syntax

/-!
# Membership in `Π₂ᵖ`

The yes-instances are defined by a `∀∃` second-order sentence: for all valuations `H` of
one query (given by their graphs) and all injections `F` of the facts of its image into the
unit elements minus one, there is a valuation `G` of the other query mapping it into the
image, with matching heads; and symmetrically. This is the "co-guess an instance with fewer
than `k` facts and check that the queries agree on it" of the paper's proof, the instance
being a homomorphic image of one of the queries.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

open FirstOrder Language Structure Spec Problem DescriptiveComplexity

namespace Proof

/-! ### The blocks and the vocabulary of the kernel -/

/-- The universal block: `H₁, F₁, H₂, F₂`. -/
def B1 : SOBlock where
  ι := Fin 4
  arity := fun _ => 2

/-- The existential block: `G₁, G₂`. -/
def B2 : SOBlock where
  ι := Fin 2
  arity := fun _ => 2

/-- The vocabulary of the kernel. -/
abbrev KL : Language := (Spec.L.sum B1.lang).sum B2.lang

/-- A symbol of the base vocabulary, in the kernel. -/
def base {n : ℕ} (r : Spec.L.Relations n) : KL.Relations n := Sum.inl (Sum.inl r)
/-- A relation variable of the universal block. -/
def v1 (i : Fin 4) : KL.Relations 2 := Sum.inl (Sum.inr ⟨i, rfl⟩)
/-- A relation variable of the existential block. -/
def v2 (i : Fin 2) : KL.Relations 2 := Sum.inr ⟨i, rfl⟩

@[simp] theorem forall_fin1_fun {M : Type} {P : (Fin 1 → M) → Prop} :
    (∀ i : Fin 1 → M, P i) ↔ ∀ x : M, P (fun _ => x) :=
  ⟨fun h x => h _, fun h i => by
    have e : (fun _ => i 0) = i := funext fun j => by rw [Subsingleton.elim j 0]
    exact e ▸ h (i 0)⟩

@[simp] theorem exists_fin1_fun {M : Type} {P : (Fin 1 → M) → Prop} :
    (∃ i : Fin 1 → M, P i) ↔ ∃ x : M, P (fun _ => x) :=
  ⟨fun ⟨i, h⟩ => ⟨i 0, by
    have e : (fun _ => i 0) = i := funext fun j => by rw [Subsingleton.elim j 0]
    exact e ▸ h⟩, fun ⟨x, h⟩ => ⟨_, h⟩⟩

/-! ### The kernel -/

/-- `H` is the graph of a function on the variables. -/
noncomputable def funF (H : KL.Relations 2) : KL.Sentence :=
  fo% (∀ x, (base sdVar)(x) → ∃ y, (H)(x, y)) ∧
    (∀ x, ∀ y, ∀ z, (H)(x, y) ∧ (H)(x, z) → y ≐ z)

/-- The atom `a` under `G` and the atom `b` under `H` have the same image. -/
noncomputable def matchF {α : Type} (G H : KL.Relations 2) (a b : α) : KL.Formula α :=
  fo%[a, b] (∃ r, (base sdAtomRel)(a, r) ∧ (base sdAtomRel)(b, r)) ∧
    (∀ j, (∃ v, (base sdArg)(a, j, v)) ↔ (∃ w, (base sdArg)(b, j, w))) ∧
    (∀ j, ∀ v, ∀ w, ∀ y, ∀ z,
      (base sdArg)(a, j, v) ∧ (base sdArg)(b, j, w) ∧ (G)(v, y) ∧ (H)(w, z) → y ≐ z)

/-- The image of the atoms `PR` under `H` has fewer facts than there are unit elements. -/
noncomputable def smallF (PR : KL.Relations 1) (H F : KL.Relations 2) : KL.Sentence :=
  fo% (∀ b, (PR)(b) → ∃ u, (F)(b, u)) ∧
    (∀ b, ∀ u, ∀ w, (F)(b, u) ∧ (F)(b, w) → u ≐ w) ∧
    (∃ o, (base sdUnit)(o) ∧ ∀ b, ∀ u, (PR)(b) ∧ (F)(b, u) → (base sdUnit)(u) ∧ ¬ u ≐ o) ∧
    (∀ b, ∀ c, ∀ u, (PR)(b) ∧ (PR)(c) ∧ (F)(b, u) ∧ (F)(c, u) → (matchF H H)⟨b, c⟩)

/-- The heads under `G` and `H` agree. -/
noncomputable def headF (HL HR G H : KL.Relations 2) : KL.Sentence :=
  fo% (∀ j, (∃ v, (HL)(j, v)) ↔ (∃ w, (HR)(j, w))) ∧
    (∀ j, ∀ v, ∀ w, ∀ y, ∀ z, (HL)(j, v) ∧ (HR)(j, w) ∧ (G)(v, y) ∧ (H)(w, z) → y ≐ z)

/-- `G` maps the atoms `PL` into the image of the atoms `PR` under `H`. -/
noncomputable def atomsF (PL PR : KL.Relations 1) (H G : KL.Relations 2) : KL.Sentence :=
  fo% ∀ a, (PL)(a) → ∃ b, (PR)(b) ∧ (matchF G H)⟨a, b⟩

/-- One direction of the kernel. -/
noncomputable def dirF (PL PR : KL.Relations 1) (HL HR H F G : KL.Relations 2) : KL.Sentence :=
  (funF H ⊓ smallF PR H F) ⟹ (funF G ⊓ (atomsF PL PR H G ⊓ headF HL HR G H))

/-- The kernel. -/
noncomputable def kernel : KL.Sentence :=
  dirF (base sdAtomL) (base sdAtomR) (base sdHeadL) (base sdHeadR) (v1 0) (v1 1) (v2 0) ⊓
    dirF (base sdAtomR) (base sdAtomL) (base sdHeadR) (base sdHeadL) (v1 2) (v1 3) (v2 1)

/-- Structural well-formedness, as a first-order sentence. -/
noncomputable def wffSentence : Spec.L.Sentence :=
  fo% (∀ a, ∀ b, ∀ r, sdAtomRel(a, r) ∧ sdAtomRel(b, r) →
      ∀ j, ((∃ v, sdArg(a, j, v)) ↔ (∃ w, sdArg(b, j, w)))) ∧
    (∀ j, ∀ v, sdHeadL(j, v) → ∃ a, ∃ k, sdAtomL(a) ∧ sdArg(a, k, v)) ∧
    (∀ j, ∀ v, sdHeadR(j, v) → ∃ a, ∃ k, sdAtomR(a) ∧ sdArg(a, k, v)) ∧
    (∀ j, (∃ v, sdHeadL(j, v)) ↔ (∃ w, sdHeadR(j, w)))

theorem realize_wffSentence {A : Type} [Spec.L.Structure A] : A ⊨ wffSentence ↔ WFF A := by
  simp only [wffSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    forall_fin1_fun, exists_fin1_fun, realize_rel₃, and_imp]
  exact Iff.rfl

/-! ### Realization of the kernel -/

section Realize

variable {A : Type} [inst : Spec.L.Structure A] (ρ1 : B1.Assignment A) (ρ2 : B2.Assignment A)

/-- The structure of the kernel. -/
abbrev kStr : KL.Structure A :=
  @sumStructure _ _ A (@sumStructure _ _ A inst (B1.structure ρ1)) (B2.structure ρ2)

/-- The relation of a binary symbol of the kernel. -/
def R2 (s : KL.Relations 2) : A → A → Prop := fun x y => @RelMap KL A (kStr ρ1 ρ2) _ s ![x, y]

/-- The relation of a unary symbol of the kernel. -/
def R1 (s : KL.Relations 1) : A → Prop := fun x => @RelMap KL A (kStr ρ1 ρ2) _ s ![x]

theorem realize_funF (H : KL.Relations 2) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (funF H) ↔ FunR (R2 ρ1 ρ2 H) := by
  letI := kStr ρ1 ρ2
  simp only [funF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    forall_fin1_fun, exists_fin1_fun, realize_rel₃, and_imp]
  exact Iff.rfl

theorem realize_matchF {α : Type} (G H : KL.Relations 2) (a b : α) (w : α → A) :
    @Formula.Realize KL A (kStr ρ1 ρ2) α (matchF G H a b) w ↔
      Match (R2 ρ1 ρ2 G) (R2 ρ1 ρ2 H) (w a) (w b) := by
  letI := kStr ρ1 ρ2
  simp only [matchF, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    forall_fin1_fun, exists_fin1_fun, realize_rel₃, and_imp]
  exact Iff.rfl

theorem realize_smallF (PR : KL.Relations 1) (H F : KL.Relations 2) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (smallF PR H F) ↔
      SmallR (R1 ρ1 ρ2 PR) (R2 ρ1 ρ2 H) (R2 ρ1 ρ2 F) := by
  letI := kStr ρ1 ρ2
  simp only [smallF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Formula.realize_not, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, forall_fin1_fun, exists_fin1_fun, realize_rel₃, and_imp,
    realize_matchF]
  exact Iff.rfl

theorem realize_headF (HL HR G H : KL.Relations 2) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (headF HL HR G H) ↔
      HeadMatch (R2 ρ1 ρ2 HL) (R2 ρ1 ρ2 HR) (R2 ρ1 ρ2 G) (R2 ρ1 ρ2 H) := by
  letI := kStr ρ1 ρ2
  simp only [headF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    forall_fin1_fun, exists_fin1_fun, realize_rel₃, and_imp]
  exact Iff.rfl

theorem realize_atomsF (PL PR : KL.Relations 1) (H G : KL.Relations 2) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (atomsF PL PR H G) ↔
      ∀ a, R1 ρ1 ρ2 PL a → ∃ b, R1 ρ1 ρ2 PR b ∧ Match (R2 ρ1 ρ2 G) (R2 ρ1 ρ2 H) a b := by
  letI := kStr ρ1 ρ2
  simp only [atomsF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, Formula.realize_rel₁,
    Formula.realize_rel₂, Formula.realize_equal, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    forall_fin1_fun, exists_fin1_fun, realize_rel₃, and_imp, realize_matchF]
  exact Iff.rfl

theorem realize_dirF (PL PR : KL.Relations 1) (HL HR H F G : KL.Relations 2) :
    @Sentence.Realize KL A (kStr ρ1 ρ2) (dirF PL PR HL HR H F G) ↔
      (FunR (R2 ρ1 ρ2 H) → SmallR (R1 ρ1 ρ2 PR) (R2 ρ1 ρ2 H) (R2 ρ1 ρ2 F) →
        ConclR (R1 ρ1 ρ2 PL) (R1 ρ1 ρ2 PR) (R2 ρ1 ρ2 HL) (R2 ρ1 ρ2 HR) (R2 ρ1 ρ2 H)
          (R2 ρ1 ρ2 G)) := by
  letI := kStr ρ1 ρ2
  unfold dirF
  rw [Sentence.Realize, Formula.realize_imp, Formula.realize_inf, Formula.realize_inf,
    Formula.realize_inf]
  rw [← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize, ← Sentence.Realize,
    ← Sentence.Realize, realize_funF, realize_funF, realize_smallF, realize_atomsF,
    realize_headF, ConclR, and_imp]

theorem realize_kernel :
    @Sentence.Realize KL A (kStr ρ1 ρ2) kernel ↔
      (FunR (R2 ρ1 ρ2 (v1 0)) → SmallR (R1 ρ1 ρ2 (base sdAtomR)) (R2 ρ1 ρ2 (v1 0)) (R2 ρ1 ρ2 (v1 1)) →
        ConclR (R1 ρ1 ρ2 (base sdAtomL)) (R1 ρ1 ρ2 (base sdAtomR)) (R2 ρ1 ρ2 (base sdHeadL))
          (R2 ρ1 ρ2 (base sdHeadR)) (R2 ρ1 ρ2 (v1 0)) (R2 ρ1 ρ2 (v2 0))) ∧
      (FunR (R2 ρ1 ρ2 (v1 2)) → SmallR (R1 ρ1 ρ2 (base sdAtomL)) (R2 ρ1 ρ2 (v1 2)) (R2 ρ1 ρ2 (v1 3)) →
        ConclR (R1 ρ1 ρ2 (base sdAtomR)) (R1 ρ1 ρ2 (base sdAtomL)) (R2 ρ1 ρ2 (base sdHeadR))
          (R2 ρ1 ρ2 (base sdHeadL)) (R2 ρ1 ρ2 (v1 2)) (R2 ρ1 ρ2 (v2 1))) := by
  letI := kStr ρ1 ρ2
  unfold kernel
  rw [Sentence.Realize, Formula.realize_inf, ← Sentence.Realize, ← Sentence.Realize,
    realize_dirF, realize_dirF]

end Realize

/-- The universal assignment built from four relations. -/
def asg1 {A : Type} (H₁ F₁ H₂ F₂ : A → A → Prop) : B1.Assignment A :=
  fun (i : Fin 4) (w : Fin 2 → A) => (![H₁, F₁, H₂, F₂] : Fin 4 → A → A → Prop) i (w 0) (w 1)

/-- The existential assignment built from two relations. -/
def asg2 {A : Type} (G₁ G₂ : A → A → Prop) : B2.Assignment A :=
  fun (i : Fin 2) (w : Fin 2 → A) => (![G₁, G₂] : Fin 2 → A → A → Prop) i (w 0) (w 1)

theorem forall_exists_iff {A : Type} [Spec.L.Structure A] :
    (∀ ρ1 : B1.Assignment A, ∃ ρ2 : B2.Assignment A, @Sentence.Realize KL A (kStr ρ1 ρ2) kernel) ↔
      DirR (fun a : A => AtomL a) (fun a => AtomR a) (fun j v => HeadL j v) (fun j v => HeadR j v) ∧
      DirR (fun a : A => AtomR a) (fun a => AtomL a) (fun j v => HeadR j v) (fun j v => HeadL j v) := by
  simp only [realize_kernel]
  constructor
  · intro h
    constructor
    · intro H F hH hS
      obtain ⟨ρ2, h1, -⟩ := h (asg1 H F H F)
      exact ⟨_, h1 hH hS⟩
    · intro H F hH hS
      obtain ⟨ρ2, -, h2⟩ := h (asg1 H F H F)
      exact ⟨_, h2 hH hS⟩
  · rintro ⟨d1, d2⟩ ρ1
    classical
    have e1 : ∃ G : A → A → Prop, FunR (fun x y => ρ1 (0 : Fin 4) ![x, y]) →
        SmallR (fun a : A => AtomR a) (fun x y => ρ1 (0 : Fin 4) ![x, y]) (fun x y => ρ1 (1 : Fin 4) ![x, y]) →
        ConclR (fun a : A => AtomL a) (fun a => AtomR a) (fun j v => HeadL j v)
          (fun j v => HeadR j v) (fun x y => ρ1 (0 : Fin 4) ![x, y]) G := by
      by_cases hc : FunR (fun x y => ρ1 (0 : Fin 4) ![x, y]) ∧
          SmallR (fun a : A => AtomR a) (fun x y => ρ1 (0 : Fin 4) ![x, y]) (fun x y => ρ1 (1 : Fin 4) ![x, y])
      · obtain ⟨G, hG⟩ := d1 _ _ hc.1 hc.2
        exact ⟨G, fun _ _ => hG⟩
      · exact ⟨fun _ _ => True, fun a b => absurd ⟨a, b⟩ hc⟩
    have e2 : ∃ G : A → A → Prop, FunR (fun x y => ρ1 (2 : Fin 4) ![x, y]) →
        SmallR (fun a : A => AtomL a) (fun x y => ρ1 (2 : Fin 4) ![x, y]) (fun x y => ρ1 (3 : Fin 4) ![x, y]) →
        ConclR (fun a : A => AtomR a) (fun a => AtomL a) (fun j v => HeadR j v)
          (fun j v => HeadL j v) (fun x y => ρ1 (2 : Fin 4) ![x, y]) G := by
      by_cases hc : FunR (fun x y => ρ1 (2 : Fin 4) ![x, y]) ∧
          SmallR (fun a : A => AtomL a) (fun x y => ρ1 (2 : Fin 4) ![x, y]) (fun x y => ρ1 (3 : Fin 4) ![x, y])
      · obtain ⟨G, hG⟩ := d2 _ _ hc.1 hc.2
        exact ⟨G, fun _ _ => hG⟩
      · exact ⟨fun _ _ => True, fun a b => absurd ⟨a, b⟩ hc⟩
    obtain ⟨G₁, hG₁⟩ := e1
    obtain ⟨G₂, hG₂⟩ := e2
    exact ⟨asg2 G₁ G₂, hG₁, hG₂⟩

/-! ### The instance read off a structure -/

section ReadInst

variable (A : Type) [Spec.L.Structure A] [Fintype A]
  [∀ {n : ℕ} (R : Spec.L.Relations n) (x : Fin n → A), Decidable (RelMap R x)]

/-- The instance read off a finite structure. -/
noncomputable def readInst : Instance :=
  ⟨⟨readList fun j v : A => HeadL j v,
      ((Finset.univ.filter fun a : A => AtomL a).toList.map readAtom)⟩,
    ⟨readList fun j v : A => HeadR j v,
      ((Finset.univ.filter fun a : A => AtomR a).toList.map readAtom)⟩, numUnits A⟩

theorem reads_readInst : Reads A (readInst A) := by
  refine ⟨rfl, rfl, fun α => ?_, fun α => ?_, rfl⟩ <;> simp [readInst]

end ReadInst

/-- On a well-formed finite nonempty structure, `problem` is the conjunction of structural
well-formedness and the two relational directions. -/
theorem problem_iff_dirR {A : Type} [Spec.L.Structure A] [Finite A] [Nonempty A] (hwf : WF A) :
    problem A ↔ WFF A ∧
      DirR (fun a : A => AtomL a) (fun a => AtomR a) (fun j v => HeadL j v) (fun j v => HeadR j v) ∧
      DirR (fun a : A => AtomR a) (fun a => AtomL a) (fun j v => HeadR j v) (fun j v => HeadL j v) := by
  classical
  letI := Fintype.ofFinite A
  rw [problem_iff (reads_readInst A), isYes_iff_struct hwf (reads_readInst A),
    c1_iff_dirR hwf (listHL hwf) (listHR hwf) (fun a h => Or.inl h) (fun a h => Or.inr h),
    c1_iff_dirR hwf (listHR hwf) (listHL hwf) (fun a h => Or.inr h) (fun a h => Or.inl h)]

/-- The kernel, as a sentence of the expanded vocabulary. -/
noncomputable def kernel' : (soLang Spec.L [B1, B2]).Sentence := kernel

/-- **Membership in `Π₂ᵖ`.** -/
theorem mem_piP : (wellFormed ⊓ problem) ∈ PiP 2 := by
  let χ : Spec.L.Sentence := wfSentence ⊓ wffSentence
  refine ⟨[B1, B2], rfl, (soLangEmbed [B1, B2] Spec.L).onSentence χ ⊓
    ((soLangEmbed [B1, B2] Spec.L).onSentence χ ⟹ kernel'),
    ?_⟩
  intro A _ _ _
  rw [sorealize_inf_embed, sorealize_imp_embed]
  classical
  letI := Fintype.ofFinite A
  have hχ : A ⊨ χ ↔ WF A ∧ WFF A := by
    rw [Sentence.realize_inf, realize_wfSentence, realize_wffSentence]
  rw [hχ, DecisionProblem.min_holds]
  change (A ⊨ wfSentence ∧ problem A) ↔ _
  rw [realize_wfSentence]
  change _ ↔ _ ∧ (_ → ∀ ρ1 : B1.Assignment A, ∃ ρ2 : B2.Assignment A,
    @Sentence.Realize KL A (kStr ρ1 ρ2) kernel)
  rw [forall_exists_iff]
  by_cases hwf : WF A
  · rw [problem_iff_dirR hwf]
    tauto
  · tauto

end Proof
