module

public import DescriptiveComplexity.TransitiveClosureSentenceDecide
public import DescriptiveComplexity.TransitiveClosureReductionClosure
public import DescriptiveComplexity.ImmermanSzelepcsenyi
import all DescriptiveComplexity.TransitiveClosureDecide
import all DescriptiveComplexity.TransitiveClosureDecideReach
import all DescriptiveComplexity.TransitiveClosureFlatten
import all DescriptiveComplexity.TransitiveClosureSentenceDecide

/-!
# A small FO(TC) syntax, every formula of which has a decider

`GQLProof.Fml L β` is first-order logic over a relational vocabulary `L` with
free variables `β`, extended with a transitive-closure operator (`tc`) whose
step formula is closed. Every formula is decided by a
`DescriptiveComplexity.Decider` (`GQLProof.Fml.exists_decider`); this is
Immerman's normal form, obtained from the library's algebra of walks. A
sentence of this logic therefore defines an NL problem
(`GQLProof.Fml.mem_NL`).
-/

@[expose] public section

namespace GQLProof

open FirstOrder Language Structure DescriptiveComplexity

/-- FO(TC) formulas over `L` with free variables in `β`. -/
inductive Fml (L : Language.{0, 0}) : Type → Type 1 where
  /-- A first-order formula of the vocabulary. -/
  | fo {β : Type} (φ : L.Formula β) : Fml L β
  /-- Negation. -/
  | not {β : Type} (φ : Fml L β) : Fml L β
  /-- Conjunction. -/
  | and {β : Type} (φ ψ : Fml L β) : Fml L β
  /-- Existential quantification over a tuple of `k` fresh variables. -/
  | ex {β : Type} (k : ℕ) (φ : Fml L (β ⊕ Fin k)) : Fml L β
  /-- Renaming of the free variables. -/
  | sub {β γ : Type} (φ : Fml L γ) (f : γ → β) : Fml L β
  /-- Reflexive-transitive closure of a closed step formula on `k`-tuples,
  between the tuples `x` and `y`. -/
  | tc {β : Type} (k : ℕ) (φ : Fml L (Fin k ⊕ Fin k)) (x y : Fin k → β) : Fml L β

namespace Fml

variable {L : Language.{0, 0}}

/-- Semantics. -/
def eval {A : Type} [L.Structure A] : {β : Type} → Fml L β → (β → A) → Prop
  | _, .fo φ, v => φ.Realize v
  | _, .not φ, v => ¬ φ.eval v
  | _, .and φ ψ, v => φ.eval v ∧ ψ.eval v
  | _, .ex k φ, v => ∃ w : Fin k → A, φ.eval (Sum.elim v w)
  | _, .sub φ f, v => φ.eval (v ∘ f)
  | _, .tc k φ x y, v =>
      Relation.ReflTransGen (fun a b : Fin k → A => φ.eval (Sum.elim a b)) (v ∘ x) (v ∘ y)

/-! ### Derived connectives -/

/-- Falsity. -/
noncomputable def fls {β : Type} : Fml L β := .fo ⊥
/-- Truth. -/
noncomputable def tru {β : Type} : Fml L β := .not fls
/-- Disjunction. -/
def or {β : Type} (φ ψ : Fml L β) : Fml L β := .not (.and (.not φ) (.not ψ))
/-- Implication. -/
def imp {β : Type} (φ ψ : Fml L β) : Fml L β := .not (.and φ (.not ψ))
/-- Equivalence. -/
def iff {β : Type} (φ ψ : Fml L β) : Fml L β := .and (imp φ ψ) (imp ψ φ)
/-- Universal quantification over a tuple. -/
def all {β : Type} (k : ℕ) (φ : Fml L (β ⊕ Fin k)) : Fml L β := .not (.ex k (.not φ))
/-- Existential quantification over one variable. -/
def ex1 {β : Type} (φ : Fml L (β ⊕ Unit)) : Fml L β :=
  .ex 1 (.sub φ (Sum.map id fun _ => 0))
/-- Universal quantification over one variable. -/
def all1 {β : Type} (φ : Fml L (β ⊕ Unit)) : Fml L β := .not (ex1 (.not φ))
/-- An atom. -/
noncomputable def rel {β : Type} {n : ℕ} (R : L.Relations n) (xs : Fin n → β) : Fml L β :=
  .fo (Relations.formula R fun i => Term.var (xs i))
/-- Equality of two variables. -/
noncomputable def eq {β : Type} (x y : β) : Fml L β := .fo (Term.equal (Term.var x) (Term.var y))
/-- Conjunction of a list. -/
noncomputable def andL {β : Type} : List (Fml L β) → Fml L β
  | [] => tru
  | φ :: l => .and φ (andL l)
/-- Disjunction of a list. -/
noncomputable def orL {β : Type} : List (Fml L β) → Fml L β
  | [] => fls
  | φ :: l => or φ (orL l)
/-- Conjunction of a family. -/
noncomputable def andF {β : Type} (n : ℕ) (φ : Fin n → Fml L β) : Fml L β := andL (List.ofFn φ)
/-- Disjunction of a family. -/
noncomputable def orF {β : Type} (n : ℕ) (φ : Fin n → Fml L β) : Fml L β := orL (List.ofFn φ)

section EvalLemmas

variable {A : Type} [L.Structure A] {β : Type} (v : β → A)

@[simp] theorem eval_fo (φ : L.Formula β) : (Fml.fo φ).eval v ↔ φ.Realize v := Iff.rfl
@[simp] theorem eval_not (φ : Fml L β) : (Fml.not φ).eval v ↔ ¬ φ.eval v := Iff.rfl
@[simp] theorem eval_and (φ ψ : Fml L β) : (Fml.and φ ψ).eval v ↔ φ.eval v ∧ ψ.eval v := Iff.rfl
@[simp] theorem eval_ex (k : ℕ) (φ : Fml L (β ⊕ Fin k)) :
    (Fml.ex k φ).eval v ↔ ∃ w : Fin k → A, φ.eval (Sum.elim v w) := Iff.rfl
@[simp] theorem eval_sub {γ : Type} (φ : Fml L γ) (f : γ → β) :
    (Fml.sub φ f).eval v ↔ φ.eval (v ∘ f) := Iff.rfl
@[simp] theorem eval_tc (k : ℕ) (φ : Fml L (Fin k ⊕ Fin k)) (x y : Fin k → β) :
    (Fml.tc k φ x y).eval v ↔
      Relation.ReflTransGen (fun a b : Fin k → A => φ.eval (Sum.elim a b)) (v ∘ x) (v ∘ y) :=
  Iff.rfl
@[simp] theorem eval_fls : (fls : Fml L β).eval v ↔ False := by
  simp [fls]
@[simp] theorem eval_tru : (tru : Fml L β).eval v ↔ True := by
  simp [tru]
@[simp] theorem eval_or (φ ψ : Fml L β) : (or φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  simp only [or, eval_not, eval_and]; tauto
@[simp] theorem eval_imp (φ ψ : Fml L β) : (imp φ ψ).eval v ↔ (φ.eval v → ψ.eval v) := by
  simp only [imp, eval_not, eval_and]; tauto
@[simp] theorem eval_iff (φ ψ : Fml L β) : (iff φ ψ).eval v ↔ (φ.eval v ↔ ψ.eval v) := by
  simp only [iff, eval_and, eval_imp]; tauto
@[simp] theorem eval_all (k : ℕ) (φ : Fml L (β ⊕ Fin k)) :
    (all k φ).eval v ↔ ∀ w : Fin k → A, φ.eval (Sum.elim v w) := by
  simp [all]
@[simp] theorem eval_ex1 (φ : Fml L (β ⊕ Unit)) :
    (ex1 φ).eval v ↔ ∃ a : A, φ.eval (Sum.elim v fun _ => a) := by
  simp only [ex1, eval_ex, eval_sub]
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w 0, ?_⟩
    convert h using 2
    funext i; rcases i with i | i <;> simp
  · rintro ⟨a, h⟩
    refine ⟨fun _ => a, ?_⟩
    convert h using 2
    funext i; rcases i with i | i <;> simp
@[simp] theorem eval_all1 (φ : Fml L (β ⊕ Unit)) :
    (all1 φ).eval v ↔ ∀ a : A, φ.eval (Sum.elim v fun _ => a) := by
  simp [all1]
@[simp] theorem eval_rel {n : ℕ} (R : L.Relations n) (xs : Fin n → β) :
    (rel R xs).eval v ↔ RelMap R (v ∘ xs) := by
  simp only [rel, eval_fo, Formula.realize_rel, Term.realize_var]; rfl
@[simp] theorem eval_eq (x y : β) : (eq x y : Fml L β).eval v ↔ v x = v y := by
  simp [eq]
@[simp] theorem eval_andL (l : List (Fml L β)) : (andL l).eval v ↔ ∀ φ ∈ l, φ.eval v := by
  induction l with
  | nil => simp [andL]
  | cons φ l ih => simp [andL, ih]
@[simp] theorem eval_orL (l : List (Fml L β)) : (orL l).eval v ↔ ∃ φ ∈ l, φ.eval v := by
  induction l with
  | nil => simp [orL]
  | cons φ l ih => simp [orL, ih]
@[simp] theorem eval_andF (n : ℕ) (φ : Fin n → Fml L β) :
    (andF n φ).eval v ↔ ∀ i, (φ i).eval v := by
  simp [andF]
@[simp] theorem eval_orF (n : ℕ) (φ : Fin n → Fml L β) :
    (orF n φ).eval v ↔ ∃ i, (φ i).eval v := by
  simp [orF]

end EvalLemmas

/-! ### The transitive-closure decider -/

section TC

variable (k : ℕ)

/-- The block with one relation variable, the step relation. -/
def stepBlock : SOBlock where
  ι := Unit
  arity := fun _ => k + k

/-- The outer walk: one mode, its step the block's relation variable. -/
@[reducible]
noncomputable def stepSpec : ParamTCSpec ((L.sum Language.order).sum (stepBlock k).lang) where
  Mode := Unit
  k := k
  par := 0
  step _ _ := Relations.formula (Sum.inr (⟨(), rfl⟩ : {i : Unit // k + k = k + k}))
    fun j => Term.var (Sum.inl (finSumFinEquiv.symm j))

/-- The structure interpreting the block by a given relation. -/
@[instance_reducible]
def blockStr {A : Type} (P : (Fin k → A) → (Fin k → A) → Prop) :
    (stepBlock k).lang.Structure A where
  funMap := fun f => Empty.elim f
  RelMap := fun {_} R w =>
    P (fun i => w (Fin.cast R.2 (Fin.castAdd k i))) (fun i => w (Fin.cast R.2 (Fin.natAdd k i)))

variable {k}

theorem stepSpec_stepAt {A : Type} [L.Structure A] [LinearOrder A]
    (P : (Fin k → A) → (Fin k → A) → Prop) (z : Fin 0 → A) (a b : (stepSpec (L := L) k).Node A) :
    (letI := blockStr k P
     (stepSpec (L := L) k).StepAt z a b) ↔ P a.2 b.2 := by
  let := blockStr k P
  change RelMap (L := (L.sum Language.order).sum (stepBlock k).lang)
    (Sum.inr (⟨(), rfl⟩ : {i : Unit // k + k = k + k})) _ ↔ _
  change P _ _ ↔ _
  apply iff_of_eq
  congr 1
  · funext i
    change Sum.elim a.2 b.2 (finSumFinEquiv.symm (Fin.castAdd k i)) = _
    simp
  · funext i
    change Sum.elim a.2 b.2 (finSumFinEquiv.symm (Fin.natAdd k i)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]; rfl

theorem stepSpec_reachAt {A : Type} [L.Structure A] [LinearOrder A]
    (P : (Fin k → A) → (Fin k → A) → Prop) (z : Fin 0 → A) (x y : Fin k → A) :
    (letI := blockStr k P
     (stepSpec (L := L) k).ReachAt z ((), x) ((), y)) ↔ Relation.ReflTransGen P x y := by
  let := blockStr k P
  constructor
  · intro h
    have : ∀ a b : (stepSpec (L := L) k).Node A, (stepSpec (L := L) k).ReachAt z a b →
        Relation.ReflTransGen P a.2 b.2 := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hcd ih => exact ih.tail ((stepSpec_stepAt P z _ _).mp hcd)
    exact this _ _ h
  · intro h
    refine Relation.ReflTransGen.lift (fun c : Fin k → A => (((), c) :
      (stepSpec (L := L) k).Node A)) (fun c d hcd => ?_) _ _ h
    exact (stepSpec_stepAt P z ((), c) ((), d)).mpr hcd

variable (D₀ : Decider L (Fin k ⊕ Fin k))

/-- The step deciders of the outer walk. -/
noncomputable def stepDs : (stepSpec (L := L) k).Mode → (stepSpec (L := L) k).Mode →
    Decider L ((Fin (stepSpec (L := L) k).k ⊕ Fin (stepSpec (L := L) k).k) ⊕
      Fin (stepSpec (L := L) k).par) :=
  fun _ _ => D₀.relabelPar Sum.inl

/-- The number of coordinates of the flat walk. -/
noncomputable abbrev NC : ℕ := Nat.card ((stepSpec (L := L) k).flat (stepDs D₀) false).Coord

/-- The flat walk, as a parameterized walk. -/
noncomputable abbrev flatW : ParamTCSpec (L.sum Language.order) :=
  ((stepSpec (L := L) k).flat (stepDs D₀) false).toParam

/-- The parameter type of the closure decider before quantifying the
encodings. -/
abbrev TCPar : Type := ((Fin k ⊕ Fin k) ⊕ Fin (NC D₀)) ⊕ Fin (NC D₀)

/-- The variables of the reachability decider. -/
noncomputable def tcReachVar : (flatW D₀).AtomPar → TCPar D₀ :=
  ParamTCSpec.pack (s := flatW D₀) (fun j => Sum.inl (Sum.inr j)) (fun j => Sum.inr j)
    (fun j => Fin.elim0 j)

/-- **The decider of the closure of a decided step**, at the two endpoints. -/
noncomputable def tcDecider : Decider L (Fin k ⊕ Fin k) :=
  Decider.exTup (NC D₀) (Decider.exTup (NC D₀)
    (Decider.seq
      (Decider.atom ((stepSpec (L := L) k).encF (stepDs D₀) (det := false)
        (fun i => (Sum.inl (Sum.inl (Sum.inl i)) : TCPar D₀))
        (fun j => Sum.inl (Sum.inr j))))
      (Decider.seq
        (Decider.atom ((stepSpec (L := L) k).encF (stepDs D₀) (det := false)
          (fun i => (Sum.inl (Sum.inl (Sum.inr i)) : TCPar D₀))
          (fun j => Sum.inr j)))
        (((flatW D₀).reachDecider (Sum.inl ()) (Sum.inl ())).relabelPar (tcReachVar D₀)))))

theorem decides_tcDecider {A : Type} [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A]
    (P : (Fin k → A) → (Fin k → A) → Prop)
    (hD₀ : ∀ x y : Fin k → A, D₀.Decides (Sum.elim x y) (P x y))
    (v : Fin k ⊕ Fin k → A) :
    (tcDecider D₀).Decides v (Relation.ReflTransGen P (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
  letI instE : ((L.sum Language.order).sum (stepBlock k).lang).Structure A :=
    @Language.sumStructure _ _ A _ (blockStr k P)
  obtain ⟨a₀, hbot⟩ := exists_bot A
  set S := stepSpec (L := L) k
  have hD : ∀ z : Fin 0 → A, S.DecidesSteps (stepDs D₀) z := by
    intro z p x y
    refine (Decider.decides_relabelPar _ _ _ ((hD₀ x y).congr_val ?_)).congr ?_
    · funext i; rcases i with i | i <;> rfl
    · exact (stepSpec_stepAt P _ (p.1, x) (p.2, y)).symm
  have hsim := fun z a b => S.reachAt_flat_iff (stepDs D₀) (hD z) hbot a b
  have hr := fun w => (flatW D₀).decides_reachDecider (ma := Sum.inl ()) (mb := Sum.inl ())
    (A := A) w
  set N := NC D₀
  let val : (Fin N → A) → (Fin N → A) → TCPar D₀ → A := fun w₁ w₂ =>
    Sum.elim (Sum.elim v w₁) w₂
  have hinner : ∀ w₁ w₂ : Fin N → A,
      (Decider.seq
        (Decider.atom (S.encF (stepDs D₀) (det := false)
          (fun i => (Sum.inl (Sum.inl (Sum.inl i)) : TCPar D₀))
          (fun j => Sum.inl (Sum.inr j))))
        (Decider.seq
          (Decider.atom (S.encF (stepDs D₀) (det := false)
            (fun i => (Sum.inl (Sum.inl (Sum.inr i)) : TCPar D₀))
            (fun j => Sum.inr j)))
          (((flatW D₀).reachDecider (Sum.inl ()) (Sum.inl ())).relabelPar
            (tcReachVar D₀)))).Decides (val w₁ w₂)
        ((S.encF (stepDs D₀) (det := false)
          (fun i => (Sum.inl (Sum.inl (Sum.inl i)) : TCPar D₀))
          (fun j => Sum.inl (Sum.inr j))).Realize (val w₁ w₂) ∧
        ((S.encF (stepDs D₀) (det := false)
          (fun i => (Sum.inl (Sum.inl (Sum.inr i)) : TCPar D₀))
          (fun j => Sum.inr j)).Realize (val w₁ w₂) ∧
        (flatW D₀).ReachAt ((val w₁ w₂ ∘ tcReachVar D₀) ∘ (flatW D₀).parIx)
          (Sum.inl (), (val w₁ w₂ ∘ tcReachVar D₀) ∘ (flatW D₀).leftIx)
          (Sum.inl (), (val w₁ w₂ ∘ tcReachVar D₀) ∘ (flatW D₀).rightIx))) :=
    fun w₁ w₂ =>
      Decider.decides_seq _ _ _ (Decider.decides_atom _ _)
        (Decider.decides_seq _ _ _ (Decider.decides_atom _ _)
          (Decider.decides_relabelPar _ _ _ (hr _)))
  have hpack : ∀ w₁ w₂ : Fin N → A,
      ((val w₁ w₂ ∘ tcReachVar D₀) ∘ (flatW D₀).leftIx) = w₁ ∧
      ((val w₁ w₂ ∘ tcReachVar D₀) ∘ (flatW D₀).rightIx) = w₂ := by
    intro w₁ w₂
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simp [tcReachVar, ParamTCSpec.pack_left, val]
    · simp [tcReachVar, ParamTCSpec.pack_right, val]
  have hcomp : ∀ f : S.FlatCoord (stepDs D₀) → A,
      (f ∘ (S.flat (stepDs D₀) false).coordEquiv.symm) ∘
        (S.flat (stepDs D₀) false).coordEquiv = f := by
    intro f; funext c; simp
  refine (Decider.decides_exTup _ _ _ fun w₁ => Decider.decides_exTup _ _ _ fun w₂ =>
    hinner w₁ w₂).congr ?_
  constructor
  · rintro ⟨w₁, w₂, he₁, he₂, hreach⟩
    obtain ⟨hw₁, hw₂⟩ := hpack w₁ w₂
    have h2 := (CoordWalk.reachAt_toParam (S.flat (stepDs D₀) false) _ _ _).mp hreach
    simp only [hw₁, hw₂] at h2
    rw [S.realize_encF (stepDs D₀) false hbot] at he₁ he₂
    have he₁' : w₁ ∘ (S.flat (stepDs D₀) false).coordEquiv =
        (S.flatEnc (stepDs D₀) false a₀ ((), v ∘ Sum.inl)).2 := he₁
    have he₂' : w₂ ∘ (S.flat (stepDs D₀) false).coordEquiv =
        (S.flatEnc (stepDs D₀) false a₀ ((), v ∘ Sum.inr)).2 := he₂
    change (S.flat (stepDs D₀) false).ReachAt _
      (Sum.inl (), w₁ ∘ (S.flat (stepDs D₀) false).coordEquiv)
      (Sum.inl (), w₂ ∘ (S.flat (stepDs D₀) false).coordEquiv) at h2
    rw [he₁', he₂'] at h2
    exact (stepSpec_reachAt (L := L) P _ _ _).mp ((hsim _ ((), v ∘ Sum.inl) ((), v ∘ Sum.inr)).mp h2)
  · intro hreach
    refine ⟨(S.flatEnc (stepDs D₀) false a₀ ((), v ∘ Sum.inl)).2 ∘
        (S.flat (stepDs D₀) false).coordEquiv.symm,
      (S.flatEnc (stepDs D₀) false a₀ ((), v ∘ Sum.inr)).2 ∘
        (S.flat (stepDs D₀) false).coordEquiv.symm, ?_, ?_, ?_⟩
    · rw [S.realize_encF (stepDs D₀) false hbot]
      exact hcomp _
    · rw [S.realize_encF (stepDs D₀) false hbot]
      exact hcomp _
    · refine (CoordWalk.reachAt_toParam (S.flat (stepDs D₀) false) _ _ _).mpr ?_
      obtain ⟨hw₁, hw₂⟩ := hpack
        ((S.flatEnc (stepDs D₀) false a₀ ((), v ∘ Sum.inl)).2 ∘
          (S.flat (stepDs D₀) false).coordEquiv.symm)
        ((S.flatEnc (stepDs D₀) false a₀ ((), v ∘ Sum.inr)).2 ∘
          (S.flat (stepDs D₀) false).coordEquiv.symm)
      simp only [hw₁, hw₂]
      change (S.flat (stepDs D₀) false).ReachAt _ (Sum.inl (), _) (Sum.inl (), _)
      rw [hcomp, hcomp]
      exact (hsim _ ((), v ∘ Sum.inl) ((), v ∘ Sum.inr)).mpr
        ((stepSpec_reachAt (L := L) P _ _ _).mpr hreach)

end TC

/-! ### Every formula has a decider -/

/-- **Every FO(TC) formula is decided by a walk with two exits.** -/
theorem exists_decider {β : Type} (φ : Fml L β) : ∃ D : Decider L β,
    ∀ (A : Type) [L.Structure A] [LinearOrder A] [Finite A] [Nonempty A] (v : β → A),
      D.Decides v (φ.eval v) := by
  induction φ with
  | fo φ =>
    refine ⟨Decider.atom (LHom.sumInl.onFormula φ), fun A _ _ _ _ v => ?_⟩
    exact (Decider.decides_atom _ v).congr (LHom.realize_onFormula (M := A) LHom.sumInl φ)
  | not φ ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨D.neg, fun A _ _ _ _ v => Decider.decides_neg D v (hD A v)⟩
  | and φ ψ ih₁ ih₂ =>
    obtain ⟨D₁, h₁⟩ := ih₁
    obtain ⟨D₂, h₂⟩ := ih₂
    exact ⟨Decider.seq D₁ D₂, fun A _ _ _ _ v => Decider.decides_seq D₁ D₂ v (h₁ A v) (h₂ A v)⟩
  | ex k φ ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨Decider.exTup k D, fun A _ _ _ _ v => Decider.decides_exTup k D v fun w => hD A _⟩
  | sub φ f ih =>
    obtain ⟨D, hD⟩ := ih
    exact ⟨D.relabelPar f, fun A _ _ _ _ v => Decider.decides_relabelPar D f v (hD A _)⟩
  | tc k φ x y ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨(tcDecider D).relabelPar (Sum.elim x y), fun A _ _ _ _ v => ?_⟩
    refine Decider.decides_relabelPar _ _ v ?_
    exact decides_tcDecider D _ (fun a b => hD A (Sum.elim a b)) _

/-- **A sentence of FO(TC) defines a problem in NL**: if, on every finite
nonempty structure, the problem holds exactly when the sentence does, the
problem is in NL. -/
theorem mem_NL [L.IsRelational] (P : DecisionProblem L) (φ : Fml L Empty)
    (h : ∀ (A : Type) [L.Structure A] [Finite A] [Nonempty A],
      P A ↔ φ.eval (fun e : Empty => (e.elim : A))) : P ∈ NL := by
  rw [← tcDefinable_iff_mem_NL]
  obtain ⟨D, hD⟩ := exists_decider φ
  refine ⟨D.toSpec, fun A _ _ _ _ => ?_⟩
  rw [h A]
  refine (Decider.accepts_toSpec D ?_).symm
  exact (hD A _).congr_val (funext fun e => e.elim)

end Fml

end GQLProof
