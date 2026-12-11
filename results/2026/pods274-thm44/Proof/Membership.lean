import Spec
import DescriptiveComplexity.Problems.CliqueFamily

/-!
# Membership in NP (Proposition 4.3)

Bag-Set Maximization Decision for a fixed query is `Σ₁`-definable: guess the repair `S`
(a unary relation), an injection `F` of the added facts `S \ D` into the budget set
(a binary relation), and an injection `G` of the target set into the satisfying
assignments of `Q` over `S` (a relation of arity `1 + |vars(Q)|`), and check all of them
first-order. This is the paper's "guess a valid repair `D'` and verify `Q(D') ≥ τ`".
-/

noncomputable section

namespace ProofMem

open FirstOrder Language Structure Spec
open DescriptiveComplexity (SOBlock SigmaSODefinable)

variable (q : Problem.Param)

/-- The number of variables of `Q`. -/
noncomputable def nV : ℕ := Fintype.card (Var q)

/-- An enumeration of the variables of `Q`. -/
noncomputable def eV : Var q ≃ Fin (nV q) := Fintype.equivFin _

/-- The relation variables of the guessing block. -/
inductive GV : Type
  | S | F | G
  deriving DecidableEq

instance : Finite GV := by
  refine Finite.of_surjective (fun i : Fin 3 => if i = 0 then GV.S else if i = 1 then GV.F
    else GV.G) ?_
  intro g
  cases g
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The arities of the relation variables. -/
def gvArity : GV → ℕ
  | .S => 1
  | .F => 2
  | .G => nV q + 1

/-- The guessing block. -/
noncomputable def block : SOBlock where
  ι := GV
  arity := gvArity q

/-- The kernel language. -/
abbrev KL : Language := (L q).sum (block q).lang

def kInD : (KL q).Relations 1 := Sum.inl (rInD q)
def kInDr : (KL q).Relations 1 := Sum.inl (rInDr q)
def kLab (i : q.1.Atom) : (KL q).Relations 1 := Sum.inl (rLab q i)
def kArg (y : Var q) : (KL q).Relations 2 := Sum.inl (rArg q y)
def kBudget : (KL q).Relations 1 := Sum.inl (rBudget q)
def kTarget : (KL q).Relations 1 := Sum.inl (rTarget q)
def kS : (KL q).Relations 1 := Sum.inr (⟨GV.S, rfl⟩ : {i : GV // gvArity q i = 1})
def kF : (KL q).Relations 2 := Sum.inr (⟨GV.F, rfl⟩ : {i : GV // gvArity q i = 2})
def kG : (KL q).Relations (nV q + 1) :=
  Sum.inr (⟨GV.G, rfl⟩ : {i : GV // gvArity q i = nV q + 1})

variable {q}

/-- Unary atom. -/
def u1 {α : Type} (R : (KL q).Relations 1) (x : α) : (KL q).Formula α :=
  R.formula₁ (Term.var x)

/-- Binary atom. -/
def u2 {α : Type} (R : (KL q).Relations 2) (x y : α) : (KL q).Formula α :=
  R.formula₂ (Term.var x) (Term.var y)

/-- The atom `G(t, a)`. -/
noncomputable def gAt {α : Type} (t : α) (a : Var q → α) : (KL q).Formula α :=
  (kG q).formula (Fin.cons (Term.var t) fun j => Term.var (a ((eV q).symm j)))

/-- The assignment `a` satisfies `Q` over the guessed set `S`. -/
noncomputable def satF {α : Type} (a : Var q → α) : (KL q).Formula α :=
  Formula.iInf fun i : q.1.Atom =>
    Formula.iExs Unit
      (u1 (kS q) (Sum.inr ()) ⊓ u1 (kLab q i) (Sum.inr ()) ⊓
        Formula.iInf fun y : AtomVar q i => u2 (kArg q y.1) (Sum.inr ()) (Sum.inl (a y.1)))

variable (q)

/-- First kernel conjunct: properties of a single element `x`. -/
noncomputable def sent1 : (KL q).Sentence :=
  Formula.iAlls Unit
    (((u1 (kInD q) (Sum.inr ())).imp (u1 (kS q) (Sum.inr ()))) ⊓
     ((u1 (kS q) (Sum.inr ())).imp (u1 (kInD q) (Sum.inr ()) ⊔ u1 (kInDr q) (Sum.inr ()))) ⊓
     ((u1 (kS q) (Sum.inr ()) ⊓ ∼(u1 (kInD q) (Sum.inr ()))).imp
        (Formula.iExs Unit (u2 (kF q) (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓
          u1 (kBudget q) (Sum.inr ())))) ⊓
     ((u1 (kTarget q) (Sum.inr ())).imp
        (Formula.iExs (Var q) (gAt (Sum.inl (Sum.inr ())) Sum.inr))))

/-- Second kernel conjunct: `F` is injective. -/
noncomputable def sent2 : (KL q).Sentence :=
  Formula.iAlls (Fin 3)
    ((u2 (kF q) (Sum.inr 0) (Sum.inr 2) ⊓ u2 (kF q) (Sum.inr 1) (Sum.inr 2)).imp
      (Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))

/-- Third kernel conjunct: `G` lands in satisfying assignments. -/
noncomputable def sent3 : (KL q).Sentence :=
  Formula.iAlls (Unit ⊕ Var q)
    ((gAt (Sum.inr (Sum.inl ())) fun y => Sum.inr (Sum.inr y)).imp
      (satF fun y => Sum.inr (Sum.inr y)))

/-- Fourth kernel conjunct: `G` is injective. -/
noncomputable def sent4 : (KL q).Sentence :=
  Formula.iAlls (Bool ⊕ Var q)
    (((gAt (Sum.inr (Sum.inl false)) fun y => Sum.inr (Sum.inr y)) ⊓
      (gAt (Sum.inr (Sum.inl true)) fun y => Sum.inr (Sum.inr y))).imp
      (Term.equal (Term.var (Sum.inr (Sum.inl false))) (Term.var (Sum.inr (Sum.inl true)))))

/-- The kernel. -/
noncomputable def kernel : (KL q).Sentence := sent1 q ⊓ sent2 q ⊓ sent3 q ⊓ sent4 q

section Realize

variable {A : Type} [(L q).Structure A] (ρ : (block q).Assignment A)

/-- `S x` under `ρ`. -/
def RS (x : A) : Prop := ρ GV.S ![x]
/-- `F x y` under `ρ`. -/
def RF (x y : A) : Prop := ρ GV.F ![x, y]
/-- `G t a` under `ρ`. -/
noncomputable def RG (t : A) (a : Var q → A) : Prop :=
  ρ GV.G (Fin.cons t fun j => a ((eV q).symm j))

/-- The semantic content of the kernel. -/
def KSem : Prop :=
  (∀ x : A, InD (q := q) x → RS q ρ x) ∧ (∀ x : A, RS q ρ x → IsFct (q := q) x) ∧
  (∀ x : A, RS q ρ x → ¬InD (q := q) x → ∃ y, RF q ρ x y ∧ Budget (q := q) y) ∧
  (∀ t : A, Target (q := q) t → ∃ a, RG q ρ t a) ∧
  (∀ x x' y : A, RF q ρ x y → RF q ρ x' y → x = x') ∧
  (∀ t a, RG q ρ t a → Satisfies q {x | RS q ρ x} a) ∧
  (∀ t t' a, RG q ρ t a → RG q ρ t' a → t = t')

end Realize

section Proofs

variable {A : Type} [(L q).Structure A] (ρ : (block q).Assignment A)

theorem relMap_kF (w : Fin 2 → A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kF q) w ↔ ρ GV.F w := Iff.rfl
theorem relMap_kS (w : Fin 1 → A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kS q) w ↔ ρ GV.S w := Iff.rfl
theorem relMap_kG (w : Fin (nV q + 1) → A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kG q) w ↔ ρ GV.G w := Iff.rfl
theorem relMap_kInD (x : A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kInD q) ![x] ↔ InD (q := q) x := Iff.rfl
theorem relMap_kInDr (x : A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kInDr q) ![x] ↔ InDr (q := q) x := Iff.rfl
theorem relMap_kBudget (x : A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kBudget q) ![x] ↔ Budget (q := q) x := Iff.rfl
theorem relMap_kTarget (x : A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kTarget q) ![x] ↔ Target (q := q) x := Iff.rfl
theorem relMap_kLab (i : q.1.Atom) (x : A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kLab q i) ![x] ↔ Lab i x := Iff.rfl
theorem relMap_kArg (y : Var q) (x v : A) :
    @RelMap (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (kArg q y) ![x, v] ↔ Arg y x v := Iff.rfl

theorem realize_gAt {α : Type} (t : α) (a : Var q → α) (v : α → A) :
    @Formula.Realize (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (gAt t a) v ↔
      RG q ρ (v t) (fun y => v (a y)) := by
  let _ := (block q).structure ρ
  simp only [gAt, Formula.realize_rel, relMap_kG, RG]
  refine iff_of_eq (congrArg _ (funext fun j => ?_))
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl

theorem realize_satF {α : Type} (a : Var q → α) (v : α → A) :
    @Formula.Realize (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) _ (satF a) v ↔
      Satisfies q {x | RS q ρ x} (fun y => v (a y)) := by
  let _ := (block q).structure ρ
  simp only [satF, Formula.realize_iInf, Formula.realize_iExs, Formula.realize_inf, u1, u2,
    Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    relMap_kS, relMap_kLab, relMap_kArg, Satisfies]
  refine forall_congr' fun i => ⟨fun ⟨f, ⟨hS, hl⟩, ha⟩ => ⟨f (), hS, hl, fun y hy => ha ⟨y, hy⟩⟩,
    fun ⟨f, hS, hl, ha⟩ => ⟨fun _ => f, ⟨hS, hl⟩, fun y => ha y.1 y.2⟩⟩

theorem realize_kernel : @Sentence.Realize (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) (kernel q) ↔
   KSem q ρ := by
  let _ := (block q).structure ρ
  simp only [kernel, sent1, sent2, sent3, sent4, Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_inf,
    Formula.realize_sup, Formula.realize_not, Formula.realize_iExs,
    u1, u2, Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr, Sum.elim_inl, Formula.realize_equal,
    relMap_kF, relMap_kS, relMap_kInD, relMap_kInDr, relMap_kBudget, relMap_kTarget, realize_gAt, realize_satF]
  unfold KSem
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨fun x hx => ((h1 fun _ => x).1.1.1 hx), fun x hx => (h1 fun _ => x).1.1.2 hx,
      fun x hx hnx => ?_, fun t ht => ?_, fun x x' y hx hx' => h2 ![x, x', y] ⟨hx, hx'⟩,
      fun t a hta => h3 (Sum.elim (fun _ => t) a) hta,
      fun t t' a ht ht' => h4 (Sum.elim (fun b => if b then t' else t) a) ⟨ht, ht'⟩⟩
    · obtain ⟨y, hy⟩ := (h1 fun _ => x).1.2 ⟨hx, hnx⟩
      exact ⟨y (), hy⟩
    · obtain ⟨a, ha⟩ := (h1 fun _ => t).2 ht
      exact ⟨a, ha⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨fun i => ⟨⟨⟨h1 _, h2 _⟩, fun ⟨hS, hn⟩ => ?_⟩, fun ht => ?_⟩, fun i ⟨hx, hx'⟩ =>
      h5 _ _ _ hx hx'⟩, fun i hi => h6 _ _ hi⟩, fun i ⟨hi, hi'⟩ => h7 _ _ _ hi hi'⟩
    · obtain ⟨y, hy⟩ := h3 _ hS hn
      exact ⟨fun _ => y, hy⟩
    · obtain ⟨a, ha⟩ := h4 _ ht
      exact ⟨a, ha⟩

theorem emb_of_card_le {α β : Type} [Finite α] [Finite β] (h : Nat.card α ≤ Nat.card β) :
    Nonempty (α ↪ β) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact Function.Embedding.nonempty_of_card_le h

omit ρ in
theorem holds_iff_ksem [Finite A] : Holds q A ↔ ∃ ρ : (block q).Assignment A, KSem q ρ := by
  constructor
  · rintro ⟨S, hDS, hSF, hcost, hval⟩
    obtain ⟨eF⟩ := emb_of_card_le hcost
    obtain ⟨eG⟩ := emb_of_card_le hval
    let ρ : (block q).Assignment A := fun i => match i with
      | GV.S => fun w : Fin 1 → A => w 0 ∈ S
      | GV.F => fun w : Fin 2 → A => ∃ h : w 0 ∈ S \ {x | InD (q := q) x}, (eF ⟨w 0, h⟩).1 = w 1
      | GV.G => fun w : Fin (nV q + 1) → A => ∃ (t : A) (h : Target (q := q) t),
          w = Fin.cons t (fun j => (eG ⟨t, h⟩).1 ((eV q).symm j))
    have hRG : ∀ t a, RG q ρ t a ↔ ∃ h : Target (q := q) t, (eG ⟨t, h⟩).1 = a := by
      intro t a
      simp only [RG, ρ]
      constructor
      · rintro ⟨t', h', he⟩
        obtain ⟨rfl, hf⟩ := Fin.cons_inj.mp he
        refine ⟨h', funext fun y => ?_⟩
        have := congrFun hf (eV q y)
        simpa using this.symm
      · rintro ⟨h, rfl⟩
        exact ⟨t, h, rfl⟩
    refine ⟨ρ, fun x hx => hDS x hx, fun x hx => hSF x hx, fun x hx hnx => ?_, fun t ht => ?_,
      fun x x' y hx hx' => ?_, fun t a hta => ?_, fun t t' a ht ht' => ?_⟩
    · exact ⟨(eF ⟨x, hx, hnx⟩).1, ⟨⟨hx, hnx⟩, rfl⟩, (eF ⟨x, hx, hnx⟩).2⟩
    · exact ⟨(eG ⟨t, ht⟩).1, (hRG _ _).mpr ⟨ht, rfl⟩⟩
    · obtain ⟨h, hy⟩ := hx
      obtain ⟨h', hy'⟩ := hx'
      have := eF.injective (Subtype.ext (hy.trans hy'.symm))
      exact congrArg Subtype.val this
    · obtain ⟨h, rfl⟩ := (hRG _ _).mp hta
      exact (eG ⟨t, h⟩).2
    · obtain ⟨h, hy⟩ := (hRG _ _).mp ht
      obtain ⟨h', hy'⟩ := (hRG _ _).mp ht'
      have := eG.injective (Subtype.ext (hy.trans hy'.symm))
      exact congrArg Subtype.val this
  · rintro ⟨ρ, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨{x | RS q ρ x}, h1, h2, ?_, ?_⟩
    · have hch : ∀ x : ↥({x | RS q ρ x} \ {x | InD (q := q) x}),
          ∃ y, RF q ρ x.1 y ∧ Budget (q := q) y := fun x => h3 x.1 x.2.1 x.2.2
      choose f hf1 hf2 using hch
      refine Nat.card_le_card_of_injective (fun x => ⟨f x, hf2 x⟩) fun x x' hxx => ?_
      have hv : f x = f x' := congrArg Subtype.val hxx
      exact Subtype.ext (h5 _ _ _ (hf1 x) (hv ▸ hf1 x'))
    · have hch : ∀ t : {t : A // Target (q := q) t}, ∃ a, RG q ρ t.1 a := fun t => h4 t.1 t.2
      choose f hf using hch
      refine Nat.card_le_card_of_injective (fun t => ⟨f t, h6 _ _ (hf t)⟩) fun t t' htt => ?_
      have hv : f t = f t' := congrArg Subtype.val htt
      exact Subtype.ext (h7 _ _ _ (hf t) (hv ▸ hf t'))

end Proofs

/-- **Proposition 4.3**: Bag-Set Maximization Decision for `Q` is `Σ₁`-definable. -/
theorem problem_sigmaSODefinable : SigmaSODefinable 1 (problem q) := by
  refine ⟨[block q], rfl, kernel q, ?_⟩
  intro A _ _ _
  change Holds q A ↔ ∃ ρ : (block q).Assignment A,
    @Sentence.Realize (KL q) A (@sumStructure _ _ A _ ((block q).structure ρ)) (kernel q)
  rw [holds_iff_ksem]
  exact exists_congr fun ρ => (realize_kernel q ρ).symm


end ProofMem

end
