import Proof.HardProg
import DescriptiveComplexity.Problems.Cvp
import DescriptiveComplexity.OrderWalk

/-!
# The interpretation of `D⋆` in a circuit

From a circuit `A` with a linear order, the database `D⋆` has the elements of `A` as
constants and holds, for every pair `(x, y)` and every circuit relation `Rᵢ`, the fact
`Rᵢ(x, y)` or `R̄ᵢ(x, y)` according to whether `Rᵢ` holds, plus the successor relation and the
endpoints of the order. The candidate `D'` is `D⋆` itself, and the tuple is empty.
-/

set_option linter.deprecated false

namespace WhyMin.Hard
open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The ordered circuit vocabulary. -/
abbrev CL : Language := Language.circuit.sum Language.order

abbrev cl1 (r : Language.circuit.Relations 1) : CL.Relations 1 := Sum.inl r
abbrev cl2 (r : Language.circuit.Relations 2) : CL.Relations 2 := Sum.inl r

noncomputable def kindF (r : Language.circuit.Relations 1) : CL.Formula (Fin 2 × Fin 1) :=
  Relations.formula₁ (cl1 r) (Term.var (0, 0))

noncomputable def wireF (r : Language.circuit.Relations 2) : CL.Formula (Fin 2 × Fin 1) :=
  Relations.formula₂ (cl2 r) (Term.var (0, 0)) (Term.var (1, 0))

theorem ofFn_one {α : Type} (f : Fin 1 → α) : List.ofFn f = [f 0] := by
  rw [List.ofFn_succ, List.ofFn_zero]

theorem ofFn_two {α : Type} (f : Fin 2 → α) : List.ofFn f = [f 0, f 1] := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl

/-- The formula defining `Rᵢ(x, y)`. -/
noncomputable def phiF : ℕ → CL.Formula (Fin 2 × Fin 1)
  | 0 => kindF circIsTrue
  | 1 => kindF circIsFalse
  | 2 => kindF circIsAnd
  | 3 => kindF circIsOr
  | 4 => kindF circIsNot
  | 5 => kindF circOut
  | 6 => wireF circLeft
  | 7 => wireF circRight
  | _ => ⊥

section Sem
variable {A : Type} [Language.circuit.Structure A]

/-- The circuit relation `Rᵢ(a, b)`. -/
def sem : ℕ → A → A → Prop
  | 0, a, _ => RelMap circIsTrue ![a]
  | 1, a, _ => RelMap circIsFalse ![a]
  | 2, a, _ => RelMap circIsAnd ![a]
  | 3, a, _ => RelMap circIsOr ![a]
  | 4, a, _ => RelMap circIsNot ![a]
  | 5, a, _ => RelMap circOut ![a]
  | 6, a, b => RelMap circLeft ![a, b]
  | 7, a, b => RelMap circRight ![a, b]
  | _, _, _ => False

theorem realize_phiF [LinearOrder A] (i : ℕ) (v : Fin 2 × Fin 1 → A) :
    (phiF i).Realize v ↔ sem i (v (0, 0)) (v (1, 0)) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    rw [phiF, kindF, Formula.realize_rel₁]
    rfl
  | 6 | 7 =>
    rw [phiF, wireF, Formula.realize_rel₂]
    rfl
  | n + 8 => simp [phiF, sem]

end Sem

/-- The defining formula of each extensional predicate of `Σ⋆`. -/
noncomputable def predF : (p : Pred) → CL.Formula (Fin p.arity × Fin 1)
  | ⟨n, 2⟩ => if n < 8 then phiF n else if n < 16 then ∼(phiF (n - 8)) else
      if n = 16 then succF (0, 0) (1, 0) else ⊥
  | ⟨n, 1⟩ => if n = 17 then minF (0, 0) else if n = 18 then maxF (0, 0) else ⊥
  | _ => ⊥

/-- The interpretation: `D` and `D'` are both `D⋆`, the tuple is empty, the flag is off. -/
noncomputable def interp (c : Case) : FOInterpretation CL (L (qStar c)) Unit 1 where
  relFormula := fun {n} R _ => match n, R with
    | _, .fact _ p _ => predF p
    | _, .tup => ⊤
    | _, .bad => ⊥

section Facts

variable {A : Type} [Language.circuit.Structure A] [LinearOrder A]

/-- The facts of `D⋆`, with the element `a` denoting the constant `e a`. -/
def InD (e : A → ℕ) (f : Fact) : Prop :=
  (∃ i < 8, ∃ a b, f = ⟨posP i, [e a, e b]⟩ ∧ sem i a b) ∨
  (∃ i < 8, ∃ a b, f = ⟨negP i, [e a, e b]⟩ ∧ ¬sem i a b) ∨
  (∃ a b, f = ⟨nxP, [e a, e b]⟩ ∧ a < b ∧ ∀ c, ¬(a < c ∧ c < b)) ∨
  (∃ a, f = ⟨fstP, [e a]⟩ ∧ ∀ c, a ≤ c) ∨
  (∃ a, f = ⟨lstP, [e a]⟩ ∧ ∀ c, c ≤ a)

variable {c : Case}

/-- The element of the interpreted universe standing for `a`. -/
noncomputable def emb (c : Case) (a : A) : (interp c).Map A := ((interp c).mapEquivSelf A).symm a

/-- The element of `A` an element of the interpreted universe stands for. -/
noncomputable def proj (c : Case) (m : (interp c).Map A) : A := (interp c).mapEquivSelf A m

omit [Language.circuit.Structure A] [LinearOrder A] in
theorem emb_proj (m : (interp c).Map A) : emb c (proj c m) = m :=
  Equiv.symm_apply_apply _ m

omit [Language.circuit.Structure A] [LinearOrder A] in
theorem proj_emb (a : A) : proj c (emb c a) = a :=
  Equiv.apply_symm_apply _ a

theorem relMap_fact {k : Part} {p : Pred} {hp : p ∈ edbF (qStar c).program}
    {args : Fin p.arity → (interp c).Map A} :
    RelMap (factRel (qStar c) k p hp) args ↔
      (predF p).Realize fun ij => (args ij.1).2 ij.2 := Iff.rfl

theorem mem_factsOf {ι : (interp c).Map A → ℕ} (k : Part) (f : Fact) :
    f ∈ factsOf (qStar c) k ι ↔ InD (ι ∘ emb c) f := by
  have hι : ∀ m, ι m = (ι ∘ emb c) (proj c m) := fun m => by
    simp only [Function.comp_apply, emb_proj]
  constructor
  · rintro ⟨⟨n, ar⟩, hp, args, hr, rfl⟩
    rw [relMap_fact] at hr
    rcases ar with _ | _ | _ | ar
    · simp [predF] at hr
    · simp only [predF] at hr
      split_ifs at hr with h17 h18
      · subst h17
        rw [realize_minF] at hr
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨proj c (args 0), ?_, hr⟩)))
        rw [ofFn_one, Function.comp_apply, hι (args 0)]
      · subst h18
        rw [realize_maxF] at hr
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨proj c (args 0), ?_, hr⟩)))
        rw [ofFn_one, Function.comp_apply, hι (args 0)]
      · simp at hr
    · simp only [predF] at hr
      split_ifs at hr with h8 h16 h16'
      · rw [realize_phiF] at hr
        refine Or.inl ⟨n, h8, proj c (args 0), proj c (args 1), ?_, hr⟩
        rw [ofFn_two, Function.comp_apply, Function.comp_apply, hι (args 0), hι (args 1)]
      · rw [Formula.realize_not, realize_phiF] at hr
        refine Or.inr (Or.inl ⟨n - 8, by omega, proj c (args 0), proj c (args 1), ?_, hr⟩)
        rw [ofFn_two, Function.comp_apply, Function.comp_apply, hι (args 0), hι (args 1)]
        congr 2
        omega
      · subst h16'
        rw [realize_succF] at hr
        refine Or.inr (Or.inr (Or.inl ⟨proj c (args 0), proj c (args 1), ?_, hr⟩))
        rw [ofFn_two, Function.comp_apply, Function.comp_apply, hι (args 0), hι (args 1)]
      · simp at hr
    · simp [predF] at hr
  · rintro (⟨i, hi, a, b, rfl, hs⟩ | ⟨i, hi, a, b, rfl, hs⟩ | ⟨a, b, rfl, hs⟩ | ⟨a, rfl, hs⟩ |
      ⟨a, rfl, hs⟩)
    · refine ⟨posP i, posP_mem hi, ![emb c a, emb c b], ?_, by rw [ofFn_two]; rfl⟩
      rw [relMap_fact]
      show (if i < 8 then phiF i else _).Realize _
      rw [if_pos hi, realize_phiF]
      exact hs
    · refine ⟨negP i, negP_mem hi, ![emb c a, emb c b], ?_, by rw [ofFn_two]; rfl⟩
      rw [relMap_fact]
      show (if 8 + i < 8 then phiF (8 + i) else if 8 + i < 16 then ∼(phiF (8 + i - 8)) else _).Realize _
      rw [if_neg (show ¬ 8 + i < 8 by omega), if_pos (show 8 + i < 16 by omega),
        Formula.realize_not, realize_phiF, show 8 + i - 8 = i by omega]
      exact hs
    · refine ⟨nxP, nxP_mem, ![emb c a, emb c b], ?_, by rw [ofFn_two]; rfl⟩
      rw [relMap_fact]
      show (succF (L := Language.circuit) ((0 : Fin 2), (0 : Fin 1)) (1, 0)).Realize _
      rw [realize_succF]
      exact hs
    · refine ⟨fstP, fstP_mem, ![emb c a], ?_, by rw [ofFn_one]; rfl⟩
      rw [relMap_fact]
      show (minF (L := Language.circuit) ((0 : Fin 1), (0 : Fin 1))).Realize _
      rw [realize_minF]
      exact hs
    · refine ⟨lstP, lstP_mem, ![emb c a], ?_, by rw [ofFn_one]; rfl⟩
      rw [relMap_fact]
      show (maxF (L := Language.circuit) ((0 : Fin 1), (0 : Fin 1))).Realize _
      rw [realize_maxF]
      exact hs

end Facts

end WhyMin.Hard
