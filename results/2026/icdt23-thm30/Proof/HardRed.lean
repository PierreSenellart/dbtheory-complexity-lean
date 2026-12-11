import Proof.HardIso
import DescriptiveComplexity.Problems.ThreeColorability
import DescriptiveComplexity.Relativized

/-!
# The hardness reduction

A relativized ordered first-order interpretation of `Spec.L 1`-structures in graphs: on a
finite linearly ordered graph `V` it produces a structure isomorphic to the encoding of the
gadget query `gq V`. Hence `ThreeCol ≤ʳᶠᵒ[≤] wellFormed 1 ⊓ problem 1`, and the latter is
NP-hard.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Problem

namespace Hard

/-- The input vocabulary: graphs with a linear order. -/
abbrev GLang : Language := Language.graph.sum Language.order

section Formulas

variable {α : Type}

/-- Equality of two variables. -/
def eqF (a b : α) : GLang.Formula α := (Language.Term.var a).equal (Language.Term.var b)

/-- `a ≤ b`. -/
def leF (a b : α) : GLang.Formula α := Relations.formula₂ leSymb (Language.Term.var a) (Language.Term.var b)

/-- `a < b`. -/
def ltF (a b : α) : GLang.Formula α := ∼(leF b a)

/-- The adjacency symbol. -/
abbrev adjSym : GLang.Relations 2 := Sum.inl Language.adj

/-- Adjacency. -/
def adjF (a b : α) : GLang.Formula α :=
  Relations.formula₂ adjSym (Language.Term.var a) (Language.Term.var b)

/-- `a` is the least element. -/
noncomputable def minF (a : α) : GLang.Formula α :=
  Formula.iAlls (Fin 1) (leF (Sum.inl a) (Sum.inr 0))

/-- A truth value as a formula. -/
def boolF (b : Bool) : GLang.Formula α := if b then ⊤ else ⊥

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] {v : α → A}

@[simp] theorem realize_eqF {a b : α} : (eqF a b).Realize v ↔ v a = v b := by
  simp [eqF]

@[simp] theorem realize_leF {a b : α} : (leF a b).Realize v ↔ v a ≤ v b := by
  simp only [leF, Formula.realize_rel₂, Term.realize_var, relMap_leSymb]
  rfl

@[simp] theorem realize_ltF {a b : α} : (ltF a b).Realize v ↔ v a < v b := by
  simp [ltF]

@[simp] theorem realize_adjF {a b : α} : (adjF a b).Realize v ↔ gadj A (v a) (v b) := by
  simp only [adjF, Formula.realize_rel₂, Language.Term.realize_var,
    DescriptiveComplexity.relMap_sumInl, gadj]

@[simp] theorem realize_minF {a : α} : (minF a).Realize v ↔ ∀ z, v a ≤ z := by
  simp only [minF, Formula.realize_iAlls, realize_leF, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h z => h fun _ => z, fun h i => h (i 0)⟩

@[simp] theorem realize_boolF {b : Bool} : (boolF b : GLang.Formula α).Realize v ↔ b = true := by
  cases b <;> simp [boolF]

end Formulas

/-- The atom tags of positive atoms. -/
def isPosTag : Tg → Bool
  | .P | .A | .D | .E | .Ac _ | .Dc _ | .Ec _ _ => true
  | _ => false

/-- The domain formula of each tag. -/
noncomputable def domF : Tg → GLang.Formula (Fin 2)
  | .A => eqF 0 1
  | .D => eqF 0 1
  | .pv => eqF 0 1
  | .E => adjF 0 1
  | .Ec i j => if i ≠ j then eqF 0 1 ⊓ minF 0 else ⊥
  | _ => eqF 0 1 ⊓ minF 0

/-- The order on positions. -/
def ltForm : Tg → Tg → GLang.Formula (Fin 2 × Fin 2)
  | .p0, .p1 => ⊤
  | .p0, .pv => ⊤
  | .p1, .pv => ⊤
  | .pv, .pv => ltF (0, 0) (1, 0)
  | _, _ => ⊥

/-- Predicate bits. -/
def predBitB (t1 t2 : Tg) : Bool :=
  match predOf t1, bitOf t2 with
  | some p, some b => p.testBit b
  | _, _ => false

/-- The bits of argument names. -/
def argBitF : Option TK → Tg → GLang.Formula (Fin 3 × Fin 2)
  | some .y, t3 => boolF (t3 == .p0)
  | some (.xv k), .pv => eqF (0, k) (2, 0)
  | some (.c i), t3 => boolF (cbit t3 i)
  | _, _ => ⊥

/-- The defining formulas of the interpretation. -/
noncomputable def relF : ∀ {n : ℕ}, Language.negQuery.Relations n → (Fin n → Tg) →
    GLang.Formula (Fin n × Fin 2)
  | _, .isPos, t => boolF (isPosTag (t 0))
  | _, .isNeg, t => boolF (t 0 == .N)
  | _, .lt, t => ltForm (t 0) (t 1)
  | _, .predBit, t => boolF (predBitB (t 0) (t 1))
  | _, .argAt, t => boolF ((bitOf (t 1)).bind (tkOf (t 0))).isSome
  | _, .argVar, t => boolF ((((bitOf (t 1)).bind (tkOf (t 0))).map TK.isVar).getD false)
  | _, .argBit, t => argBitF ((bitOf (t 1)).bind (tkOf (t 0))) (t 2)

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation GLang Language.negQuery Tg 2 where
  relFormula := relF
  domFormula := domF

section Semantics

variable {V : Type} [Language.graph.Structure V] [LinearOrder V] [Fintype V]

theorem realize_domF (t : Tg) (w : Fin 2 → V) : (domF t).Realize w ↔ dom V t w := by
  cases t <;> simp [domF, dom]
  · split_ifs with h <;> simp [h]

omit [Fintype V] in
theorem tb_small {p r : ℕ} (hp : p < 4) : p.testBit (2 + r) = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hp (by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 + r) := Nat.pow_le_pow_right (by norm_num) (by omega)))

variable [Nonempty V]

theorem enc_isPos (t : Tg) (w : Fin 2 → V) (h : dom V t w) :
    Spec.encRel (gq V) nqIsPos ![toU t w h] = isPosTag t := by
  cases t <;> rfl

theorem enc_isNeg (t : Tg) (w : Fin 2 → V) (h : dom V t w) :
    Spec.encRel (gq V) nqIsNeg ![toU t w h] = (t == .N) := by
  cases t <;> rfl

theorem enc_lt (t1 t2 : Tg) (w1 w2 : Fin 2 → V) (h1 : dom V t1 w1) (h2 : dom V t2 w2) :
    Spec.encRel (gq V) nqLt ![toU t1 w1 h1, toU t2 w2 h2] = true ↔
      (ltForm t1 t2).Realize (fun p => ![w1, w2] p.1 p.2) := by
  simp only [Spec.encRel, Matrix.cons_val_zero, Matrix.cons_val_one, posOf_toU]
  cases t1 <;> cases t2 <;> simp [posM, ltForm, rk_lt_iff] <;> omega

theorem enc_predBit (t1 t2 : Tg) (w1 w2 : Fin 2 → V) (h1 : dom V t1 w1) (h2 : dom V t2 w2) :
    Spec.encRel (gq V) nqPredBit ![toU t1 w1 h1, toU t2 w2 h2] =
      predBitB t1 t2 := by
  simp only [Spec.encRel, Matrix.cons_val_zero, Matrix.cons_val_one, posOf_toU, atomOf_toU]
  cases t1 <;> cases t2 <;> simp [posM, atomM, predBitB, predOf, bitOf, inst, P1, tb_small]

omit [Nonempty V] in
theorem args_atomM (t1 t2 : Tg) (w1 w2 : Fin 2 → V) :
    (match atomM V t1 w1, posM V t2 w2 with
      | some a, some j => a.args[j]?
      | _, _ => none) = ((bitOf t2).bind (tkOf t1)).map (TK.term w1) := by
  cases t1 <;> cases t2 <;> simp [posM, atomM, bitOf, tkOf, inst, P1, TK.term, xv, cT,
    List.getElem?_eq_none]

theorem enc_argAt (t1 t2 : Tg) (w1 w2 : Fin 2 → V) (h1 : dom V t1 w1) (h2 : dom V t2 w2) :
    Spec.encRel (gq V) nqArgAt ![toU t1 w1 h1, toU t2 w2 h2] =
      ((bitOf t2).bind (tkOf t1)).isSome := by
  simp only [Spec.encRel, Matrix.cons_val_zero, Matrix.cons_val_one, posOf_toU, atomOf_toU]
  cases t1 <;> cases t2 <;> simp [posM, atomM, bitOf, tkOf, inst, P1] <;> omega

theorem enc_argVar (t1 t2 : Tg) (w1 w2 : Fin 2 → V) (h1 : dom V t1 w1) (h2 : dom V t2 w2) :
    Spec.encRel (gq V) nqArgVar ![toU t1 w1 h1, toU t2 w2 h2] =
      (((bitOf t2).bind (tkOf t1)).map TK.isVar).getD false := by
  simp only [Spec.encRel, Matrix.cons_val_zero, Matrix.cons_val_one, posOf_toU, atomOf_toU]
  cases t1 <;> cases t2 <;>
    simp [posM, atomM, bitOf, tkOf, inst, P1, TK.isVar, Spec.termIsVar, xv, cT,
      List.getElem?_eq_none]

theorem enc_argBit (t1 t2 t3 : Tg) (w1 w2 w3 : Fin 2 → V) (h1 : dom V t1 w1)
    (h2 : dom V t2 w2) (h3 : dom V t3 w3) :
    Spec.encRel (gq V) nqArgBit ![toU t1 w1 h1, toU t2 w2 h2, toU t3 w3 h3] = true ↔
      (argBitF ((bitOf t2).bind (tkOf t1)) t3).Realize (fun p => ![w1, w2, w3] p.1 p.2) := by
  have hre : Spec.encRel (gq V) nqArgBit ![toU t1 w1 h1, toU t2 w2 h2, toU t3 w3 h3] =
      (match posM V t3 w3 with
        | some b => ((match atomM V t1 w1, posM V t2 w2 with
            | some a, some j => a.args[j]?
            | _, _ => none).map fun t => (Spec.termName t).testBit b).getD false
        | none => false) := by
    simp only [Spec.encRel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, posOf_toU, atomOf_toU]
    cases atomM V t1 w1 <;> cases posM V t2 w2 <;> cases posM V t3 w3 <;> rfl
  rw [hre, args_atomM]
  generalize (bitOf t2).bind (tkOf t1) = o
  rcases o with _ | (_ | _ | k | i)
  · cases t3 <;> simp [argBitF, posM]
  · cases t3 <;> simp [argBitF, posM, TK.term, Spec.termName]
  · cases t3 <;> simp [argBitF, posM, TK.term, Spec.termName, tb_small] <;> decide
  · cases t3 <;> simp [argBitF, posM, TK.term, Spec.termName, xnm, Nat.testBit_two_pow]
    all_goals first
      | omega
      | exact ⟨fun h => rk_injective (by omega), fun h => by rw [h]⟩
  · cases t3 <;> simp [argBitF, posM, TK.term, Spec.termName, cbit, bitOf]
    exact tb_small (by omega)

end Semantics

end Hard

end Problem

namespace Problem

namespace Hard

section Iso

variable (V : Type) [Language.graph.Structure V] [LinearOrder V] [Fintype V] [Nonempty V]

/-- The universe of the interpretation is the universe `Elt V`. -/
def mapToElt : interp.MapRel V ≃ Elt V :=
  Equiv.subtypeEquivRight fun x => realize_domF x.1 x.2

/-- The structure of the encoding of the gadget. -/
noncomputable abbrev encStr : Language.negQuery.Structure (Spec.Univ (gq V)) :=
  (Spec.encoding 1).str (gq V)

theorem comp1 {α β : Type} (f : α → β) (x : Fin 1 → α) : f ∘ x = ![f (x 0)] := by
  funext i; fin_cases i; rfl

theorem comp2 {α β : Type} (f : α → β) (x : Fin 2 → α) : f ∘ x = ![f (x 0), f (x 1)] := by
  funext i; fin_cases i <;> rfl

theorem comp3 {α β : Type} (f : α → β) (x : Fin 3 → α) :
    f ∘ x = ![f (x 0), f (x 1), f (x 2)] := by
  funext i; fin_cases i <;> rfl

theorem val2 {α : Type} (x : Fin 2 → α × (Fin 2 → V)) :
    (fun p : Fin 2 × Fin 2 => (x p.1).2 p.2) = fun p => ![(x 0).2, (x 1).2] p.1 p.2 := by
  funext ⟨i, j⟩; fin_cases i <;> rfl

theorem val3 {α : Type} (x : Fin 3 → α × (Fin 2 → V)) :
    (fun p : Fin 3 × Fin 2 => (x p.1).2 p.2) =
      fun p => ![(x 0).2, (x 1).2, (x 2).2] p.1 p.2 := by
  funext ⟨i, j⟩; fin_cases i <;> rfl

/-- The interpreted structure is isomorphic to the encoding of the gadget. -/
noncomputable def isoU : @Language.Equiv Language.negQuery (interp.MapRel V) (Spec.Univ (gq V)) _
    (encStr V) := by
  letI := encStr V
  exact
  { toEquiv := (mapToElt V).trans eltEquiv
    map_fun' := fun f => isEmptyElim f
    map_rel' := by
      intro n R xs
      have hx : ∀ i, (((mapToElt V).trans eltEquiv) (xs i)) =
          toU (xs i).1.1 (xs i).1.2 ((realize_domF _ _).mp (xs i).2) := fun i => rfl
      change Spec.encRel (gq V) R (((mapToElt V).trans eltEquiv) ∘ xs) = true ↔
        (relF R fun i => (xs i).1.1).Realize fun p => (xs p.1).1.2 p.2
      cases R
      · rw [comp1, hx, enc_isPos]; simp [relF]
      · rw [comp1, hx, enc_isNeg]; simp [relF]
      · rw [comp2, hx, hx, enc_lt]
        simp only [relF]
        rw [val2 V (fun i => (xs i).1)]
      · rw [comp2, hx, hx, enc_predBit]; simp [relF]
      · rw [comp2, hx, hx, enc_argAt]; simp [relF]
      · rw [comp2, hx, hx, enc_argVar]; simp [relF]
      · rw [comp3, hx, hx, hx, enc_argBit]
        simp only [relF]
        rw [val3 V (fun i => (xs i).1)] }

end Iso

/-- **The hardness reduction**: 3-colorability reduces to the problem for `k = 1`. -/
noncomputable def threeCol_red :
    DescriptiveComplexity.ThreeCol ≤ʳᶠᵒ[≤] (Spec.wellFormed 1 ⊓ Spec.problem 1) where
  Tag := Tg
  dim := 2
  toRelInterpretation := interp
  dom_nonempty := by
    intro A _ _ _ _
    letI := Fintype.ofFinite A
    exact ⟨.P, fun _ => vmin, (realize_domF (V := A) Tg.P (fun _ => vmin)).mpr ⟨rfl, vmin_le⟩⟩
  correct := by
    intro A _ _ _ _
    letI := Fintype.ofFinite A
    letI := encStr A
    rw [(Spec.wellFormed 1 ⊓ Spec.problem 1).iso_invariant (isoU A)]
    exact gq_isYes_iff.symm.trans (Spec.faithful 1 (gq A))

theorem problem_NP_hard : DescriptiveComplexity.NP.Hard (Spec.wellFormed 1 ⊓ Spec.problem 1) :=
  DescriptiveComplexity.NP.hard_of_relOrderedReduction threeCol_red
    DescriptiveComplexity.threeCol_NP_hard

end Hard

end Problem
