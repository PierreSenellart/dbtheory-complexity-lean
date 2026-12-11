import DescriptiveComplexity.Problems.Sat.Hardness
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Syntax

/-!
# Normalizing CNF formulas

The paper assumes, without loss of generality, that no clause contains a variable
together with its negation and that no variable occurs in every clause. The
reduction of Section 3 needs, more precisely, that no clause is tautological and
that no *literal* occurs in every clause. This file builds a first-order reduction
from SAT to SAT restricted to such formulas (`NiceSAT`): tautological clauses are
dropped, and two fresh clauses `(y_a)` and `(z_a)` on fresh variables are added for
every element `a`.

Concretely, the output universe is `Fin 3 × A`: `(0, a)` is the original element
(a clause if `a` is a non-tautological clause), and `(1, a)`, `(2, a)` are both
fresh variables and fresh clauses, the clause `(1, a)` containing the positive
literal `(2, a)` and vice versa.
-/

namespace AMProof

open FirstOrder Language Structure DescriptiveComplexity

/-- No clause is tautological, and every literal is avoided by some clause. -/
noncomputable def niceSentence : Language.sat.Sentence :=
  fo% (∀ c, satIsClause(c) → ∀ x, ¬ (satPosIn(c, x) ∧ satNegIn(c, x))) ∧
    ∀ x, (∃ c, satIsClause(c) ∧ ¬ satPosIn(c, x)) ∧ (∃ c, satIsClause(c) ∧ ¬ satNegIn(c, x))

/-- SAT restricted to nice formulas. -/
noncomputable def NiceSAT : DecisionProblem Language.sat :=
  DecisionProblem.ofSentence niceSentence ⊓ SAT

section Semantics

variable {A : Type} [Language.sat.Structure A]

/-- The nice condition, semantically. -/
def IsNice (A : Type) [Language.sat.Structure A] : Prop :=
  (∀ c : A, RelMap satIsClause ![c] → ∀ x, ¬ (RelMap satPosIn ![c, x] ∧ RelMap satNegIn ![c, x])) ∧
    ∀ x : A, (∃ c, RelMap satIsClause ![c] ∧ ¬ RelMap satPosIn ![c, x]) ∧
      (∃ c, RelMap satIsClause ![c] ∧ ¬ RelMap satNegIn ![c, x])

theorem realize_niceSentence : A ⊨ niceSentence ↔ IsNice A := by
  unfold niceSentence IsNice
  simp only [Sentence.Realize, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_inf, Formula.realize_not, Formula.realize_rel₂,
    Formula.realize_rel₁, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Formula.realize_iExs, Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi, Fin.exists_fin_succ_pi,
    Fin.exists_fin_zero_pi, Fin.cons_zero]

end Semantics

/-! ### The normalizing interpretation -/

/-- The clauses of the output: the non-tautological clauses on copy `0`, every
element on copies `1` and `2`. -/
noncomputable def niceClF (t : Fin 3) : Language.sat.Formula (Fin 1 × Fin 1) :=
  if t = 0 then fo%⟨u⟩ satIsClause(u) ∧ ¬ (∃ x, satPosIn(u, x) ∧ satNegIn(u, x)) else ⊤

/-- Positive occurrences: the original ones on copy `0`, and `(1, a) ∋ (2, a)`,
`(2, a) ∋ (1, a)`. -/
noncomputable def nicePosF (t t' : Fin 3) : Language.sat.Formula (Fin 2 × Fin 1) :=
  if t = 0 ∧ t' = 0 then fo%⟨u, v⟩ satPosIn(u, v)
  else if (t = 1 ∧ t' = 2) ∨ (t = 2 ∧ t' = 1) then fo%⟨u, v⟩ u ≐ v
  else ⊥

/-- Negative occurrences: the original ones on copy `0`. -/
noncomputable def niceNegF (t t' : Fin 3) : Language.sat.Formula (Fin 2 × Fin 1) :=
  if t = 0 ∧ t' = 0 then fo%⟨u, v⟩ satNegIn(u, v) else ⊥

/-- The interpretation. -/
noncomputable def niceInterp : FOInterpretation Language.sat Language.sat (Fin 3) 1 where
  relFormula {n} R :=
    match n, R with
    | _, .isClause => fun t => niceClF (t 0)
    | _, .posIn => fun t => nicePosF (t 0) (t 1)
    | _, .negIn => fun t => niceNegF (t 0) (t 1)

section Map

variable {A : Type} [Language.sat.Structure A]

theorem nice_isClause (x : niceInterp.Map A) :
    RelMap satIsClause ![x] ↔
      (x.1 = 0 → RelMap satIsClause ![x.2 0] ∧
        ¬ ∃ y, RelMap satPosIn ![x.2 0, y] ∧ RelMap satNegIn ![x.2 0, y]) := by
  rw [FOInterpretation.relMap_map]
  change (niceClF (![x] 0).1).Realize _ ↔ _
  simp only [Matrix.cons_val_fin_one]
  unfold niceClF
  split_ifs with ht
  · simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_iExs,
      Formula.realize_rel₁, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.exists_fin_succ_pi, Fin.exists_fin_zero_pi, Fin.cons_zero, ht, true_implies]
  · simp [ht]

theorem nice_posIn (x y : niceInterp.Map A) :
    RelMap satPosIn ![x, y] ↔
      (x.1 = 0 ∧ y.1 = 0 ∧ RelMap satPosIn ![x.2 0, y.2 0]) ∨
        (((x.1 = 1 ∧ y.1 = 2) ∨ (x.1 = 2 ∧ y.1 = 1)) ∧ x.2 0 = y.2 0) := by
  rw [FOInterpretation.relMap_map]
  change (nicePosF (![x, y] 0).1 (![x, y] 1).1).Realize _ ↔ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold nicePosF
  split_ifs with h1 h2
  · obtain ⟨h1, h1'⟩ := h1
    simp [h1, h1']
  · simp only [Formula.realize_equal, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h; exact Or.inr ⟨h2, h⟩
    · rintro (⟨ha, hb, -⟩ | ⟨-, h⟩)
      · exact absurd ⟨ha, hb⟩ h1
      · exact h
  · simp only [Formula.realize_bot, false_iff, not_or, not_and]
    exact ⟨fun ht ht' => absurd ⟨ht, ht'⟩ h1, fun h => absurd h h2⟩

theorem nice_negIn (x y : niceInterp.Map A) :
    RelMap satNegIn ![x, y] ↔ (x.1 = 0 ∧ y.1 = 0 ∧ RelMap satNegIn ![x.2 0, y.2 0]) := by
  rw [FOInterpretation.relMap_map]
  change (niceNegF (![x, y] 0).1 (![x, y] 1).1).Realize _ ↔ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold niceNegF
  split_ifs with h1
  · obtain ⟨h1, h1'⟩ := h1
    simp [h1, h1']
  · simp only [Formula.realize_bot, false_iff, not_and]
    exact fun ht ht' => absurd ⟨ht, ht'⟩ h1

/-- An element of the output, from a copy and an input element. -/
def nmk (t : Fin 3) (a : A) : niceInterp.Map A := (t, fun _ => a)

theorem nmk_eta (x : niceInterp.Map A) : x = nmk x.1 (x.2 0) := by
  obtain ⟨t, w⟩ := x
  show (t, w) = (t, fun _ => w 0)
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> simp

/-- The output is always nice. -/
theorem nice_map : IsNice (niceInterp.Map A) := by
  refine ⟨fun c hc x hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [nice_isClause] at hc
    rw [nice_posIn, nice_negIn] at hx
    obtain ⟨hp, hn⟩ := hx
    obtain ⟨h0, h0', hn⟩ := hn
    rcases hp with ⟨-, -, hp⟩ | ⟨h, -⟩
    · exact (hc h0).2 ⟨x.2 0, hp, hn⟩
    · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h0] at h <;> exact absurd h (by decide)
  · -- the positive literal `x` is avoided by `(1, a)` or `(2, a)`
    by_cases hx : x.1 = 2
    · refine ⟨nmk 2 (x.2 0), by rw [nice_isClause]; simp [nmk], ?_⟩
      rw [nice_posIn]
      simp [nmk, hx]
    · refine ⟨nmk 1 (x.2 0), by rw [nice_isClause]; simp [nmk], ?_⟩
      rw [nice_posIn]
      simp [nmk, hx]
  · refine ⟨nmk 1 (x.2 0), by rw [nice_isClause]; simp [nmk], ?_⟩
    rw [nice_negIn]
    simp [nmk]

theorem satisfiable_map_iff : Satisfiable A ↔ Satisfiable (niceInterp.Map A) := by
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨fun x => x.1 ≠ 0 ∨ ν (x.2 0), fun c hc => ?_⟩
    rw [nice_isClause] at hc
    rcases fin3_cases c.1 with h0 | h1 | h2
    · obtain ⟨hcl, -⟩ := hc h0
      obtain ⟨x, hx⟩ := hν (c.2 0) hcl
      refine ⟨nmk 0 x, ?_⟩
      rw [nice_posIn, nice_negIn]
      rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
      · exact Or.inl ⟨Or.inl ⟨h0, by simp [nmk], by simpa [nmk] using hp⟩, Or.inr (by simpa [nmk])⟩
      · refine Or.inr ⟨⟨h0, by simp [nmk], by simpa [nmk] using hn⟩, ?_⟩
        simpa [nmk] using hx
    · refine ⟨nmk 2 (c.2 0), Or.inl ⟨?_, Or.inl (by simp [nmk])⟩⟩
      rw [nice_posIn]
      exact Or.inr ⟨Or.inl ⟨h1, by simp [nmk]⟩, by simp [nmk]⟩
    · refine ⟨nmk 1 (c.2 0), Or.inl ⟨?_, Or.inl (by simp [nmk])⟩⟩
      rw [nice_posIn]
      exact Or.inr ⟨Or.inr ⟨h2, by simp [nmk]⟩, by simp [nmk]⟩
  · rintro ⟨ν, hν⟩
    refine ⟨fun a => ν (nmk 0 a), fun c hc => ?_⟩
    by_cases htaut : ∃ x, RelMap satPosIn ![c, x] ∧ RelMap satNegIn ![c, x]
    · obtain ⟨x, hp, hn⟩ := htaut
      by_cases hx : ν (nmk 0 x)
      · exact ⟨x, Or.inl ⟨hp, hx⟩⟩
      · exact ⟨x, Or.inr ⟨hn, hx⟩⟩
    · have hc' : RelMap satIsClause ![nmk 0 c] := by
        rw [nice_isClause]
        intro _
        exact ⟨by simpa [nmk] using hc, by simpa [nmk] using htaut⟩
      obtain ⟨x, hx⟩ := hν _ hc'
      rw [nice_posIn, nice_negIn] at hx
      rcases hx with ⟨hp, hx⟩ | ⟨hn, hx⟩
      · rcases hp with ⟨-, hx0, hp⟩ | ⟨h, -⟩
        · refine ⟨x.2 0, Or.inl ⟨by simpa [nmk] using hp, ?_⟩⟩
          rw [nmk_eta x, hx0] at hx
          exact hx
        · simp [nmk] at h
      · obtain ⟨-, hx0, hn⟩ := hn
        refine ⟨x.2 0, Or.inr ⟨by simpa [nmk] using hn, ?_⟩⟩
        rw [nmk_eta x, hx0] at hx
        exact hx

end Map

/-- **Normalization is a first-order reduction**. -/
noncomputable def sat_fo_reduction_niceSat : SAT ≤ᶠᵒ NiceSAT where
  Tag := Fin 3
  dim := 1
  toInterpretation := niceInterp
  correct := fun A _ _ _ => by
    change Satisfiable A ↔ (_ ⊨ niceSentence) ∧ Satisfiable (niceInterp.Map A)
    rw [realize_niceSentence, satisfiable_map_iff]
    exact ⟨fun h => ⟨nice_map, h⟩, fun h => h.2⟩

theorem niceSat_NP_hard : NP.Hard NiceSAT :=
  NP.hard_of_foReduction sat_fo_reduction_niceSat sat_NP_hard

end AMProof
