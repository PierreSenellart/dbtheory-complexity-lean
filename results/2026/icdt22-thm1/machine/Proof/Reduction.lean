import Proof.Clause
import Proof.Inc
import Proof.Ex
import Proof.Determinacy
import Spec

/-!
# The reduction from quantified Boolean formulas to determinacy

An instance `(ps, ψ)` of `TQBFCNF` (the formula `∃ x₁ ∀ y₁ ⋯ ∃ xₙ ∀ yₙ, ψ`) is mapped to the
determinacy instance whose query accepts `start · Σ* · end` and whose views accept
`start · (Σ* \ L(B)) · end` for the checking automata `B`: the format automaton, one automaton per
clause of `ψ`, and one counter and one consistency automaton per round. The views determine the
query exactly when no word is accepted by all checking automata, that is, when the formula is
false.
-/

namespace Proof

open CDFA Cslib.Logic.PL Problem

/-- The checking automata. -/
def checks (n : ℕ) (vs : List ℕ) (ψ : CNF ℕ) : List CDFA :=
  fmt n :: (ψ.map (clauseDFA n vs) ++ ((List.range n).map (incDFA n) ++
    (List.range n).map (exDFA n)))

theorem checks_valid (n : ℕ) (vs : List ℕ) (ψ : CNF ℕ) :
    ∀ B ∈ checks n vs ψ, B.Valid (4 * n + 1) := by
  intro B hB
  simp only [checks, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hB
  rcases hB with rfl | ⟨C, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · exact fmt_valid n
  · exact clauseDFA_valid n vs C
  · exact incDFA_valid n i
  · exact exDFA_valid n i

theorem exists_word_iff (n : ℕ) (vs : List ℕ) (hvs : vs.length = 2 * n) (ψ : CNF ℕ) :
    (∃ u : List ℕ, (∀ a ∈ u, a < 4 * n + 1) ∧ ∀ B ∈ checks n vs ψ, B.acc (B.run u) = true) ↔
      Tr n (fun b => ψ.eval (upd (fun _ => false) vs b) = true) := by
  constructor
  · rintro ⟨u, hu, hacc⟩
    obtain ⟨L, hne, hL, rfl⟩ := fmt_parse n u hu (hacc _ (by simp [checks]))
    refine tr_of_checks n _ L hne hL ?_ ?_ ?_
    · intro b hb
      rw [CNF.eval_eq_true_iff]
      intro C hC
      exact (clause_accepts_iff n vs hvs C L hL).1
        (hacc _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hC)))) b hb
    · intro i hi
      exact (inc_accepts_iff n i hi L hne hL).1 (hacc _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_range.2 hi))))))
    · intro i hi
      exact (ex_accepts_iff n i hi L hne hL).1 (hacc _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_range.2 hi))))))
  · intro h
    obtain ⟨L, hne, hL, hP, hinc, hex⟩ := checks_of_tr n _ h
    refine ⟨word n L, lt_of_mem_word n L hL, ?_⟩
    intro B hB
    simp only [checks, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hB
    rcases hB with rfl | ⟨C, hC, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact fmt_accepts n L hL hne
    · exact (clause_accepts_iff n vs hvs C L hL).2 fun b hb =>
        (CNF.eval_eq_true_iff _ _).1 (hP b hb) C hC
    · exact (inc_accepts_iff n i hi L hne hL).2 (hinc i hi)
    · exact (ex_accepts_iff n i hi L hne hL).2 (hex i hi)

/-- **The reduction.** -/
def reduce (x : List (ℕ × ℕ) × CNF ℕ) : Instance :=
  ⟨4 * x.1.length + 1 + 2,
    (checks x.1.length (QBF.roundVars x.1) x.2).map (CDFA.view (4 * x.1.length + 1)),
    CDFA.view (4 * x.1.length + 1) CDFA.triv⟩

theorem length_roundVars (ps : List (ℕ × ℕ)) : (QBF.roundVars ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [QBF.roundVars, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]
    ring

theorem reduce_isYes_iff (X : Semantics) (x : List (ℕ × ℕ) × CNF ℕ) :
    IsYes X (reduce x) ↔ ¬ (QBF.rounds x.1 (QBF.ofCNF x.2)).eval (fun _ => false) = true := by
  obtain ⟨ps, ψ⟩ := x
  set n := ps.length
  have hvalid := checks_valid n (QBF.roundVars ps) ψ
  have hwf : (reduce (ps, ψ)).WellFormed := by
    refine ⟨fun A hA => ?_, view_wellFormed _ _ (triv_valid _)⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
    exact view_wellFormed _ _ (hvalid B hB)
  have hdet : (reduce (ps, ψ)).Deterministic := by
    refine ⟨fun A hA => ?_, view_deterministic _ _⟩
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 hA
    exact view_deterministic _ _
  simp only [IsYes, hwf, hdet, true_and]
  rw [reduce, determines_iff X _ _ hvalid, eval_rounds_iff]
  simp only [QBF.eval_ofCNF]
  rw [← exists_word_iff n _ (length_roundVars ps) ψ]
  constructor
  · rintro h ⟨u, hu, hacc⟩
    obtain ⟨B, hB, hB'⟩ := h u hu
    rw [hacc B hB] at hB'
    exact Bool.noConfusion hB'
  · intro h u hu
    by_contra hno
    push Not at hno
    exact h ⟨u, hu, fun B hB => by simpa using hno B hB⟩

end Proof
