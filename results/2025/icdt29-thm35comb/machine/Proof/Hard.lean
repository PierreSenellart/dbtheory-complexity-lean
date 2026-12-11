import Proof.HardSem

/-!
# Combined complexity of linear FC-Datalog is `PSPACE`-hard

True quantified Boolean formulas in alternating prenex conjunctive normal form (`TQBFCNF`) reduce
to model checking of a non-recursive, hence linear, FC-Datalog program on the one-letter word `a`.
-/

open Problem ProofBasic Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace Hard

variable {xs : List ℕ} {ψ : CNF ℕ}

theorem mem_relDecls {N m R k : ℕ} :
    (R, k) ∈ relDecls N m ↔ (R ≤ N ∧ k = R) ∨ ∃ i < m, R = N + 1 + i ∧ k = N := by
  simp only [relDecls, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, h1, h2⟩ | ⟨i, hi, h1, h2⟩)
    · subst h1 h2; exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr ⟨i, hi, h1.symm, h2.symm⟩
  · rintro (⟨hR, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact Or.inl ⟨k, by omega, rfl, rfl⟩
    · exact Or.inr ⟨i, hi, rfl, rfl⟩

theorem hasArity_iff {R k : ℕ} : (program xs ψ).HasArity R k ↔
    (R ≤ xs.length ∧ k = R) ∨ ∃ i < ψ.length, R = xs.length + 1 + i ∧ k = xs.length :=
  mem_relDecls

theorem nodup_relDecls (N m : ℕ) : ((relDecls N m).map Prod.fst).Nodup := by
  simp only [relDecls, List.map_append, List.map_map]
  refine List.Nodup.append ?_ ?_ ?_
  · simpa [Function.comp_def] using List.nodup_range
  · simp only [Function.comp_def]
    exact (List.nodup_range).map fun a b h => by omega
  · intro a ha hb
    simp only [List.mem_map, List.mem_range, Function.comp_apply] at ha hb
    obtain ⟨j, hj, rfl⟩ := ha
    obtain ⟨i, hi, h⟩ := hb
    omega

theorem mem_vars_atom_of_mem_vars {N v : ℕ} (hv : v ∈ vars N) :
    ∃ φ ∈ domAtoms N, v ∈ φ.vars :=
  ⟨.eq v [.var v], mem_domAtoms_vars hv, by simp [Atom.vars]⟩

theorem wellFormed_program : (program xs ψ).WellFormedBoolean := by
  refine ⟨nodup_relDecls _ _, (hasArity_iff (R := 0) (k := 0)).2 (Or.inl ⟨by omega, rfl⟩),
    fun r hr => ?_⟩
  rcases mem_rules.1 hr with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, l, hl, rfl⟩
  · by_cases hpar : j % 2 = 0
    · rw [quantRule_even hpar]
      refine ⟨hasArity_iff.2 (Or.inl ⟨show j ≤ xs.length by omega, length_vars j⟩), by simp,
        fun x hx => ?_,
        fun R ys h => ?_⟩
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        simp only [Atom.vars, mem_vars] at hx ⊢; omega
      · simp only [List.mem_singleton, Atom.rel.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hasArity_iff.2 (Or.inl ⟨by omega, length_vars _⟩)
    · rw [quantRule_odd hpar]
      refine ⟨hasArity_iff.2 (Or.inl ⟨show j ≤ xs.length by omega, length_vars j⟩), by simp,
        fun x hx => ?_,
        fun R ys h => ?_⟩
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        simp only [Atom.vars, mem_vars] at hx ⊢; omega
      · simp only [List.mem_cons, Atom.rel.injEq, reduceCtorEq, List.not_mem_nil, or_false] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hasArity_iff.2 (Or.inl ⟨by omega, length_vars _⟩)
        · exact hasArity_iff.2 (Or.inl ⟨by omega, by simp [length_vars]⟩)
  · refine ⟨hasArity_iff.2 (Or.inl ⟨le_rfl, length_vars _⟩), by simp [matrixRule, domAtoms],
      fun x hx => ?_, fun R ys h => ?_⟩
    · obtain ⟨φ, hφ, hxφ⟩ := mem_vars_atom_of_mem_vars hx
      exact ⟨φ, by simp only [matrixRule, List.mem_append]; exact Or.inl hφ, hxφ⟩
    · obtain ⟨i, hi, rfl, rfl⟩ := rel_mem_matrixRule.1 h
      exact hasArity_iff.2 (Or.inr ⟨i, hi, rfl, length_vars _⟩)
  · refine ⟨hasArity_iff.2 (Or.inr ⟨i, hi, rfl, length_vars _⟩), by simp [litRule],
      fun x hx => ?_, fun R ys h => ?_⟩
    · obtain ⟨φ, hφ, hxφ⟩ := mem_vars_atom_of_mem_vars hx
      exact ⟨φ, by simp only [litRule, List.mem_append]; exact Or.inl hφ, hxφ⟩
    · exfalso
      simp only [litRule, List.mem_append, List.mem_singleton, litAtom, reduceCtorEq,
        or_false] at h
      exact not_rel_domAtoms h

theorem calls_lt {R R' : ℕ} (h : (program xs ψ).Calls R R') : R < R' := by
  obtain ⟨r, hr, rfl, ys, hys⟩ := h
  rcases mem_rules.1 hr with ⟨j, hj, rfl⟩ | rfl | ⟨i, hi, l, hl, rfl⟩
  · rw [quantRule_headRel]
    by_cases hpar : j % 2 = 0
    · rw [quantRule_even hpar] at hys
      simp only [List.mem_singleton, Atom.rel.injEq] at hys
      omega
    · rw [quantRule_odd hpar] at hys
      simp only [List.mem_cons, Atom.rel.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hys
      omega
  · obtain ⟨i, hi, rfl, rfl⟩ := rel_mem_matrixRule.1 hys
    simp [matrixRule]; omega
  · exfalso
    simp only [litRule, List.mem_append, List.mem_singleton, litAtom, reduceCtorEq,
      or_false] at hys
    exact not_rel_domAtoms hys

theorem transGen_calls_lt {R R' : ℕ} (h : Relation.TransGen (program xs ψ).Calls R R') :
    R < R' := by
  induction h with
  | single h => exact calls_lt h
  | tail _ h ih => exact ih.trans (calls_lt h)

theorem linear_program : (program xs ψ).Linear := by
  intro r _ i j hi hj h _
  exfalso
  revert h
  cases r.body[i] with
  | eq _ _ => exact id
  | rel R _ =>
    intro h
    exact lt_irrefl _ ((transGen_calls_lt h.1).trans (transGen_calls_lt h.2))

/-- **The reduction is correct.** -/
theorem reduce_mem_iff (x : List (ℕ × ℕ) × CNF ℕ) :
    reduce x ∈ {i | IsYes i} ↔ x ∈ TQBFCNF := by
  obtain ⟨ps, ψ⟩ := x
  unfold reduce
  split_ifs with hall
  · have hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hall
    have hclosed := (QBF.closed_rounds_ofCNF_iff ps ψ).2 hvars
    simp only [Set.mem_ofPred_eq, IsYes]
    rw [and_iff_right wellFormed_program, and_iff_right linear_program, accepts_program hvars,
      TQBFCNF, Set.mem_ofPred_eq, mem_TQBF_iff_of_closed hclosed (fun _ => false),
      QBF.eval_rounds_eq_true_iff, ← QBF.length_roundVars]
    refine alternation_congr_of_length fun z hz => ?_
    rw [sum_replicate_one] at hz
    rw [QBF.eval_ofCNF]
    refine Eq.congr_left (CNF.eval_congr fun v hv => ?_)
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv
    obtain ⟨c, hc, hlc⟩ := List.mem_flatten.1 hl
    exact (GeneralizedGeography.updates_eq_getD_lastIdx _ _ z hz l.1 (hvars c hc l hlc)).symm
  · refine iff_of_false (fun h => ?_) fun h => hall ?_
    · obtain ⟨r, hr, -⟩ := derives_iff.1 h.2.2
      simp at hr
    · simpa only [List.all_eq_true, decide_eq_true_eq] using
        (QBF.closed_rounds_ofCNF_iff ps ψ).1 h.1

/-- **Combined complexity of linear FC-Datalog is `PSPACE`-hard.** -/
theorem pspaceHard : PSPACEHard Spec.enc {i | IsYes i} :=
  TQBFCNF_pspaceHard.trans ⟨reduce, polyTime_reduce, fun x => (reduce_mem_iff x).symm⟩

end Hard
