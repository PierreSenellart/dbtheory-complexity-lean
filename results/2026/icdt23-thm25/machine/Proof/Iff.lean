import Proof.Correct

/-!
# The full-ded is uniformly one-bounded exactly when the machine accepts
-/

namespace Proof

open Problem Turing

variable {k : ℕ} {State : Type} [Fintype State]
variable {tm : MultiTapeTM k Bool State} {x : List Bool} {m : ℕ}

theorem mem_vars_of_mem {a : Atom} {v : ℕ} (h : Term.var v ∈ a.args) : v ∈ a.vars := by
  unfold Atom.vars
  exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem mem_args_of_mem_vars {a : Atom} {v : ℕ} (h : v ∈ a.vars) : Term.var v ∈ a.args := by
  unfold Atom.vars at h
  obtain ⟨t, ht, he⟩ := List.mem_filterMap.mp h
  cases t with
  | var w => simp at he; rw [← he]; exact ht
  | const c => simp at he

theorem head_full (B : ℕ) :
    ∀ v ∈ (headAtom k m).vars, ∃ l ∈ lhsAtoms k m B, v ∈ l.vars := by
  intro v hv
  have h := mem_args_of_mem_vars hv
  simp only [headAtom, colA, vecT, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (⟨i, hi, he⟩ | ⟨i, hi, he⟩) | he
  · refine ⟨⟨pTB, [.var 0, vT k 6 i, vT k 7 i]⟩, mem_lhs_perBit hi (by simp [perBit]),
      mem_vars_of_mem ?_⟩
    simp [vT] at he ⊢; simp [he]
  · refine ⟨⟨pZB, [.var 0, vT k 1 i, vT k 5 i, vT k 8 i]⟩, mem_lhs_perBit hi (by simp [perBit]),
      mem_vars_of_mem ?_⟩
    simp [vT] at he ⊢; simp [he]
  · refine ⟨⟨pFIN, [.var 0, .var 1, .var 4, cT k 12 0 m, .var 2]⟩, by simp [lhsAtoms],
      mem_vars_of_mem ?_⟩
    simp at he; simp [he]

theorem head_ne_acc : headAtom k m ≠ GAtom.toAtom (accAtom k State m) := by
  intro h
  have h1 : Term.var 2 ∈ (headAtom k m).args := by simp [headAtom, colA]
  rw [h] at h1
  simp [GAtom.toAtom] at h1

/-- The machine halts with output `[true]` within `2 ^ m` steps. -/
def AcceptsWithin (tm : MultiTapeTM k Bool State) (x : List Bool) (m : ℕ) : Prop :=
  ∃ τ < 2 ^ m, (run tm x τ).state = none ∧ (run tm x τ).output = [true]

theorem init_match (hF : Fit tm x m) :
    ∃ σ : Subst, ∀ l ∈ lhsAtoms k m (bnd x), l.subst σ ∈ (DB tm x m).toFinset := by
  have hBm : bnd x + 1 < 2 ^ m := by
    have := hF.bnd_lt; have := two_pow_eq hF.one_le; have : 0 < half m := by omega
    omega
  exact ⟨_, asg_lhs hF _ le_rfl (M := 1) (τ := 0) (z := bnd x + 1) (by omega)
    (fun z' _ h => init_mem_DB (h rfl)) hBm (fun _ => ⟨by omega, rfl⟩) (by omega) (by omega)⟩

theorem entails_of_accepts (hF : Fit tm x m) (hacc : AcceptsWithin tm x m) (Mo : Database)
    (hD : (DB tm x m).toFinset ⊆ Mo) (hMo : TSat (lhsAtoms k m (bnd x)) (headAtom k m) Mo) :
    accAtom k State m ∈ Mo := by
  obtain ⟨τ, hτ, hs, ho⟩ := hacc
  have hcols := complete hF Mo hD hMo τ hτ
  rw [← asg_head_acc (tm := tm) (x := x) (τ := τ) (z := 0)]
  apply hMo
  refine asg_lhs hF Mo hD (M := 2) (by omega) (fun z hz _ => hcols z hz) (by positivity)
    (by omega) (by omega) (fun _ => ⟨?_, ?_⟩)
  · simp [cols, colOf, hs]
  · simp [cols, colOf, ho, OutV.ofList]

theorem acc_not_mem_cSet (hF : Fit tm x m) : accAtom k State m ∉ cSet tm x m := by
  intro h
  obtain ⟨τ, -, z, -, he⟩ := mem_cSet_col hF h rfl
  simp only [accAtom, trueFact, colFact, GAtom.mk.injEq, true_and] at he
  have h1 := List.append_inj he (by simp [length_bitsL])
  simp only [List.cons.injEq, and_true] at h1
  have := code_lt (colOf (half m) (run tm x τ) z)
  rw [← h1.2] at this
  exact lt_irrefl _ this

theorem tsat_cSet (hF : Fit tm x m) (hacc : ¬ AcceptsWithin tm x m) :
    TSat (lhsAtoms k m (bnd x)) (headAtom k m) (cSet tm x m) := by
  intro σ hσ
  obtain ⟨τ, hτ, z, hz, -, h⟩ := sound hF σ hσ
  rcases h with ⟨hτ1, he⟩ | ⟨zf, hzf, -, he⟩ | ⟨hs, ho⟩
  · rw [he]; exact trueSet_subset_cSet (mem_trueSet.mpr ⟨τ + 1, hτ1, z, hz, rfl⟩)
  · rw [he]; exact trueSet_subset_cSet (mem_trueSet.mpr ⟨0, by positivity, zf, hzf, rfl⟩)
  · exact absurd ⟨τ, hτ, hs, ho⟩ hacc

theorem cSet_least (hF : Fit tm x m) (Mo : Database) (hD : (DB tm x m).toFinset ⊆ Mo)
    (hMo : TSat (lhsAtoms k m (bnd x)) (headAtom k m) Mo) : cSet tm x m ⊆ Mo := by
  intro g hg
  simp only [cSet, Finset.mem_union] at hg
  rcases hg with hg | hg
  · exact hD hg
  · obtain ⟨τ, hτ, z, hz, rfl⟩ := mem_trueSet.mp hg
    exact complete hF Mo hD hMo τ hτ z hz

/-- **The reduction is correct.** -/
theorem isYes_theDed_iff (hF : Fit tm x m) : IsYes (theDed tm x m) ↔ AcceptsWithin tm x m := by
  have h2 := two_pow_eq hF.one_le
  have hB := hF.bnd_lt
  constructor
  · intro hyes
    by_contra hacc
    refine not_isYes_ded (cSet tm x m) DB_subset_cSet (tsat_cSet hF hacc) (acc_not_mem_cSet hF)
      (cSet_least hF) (trueFact tm x m 1 (half m))
      (trueSet_subset_cSet (mem_trueSet.mpr ⟨1, by omega, half m, by omega, rfl⟩)) ?_ ?_ hyes
    · intro hb
      obtain ⟨z, hz, he⟩ := mem_DB_col hF (List.mem_toFinset.mp hb) rfl
      have := (trueFact_inj (by omega) (by omega) (by omega) (by omega) he).1
      omega
    · intro σ hσ heq
      have hσ' : ∀ l ∈ lhsAtoms k m (bnd x), l.subst σ ∈ cSet tm x m :=
        fun l hl => DB_subset_cSet (hσ l hl)
      obtain ⟨τ, hτ, z, hz, hC, h⟩ := sound hF σ hσ'
      have hCD := hσ (colA k m 0 1 4) (by simp [lhsAtoms])
      rw [hC] at hCD
      obtain ⟨z', hz', he'⟩ := mem_DB_col hF (List.mem_toFinset.mp hCD) rfl
      obtain ⟨rfl, rfl⟩ := trueFact_inj hτ hz (by omega) (by omega) he'
      rcases h with ⟨hτ1, he⟩ | ⟨zf, hzf, -, he⟩ | ⟨hs, ho⟩
      · rw [he] at heq
        have := (trueFact_inj hτ1 hz (by omega) (by omega) heq).2
        omega
      · rw [he] at heq
        have := (trueFact_inj (by omega) hzf (by omega) (by omega) heq).1
        omega
      · exact hacc ⟨0, by omega, hs, ho⟩
  · intro hacc
    exact isYes_ded_of_entails (head_full _) head_ne_acc (init_match hF)
      (entails_of_accepts hF hacc)

end Proof
