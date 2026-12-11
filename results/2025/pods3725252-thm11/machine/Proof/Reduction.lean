import Proof.Core
import Proof.Membership

/-! # Correctness of the reduction from EU3SAT, and sortedness of its output -/

open scoped List
open Cslib.Logic.PL Cslib.Complexity

namespace AMCS

variable {N : ℕ} {ψ : List (List (ℕ × Bool))}

/-! ### The fresh prefixes do not change the common subsequences -/

theorem commonL_Slist_iff (X : List ℕ) : CommonL (Slist N ψ) X ↔ Common N ψ X := by
  simp only [CommonL, Slist, List.mem_cons, List.mem_map, forall_eq_or_imp, Common]
  refine and_congr_right fun h0 => ⟨fun h c hc => ?_, fun h T ⟨p, hp, hT⟩ => ?_⟩
  · have : c ∈ (ψ.zipIdx).map Prod.fst := by rw [List.zipIdx_map_fst]; exact hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
    have hs := h _ ⟨p, hp, rfl⟩
    rcases List.sublist_cons_iff.1 hs with hs | ⟨r, rfl, -⟩
    · exact hs
    · have := mem_S0.1 (h0.subset List.mem_cons_self); omega
  · subst hT
    have : p.1 ∈ (ψ.zipIdx).map Prod.fst := List.mem_map_of_mem hp
    rw [List.zipIdx_map_fst] at this
    exact (h _ this).cons _

theorem MCSL_Slist_iff (X : List ℕ) : MCSL (Slist N ψ) X ↔ IsMax N ψ X := by
  simp only [MCSL, IsMax, commonL_Slist_iff]

theorem isMCS_iff_isMax (X : List ℕ) : Problem.IsMCS (Slist N ψ).toFinset X ↔ IsMax N ψ X := by
  rw [isMCS_iff_MCSL (l := Slist N ψ) (fun T => List.mem_toFinset), MCSL_Slist_iff]

/-- **The constructed instance.** Under the hypotheses `Good`, it satisfies the promise and the
bound `|Z| ≤ n`, and it is a yes-instance exactly when the formula is satisfiable. -/
theorem isYes_iff (hg : Good N ψ) :
    Problem.IsYes ⟨(Slist N ψ).toFinset, (Zlist N).toFinset⟩ ↔
      ∃ σ : ℕ → Bool, ∀ c ∈ ψ, ∃ l ∈ c, σ l.1 = l.2 := by
  rw [← exists_isMax_not_mem_iff hg]
  simp only [Problem.IsYes, isMCS_iff_isMax, List.mem_toFinset]
  refine ⟨fun h => h.2.2, fun h => ⟨fun X hX => ?_, ?_, h⟩⟩
  · obtain ⟨i, hi, rfl⟩ := mem_Zlist.1 hX
    exact isMax_Zstr hg hi
  · calc (Zlist N).toFinset.card ≤ (Zlist N).length := List.toFinset_card_le _
      _ = N := by simp [Zlist]
      _ ≤ (S0 N).length := by rw [S0_eq, List.length_range]; omega
      _ ≤ Problem.zBoundConst * Problem.maxLen (Slist N ψ).toFinset := by
          rw [Problem.zBoundConst, one_mul]
          exact Finset.le_sup (f := List.length) (List.mem_toFinset.2 List.mem_cons_self)

/-! ### Sortedness -/

theorem pairwise_zipIdx (l : List (List (ℕ × Bool))) (n : ℕ) :
    (l.zipIdx n).Pairwise (fun p q => p.2 < q.2) := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    exact ⟨fun q hq => by have := (List.mem_zipIdx hq).1; simp only at this ⊢; omega, ih _⟩

theorem Slist_pairwise (hN : 1 ≤ N) : (Slist N ψ).Pairwise (· < ·) := by
  rw [Slist, List.pairwise_cons, List.pairwise_map]
  refine ⟨fun T hT => ?_, (pairwise_zipIdx ψ 0).imp fun h => List.cons_lt_cons_of_lt (by omega)⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hT
  obtain ⟨m, hm⟩ : ∃ m, 2 * N = m + 1 := ⟨2 * N - 1, by omega⟩
  rw [S0_eq, hm, List.range_succ_eq_map]
  exact List.cons_lt_cons_of_lt (by omega)

/-- Filtering an increasing list by two predicates that first differ at `b`, kept by `p` only. -/
theorem filter_lt_filter {A B : List ℕ} {b : ℕ} (hL : (A ++ b :: B).Pairwise (· < ·))
    {p q : ℕ → Bool} (hA : ∀ x ∈ A, p x = q x) (hp : p b = true) (hq : q b = false)
    (hB : ∃ c ∈ B, q c = true) : (A ++ b :: B).filter p < (A ++ b :: B).filter q := by
  rw [List.filter_append, List.filter_append, List.filter_congr hA]
  apply List.append_left_lt
  rw [List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hq])]
  have hne : B.filter q ≠ [] := by
    obtain ⟨c, hc, hqc⟩ := hB
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hc, hqc⟩)
  obtain ⟨d, r, hdr⟩ := List.exists_cons_of_ne_nil hne
  rw [hdr]
  have hd : d ∈ B := (List.mem_filter.1 (hdr ▸ List.mem_cons_self : d ∈ B.filter q)).1
  have := List.rel_of_pairwise_cons (List.pairwise_append.1 hL).2.1 hd
  exact List.cons_lt_cons_of_lt this

theorem Zstr_lt {i j : ℕ} (hji : j < i) (hi : i < N) : Zstr N i < Zstr N j := by
  rw [Zstr_eq_filter, Zstr_eq_filter, S0_eq]
  obtain ⟨m, hm⟩ : ∃ m, 2 * N = 2 * j + (m + 1) := ⟨2 * N - 2 * j - 1, by omega⟩
  rw [hm, List.range_add, List.range_succ_eq_map, List.map_cons, Nat.add_zero]
  have hsorted := List.pairwise_lt_range (n := 2 * j + (m + 1))
  rw [List.range_add, List.range_succ_eq_map, List.map_cons, Nat.add_zero] at hsorted
  refine filter_lt_filter hsorted (fun x hx => ?_) ?_ ?_ ⟨2 * j + 2, ?_, ?_⟩
  · simp only [List.mem_range] at hx
    simp only [decide_eq_decide]; omega
  · rw [decide_eq_true_iff, show 2 * j / 2 = j by omega]; omega
  · rw [decide_eq_false_iff_not, show 2 * j / 2 = j by omega]; simp
  · simp only [List.mem_map, List.mem_range]
    exact ⟨2, ⟨1, by omega, rfl⟩, rfl⟩
  · rw [decide_eq_true_iff, show (2 * j + 2) / 2 = j + 1 by omega]; omega

theorem Zlist_pairwise : (Zlist N).Pairwise (· < ·) := by
  rw [Zlist, List.pairwise_map, List.pairwise_reverse]
  exact List.pairwise_lt_range.imp_of_mem fun _ hb h => Zstr_lt h (List.mem_range.1 hb)

/-! ### Renaming -/

section Rename

variable {φ : CNF ℕ}

theorem mem_distinctVars_of_mem {c : Clause ℕ} {l : Literal ℕ} (hc : c ∈ φ) (hl : l ∈ c) :
    l.1 ∈ φ.distinctVars :=
  CNF.mem_distinctVars.2 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)

theorem mem_rename {c : List (ℕ × Bool)} :
    c ∈ rename φ ↔ (∃ c₀ ∈ φ, c₀.map (fun l => (φ.distinctVars.idxOf l.1, l.2)) = c) ∨
      c = [(φ.distinctVars.length, true)] ∨ c = [(φ.distinctVars.length + 1, true)] := by
  simp [rename]

theorem good_rename (hφ : φ.IsExactThreeDistinct) :
    Good (φ.distinctVars.length + 2) (rename φ) where
  pos := by omega
  lt c hc l hl := by
    rcases mem_rename.1 hc with ⟨c₀, hc₀, rfl⟩ | rfl | rfl
    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
      have := List.idxOf_lt_length_of_mem (mem_distinctVars_of_mem hc₀ hl₀)
      simp only; omega
    · simp at hl; subst hl; simp
    · simp at hl; subst hl; simp
  noTaut c hc k := by
    rintro ⟨ht, hf⟩
    rcases mem_rename.1 hc with ⟨c₀, hc₀, rfl⟩ | rfl | rfl
    · obtain ⟨l₁, hl₁, e₁⟩ := List.mem_map.1 ht
      obtain ⟨l₂, hl₂, e₂⟩ := List.mem_map.1 hf
      simp only [Prod.mk.injEq] at e₁ e₂
      have hv : l₁.1 = l₂.1 :=
        (List.idxOf_inj (mem_distinctVars_of_mem hc₀ hl₁)).1 (e₁.1.trans e₂.1.symm)
      have := List.inj_on_of_nodup_map (hφ c₀ hc₀).2 hl₁ hl₂ hv
      rw [this] at e₁
      exact absurd (e₁.2.symm.trans e₂.2) (by simp)
    · simp at hf
    · simp at hf
  miss i hi := by
    by_cases h : i = φ.distinctVars.length
    · exact ⟨_, mem_rename.2 (Or.inr (Or.inr rfl)), by simp; omega⟩
    · exact ⟨_, mem_rename.2 (Or.inr (Or.inl rfl)), by simp; omega⟩

theorem sat_rename_iff :
    (∃ σ : ℕ → Bool, ∀ c ∈ rename φ, ∃ l ∈ c, σ l.1 = l.2) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun y => σ (φ.distinctVars.idxOf y), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c₀ hc₀
    rw [Clause.eval_eq_true_iff]
    obtain ⟨l, hl, hσl⟩ := hσ _ (mem_rename.2 (Or.inl ⟨c₀, hc₀, rfl⟩))
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    exact ⟨l₀, hl₀, hσl⟩
  · rintro ⟨τ, hτ⟩
    rw [CNF.eval_eq_true_iff] at hτ
    refine ⟨fun k => if h : k < φ.distinctVars.length then τ φ.distinctVars[k] else true,
      fun c hc => ?_⟩
    rcases mem_rename.1 hc with ⟨c₀, hc₀, rfl⟩ | rfl | rfl
    · obtain ⟨l₀, hl₀, hτl⟩ := (Clause.eval_eq_true_iff _ _).1 (hτ c₀ hc₀)
      have hmem := mem_distinctVars_of_mem hc₀ hl₀
      have hlt := List.idxOf_lt_length_of_mem hmem
      refine ⟨_, List.mem_map_of_mem hl₀, ?_⟩
      simp only [hlt, dite_true, List.getElem_idxOf]
      exact hτl
    · simp
    · simp

end Rename

/-! ### The reduction -/

theorem gred_sorted (φ : CNF ℕ) :
    (gred φ).1.Pairwise (· < ·) ∧ (gred φ).2.Pairwise (· < ·) := by
  unfold gred
  split_ifs
  · exact ⟨Slist_pairwise (by omega), Zlist_pairwise⟩
  · simp

theorem not_isYes_empty : ¬ Problem.IsYes ⟨∅, ∅⟩ := by
  rintro ⟨-, -, X, ⟨-, hX⟩, -⟩
  have := hX (X ++ [0]) (List.sublist_append_left _ _) (fun T hT => by simp at hT)
  simpa using congrArg List.length this

theorem fred_correct (φ : CNF ℕ) : φ ∈ EUThreeSAT ↔ fred φ ∈ {i | Problem.IsYes i} := by
  simp only [Set.mem_ofPred_eq, fred, gred]
  split_ifs with h
  · rw [EUThreeSAT.syntaxCheck_iff] at h
    rw [isYes_iff (good_rename h), sat_rename_iff]
    exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · refine iff_of_false (fun h' => h ((EUThreeSAT.syntaxCheck_iff φ).2 h'.1)) ?_
    simpa using not_isYes_empty

end AMCS
