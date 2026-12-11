import Proof.Combi
import Proof.Compute

/-!
# Correctness of the reduction, and Corollary 3

`MCSRed.main_equiv` is Lemma 3 of the paper turned into the assessment question with threshold
`z = v`: the `v` strings `Z_y` are pairwise distinct MCSs (Lemma 1), and every MCS is one of them
unless the formula is satisfiable (Lemma 3), in which case there is one more.
-/

open Cslib.Logic.PL Cslib.Complexity

namespace MCSRed

/-! ### From the instance to `CS` -/

theorem isCommon_iff {Vs : List ℕ} {ψ : CNF ℕ} (hψ : ψ ≠ []) (X : List ℕ) :
    Problem.IsCommonSubseq (stringsOf Vs ψ).toFinset X ↔ CS Vs ψ X := by
  constructor
  · intro h
    obtain ⟨c0, ψ', rfl⟩ := List.exists_cons_of_ne_nil hψ
    have h1 : X.Sublist (1 :: S0 Vs) := h _ (by simp [stringsOf])
    have h2 : X.Sublist (3 :: clauseStr Vs c0) := h _ (by simp [stringsOf, List.zipIdx_cons])
    have heven : ∀ s ∈ X, s % 2 = 0 := by
      intro s hs
      rcases List.mem_cons.1 (h1.subset hs) with rfl | hs1
      · rcases List.mem_cons.1 (h2.subset hs) with h | hs2
        · omega
        · exact even_of_mem_clauseStr hs2
      · exact even_of_mem_S0 hs1
    refine ⟨sublist_of_sublist_cons_of_not_mem (fun h => by simpa using heven 1 h) h1,
      fun c hc => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    have hmem : (c, i) ∈ (c0 :: ψ').zipIdx := List.mem_zipIdx_iff_getElem?.2 hi
    have h3 : X.Sublist ((2 * i + 3) :: clauseStr Vs c) :=
      h _ (List.mem_toFinset.2 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(c, i), hmem, rfl⟩)))
    exact sublist_of_sublist_cons_of_not_mem (fun h => by have := heven _ h; omega) h3
  · intro hX T hT
    rw [List.mem_toFinset] at hT
    unfold stringsOf at hT
    rcases List.mem_cons.1 hT with rfl | hT
    · exact hX.1.cons _
    · obtain ⟨⟨c, i⟩, hci, rfl⟩ := List.mem_map.1 hT
      exact (hX.2 c (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hci))).cons _

theorem main_equiv {Vs : List ℕ} {ψ : CNF ℕ} (hVs : Vs.Nodup) (hne : Vs ≠ []) (hψ : ψ ≠ [])
    (hdist : ∀ c ∈ ψ, ∀ y, ¬ ((y, true) ∈ c ∧ (y, false) ∈ c))
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ Vs) (havoid : ∀ y, ∃ c ∈ ψ, lit c y = []) :
    Problem.IsYes ⟨(stringsOf Vs ψ).toFinset, (Vs.length : ℤ)⟩ ↔
      ∃ σ : ℕ → Bool, ∀ c ∈ ψ, Clause.eval σ c = true := by
  have hmcs : ∀ X, Problem.IsMCS (stringsOf Vs ψ).toFinset X ↔
      CS Vs ψ X ∧ ∀ Y, CS Vs ψ Y → X.Sublist Y → Y = X := by
    intro X
    simp only [Problem.IsMCS, isCommon_iff hψ]
  have hZmcs : ∀ y ∈ Vs, Problem.IsMCS (stringsOf Vs ψ).toFinset (Z Vs y) := fun y hy =>
    (hmcs _).2 ⟨Z_CS ψ hy, fun W hW hZW => Z_max hVs hy (havoid y) hW hZW⟩
  constructor
  · rintro ⟨-, F, hF, hall⟩
    by_contra hsat
    have hsub : F ⊆ (Vs.map (Z Vs)).toFinset := by
      intro X hX
      obtain ⟨hcs, hmax⟩ := (hmcs X).1 (hall X hX)
      by_cases hz : ∀ y ∈ Vs, ¬ X.Sublist (Z Vs y)
      · exact absurd (sat_of_CS hVs hne hcs hz) hsat
      · push Not at hz
        obtain ⟨y, hy, hXZ⟩ := hz
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨y, hy, hmax _ (Z_CS ψ hy) hXZ⟩
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le (Vs.map (Z Vs))
    rw [List.length_map] at h2
    simp only at hF
    omega
  · rintro ⟨σ, hσ⟩
    obtain ⟨X, hX, hXZ⟩ := CS_of_sat hne hdist hvars hσ
    obtain ⟨Y, hY, hXY, hYmax⟩ := exists_max (CS Vs ψ) (S0 Vs).length
      (fun Y hY => hY.1.length_le) _ X rfl hX
    have hYZ : ∀ y ∈ Vs, Y ≠ Z Vs y := fun y hy h => hXZ y hy (h ▸ hXY)
    have hnd : (Vs.map (Z Vs)).Nodup := by
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) hVs
      by_contra hab'
      have hmem : 4 * a ∈ Z Vs b :=
        List.mem_flatMap.2 ⟨a, ha, by rw [if_neg hab']; simp [pr]⟩
      rw [← hab] at hmem
      exact div_ne_of_mem_Z hmem (by omega)
    refine ⟨?_, insert Y (Vs.map (Z Vs)).toFinset, ?_, ?_⟩
    · have : (1 :: S0 Vs).length ≤ Problem.maxLen (stringsOf Vs ψ).toFinset :=
        Finset.le_sup (f := List.length) (by simp [stringsOf])
      rw [List.length_cons, length_S0] at this
      simp only
      omega
    · rw [Finset.card_insert_of_notMem, List.toFinset_card_of_nodup hnd, List.length_map]
      · simp only; push_cast; omega
      · rw [List.mem_toFinset, List.mem_map]
        rintro ⟨y, hy, h⟩
        exact hYZ y hy h.symm
    · intro W hW
      rcases Finset.mem_insert.1 hW with rfl | hW
      · exact (hmcs W).2 ⟨hY, hYmax⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hW)
        exact hZmcs y hy

/-! ### Properties of the padded formula -/

theorem pad_ne_nil (φ : CNF ℕ) : pad φ ≠ [] := by simp [pad]

theorem mem_vars {ψ : CNF ℕ} {y : ℕ} : y ∈ vars ψ ↔ ∃ c ∈ ψ, ∃ l ∈ c, l.1 = y := by
  simp [vars, List.mem_eraseDupsBy_eq, List.mem_flatMap]

theorem vars_nodup (ψ : CNF ℕ) : (vars ψ).Nodup := List.nodup_eraseDupsBy_eq _

theorem vars_pad_ne_nil (φ : CNF ℕ) : vars (pad φ) ≠ [] :=
  List.ne_nil_of_mem (mem_vars.2 ⟨_, List.mem_cons_self, (0, true), by simp, rfl⟩)

theorem vars_pad_mem (φ : CNF ℕ) : ∀ c ∈ pad φ, ∀ l ∈ c, l.1 ∈ vars (pad φ) :=
  fun c hc l hl => mem_vars.2 ⟨c, hc, l, hl, rfl⟩

theorem avoid_pad (φ : CNF ℕ) (y : ℕ) : ∃ c ∈ pad φ, lit c y = [] := by
  by_cases hy : y < 3
  · refine ⟨[(3, true), (4, true), (5, true)], by simp [pad], lit_eq_nil (by simp; omega) (by simp)⟩
  · refine ⟨[(0, true), (1, true), (2, true)], by simp [pad], lit_eq_nil (by simp; omega) (by simp)⟩

theorem dist_pad {φ : CNF ℕ} (hφ : φ.IsExactThreeDistinct) :
    ∀ c ∈ pad φ, ∀ y, ¬ ((y, true) ∈ c ∧ (y, false) ∈ c) := by
  intro c hc y ⟨h1, h2⟩
  simp only [pad, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | rfl | ⟨a, ha, rfl⟩
  · simp at h2
  · simp at h2
  · obtain ⟨l1, hl1, e1⟩ := List.mem_map.1 h1
    obtain ⟨l2, hl2, e2⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at e1 e2
    have := List.inj_on_of_nodup_map (hφ a ha).2 hl1 hl2 (by omega)
    rw [this] at e1
    exact absurd (e1.2.symm.trans e2.2) (by simp)

theorem eval_shift (σ : ℕ → Bool) (c : Clause ℕ) :
    Clause.eval σ (c.map fun l => (l.1 + 6, l.2)) = Clause.eval (fun x => σ (x + 6)) c := by
  unfold Clause.eval
  rw [List.any_map]
  rfl

theorem sat_pad (φ : CNF ℕ) :
    (∃ σ : ℕ → Bool, ∀ c ∈ pad φ, Clause.eval σ c = true) ↔ φ.Satisfiable := by
  unfold CNF.Satisfiable CNF.eval
  simp only [List.all_eq_true]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun x => σ (x + 6), fun c hc => ?_⟩
    rw [← eval_shift]
    exact hσ _ (by simp only [pad, List.mem_cons, List.mem_map]; exact Or.inr (Or.inr ⟨c, hc, rfl⟩))
  · rintro ⟨τ, hτ⟩
    refine ⟨fun x => if x < 6 then true else τ (x - 6), fun c hc => ?_⟩
    simp only [pad, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | rfl | ⟨a, ha, rfl⟩
    · simp [Clause.eval, Literal.eval]
    · simp [Clause.eval, Literal.eval]
    · rw [eval_shift]
      simpa using hτ a ha

/-! ### The reduction is correct -/

theorem red_correct (φ : CNF ℕ) : φ ∈ EUThreeSAT ↔ Problem.IsYes (red φ) := by
  unfold red out
  split_ifs with hs
  · have hφ := (EUThreeSAT.syntaxCheck_iff φ).1 hs
    simp only
    rw [main_equiv (vars_nodup _) (vars_pad_ne_nil φ) (pad_ne_nil φ) (dist_pad hφ)
      (vars_pad_mem φ) (avoid_pad φ), sat_pad]
    exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩
  · refine iff_of_false (fun h => hs ((EUThreeSAT.syntaxCheck_iff φ).2 h.1)) ?_
    rintro ⟨h, -⟩
    simp [Problem.maxLen] at h

theorem reducible : PolyTimeReducible encCNF Spec.enc EUThreeSAT {i | Problem.IsYes i} :=
  ⟨red, red_polyTime, red_correct⟩

end MCSRed
