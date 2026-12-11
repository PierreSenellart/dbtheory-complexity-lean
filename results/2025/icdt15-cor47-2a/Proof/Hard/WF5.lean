import Proof.Hard.WF4

/-!
# Hardness, part 11: the produced structure satisfies `WFProp`
-/

namespace HWF

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

theorem ix_val (k : Fin 4) : ix (0 + k.1) = k :=
  Fin.ext (by simp [ix, Nat.mod_eq_of_lt k.2])

/-- The atom `T(x)` of `q`. -/
noncomputable def qaT : Out A :=
  mkE (.qa .T) (tupN 0 ![m0 A, m0 A, m0 A, m0 A]) ⟨tupN_nrm _ _, trivial⟩

theorem nums_used (n : Out A) (hn : Num n) :
    (∃ a, Rel a n) ∨ (∃ i, QHead i n) ∨ (∃ i, CHead i n) ∨ (∃ a i, Arg a i n) ∨
      (∃ e i, Tup e i n) := by
  rw [num_iff] at hn
  obtain ⟨ν, hν⟩ : ∃ ν, n.1.1 = .num ν := by
    revert hn; generalize n.1.1 = τ; intro hn; cases τ <;> simp_all [OT.isNum]
  have hc := (condD_of n).2
  rw [hν] at hc
  cases ν with
  | xv =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨qaT, idxE .p0 (m0 A), ?_⟩)))
    rw [arg_iff]
    exact argS_iff.mpr ⟨0, .xv, none, rfl, by show argSpec (OT.qa SK.T) 0 = _; simp [argSpec, SK.ar], hν, by simp⟩
  | iv x y =>
    obtain ⟨d, hd⟩ := hc
    let a : Out A := mkE (.fi .T x y false false 0) (tupN 1 ![d, d, d, d])
      ⟨tupN_nrm _ _, by
        refine ⟨?_, trivial, ⟨rfl, rfl, rfl⟩, rfl⟩
        rw [tupN_lt (by simp [OT.np, SK.np])]; exact hd⟩
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, idxE .p0 (m0 A), ?_⟩)))
    rw [arg_iff]
    exact argS_iff.mpr ⟨0, .iv x y, none, rfl, by show argSpec (OT.fi SK.T x y false false 0) 0 = _; simp [argSpec, SK.ar], hν, by simp⟩
  | jv b =>
    obtain ⟨hlin, ht⟩ := hc
    let a : Out A := mkE (.ca .T b false) (tupN 1 ![n.1.2 0, n.1.2 0, n.1.2 0, n.1.2 0])
      ⟨tupN_nrm _ _, by
        refine ⟨trivial, hlin, ?_, fun h => by simp [SK.ar] at h, trivial, fun _ => rfl⟩
        simp only [SK.np, ix_0]
        rw [tupN_lt (by simp [OT.np, SK.np, SK.ar])]; exact ht⟩
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, idxE .p0 (m0 A), ?_⟩)))
    rw [arg_iff]
    refine argS_iff.mpr ⟨0, .jv b, some 0, rfl, by show argSpec (OT.ca SK.T b false) 0 = _; simp [argSpec, SK.ar, SK.np], hν, ?_⟩
    intro c hcc
    simp at hcc
    subst hcc
    show _ = tupN 1 _ (ix 0)
    rw [ix_0, tupN_lt (by simp [OT.np, SK.np, SK.ar])]
    rfl
  | sym σ =>
    let a : Out A := mkE (.qa σ) n.1.2 ⟨by
      intro k hk
      exact (condD_of n).1 k (by rw [hν]; exact hk), hc⟩
    refine Or.inl ⟨a, ?_⟩
    rw [rel_iff]
    refine ⟨hν, fun k _ => ?_⟩
    show n.1.2 k = n.1.2 (ix (0 + k.1))
    rw [ix_val]

theorem idx_bound (i : Out A) (hi : Idx i) :
    ∃ j : Out A, ¬Lt j i ∧ ((∃ n : Out A, Bit n j) ∨ (∃ n : Out A, QHead j n) ∨
      (∃ n : Out A, CHead j n) ∨ (∃ a n : Out A, Arg a j n) ∨ (∃ e n : Out A, Tup e j n)) := by
  refine ⟨idxE (.tb (.sym .T)) (m0 A), ?_, Or.inl ⟨symE .T (m0 A) (m0 A) trivial, ?_⟩⟩
  · rw [lt_iff]
    rw [idx_iff] at hi
    obtain ⟨k, hk⟩ : ∃ k, i.1.1 = .idx k := by
      revert hi; generalize i.1.1 = τ; intro hi; cases τ <;> simp_all [OT.isIdx]
    rw [hk]
    show ¬LtS (.idx (.tb (.sym .T))) _ (.idx k) _
    simp only [LtS]
    rintro (h | ⟨-, h, -⟩)
    · have : k.key ≤ 21 := by
        cases k with
        | tb ν => have := NK.code_le ν; show 4 + ν.code ≤ 21; omega
        | _ => simp [IK.key]
      have h21 : (IK.tb (NK.sym SK.T)).key = 21 := rfl
      omega
    · simp [IK.np] at h
  · rw [bit_iff]
    exact Or.inl rfl

/-- **The produced structure is well-formed.** -/
theorem wf_out : WFProp (Out A) :=
  ⟨sorts, sorts_excl, lt_sorts, lt_irrefl', lt_trans', lt_total', bit_sorts, bits_ext,
    rel_sorts, rel_fun, rel_exists,
    fun i n h => absurd h (qhead_iff i n), fun i n _ h => absurd h (qhead_iff i n),
    fun i n _ h => absurd h (qhead_iff i n),
    fun i n h => absurd h (chead_iff i n), fun i n _ h => absurd h (chead_iff i n),
    fun i n _ h => absurd h (chead_iff i n),
    arg_sorts, arg_fun, arg_down,
    fun e i n h => absurd h (tup_iff e i n), fun e i n _ h => absurd h (tup_iff e i n),
    fun e i n _ h => absurd h (tup_iff e i n),
    factOf_sorts, factOf_fun, fact_has_ex, facts_distinct, nums_used, idx_bound⟩

end HWF
