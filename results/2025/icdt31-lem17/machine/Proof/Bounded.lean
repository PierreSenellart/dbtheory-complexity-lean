import Proof.Semantics
import Proof.Counter
import CslibFrontier.Foundations.Relation.RelatesWithinSteps

/-!
# Without an accepting run, the query is bounded

This is the "if `M` halts on `x` … `(π, G)` is bounded" half of the proof of Lemma 17. Along a
derivation of the finger, the first error (a missing or repeated label, a falsified tableau
clause, a wrong counter step, or an overflow) is at most `2 ^ W` blocks away from the start,
because the labels before it encode a run of the counter from zero along steps of the encoded
relation, which cannot reach the accepting code.
-/

namespace Proof

open Problem Relation

variable {W : ℕ} {init : List Bool} {cls : List (List (ℕ × Bool))} {D : Database}

/-- The certificate words of a tableau assignment: `W` bits from offset `off`. -/
def certW (W : ℕ) (τ : ℕ → Bool) (off : ℕ) : List Bool :=
  (List.range W).map fun j => τ (certIdx (off + j))

open Classical in
/-- The value of the label of bit `n` at `x` (meaningful for complete, unique labels). -/
noncomputable def labOf (D : Database) (x n : ℕ) : Bool := decide (HasLab D x n true)

/-- No bit name of a block has two labels at `x`. -/
def Unique (W : ℕ) (cls : List (List (ℕ × Bool))) (D : Database) (x : ℕ) : Prop :=
  ∀ n ∈ bitList W cls, ¬ (HasLab D x n false ∧ HasLab D x n true)

/-- The code held by `x`. -/
noncomputable def codeOf (W : ℕ) (D : Database) (x : ℕ) : List Bool :=
  (List.range W).map fun j => labOf D x (nCode j)

theorem hasLab_iff {x n : ℕ} (hc : Complete W cls D x) (hu : Unique W cls D x)
    (hn : n ∈ bitList W cls) (b : Bool) : HasLab D x n b ↔ b = labOf D x n := by
  obtain ⟨b0, hb0⟩ := hc n hn
  cases b
  · constructor
    · intro h
      have : ¬ HasLab D x n true := fun ht => hu n hn ⟨h, ht⟩
      simp [labOf, this]
    · intro h
      have : ¬ HasLab D x n true := by simpa [labOf] using h.symm
      cases b0
      · exact hb0
      · exact absurd hb0 this
  · simp [labOf]

theorem hasLab_labOf {x n : ℕ} (hc : Complete W cls D x) (hu : Unique W cls D x)
    (hn : n ∈ bitList W cls) : HasLab D x n (labOf D x n) :=
  (hasLab_iff hc hu hn _).2 rfl

/-! ### Bit names -/

theorem nCode_mem {j : ℕ} (hj : j < W) : nCode j ∈ bitList W cls := by
  simp [bitList, hj]

theorem nCnt_mem {j : ℕ} (hj : j < W) : nCnt j ∈ bitList W cls := by
  simp [bitList, hj]

theorem nTab_cert_mem {j : ℕ} (hj : j < 2 * W) : nTab (certIdx j) ∈ bitList W cls := by
  simp only [bitList, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨j, hj, rfl⟩)

theorem nTab_lit_mem {cl : List (ℕ × Bool)} (hcl : cl ∈ cls) {l : ℕ × Bool} (hl : l ∈ cl) :
    nTab l.1 ∈ bitList W cls := by
  simp only [bitList, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨cl, hcl, l, hl, rfl⟩

/-! ### Patterns -/

theorem mem_allPats_dup {n : ℕ} (hn : n ∈ bitList W cls) :
    [(0, n, false), (0, n, true)] ∈ allPats W cls := by
  simp only [allPats, dupPats, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨n, hn, rfl⟩))))

theorem mem_allPats_clause {cl : List (ℕ × Bool)} (hcl : cl ∈ cls) :
    cl.map (fun l => ((0 : ℕ), nTab l.1, !l.2)) ∈ allPats W cls := by
  simp only [allPats, clausePats, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨cl, hcl, rfl⟩))))

theorem mem_allPats_linkA {j : ℕ} (hj : j < W) (b : Bool) :
    [(0, nTab (certIdx j), b), (0, nCode j, !b)] ∈ allPats W cls := by
  simp only [allPats, linkPats, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, b, by cases b <;> simp, by simp⟩)))

theorem mem_allPats_linkB {j : ℕ} (hj : j < W) (b : Bool) :
    [(0, nTab (certIdx (W + j)), b), (1, nCode j, !b)] ∈ allPats W cls := by
  simp only [allPats, linkPats, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, b, by cases b <;> simp, by simp⟩)))

theorem mem_allPats_cntA {i j : ℕ} (hi : i < W) (hj : j < i) (b : Bool) :
    [(0, nCnt j, false), (0, nCnt i, b), (1, nCnt i, !b)] ∈ allPats W cls := by
  simp only [allPats, cntPatsA, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨i, hi, j, hj, b, by cases b <;> simp, rfl⟩))

theorem mem_allPats_cntB {i : ℕ} (hi : i < W) (b : Bool) :
    (List.range i).map (fun j => ((0 : ℕ), nCnt j, true)) ++ [(0, nCnt i, b), (1, nCnt i, b)] ∈
      allPats W cls := by
  simp only [allPats, cntPatsB, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  exact Or.inl (Or.inr ⟨i, hi, b, by cases b <;> simp, rfl⟩)

theorem mem_allPats_ovf {j : ℕ} (hj : j < W) :
    (List.range W).map (fun i => ((0 : ℕ), nCnt i, true)) ++ [(1, nCode j, false)] ∈
      allPats W cls := by
  simp only [allPats, ovfPats, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨j, hj, rfl⟩

@[simp] theorem env_zero (x y : ℕ) : env x y 0 = x := rfl
@[simp] theorem env_one (x y : ℕ) : env x y 1 = y := rfl

/-! ### What an error-free step tells -/

section Step

variable {x y : ℕ} (hcx : Complete W cls D x) (hux : Unique W cls D x)
  (hcy : Complete W cls D y) (huy : Unique W cls D y)
  (hn : (⟨pNext, [x, y]⟩ : Atom) ∈ D) (hpf : ¬ PatFires W cls D x)
include hcx hux hcy huy hn hpf

omit hcy huy in
theorem step_clauses : ∀ cl ∈ cls, ∃ l ∈ cl, labOf D x (nTab l.1) = l.2 := by
  intro cl hcl
  by_contra hne
  push Not at hne
  refine hpf ⟨_, mem_allPats_clause hcl, y, hn, fun l hl => ?_⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  refine (hasLab_iff hcx hux (nTab_lit_mem hcl hl') _).2 ?_
  have := hne l' hl'
  revert this; cases l'.2 <;> cases labOf D x (nTab l'.1) <;> simp

omit hcy huy in
theorem step_linkA : ∀ j < W, labOf D x (nTab (certIdx j)) = labOf D x (nCode j) := by
  intro j hj
  by_contra hne
  refine hpf ⟨_, mem_allPats_linkA hj (labOf D x (nTab (certIdx j))), y, hn, fun l hl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hasLab_labOf hcx hux (nTab_cert_mem (by omega))
  · refine (hasLab_iff hcx hux (nCode_mem hj) _).2 ?_
    revert hne; cases labOf D x (nTab (certIdx j)) <;> cases labOf D x (nCode j) <;> simp

theorem step_linkB : ∀ j < W, labOf D x (nTab (certIdx (W + j))) = labOf D y (nCode j) := by
  intro j hj
  by_contra hne
  refine hpf ⟨_, mem_allPats_linkB hj (labOf D x (nTab (certIdx (W + j)))), y, hn,
    fun l hl => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact hasLab_labOf hcx hux (nTab_cert_mem (by omega))
  · refine (hasLab_iff hcy huy (nCode_mem hj) _).2 ?_
    revert hne; cases labOf D x (nTab (certIdx (W + j))) <;> cases labOf D y (nCode j) <;> simp

theorem step_cnt : ∀ k < W, labOf D y (nCnt k) = inc (fun k => labOf D x (nCnt k)) k := by
  intro k hk
  by_cases hall : ∀ j < k, labOf D x (nCnt j) = true
  · have hinc : inc (fun k => labOf D x (nCnt k)) k = !labOf D x (nCnt k) := by
      simp [inc, eq_true hall]
    rw [hinc]
    by_contra hne
    refine hpf ⟨_, mem_allPats_cntB hk (labOf D x (nCnt k)), y, hn, fun l hl => ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hl
    rcases hl with ⟨j, hj, rfl⟩ | rfl | rfl
    · exact (hasLab_iff hcx hux (nCnt_mem (by omega)) _).2 (hall j hj).symm
    · exact hasLab_labOf hcx hux (nCnt_mem hk)
    · refine (hasLab_iff hcy huy (nCnt_mem hk) _).2 ?_
      revert hne; cases labOf D x (nCnt k) <;> cases labOf D y (nCnt k) <;> simp
  · push Not at hall
    obtain ⟨j, hj, hjf⟩ := hall
    have hinc : inc (fun k => labOf D x (nCnt k)) k = labOf D x (nCnt k) := by
      simp only [inc]
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hjf (h j hj))]
    rw [hinc]
    by_contra hne
    refine hpf ⟨_, mem_allPats_cntA hk hj (labOf D x (nCnt k)), y, hn, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hasLab_iff hcx hux (nCnt_mem (by omega)) _).2 (by simpa using hjf)
    · exact hasLab_labOf hcx hux (nCnt_mem hk)
    · refine (hasLab_iff hcy huy (nCnt_mem hk) _).2 ?_
      revert hne; cases labOf D x (nCnt k) <;> cases labOf D y (nCnt k) <;> simp

theorem step_ovf (hall : ∀ k < W, labOf D x (nCnt k) = true) :
    ∀ j < W, labOf D y (nCode j) = true := by
  intro j hj
  by_contra hne
  refine hpf ⟨_, mem_allPats_ovf hj, y, hn, fun l hl => ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with ⟨i, hi, rfl⟩ | rfl
  · exact (hasLab_iff hcx hux (nCnt_mem hi) _).2 (hall i hi).symm
  · exact (hasLab_iff hcy huy (nCode_mem hj) _).2 (by simpa using hne)

end Step

/-! ### The bound -/

/-- An object holding block number `i` of a run from the initial code. -/
def Good (W : ℕ) (cls : List (List (ℕ × Bool))) (Step : List Bool → List Bool → Prop)
    (init : List Bool) (D : Database) (x i : ℕ) : Prop :=
  Complete W cls D x ∧ Unique W cls D x ∧ i < 2 ^ W ∧
    (∀ j < W, labOf D x (nCnt j) = cnt i j) ∧
    RelatesInSteps (ReflGen Step) init (codeOf W D x) i

theorem complete_of_labels {x : ℕ}
    (h : ∀ i, ∀ hi : i < (bitList W cls).length, 0 ≤ i → ∃ b, HasLab D x (bitList W cls)[i] b) :
    Complete W cls D x := by
  intro n hn
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
  exact h i hi (Nat.zero_le _)

theorem unique_or_fires {x y : ℕ} (hn : (⟨pNext, [x, y]⟩ : Atom) ∈ D) :
    Unique W cls D x ∨ PatFires W cls D x := by
  by_cases h : Unique W cls D x
  · exact Or.inl h
  · right
    simp only [Unique, not_forall, not_not] at h
    obtain ⟨n, hn', hf, ht⟩ := h
    refine ⟨_, mem_allPats_dup hn', y, hn, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hf
    · exact ht

variable (Step : List Bool → List Bool → Prop)
  (hsound : ∀ τ : ℕ → Bool, (∀ cl ∈ cls, ∃ l ∈ cl, τ l.1 = l.2) →
    ReflGen Step (certW W τ 0) (certW W τ W))
  (hnot : ¬ RelatesWithinSteps Step init (List.replicate W true) (2 ^ W))
include hsound hnot

theorem bound_H0 (hDH : ∀ j x, (⟨pH j, [x]⟩ : Atom) ∉ D) :
    ∀ s x i, Good W cls Step init D x i →
      (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D s →
      (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D ((2 ^ W - i) * ((bitList W cls).length + 2)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro x i hgood h
  obtain ⟨hcx, hux, hi, hcnt, hreach⟩ := hgood
  set L := (bitList W cls).length
  have hpos : 1 ≤ 2 ^ W - i := by omega
  have hstage1 : (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D 1 →
      (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D ((2 ^ W - i) * (L + 2)) :=
    fun h1 => mem_stage_mono h1 (by nlinarith)
  rcases H_unwind hDH s 0 x (Nat.zero_le _) h with ⟨-, hstop | hpf⟩ | ⟨-, hs, y, hn, hy⟩
  · exact hstage1 (H0_of_stop hstop)
  · exact hstage1 (H0_of_patFires hpf)
  by_cases hpf : PatFires W cls D x
  · exact hstage1 (H0_of_patFires hpf)
  have hviay : ∀ t, (⟨pH 0, [y]⟩ : Atom) ∈ stage (prog W init cls) D t →
      (⟨pH 0, [x]⟩ : Atom) ∈ stage (prog W init cls) D (t + L + 1) :=
    fun t ht => H0_of_next hcx hn ht
  rcases H_unwind hDH _ 0 y (Nat.zero_le _) hy with ⟨-, hstop | hpfy⟩ | ⟨hlaby, -, z, hnz, -⟩
  · exact mem_stage_mono (hviay 1 (H0_of_stop hstop)) (by nlinarith)
  · exact mem_stage_mono (hviay 1 (H0_of_patFires hpfy)) (by nlinarith)
  have hcy := complete_of_labels hlaby
  rcases unique_or_fires (cls := cls) hnz with huy | hpfy
  swap
  · exact mem_stage_mono (hviay 1 (H0_of_patFires hpfy)) (by nlinarith)
  -- the step from `x` to `y` is error-free
  have hcl := step_clauses hcx hux hn hpf
  have hlA := step_linkA hcx hux hn hpf
  have hlB := step_linkB hcx hux hcy huy hn hpf
  have hcn := step_cnt hcx hux hcy huy hn hpf
  have hov := step_ovf hcx hux hcy huy hn hpf
  have hstep : ReflGen Step (codeOf W D x) (codeOf W D y) := by
    have := hsound (fun k => labOf D x (nTab k)) hcl
    have e1 : certW W (fun k => labOf D x (nTab k)) 0 = codeOf W D x := by
      simp only [certW, codeOf, zero_add]
      exact List.map_congr_left fun j hj => hlA j (List.mem_range.1 hj)
    have e2 : certW W (fun k => labOf D x (nTab k)) W = codeOf W D y := by
      simp only [certW, codeOf]
      exact List.map_congr_left fun j hj => hlB j (List.mem_range.1 hj)
    rwa [e1, e2] at this
  have hreach' : RelatesInSteps (ReflGen Step) init (codeOf W D y) (i + 1) :=
    .tail _ _ _ _ hreach hstep
  have hi1 : i + 1 < 2 ^ W := by
    by_contra hge
    have hieq : i = 2 ^ W - 1 := by omega
    have hall : ∀ k < W, labOf D x (nCnt k) = true := fun k hk => by
      rw [hcnt k hk]; exact cnt_allTrue_of_eq hieq k hk
    have hacc : codeOf W D y = List.replicate W true := by
      simp only [codeOf]
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h1
      simp [hov hall j h1]
    apply hnot
    rw [relatesWithinSteps_iff_relatesInSteps_reflGen, ← hacc]
    convert hreach'
    omega
  have hgoody : Good W cls Step init D y (i + 1) := by
    refine ⟨hcy, huy, hi1, fun k hk => ?_, hreach'⟩
    rw [hcn k hk]
    exact inc_congr (K := W) (fun j hj => hcnt j hj) k hk
  have := ih _ (by omega) y (i + 1) hgoody hy
  refine mem_stage_mono (hviay _ this) ?_
  have : 2 ^ W - i = (2 ^ W - (i + 1)) + 1 := by omega
  rw [this]
  nlinarith

theorem bounded_of_not (hinit : init.length = W) : Bounded (prog W init cls) pGoal := by
  refine ⟨2 ^ W * ((bitList W cls).length + 2) + 2, fun D hD d hent => ?_⟩
  have hwf := (wellFormed_inst (W := W) (init := init) (cls := cls))
  have hDH : ∀ j x, (⟨pH j, [x]⟩ : Atom) ∉ D := fun j x h => by
    have hedb := (hD _ h).1
    exact hedb.2 (isIDB_pH_of_isEDB hedb)
  obtain ⟨k, hk⟩ := exists_stage_of_entails
    (fun r hr => ⟨(hwf.2.1 r hr).1, (hwf.2.1 r hr).2.1⟩) hD hwf.2.2 hent
  have hN1 : 1 ≤ 2 ^ W * ((bitList W cls).length + 2) := by have := Nat.one_le_two_pow (n := W); nlinarith
  cases k with
  | zero => simp [stage] at hk
  | succ s =>
  rcases mem_stage_succ_goal hDH hk with h | hif
  swap
  · exact mem_stage_mono (goal_of_initFails hif) (by omega)
  rcases H_unwind hDH s 0 d (Nat.zero_le _) h with ⟨-, hstop | hpf⟩ | ⟨hlab, -, y, hn, -⟩
  · exact mem_stage_mono (goal_of_H0 (H0_of_stop hstop)) (by omega)
  · exact mem_stage_mono (goal_of_H0 (H0_of_patFires hpf)) (by omega)
  have hcd := complete_of_labels hlab
  rcases unique_or_fires (cls := cls) hn with hud | hpf
  swap
  · exact mem_stage_mono (goal_of_H0 (H0_of_patFires hpf)) (by omega)
  by_cases hif : InitFails W init D d
  · exact mem_stage_mono (goal_of_initFails hif) (by omega)
  simp only [InitFails, not_or, not_exists, not_and] at hif
  obtain ⟨hif1, hif2⟩ := hif
  have hcode : codeOf W D d = init := by
    simp only [codeOf]
    refine List.ext_getElem (by simp [hinit]) fun j h1 h2 => ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have := hif1 j h1
    rw [hasLab_iff hcd hud (nCode_mem h1)] at this
    rw [← List.getD_eq_getElem (d := false)]
    revert this; cases labOf D d (nCode j) <;> cases init.getD j false <;> simp
  have hgood : Good W cls Step init D d 0 := by
    refine ⟨hcd, hud, Nat.one_le_two_pow, fun j hj => ?_, by rw [hcode]; exact .refl _⟩
    have := hif2 j hj
    rw [hasLab_iff hcd hud (nCnt_mem hj)] at this
    simpa [cnt] using this
  have := bound_H0 Step hsound hnot hDH s d 0 hgood h
  simp only [Nat.sub_zero] at this
  exact mem_stage_mono (goal_of_H0 this) (by omega)

end Proof
