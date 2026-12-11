import Proof.Hard.ModelOK

/-! # Every model contains the intended atoms -/

namespace Proof.Hard
open Problem Cslib Cslib.Logic.PL

variable {ps : List (ℕ × ℕ)} {ψ : CNF ℕ}

def asg5 (a b c d e : ℕ) (x : ℕ) : ℕ :=
  if x = 0 then a else if x = 1 then b else if x = 2 then c else if x = 3 then d else e

@[simp] theorem asg5_0 (a b c d e : ℕ) : asg5 a b c d e vk = a := rfl
@[simp] theorem asg5_1 (a b c d e : ℕ) : asg5 a b c d e vk' = b := rfl
@[simp] theorem asg5_2 (a b c d e : ℕ) : asg5 a b c d e vc = c := rfl
@[simp] theorem asg5_3 (a b c d e : ℕ) : asg5 a b c d e vc' = d := rfl
@[simp] theorem asg5_4 (a b c d e : ℕ) : asg5 a b c d e vv = e := rfl

theorem vars_lt : ∀ r ∈ prog.rules, ∀ v ∈ r.vars, v < 5 := by decide

theorem indom_zero : (inst ps ψ).InDomain 0 := by
  have := indom_level (ps := ps) (ψ := ψ) (k := 0) (Nat.zero_le _)
  simpa using this

theorem fire {E : ℤ → ℕ → List ℕ → Prop} (hE : IsModel prog (inst ps ψ) E) (r : Rule)
    (hr : r ∈ prog.rules) (t : ℤ) (a b c d e : ℕ) (ha : (inst ps ψ).InDomain a)
    (hb : (inst ps ψ).InDomain b) (hc : (inst ps ψ).InDomain c) (hd : (inst ps ψ).InDomain d)
    (he : (inst ps ψ).InDomain e)
    (hbody : ∀ lit ∈ r.body, evalOps (fun t' => Holds prog (inst ps ψ) E t' lit.atom.rel
      (lit.atom.args.map (asg5 a b c d e))) lit.ops t) :
    Holds prog (inst ps ψ) E t r.head.rel (r.head.args.map (asg5 a b c d e)) := by
  refine hE.2 r hr t _ (fun v hv => ?_) hbody
  have := vars_lt r hr v hv
  unfold asg5
  split_ifs
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

macro "body_simp" : tactic => `(tactic| simp only [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
  r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, lit, List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil, evalOps_nil, evalOps_Y, evalOps_P,
  evalOps_F, holds_idb idb_one, holds_idb idb_zero, holds_idb idb_be, holds_idb idb_nbe,
  holds_idb idb_sat, holds_idb idb_satUpTo, holds_idb idb_fin, holds_idb idb_acc,
  holds_idb idb_done, holds_idb idb_g, holds_edb edb_bit, holds_edb edb_succ, holds_edb edb_last,
  holds_edb edb_root, holds_edb edb_qex, holds_edb edb_qall, holds_edb edb_cstart,
  holds_edb edb_cnext, holds_edb edb_clast, holds_edb edb_pos, holds_edb edb_neg,
  holds_edb edb_var, fact_inst, mem_facts_bit, mem_facts_succ,
  mem_facts_last, mem_facts_root, mem_facts_qex, mem_facts_qall, mem_facts_cstart,
  mem_facts_cnext, mem_facts_clast, mem_facts_pos, mem_facts_neg, mem_facts_var,
  exists_eq_right, and_true, true_and, List.cons.injEq, ex_past, asg5_0, asg5_1, asg5_2, asg5_3,
  asg5_4])

theorem mem_r (r : Rule) (h : r ∈ [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, r18, r19, r20, r21]) : r ∈ prog.rules := h

/-! ### Unpacking the intended atoms on levels -/

theorem mone_iff {t : ℤ} {k : ℕ} : MOne ps t [3 * k] ↔
    1 ≤ t ∧ 1 ≤ k ∧ k ≤ NN ps ∧ (ww ps t).getD (NN ps - k) false = true := by
  unfold MOne
  constructor
  · rintro ⟨h1, k', h2, h3, h4, h5⟩
    simp only [List.cons.injEq, and_true] at h4
    obtain rfl : k = k' := by omega
    exact ⟨h1, h2, h3, h5⟩
  · rintro ⟨h1, h2, h3, h5⟩; exact ⟨h1, k, h2, h3, rfl, h5⟩

theorem mzero_iff {t : ℤ} {k : ℕ} : MZero ps t [3 * k] ↔
    1 ≤ t ∧ 1 ≤ k ∧ k ≤ NN ps ∧ (ww ps t).getD (NN ps - k) false = false := by
  unfold MZero
  constructor
  · rintro ⟨h1, k', h2, h3, h4, h5⟩
    simp only [List.cons.injEq, and_true] at h4
    obtain rfl : k = k' := by omega
    exact ⟨h1, h2, h3, h5⟩
  · rintro ⟨h1, h2, h3, h5⟩; exact ⟨h1, k, h2, h3, rfl, h5⟩

theorem mbe_iff {t : ℤ} {k : ℕ} : MBE ps t [3 * k] ↔ 1 ≤ t ∧ k ≤ NN ps ∧ BEp ps t k := by
  unfold MBE
  constructor
  · rintro ⟨h1, k', h3, h4, h5⟩
    simp only [List.cons.injEq, and_true] at h4
    obtain rfl : k = k' := by omega
    exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h3, h5⟩; exact ⟨h1, k, h3, rfl, h5⟩

theorem mnbe_iff {t : ℤ} {k : ℕ} : MNBE ps t [3 * k] ↔ 1 ≤ t ∧ k ≤ NN ps ∧ ¬ BEp ps t k := by
  unfold MNBE
  constructor
  · rintro ⟨h1, k', h3, h4, h5⟩
    simp only [List.cons.injEq, and_true] at h4
    obtain rfl : k = k' := by omega
    exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h3, h5⟩; exact ⟨h1, k, h3, rfl, h5⟩

theorem mfin_iff {t : ℤ} {k : ℕ} : MFin ps ψ t [3 * k] ↔ 1 ≤ t ∧ k ≤ NN ps ∧ BEp ps t k ∧
    Vf ps ψ (NN ps - k) ((ww ps t).drop (NN ps - k)) = true := by
  unfold MFin
  constructor
  · rintro ⟨h1, k', h3, h4, h5⟩
    simp only [List.cons.injEq, and_true] at h4
    obtain rfl : k = k' := by omega
    exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h3, h5⟩; exact ⟨h1, k, h3, rfl, h5⟩

theorem macc_iff {t : ℤ} {k : ℕ} : MAcc ps ψ t [3 * k] ↔ 1 ≤ t ∧ k < NN ps ∧
    (ww ps t).getD (NN ps - k - 1) false = true ∧
    Vf ps ψ (NN ps - k - 1) (false :: (ww ps t).drop (NN ps - k)) = true := by
  unfold MAcc
  constructor
  · rintro ⟨h1, k', h3, h4, h5⟩
    simp only [List.cons.injEq, and_true] at h4
    obtain rfl : k = k' := by omega
    exact ⟨h1, h3, h5⟩
  · rintro ⟨h1, h3, h5⟩; exact ⟨h1, k, h3, rfl, h5⟩

/-- The intended atoms on levels at a time. -/
structure Claim (E : ℤ → ℕ → List ℕ → Prop) (t : ℤ) : Prop where
  one : ∀ k, MOne ps t [3 * k] → E t rOne [3 * k]
  zero : ∀ k, MZero ps t [3 * k] → E t rZero [3 * k]
  be : ∀ k, MBE ps t [3 * k] → E t rBE [3 * k]
  nbe : ∀ k, MNBE ps t [3 * k] → E t rNBE [3 * k]
  acc : ∀ k, MAcc ps ψ t [3 * k] → E t rAcc [3 * k]
  fin : ∀ k, MFin ps ψ t [3 * k] → E t rFin [3 * k]

theorem ww_one_getD (i : ℕ) : (ww ps 1).getD i false = false := by
  simp [ww, wd_one]

theorem exists_last : ∀ (l : List ℕ) (v : ℕ), v ∈ l →
    ∃ j < l.length, l.getD j 0 = v ∧ v ∉ l.drop (j + 1)
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: l, v, h => by
    by_cases hv : v ∈ l
    · obtain ⟨j, hj, h1, h2⟩ := exists_last l v hv
      exact ⟨j + 1, by simp; omega, by simpa using h1, by simpa using h2⟩
    · have : v = a := by simpa [hv] using h
      exact ⟨0, by simp, by simp [this], by simpa using hv⟩

theorem indom_of_mem {R : ℕ} {args : List ℕ} (h : (⟨R, args⟩ : GroundAtom) ∈ facts ps ψ)
    {d : ℕ} (hd : d ∈ args) : (inst ps ψ).InDomain d :=
  ⟨facts ps ψ, by simp [inst], _, h, hd⟩

/-- Closed formulas: every variable of a clause is quantified. -/
def ClosedF (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) : Prop := ∀ c ∈ ψ, ∀ l ∈ c, l.1 ∈ vs ps

section Steps

variable {E : ℤ → ℕ → List ℕ → Prop} (hE : IsModel prog (inst ps ψ) E)
include hE

theorem step_counter {t : ℤ} (ht : 1 ≤ t) (hprev : 2 ≤ t → Claim (ps := ps) (ψ := ψ) E (t - 1)) :
    (∀ k, MOne ps t [3 * k] → E t rOne [3 * k]) ∧ (∀ k, MZero ps t [3 * k] → E t rZero [3 * k]) := by
  by_cases h1 : t = 1
  · subst h1
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [mone_iff, ww_one_getD] at hk; exact absurd hk.2.2.2 (by simp)
    · rw [mzero_iff] at hk
      have h := fire hE r1 (mem_r _ (by simp)) 1 (3 * k) 0 0 0 0 (indom_level hk.2.2.1) indom_zero
        indom_zero indom_zero indom_zero (by body_simp; exact ⟨by norm_num, k - 1, by omega, by omega⟩)
      simpa [r1, holds_idb idb_zero] using h
  · have ht2 : 1 ≤ t - 1 := by omega
    have hc := hprev (by omega)
    have key : ∀ k, 1 ≤ k → k ≤ NN ps → ∀ b : Bool, (ww ps t).getD (NN ps - k) false = b →
        E t (if b then rOne else rZero) [3 * k] := by
      intro k hk1 hk2 b hb
      rw [ww_getD_step ht2 (by omega)] at hb
      have hold : E (t - 1) (if (ww ps (t - 1)).getD (NN ps - k) false then rOne else rZero) [3 * k] := by
        cases hw : (ww ps (t - 1)).getD (NN ps - k) false
        · exact hc.zero k (mzero_iff.2 ⟨ht2, hk1, hk2, hw⟩)
        · exact hc.one k (mone_iff.2 ⟨ht2, hk1, hk2, hw⟩)
      by_cases hbe : ∀ j < NN ps - k, (ww ps (t - 1)).getD j false = true
      · have hbeE := hc.be k (mbe_iff.2 ⟨ht2, hk2, hbe⟩)
        have hd : decide (∀ j < NN ps - k, (ww ps (t - 1)).getD j false = true) = true := by
          simpa using hbe
        rw [hd] at hb
        cases hw : (ww ps (t - 1)).getD (NN ps - k) false <;> rw [hw] at hb hold <;> subst hb
        · have h := fire hE r2 (mem_r _ (by simp)) t (3 * k) 0 0 0 0 (indom_level hk2) indom_zero
            indom_zero indom_zero indom_zero (by body_simp; exact ⟨hold, hbeE⟩)
          simpa [r2, holds_idb idb_one] using h
        · have h := fire hE r3 (mem_r _ (by simp)) t (3 * k) 0 0 0 0 (indom_level hk2) indom_zero
            indom_zero indom_zero indom_zero (by body_simp; exact ⟨hold, hbeE⟩)
          simpa [r3, holds_idb idb_zero] using h
      · have hnbeE := hc.nbe k (mnbe_iff.2 ⟨ht2, hk2, hbe⟩)
        have hd : decide (∀ j < NN ps - k, (ww ps (t - 1)).getD j false = true) = false := by
          simpa using hbe
        rw [hd] at hb
        cases hw : (ww ps (t - 1)).getD (NN ps - k) false <;> rw [hw] at hb hold <;> subst hb
        · have h := fire hE r5 (mem_r _ (by simp)) t (3 * k) 0 0 0 0 (indom_level hk2) indom_zero
            indom_zero indom_zero indom_zero (by body_simp; exact ⟨hold, hnbeE⟩)
          simpa [r5, holds_idb idb_zero] using h
        · have h := fire hE r4 (mem_r _ (by simp)) t (3 * k) 0 0 0 0 (indom_level hk2) indom_zero
            indom_zero indom_zero indom_zero (by body_simp; exact ⟨hold, hnbeE⟩)
          simpa [r4, holds_idb idb_one] using h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [mone_iff] at hk; simpa using key k hk.2.1 hk.2.2.1 true hk.2.2.2
    · rw [mzero_iff] at hk; simpa using key k hk.2.1 hk.2.2.1 false hk.2.2.2

theorem step_be {t : ℤ} (ht : 1 ≤ t) (hone : ∀ k, MOne ps t [3 * k] → E t rOne [3 * k])
    (hzero : ∀ k, MZero ps t [3 * k] → E t rZero [3 * k]) :
    ∀ d k, k + d = NN ps → (BEp ps t k → E t rBE [3 * k]) ∧ (¬ BEp ps t k → E t rNBE [3 * k]) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    refine ⟨fun _ => ?_, fun h => absurd (fun i hi => by omega) h⟩
    have h := fire hE r6 (mem_r _ (by simp)) t (3 * k) 0 0 0 0 (indom_level (by omega)) indom_zero
      indom_zero indom_zero indom_zero (by body_simp; exact ⟨by omega, by omega⟩)
    simpa [r6, holds_idb idb_be] using h
  | succ d ih =>
    intro k hk
    obtain ⟨ihb, ihn⟩ := ih (k + 1) (by omega)
    have hsucc : 0 < t ∧ ∃ j < NN ps, 3 * k = 3 * j ∧ 3 * (k + 1) = 3 * (j + 1) :=
      ⟨by omega, k, by omega, rfl, rfl⟩
    have hd : NN ps - (k + 1) = d := by omega
    have hiff : BEp ps t k ↔ (ww ps t).getD d false = true ∧ BEp ps t (k + 1) := by
      unfold BEp
      rw [hd, show NN ps - k = d + 1 by omega]
      constructor
      · intro h; exact ⟨h d (by omega), fun i hi => h i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h2 i h
        · exact h1
    refine ⟨fun hbe => ?_, fun hnbe => ?_⟩
    · obtain ⟨h1, h2⟩ := hiff.1 hbe
      have hO := hone (k + 1) (mone_iff.2 ⟨ht, by omega, by omega, by rwa [hd]⟩)
      have h := fire hE r7 (mem_r _ (by simp)) t (3 * k) (3 * (k + 1)) 0 0 0
        (indom_level (by omega)) (indom_level (by omega)) indom_zero indom_zero indom_zero
        (by body_simp; exact ⟨hsucc, hO, ihb h2⟩)
      simpa [r7, holds_idb idb_be] using h
    · by_cases hw : (ww ps t).getD d false = true
      · have h2 : ¬ BEp ps t (k + 1) := fun h2 => hnbe (hiff.2 ⟨hw, h2⟩)
        have h := fire hE r9 (mem_r _ (by simp)) t (3 * k) (3 * (k + 1)) 0 0 0
          (indom_level (by omega)) (indom_level (by omega)) indom_zero indom_zero indom_zero
          (by body_simp; exact ⟨hsucc, ihn h2⟩)
        simpa [r9, holds_idb idb_nbe] using h
      · have hZ := hzero (k + 1) (mzero_iff.2 ⟨ht, by omega, by omega, by rw [hd]; simpa using hw⟩)
        have h := fire hE r8 (mem_r _ (by simp)) t (3 * k) (3 * (k + 1)) 0 0 0
          (indom_level (by omega)) (indom_level (by omega)) indom_zero indom_zero indom_zero
          (by body_simp; exact ⟨hsucc, hZ⟩)
        simpa [r8, holds_idb idb_nbe] using h

theorem step_sat (hcl : ClosedF ps ψ) {t : ℤ} (ht : 1 ≤ t)
    (hone : ∀ k, MOne ps t [3 * k] → E t rOne [3 * k])
    (hzero : ∀ k, MZero ps t [3 * k] → E t rZero [3 * k]) :
    ∀ i < ψ.length, Clause.eval (asgt ps t) (ψ.getD i []) = true → E t rSat [3 * (i + 1) + 1] := by
  intro i hi hc
  unfold Clause.eval at hc
  rw [List.any_eq_true] at hc
  obtain ⟨⟨v, b⟩, hl, hle⟩ := hc
  simp only [Literal.eval, beq_iff_eq] at hle
  have hvs : v ∈ vs ps := hcl _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _) _ hl
  obtain ⟨j, hj, hjv, hjn⟩ := exists_last (vs ps) v hvs
  have hvl : (vs ps).length = NN ps := by unfold vs NN; rw [QBF.length_roundVars]
  have hlo : lastOcc ps j = true := by unfold lastOcc; rw [hjv]; simpa using hjn
  have hbit := asgt_eq t (by omega) hlo
  rw [hjv, hle] at hbit
  have hvar : 0 < t ∧ ∃ j' < NN ps, lastOcc ps j' = true ∧ 3 * (j + 1) = 3 * (j' + 1) ∧
      3 * v + 2 = 3 * (vs ps).getD j' 0 + 2 := ⟨by omega, j, by omega, hlo, rfl, by rw [hjv]⟩
  have hdv : (inst ps ψ).InDomain (3 * v + 2) := by
    cases b
    · exact indom_of_mem ((mem_facts_neg _).2 ⟨i, hi, v, hl, rfl⟩) (by simp)
    · exact indom_of_mem ((mem_facts_pos _).2 ⟨i, hi, v, hl, rfl⟩) (by simp)
  cases b
  · have hZ := hzero (j + 1) (mzero_iff.2 ⟨ht, by omega, by omega, hbit.symm⟩)
    have h := fire hE r11 (mem_r _ (by simp)) t (3 * (j + 1)) 0 (3 * (i + 1) + 1) 0 (3 * v + 2)
      (indom_level (by omega)) indom_zero (indom_clause (by omega)) indom_zero hdv
      (by body_simp; exact ⟨⟨by omega, i, hi, v, hl, rfl, rfl⟩, hvar, hZ⟩)
    simpa [r11, holds_idb idb_sat] using h
  · have hO := hone (j + 1) (mone_iff.2 ⟨ht, by omega, by omega, hbit.symm⟩)
    have h := fire hE r10 (mem_r _ (by simp)) t (3 * (j + 1)) 0 (3 * (i + 1) + 1) 0 (3 * v + 2)
      (indom_level (by omega)) indom_zero (indom_clause (by omega)) indom_zero hdv
      (by body_simp; exact ⟨⟨by omega, i, hi, v, hl, rfl, rfl⟩, hvar, hO⟩)
    simpa [r10, holds_idb idb_sat] using h

theorem step_satUpTo {t : ℤ} (ht : 1 ≤ t)
    (hsat : ∀ i < ψ.length, Clause.eval (asgt ps t) (ψ.getD i []) = true →
      E t rSat [3 * (i + 1) + 1]) :
    ∀ i ≤ ψ.length, (∀ i' < i, Clause.eval (asgt ps t) (ψ.getD i' []) = true) →
      E t rSatUpTo [3 * i + 1] := by
  intro i
  induction i with
  | zero =>
    intro _ _
    have h := fire hE r12 (mem_r _ (by simp)) t 0 0 1 0 0 indom_zero indom_zero
      (by simpa using indom_clause (ps := ps) (ψ := ψ) (i := 0) (Nat.zero_le _)) indom_zero indom_zero
      (by body_simp; omega)
    simpa [r12, holds_idb idb_satUpTo] using h
  | succ i ih =>
    intro hi hall
    have h1 := ih (by omega) (fun i' hi' => hall i' (by omega))
    have h2 := hsat i (by omega) (hall i (by omega))
    have h := fire hE r13 (mem_r _ (by simp)) t 0 0 (3 * i + 1) (3 * (i + 1) + 1) 0 indom_zero
      indom_zero (indom_clause (by omega)) (indom_clause (by omega)) indom_zero
      (by body_simp; exact ⟨h1, ⟨by omega, i, by omega, rfl, rfl⟩, h2⟩)
    simpa [r13, holds_idb idb_satUpTo] using h

theorem step_finN {t : ℤ} (ht : 1 ≤ t)
    (hsu : ∀ i ≤ ψ.length, (∀ i' < i, Clause.eval (asgt ps t) (ψ.getD i' []) = true) →
      E t rSatUpTo [3 * i + 1]) :
    MFin ps ψ t [3 * NN ps] → E t rFin [3 * NN ps] := by
  intro hm
  rw [mfin_iff] at hm
  obtain ⟨-, -, -, hV⟩ := hm
  simp only [Nat.sub_self, List.drop_zero] at hV
  unfold Vf at hV
  rw [V, leaf_eq, cnf_eval_iff] at hV
  have h1 := hsu ψ.length le_rfl hV
  have h := fire hE r14 (mem_r _ (by simp)) t (3 * NN ps) 0 (3 * ψ.length + 1) 0 0
    (indom_level le_rfl) indom_zero (indom_clause le_rfl) indom_zero indom_zero
    (by body_simp; exact ⟨h1, by omega, by omega⟩)
  simpa [r14, holds_idb idb_fin] using h

theorem step_acc {t : ℤ} (ht : 1 ≤ t) (hprev : 2 ≤ t → Claim (ps := ps) (ψ := ψ) E (t - 1)) :
    ∀ k, MAcc ps ψ t [3 * k] → E t rAcc [3 * k] := by
  intro k hm
  rw [macc_iff] at hm
  obtain ⟨-, hk, hb, hV⟩ := hm
  by_cases h1 : t = 1
  · subst h1; rw [ww_one_getD] at hb; cases hb
  have ht2 : 1 ≤ t - 1 := by omega
  have hc := hprev (by omega)
  obtain ⟨a, ha⟩ : ∃ a, NN ps - k = a + 1 := ⟨NN ps - k - 1, by omega⟩
  rw [ha, show a + 1 - 1 = a by omega] at hb hV
  have hsucc : 0 < t ∧ ∃ j < NN ps, 3 * k = 3 * j ∧ 3 * (k + 1) = 3 * (j + 1) :=
    ⟨by omega, k, by omega, rfl, rfl⟩
  have hstep := ww_getD_step ht2 (show a < NN ps by omega)
  cases hw : (ww ps (t - 1)).getD a false
  · -- the bit flipped: end of the first half
    rw [hw, hb, Bool.false_xor] at hstep
    have hstep := of_decide_eq_true hstep.symm
    have hd : (ww ps t).drop (a + 1) = (ww ps (t - 1)).drop (a + 1) :=
      ww_drop_step ht2 ⟨a, by omega, hw⟩
    have hfin : MFin ps ψ (t - 1) [3 * (k + 1)] := by
      rw [mfin_iff, show NN ps - (k + 1) = a by omega]
      refine ⟨ht2, by omega, fun i hi => hstep i (by omega), ?_⟩
      rw [drop_eq_cons _ (by rw [length_ww]; omega), hw, ← hd]; exact hV
    have hZ : MZero ps (t - 1) [3 * (k + 1)] := by
      rw [mzero_iff, show NN ps - (k + 1) = a by omega]; exact ⟨ht2, by omega, by omega, hw⟩
    have h := fire hE r15 (mem_r _ (by simp)) t (3 * k) (3 * (k + 1)) 0 0 0
      (indom_level (by omega)) (indom_level (by omega)) indom_zero indom_zero indom_zero
      (by body_simp; exact ⟨hc.fin _ hfin, hc.zero _ hZ, hsucc⟩)
    simpa [r15, holds_idb idb_acc] using h
  · -- no flip: the accumulator is carried
    rw [hw, hb, Bool.true_xor] at hstep
    have hstep : ¬ ∀ j < a, (ww ps (t - 1)).getD j false = true := by
      intro hP; rw [decide_eq_true hP] at hstep; cases hstep
    push Not at hstep
    obtain ⟨j, hj, hjf⟩ := hstep
    have hjf' : (ww ps (t - 1)).getD j false = false := by simpa using hjf
    have hd : (ww ps t).drop a = (ww ps (t - 1)).drop a := ww_drop_step ht2 ⟨j, hj, hjf'⟩
    have hacc : MAcc ps ψ (t - 1) [3 * k] := by
      rw [macc_iff, ha, show a + 1 - 1 = a by omega]
      refine ⟨ht2, hk, hw, ?_⟩
      rw [← drop_succ_of_drop_eq hd]; exact hV
    have hnbe : MNBE ps (t - 1) [3 * k] := by
      rw [mnbe_iff]
      refine ⟨ht2, by omega, fun hbe => ?_⟩
      have := hbe j (by omega)
      rw [hjf'] at this; cases this
    have h := fire hE r16 (mem_r _ (by simp)) t (3 * k) 0 0 0 0
      (indom_level (by omega)) indom_zero indom_zero indom_zero indom_zero
      (by body_simp; exact ⟨hc.acc _ hacc, hc.nbe _ hnbe⟩)
    simpa [r16, holds_idb idb_acc] using h

theorem step_fin {t : ℤ} (ht : 1 ≤ t) (hbe : ∀ k, MBE ps t [3 * k] → E t rBE [3 * k])
    (hacc : ∀ k, MAcc ps ψ t [3 * k] → E t rAcc [3 * k])
    (hfinN : MFin ps ψ t [3 * NN ps] → E t rFin [3 * NN ps]) :
    ∀ d k, k + d = NN ps → MFin ps ψ t [3 * k] → E t rFin [3 * k] := by
  intro d
  induction d with
  | zero => intro k hk; rw [show k = NN ps by omega]; exact hfinN
  | succ d ih =>
    intro k hk hm
    rw [mfin_iff] at hm
    obtain ⟨-, -, hbek, hV⟩ := hm
    have hd : NN ps - k = d + 1 := by omega
    rw [hd, Vf_succ (by omega), show NN ps - d - 1 = k by omega] at hV
    have hwd : (ww ps t).getD d false = true := hbek d (by omega)
    have hdrop : (ww ps t).drop d = true :: (ww ps t).drop (d + 1) := by
      rw [drop_eq_cons _ (by rw [length_ww]; omega), hwd]
    have hBE := hbe k (mbe_iff.2 ⟨ht, by omega, hbek⟩)
    have hsucc : 0 < t ∧ ∃ j < NN ps, 3 * k = 3 * j ∧ 3 * (k + 1) = 3 * (j + 1) :=
      ⟨by omega, k, by omega, rfl, rfl⟩
    have hFin1 : Vf ps ψ d (true :: (ww ps t).drop (d + 1)) = true →
        E t rFin [3 * (k + 1)] := fun h => ih (k + 1) (by omega)
      (mfin_iff.2 ⟨ht, by omega, fun i hi => hbek i (by omega),
        by rw [show NN ps - (k + 1) = d by omega, hdrop]; exact h⟩)
    have hAcc : Vf ps ψ d (false :: (ww ps t).drop (d + 1)) = true → E t rAcc [3 * k] :=
      fun h => hacc k (macc_iff.2 ⟨ht, by omega, by rwa [show NN ps - k - 1 = d by omega],
        by rwa [show NN ps - k - 1 = d by omega, hd]⟩)
    split_ifs at hV with hc
    · simp only [Bool.or_eq_true] at hV
      rcases hV with hV | hV
      · have h := fire hE r17 (mem_r _ (by simp)) t (3 * k) 0 0 0 0
          (indom_level (by omega)) indom_zero indom_zero indom_zero indom_zero
          (by body_simp; exact ⟨⟨by omega, k, by omega, hc.2, rfl⟩, hBE, hAcc hV⟩)
        simpa [r17, holds_idb idb_fin] using h
      · have h := fire hE r18 (mem_r _ (by simp)) t (3 * k) (3 * (k + 1)) 0 0 0
          (indom_level (by omega)) (indom_level (by omega)) indom_zero indom_zero indom_zero
          (by body_simp; exact ⟨⟨by omega, k, by omega, hc.2, rfl⟩, hsucc, hBE, hFin1 hV⟩)
        simpa [r18, holds_idb idb_fin] using h
    · simp only [Bool.and_eq_true] at hV
      have hodd : k % 2 ≠ 0 := fun h' => hc ⟨by omega, h'⟩
      have h := fire hE r19 (mem_r _ (by simp)) t (3 * k) (3 * (k + 1)) 0 0 0
        (indom_level (by omega)) (indom_level (by omega)) indom_zero indom_zero indom_zero
        (by body_simp; exact ⟨⟨by omega, k, by omega, hodd, rfl⟩, hsucc, hBE, hAcc hV.1,
          hFin1 hV.2⟩)
      simpa [r19, holds_idb idb_fin] using h

theorem claim_at (hcl : ClosedF ps ψ) {t : ℤ} (ht : 1 ≤ t)
    (hprev : 2 ≤ t → Claim (ps := ps) (ψ := ψ) E (t - 1)) : Claim (ps := ps) (ψ := ψ) E t := by
  obtain ⟨hone, hzero⟩ := step_counter hE ht hprev
  have hb := step_be hE ht hone hzero
  have hbe : ∀ k, MBE ps t [3 * k] → E t rBE [3 * k] := fun k hm => by
    rw [mbe_iff] at hm; exact (hb (NN ps - k) k (by omega)).1 hm.2.2
  have hnbe : ∀ k, MNBE ps t [3 * k] → E t rNBE [3 * k] := fun k hm => by
    rw [mnbe_iff] at hm; exact (hb (NN ps - k) k (by omega)).2 hm.2.2
  have hsat := step_sat hE hcl ht hone hzero
  have hsu := step_satUpTo hE ht hsat
  have hfinN := step_finN hE ht hsu
  have hacc := step_acc hE ht hprev
  refine ⟨hone, hzero, hbe, hnbe, hacc, fun k hm => ?_⟩
  have hk := (mfin_iff.1 hm).2.1
  exact step_fin hE ht hbe hacc hfinN (NN ps - k) k (by omega) hm

theorem claim_all (hcl : ClosedF ps ψ) : ∀ n : ℕ, Claim (ps := ps) (ψ := ψ) E ((n : ℤ) + 1) := by
  intro n
  induction n with
  | zero => exact claim_at hE hcl (by simp) (fun h => by norm_num at h)
  | succ n ih =>
    refine claim_at hE hcl (by omega) (fun _ => ?_)
    rwa [show ((n + 1 : ℕ) : ℤ) + 1 - 1 = (n : ℤ) + 1 by push_cast; ring]

/-- **If the formula is true, the goal is entailed.** -/
theorem goal_of_true (hcl : ClosedF ps ψ) (hv : Vf ps ψ (NN ps) [] = true) : E 0 rG [] := by
  set T : ℤ := 2 ^ NN ps
  have hT : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hw : ww ps T = List.replicate (NN ps) true := wd_top _
  have hc := claim_all hE hcl (2 ^ NN ps - 1)
  rw [show (((2 ^ NN ps - 1 : ℕ) : ℤ) + 1) = T by
    simp only [T]; rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring] at hc
  have hfin : MFin ps ψ T [3 * 0] := by
    rw [mfin_iff]
    refine ⟨hT, Nat.zero_le _, fun i hi => ?_, ?_⟩
    · rw [hw, List.getD_eq_getElem _ _ (by simp; omega)]; simp
    · rw [Nat.sub_zero, show (ww ps T).drop (NN ps) = [] by
        rw [List.drop_eq_nil_iff, length_ww]]
      exact hv
  have hF := hc.fin 0 hfin
  have hD := fire hE r20 (mem_r _ (by simp)) T 0 0 0 0 0 indom_zero indom_zero indom_zero
    indom_zero indom_zero (by body_simp; exact ⟨hF, by omega⟩)
  simp only [r20, List.map_nil, holds_idb idb_done] at hD
  have hG := fire hE r21 (mem_r _ (by simp)) 0 0 0 0 0 0 indom_zero indom_zero indom_zero
    indom_zero indom_zero (by body_simp; exact ⟨T, by omega, hD⟩)
  simpa [r21, holds_idb idb_g] using hG

end Steps

end Proof.Hard
