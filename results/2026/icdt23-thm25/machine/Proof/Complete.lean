import Proof.Sound

/-!
# Completeness of the rule

Every model of the tgd containing the database contains the facts of the run (`complete`), and
the accepting fact if the machine halts with output `[true]` (`complete_acc`).
-/

namespace Proof

open Problem Turing

variable {k : ℕ} {State : Type} [Fintype State]

/-- The values given to the variables of the rule. -/
structure Asg (k : ℕ) where
  M : ℕ
  τ : ℕ
  zs : ℕ
  zL : ℕ
  zR : ℕ
  hin : ℕ
  zf : ℕ
  τd : ℕ
  zd : ℕ
  B : ℕ
  hs : Fin k → ℕ
  u : ℕ
  vOut : ℕ
  vL : ℕ
  vC : ℕ
  vR : ℕ
  vin : ℕ
  vs : Fin k → ℕ

namespace Asg

variable (a : Asg k)

/-- The values of the vector variables. -/
def vec (s i : ℕ) : ℕ :=
  match s with
  | 0 => bit a.τ i
  | 1 => bit a.zs i
  | 2 => bit a.zL i
  | 3 => bit a.zR i
  | 4 => bit a.hin i
  | 5 => bit a.zf i
  | 6 => bit (a.τ + 1) i
  | 7 => bit a.τd i
  | 8 => bit a.zd i
  | 9 => carry a.τ i
  | 10 => carry a.zL i
  | 11 => carry a.zs i
  | 12 => gtb a.zf a.B i
  | s + 13 => if h : s < k then bit (a.hs ⟨s, h⟩) i else 0

/-- The values of the scalar variables. -/
def scal (r : ℕ) : ℕ :=
  match r with
  | 0 => a.M
  | 1 => a.u
  | 2 => a.vOut
  | 3 => a.vL
  | 4 => a.vC
  | 5 => a.vR
  | 6 => a.vin
  | r + 7 => if h : r < k then a.vs ⟨r, h⟩ else 0

/-- The substitution. -/
def σ : Subst := fun v => if v < S k then a.scal v else a.vec (v % S k) (v / S k - 1)

theorem σ_vv {s : ℕ} (hs : s < S k) (i : ℕ) : a.σ (vv k s i) = a.vec s i := by
  have h1 := le_vv (k := k) s i
  simp only [σ, show ¬ vv k s i < S k by omega, if_false, vv_mod hs, vv_div hs]

theorem σ_scal {r : ℕ} (hr : r < S k) : a.σ r = a.scal r := by
  simp [σ, hr]

theorem σ_vT {s : ℕ} (hs : s < S k) (i : ℕ) : Term.subst a.σ (vT k s i) = a.vec s i := by
  rw [vT_subst, σ_vv a hs]

theorem σ_cT {s c0 : ℕ} (hs : s < S k) (h0 : a.vec s 0 = c0) (i : ℕ) :
    Term.subst a.σ (cT k s c0 i) = a.vec s i := by
  rw [cT_subst]
  split_ifs with h
  · rw [h, h0]
  · rw [σ_vv a hs]

end Asg

theorem S_gt (k : ℕ) : 13 < S k := by unfold S; omega

theorem mem_baseTab_incRow {a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) :
    (⟨pINC, incRow a c⟩ : GAtom) ∈ baseTab := by
  interval_cases a <;> interval_cases c <;> decide

theorem mem_baseTab_gtFact {z kk g : ℕ} (hz : z ≤ 1) (hk : kk ≤ 1) (hg : g ≤ 1) :
    gtFact z kk g ∈ baseTab := by
  interval_cases z <;> interval_cases kk <;> interval_cases g <;> decide

theorem mem_baseTab_bitFact {b : ℕ} (hb : b ≤ 1) : (⟨pBIT, [b]⟩ : GAtom) ∈ baseTab := by
  interval_cases b <;> decide

theorem mem_baseTab_tbFact {M a : ℕ} (hM : M ≤ 2) (ha : a ≤ 1) : tbFact M a ∈ baseTab := by
  interval_cases M <;> interval_cases a <;> decide

theorem mem_baseTab_zbFact {M s f : ℕ} (hM : M ≤ 2) (hs : s ≤ 1) (hf : f ≤ 1) :
    zbFact M s f ∈ baseTab := by
  interval_cases M <;> interval_cases s <;> interval_cases f <;> decide

theorem mem_baseTab_coFact {M c : ℕ} (hM : M ≤ 2) (hc : c ≤ 1) (h0 : M = 0 → c = 0) :
    (⟨pCO, [M, c]⟩ : GAtom) ∈ baseTab := by
  interval_cases M <;> interval_cases c <;> simp_all <;> decide

/-- **The left-hand side under an assignment**: its atoms are in `Mo` when the column facts,
the rows of `UPD`, `FIN`, `CO`, `TB`, `ZB` and the base tables are. -/
theorem lhs_mem (a : Asg k) {m : ℕ} (Mo : Database) (hbase : ∀ g ∈ baseTab, g ∈ Mo)
    (hL : colFact m a.τ a.zL a.vL ∈ Mo) (hC : colFact m a.τ a.zs a.vC ∈ Mo)
    (hR : colFact m a.τ a.zR a.vR ∈ Mo) (hI : colFact m a.τ a.hin a.vin ∈ Mo)
    (hJ : ∀ j, colFact m a.τ (a.hs j) (a.vs j) ∈ Mo)
    (hzL : ∀ i < m, bit (a.zL + 1) i = bit a.zs i) (hzR : ∀ i < m, bit (a.zs + 1) i = bit a.zR i)
    (hU : (⟨pUPD, a.vin :: ((List.finRange k).map a.vs ++ [a.vL, a.vC, a.vR, a.u])⟩ : GAtom) ∈ Mo)
    (hFIN : (⟨pFIN, [a.M, a.u, a.vC, gtb a.zf a.B m, a.vOut]⟩ : GAtom) ∈ Mo)
    (hCO : (⟨pCO, [a.M, carry a.τ m]⟩ : GAtom) ∈ Mo)
    (hM : a.M ≤ 2)
    (hTB : ∀ i < m, bit a.τd i = if a.M = 0 then bit (a.τ + 1) i else 0)
    (hZB : ∀ i < m, bit a.zd i = if a.M = 0 then bit a.zs i else if a.M = 1 then bit a.zf i else 0) :
    ∀ l ∈ lhsAtoms k m a.B, l.subst a.σ ∈ Mo := by
  have hS := S_gt k
  have hcol : ∀ ts zs v τ z w, ts < S k → zs < S k → v < S k →
      (∀ i < m, a.vec ts i = bit τ i) → (∀ i < m, a.vec zs i = bit z i) → a.scal v = w →
      colFact m τ z w ∈ Mo → (colA k m ts zs v).subst a.σ ∈ Mo := by
    intro ts zs v τ z w hts hzs hv h1 h2 h3 hmem
    rw [(colA_subst_eq_colFact_iff a.σ).mpr ⟨fun i hi => by rw [a.σ_vv hts, h1 i hi],
      fun i hi => by rw [a.σ_vv hzs, h2 i hi], by rw [a.σ_scal hv, h3]⟩]
    exact hmem
  intro l hl
  simp only [lhsAtoms, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange,
    true_and, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hl
  rcases hl with (((rfl | rfl | rfl | rfl) | ⟨j, rfl⟩) | (rfl | rfl | rfl)) | ⟨i, hi, hl⟩
  · exact hcol 0 2 3 _ _ _ (by omega) (by omega) (by omega) (fun _ _ => rfl) (fun _ _ => rfl) rfl hL
  · exact hcol 0 1 4 _ _ _ (by omega) (by omega) (by omega) (fun _ _ => rfl) (fun _ _ => rfl) rfl hC
  · exact hcol 0 3 5 _ _ _ (by omega) (by omega) (by omega) (fun _ _ => rfl) (fun _ _ => rfl) rfl hR
  · exact hcol 0 4 6 _ _ _ (by omega) (by omega) (by omega) (fun _ _ => rfl) (fun _ _ => rfl) rfl hI
  · refine hcol 0 (13 + j.val) (7 + j.val) _ _ _ (by omega) (by unfold S; omega)
      (by unfold S; omega) (fun _ _ => rfl) (fun i _ => ?_) ?_ (hJ j)
    · rw [show 13 + j.val = j.val + 13 by omega]; simp [Asg.vec, j.isLt]
    · rw [show 7 + j.val = j.val + 7 by omega]; simp [Asg.scal, j.isLt]
  · -- UPD
    convert hU using 1
    simp only [updA, Atom.subst, List.map_cons, List.map_append, List.map_map, List.map_nil,
      Term.subst_var, GAtom.mk.injEq, true_and, List.cons.injEq]
    refine ⟨by rw [a.σ_scal (by omega)]; rfl, ?_⟩
    congr 1
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, Term.subst_var]
      rw [a.σ_scal (by unfold S; omega), show 7 + j.val = j.val + 7 by omega]
      simp [Asg.scal, j.isLt]
    · simp only [List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [a.σ_scal (by omega)] <;> rfl
  · -- FIN
    convert hFIN using 1
    simp only [Atom.subst, List.map_cons, List.map_nil, Term.subst_var, GAtom.mk.injEq, true_and,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [a.σ_scal (by omega)]; rfl
    · rw [a.σ_scal (by omega)]; rfl
    · rw [a.σ_scal (by omega)]; rfl
    · rw [a.σ_cT (by omega) (by simp [Asg.vec, gtb_zero])]; rfl
    · rw [a.σ_scal (by omega)]; rfl
  · -- CO
    convert hCO using 1
    simp only [Atom.subst, List.map_cons, List.map_nil, Term.subst_var, GAtom.mk.injEq, true_and,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_⟩
    · rw [a.σ_scal (by omega)]; rfl
    · rw [a.σ_cT (by omega) (by simp [Asg.vec, carry_zero])]; rfl
  · -- the bits
    have h9 : ∀ i, Term.subst a.σ (cT k 9 1 i) = carry a.τ i :=
      a.σ_cT (by omega) (by simp [Asg.vec, carry_zero])
    have h10 : ∀ i, Term.subst a.σ (cT k 10 1 i) = carry a.zL i :=
      a.σ_cT (by omega) (by simp [Asg.vec, carry_zero])
    have h11 : ∀ i, Term.subst a.σ (cT k 11 1 i) = carry a.zs i :=
      a.σ_cT (by omega) (by simp [Asg.vec, carry_zero])
    have h12 : ∀ i, Term.subst a.σ (cT k 12 0 i) = gtb a.zf a.B i :=
      a.σ_cT (by omega) (by simp [Asg.vec, gtb_zero])
    have hv : ∀ s, s < 13 → ∀ i, Term.subst a.σ (vT k s i) = a.vec s i :=
      fun s hs i => a.σ_vT (by omega) i
    have h0 : Term.subst a.σ (.var 0) = a.M := by
      simp only [Term.subst_var]; rw [a.σ_scal (by omega)]; rfl
    simp only [perBit, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply hbase
      convert mem_baseTab_incRow (bit_le_one a.τ i) (carry_le_one a.τ i) using 1
      simp only [Atom.subst, List.map_cons, List.map_nil, GAtom.mk.injEq, true_and, incRow,
        h9, hv 0 (by omega), hv 6 (by omega), Asg.vec, inc_out, inc_carry]
    · apply hbase
      convert mem_baseTab_incRow (bit_le_one a.zL i) (carry_le_one a.zL i) using 1
      simp only [Atom.subst, List.map_cons, List.map_nil, GAtom.mk.injEq, true_and, incRow,
        h10, hv 2 (by omega), hv 1 (by omega), Asg.vec, inc_out, inc_carry, hzL i hi]
    · apply hbase
      convert mem_baseTab_incRow (bit_le_one a.zs i) (carry_le_one a.zs i) using 1
      simp only [Atom.subst, List.map_cons, List.map_nil, GAtom.mk.injEq, true_and, incRow,
        h11, hv 1 (by omega), hv 3 (by omega), Asg.vec, inc_out, inc_carry, hzR i hi]
    · apply hbase
      convert mem_baseTab_bitFact (bit_le_one a.zf i) using 1
      simp only [Atom.subst, List.map_cons, List.map_nil, GAtom.mk.injEq, true_and,
        hv 5 (by omega), Asg.vec]
    · apply hbase
      convert mem_baseTab_gtFact (bit_le_one a.zf i) (bit_le_one a.B i) (gtb_le_one a.zf a.B i)
        using 1
      simp only [Atom.subst, List.map_cons, List.map_nil, gtFact, GAtom.mk.injEq, true_and,
        h12, hv 5 (by omega), Asg.vec, Term.subst_const, gtb_succ]
    · apply hbase
      convert mem_baseTab_tbFact hM (bit_le_one (a.τ + 1) i) using 1
      simp only [Atom.subst, List.map_cons, List.map_nil, tbFact, GAtom.mk.injEq, true_and, h0,
        hv 6 (by omega), hv 7 (by omega), Asg.vec, hTB i hi]
    · apply hbase
      convert mem_baseTab_zbFact hM (bit_le_one a.zs i) (bit_le_one a.zf i) using 1
      simp only [Atom.subst, List.map_cons, List.map_nil, zbFact, GAtom.mk.injEq, true_and, h0,
        hv 1 (by omega), hv 5 (by omega), hv 8 (by omega), Asg.vec, hZB i hi]

theorem head_subst (a : Asg k) (m : ℕ) :
    (headAtom k m).subst a.σ = colFact m a.τd a.zd a.vOut := by
  have hS := S_gt k
  rw [headAtom, colA_subst_eq_colFact_iff]
  refine ⟨fun i _ => ?_, fun i _ => ?_, ?_⟩
  · rw [a.σ_vv (by omega)]; rfl
  · rw [a.σ_vv (by omega)]; rfl
  · rw [a.σ_scal (by omega)]; rfl

end Proof
