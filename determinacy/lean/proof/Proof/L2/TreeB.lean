import Proof.L2.A

/-!
# (B2-RW): the finite model of `T_M` for a halting rainworm (Section VIII.E, Appendix C)

Basic facts on the set `C` of words from which the computation reaches the final
configuration `u`.
-/

set_option linter.unusedSectionVars false

namespace L2

open Green Rainworm RSym RW Relation

/-! ## Words with one state, invariants -/

theorem one_back {Δ : Instance} {w v : List RSym} (h : Step Δ w v) (hv : One v) : One w := by
  obtain ⟨i, -, w1, w2, rfl, rfl⟩ := h
  obtain ⟨x, t, y, hr, -, ht, -⟩ := i.rhs_one
  obtain ⟨A, s, B, hv', hA, -, hB⟩ := hv
  have e : A ++ s :: B = (w1 ++ x) ++ t :: (y ++ w2) := by rw [← hv', hr]; simp
  obtain ⟨h1, -, h3⟩ := split_unique hA hB ht e
  have s1 : SF w1 := by
    have : SF (w1 ++ x) := h1 ▸ hA
    exact (sf_append.1 this).1
  have s2 : SF w2 := by
    have : SF (y ++ w2) := h3 ▸ hB
    exact (sf_append.1 this).2
  refine ⟨w1 ++ i.pre, i.st, i.post ++ w2, by rw [i.lhs_eq]; simp, ?_, i.isState_st, ?_⟩
  · exact sf_append.2 ⟨s1, i.sf_pre⟩
  · exact sf_append.2 ⟨i.sf_post, s2⟩

/-- The word starts with `α` and has no other `α`. -/
def AlphaOK (w : List RSym) : Prop := ∃ r, w = alpha :: r ∧ alpha ∉ r

theorem instr_noAlpha (i : Instr) : alpha ∉ i.lhs ∧ alpha ∉ i.rhs := by
  cases i <;> simp [Instr.lhs, Instr.rhs]

theorem instr_rhs_ne (i : Instr) : i.rhs ≠ [] := by cases i <;> simp [Instr.rhs]
theorem instr_lhs_ne (i : Instr) : i.lhs ≠ [] := by cases i <;> simp [Instr.lhs]

theorem alphaOK_back {Δ : Instance} {w v : List RSym} (h : Step Δ w v) (hv : AlphaOK v) :
    AlphaOK w := by
  obtain ⟨i, -, w1, w2, rfl, rfl⟩ := h
  obtain ⟨r, hr, hna⟩ := hv
  rcases w1 with _ | ⟨z, w1⟩
  · exfalso
    obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (instr_rhs_ne i)
    rw [List.nil_append, hx] at hr
    simp only [List.cons_append, List.cons.injEq] at hr
    exact (instr_noAlpha i).2 (by rw [hx, hr.1]; simp)
  · simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨w1 ++ i.lhs ++ w2, rfl, ?_⟩
    simp only [List.mem_append, not_or] at hna ⊢
    exact ⟨⟨hna.1.1, (instr_noAlpha i).1⟩, hna.2⟩

theorem alphaOK_step {Δ : Instance} {w v : List RSym} (h : Step Δ w v) (hw : AlphaOK w) :
    AlphaOK v := by
  obtain ⟨i, -, w1, w2, rfl, rfl⟩ := h
  obtain ⟨r, hr, hna⟩ := hw
  rcases w1 with _ | ⟨z, w1⟩
  · exfalso
    obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (instr_lhs_ne i)
    rw [List.nil_append, hx] at hr
    simp only [List.cons_append, List.cons.injEq] at hr
    exact (instr_noAlpha i).1 (by rw [hx, hr.1]; simp)
  · simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨w1 ++ i.rhs ++ w2, rfl, ?_⟩
    simp only [List.mem_append, not_or] at hna ⊢
    exact ⟨⟨hna.1.1, (instr_noAlpha i).2⟩, hna.2⟩

theorem instr_noEnd_back (i : Instr) (h : ∀ y ∈ i.rhs, isEnd y = false) :
    ∀ y ∈ i.lhs, isEnd y = false := by
  cases i <;> simp_all [isEnd, Instr.lhs, Instr.rhs]

theorem endOK_back {Δ : Instance} {w v : List RSym} (h : Step Δ w v) (hv : EndOK v) : EndOK w := by
  obtain ⟨i, -, w1, w2, rfl, rfl⟩ := h
  obtain ⟨U, z, hU, hu⟩ := hv
  rcases List.eq_nil_or_concat w2 with rfl | ⟨w2', z', rfl⟩
  · obtain ⟨l, y, hl, hly⟩ := instr_lhs_dropLast i
    obtain ⟨r, y', hr, hry⟩ := instr_rhs_dropLast i
    rw [hr, List.append_nil, ← List.append_assoc] at hU
    obtain ⟨hU', -⟩ := List.append_inj' hU rfl
    refine ⟨w1 ++ l, y, by rw [hl]; simp, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · exact hu t (by rw [← hU']; exact List.mem_append_left _ ht)
    · exact hly t ht
  · simp only [List.concat_eq_append] at hU ⊢
    have e : w1 ++ i.rhs ++ (w2' ++ [z']) = (w1 ++ i.rhs ++ w2') ++ [z'] := by simp
    rw [e] at hU
    obtain ⟨hU', -⟩ := List.append_inj' hU rfl
    have hr : ∀ y ∈ i.rhs, isEnd y = false := fun y hy => hu y (by rw [← hU']; simp [hy])
    refine ⟨w1 ++ i.lhs ++ w2', z', by simp, fun t ht => ?_⟩
    simp only [List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact hu t (by rw [← hU']; simp [ht])
    · exact instr_noEnd_back i hr t ht
    · exact hu t (by rw [← hU']; simp [ht])

/-- Invariants of the words of `C`. -/
structure WInv (w : List RSym) : Prop where
  one : One w
  alpha : AlphaOK w
  ends : EndOK w

theorem wInv_back {Δ : Instance} {w v : List RSym} (h : Step Δ w v) (hv : WInv v) : WInv w :=
  ⟨one_back h hv.one, alphaOK_back h hv.alpha, endOK_back h hv.ends⟩

theorem wInv_reach {Δ : Instance} {w : List RSym} (h : Reach Δ initial w) : WInv w := by
  induction h with
  | refl => exact ⟨one_initial, ⟨[eta11], rfl, by simp⟩, endOK_initial⟩
  | tail _ hs ih => exact ⟨one_step ih.one hs, alphaOK_step hs ih.alpha, endOK_step ih.ends hs⟩

/-! ## Uniqueness of the decomposition of a step -/

theorem decomp_unique {Δ : Instance} (hpf : IsPartialFunction Δ) {w : List RSym} (hw : One w)
    {i j : Instr} (hi : i ∈ Δ) (hj : j ∈ Δ) {w1 w2 w1' w2' : List RSym}
    (h1 : w = w1 ++ i.lhs ++ w2) (h2 : w = w1' ++ j.lhs ++ w2') :
    i = j ∧ w1 = w1' ∧ w2 = w2' := by
  obtain ⟨a, s, b, rfl, ha, hs, hb⟩ := hw
  have e1 : a ++ s :: b = (w1 ++ i.pre) ++ i.st :: (i.post ++ w2) := by rw [h1, i.lhs_eq]; simp
  have e2 : a ++ s :: b = (w1' ++ j.pre) ++ j.st :: (j.post ++ w2') := by rw [h2, j.lhs_eq]; simp
  obtain ⟨f1, f2, f3⟩ := split_unique ha hb i.isState_st e1
  obtain ⟨g1, g2, g3⟩ := split_unique ha hb j.isState_st e2
  have hst : i.st = j.st := f2.symm.trans g2
  have hpre : i.pre.length = j.pre.length := by rw [i.pre_length, j.pre_length, hst]
  have hpost : i.post.length = j.post.length := by rw [i.post_length, j.post_length, hst]
  rw [f1] at g1
  obtain ⟨k1, k2⟩ := List.append_inj g1 (by
    have := congrArg List.length g1; simp only [List.length_append] at this; omega)
  rw [f3] at g3
  obtain ⟨k3, k4⟩ := List.append_inj g3 hpost
  have : i.lhs = j.lhs := by rw [i.lhs_eq, j.lhs_eq, k2, hst, k3]
  exact ⟨hpf i hi j hj this, k1, k4⟩

/-! ## The set `C` and the tree structure -/

section Tree

variable (Δ : Instance) (u : List RSym)

/-- Words from which the computation reaches `u`. -/
def C (w : List RSym) : Prop := ReflTransGen (Step Δ) w u

open Classical in
/-- The successor of a word. -/
noncomputable def succ (w : List RSym) : List RSym := if h : ∃ v, Step Δ w v then h.choose else w

open Classical in
/-- The data `(instruction, w1, w2)` of the step from `w`. -/
noncomputable def sdat (w : List RSym) : Instr × List RSym × List RSym :=
  if h : ∃ t : Instr × List RSym × List RSym, t.1 ∈ Δ ∧ w = t.2.1 ++ t.1.lhs ++ t.2.2 ∧
      succ Δ w = t.2.1 ++ t.1.rhs ++ t.2.2 then h.choose else (.d1, [], [])

open Classical in
/-- Number of steps to `u`. -/
noncomputable def dist (w : List RSym) : ℕ :=
  if h : ∃ n, RW.Path Δ n w u then Nat.find h else 0

variable {Δ u}

/-- Hypotheses: `∆` is a partial function, `u` is reachable and stuck. -/
structure Halt (Δ : Instance) (u : List RSym) : Prop where
  pf : IsPartialFunction Δ
  reach : Reach Δ initial u
  stuck : ∀ v, ¬ Step Δ u v

variable (H : Halt Δ u)
include H

theorem C_wInv {w : List RSym} (hw : C Δ u w) : WInv w := by
  induction hw using ReflTransGen.head_induction_on with
  | refl => exact wInv_reach H.reach
  | head hs _ ih => exact wInv_back hs ih

theorem C_step {w v : List RSym} (hw : C Δ u w) (h : Step Δ w v) : C Δ u v := by
  rcases ReflTransGen.cases_head hw with rfl | ⟨v', h', hv'⟩
  · exact absurd h (H.stuck v)
  · rwa [step_det H.pf (C_wInv H hw).one h h']

theorem C_ne {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) : ∃ v, Step Δ w v := by
  rcases ReflTransGen.cases_head hw with rfl | ⟨v', h', -⟩
  · exact absurd rfl hne
  · exact ⟨v', h'⟩

theorem step_succ {w v : List RSym} (hw : C Δ u w) (h : Step Δ w v) : succ Δ w = v := by
  have hex : ∃ v, Step Δ w v := ⟨v, h⟩
  rw [succ, dif_pos hex]
  exact step_det H.pf (C_wInv H hw).one hex.choose_spec h

theorem C_succ_step {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) : Step Δ w (succ Δ w) := by
  obtain ⟨v, hv⟩ := C_ne H hw hne
  rw [step_succ H hw hv]; exact hv

theorem C_succ {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) : C Δ u (succ Δ w) :=
  C_step H hw (C_succ_step H hw hne)

theorem sdat_spec {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) :
    (sdat Δ w).1 ∈ Δ ∧ w = (sdat Δ w).2.1 ++ (sdat Δ w).1.lhs ++ (sdat Δ w).2.2 ∧
      succ Δ w = (sdat Δ w).2.1 ++ (sdat Δ w).1.rhs ++ (sdat Δ w).2.2 := by
  have hex : ∃ t : Instr × List RSym × List RSym, t.1 ∈ Δ ∧ w = t.2.1 ++ t.1.lhs ++ t.2.2 ∧
      succ Δ w = t.2.1 ++ t.1.rhs ++ t.2.2 := by
    obtain ⟨i, hi, w1, w2, h1, h2⟩ := C_succ_step H hw hne
    exact ⟨(i, w1, w2), hi, h1, h2⟩
  rw [sdat, dif_pos hex]
  exact hex.choose_spec

/-- The step data are determined by any decomposition. -/
theorem sdat_eq {w : List RSym} (hw : C Δ u w) {i : Instr} (hi : i ∈ Δ) {w1 w2 : List RSym}
    (h : w = w1 ++ i.lhs ++ w2) : sdat Δ w = (i, w1, w2) ∧ succ Δ w = w1 ++ i.rhs ++ w2 := by
  have hne : w ≠ u := by
    rintro rfl; exact H.stuck _ ⟨i, hi, w1, w2, h, rfl⟩
  obtain ⟨h1, h2, h3⟩ := sdat_spec H hw hne
  obtain ⟨e1, e2, e3⟩ := decomp_unique H.pf (C_wInv H hw).one h1 hi h2 h
  refine ⟨?_, by rw [h3, e1, e2, e3]⟩
  ext1
  · exact e1
  · exact Prod.ext e2 e3

theorem path_unique {w : List RSym} (hw : C Δ u w) {n m : ℕ} (hn : RW.Path Δ n w u)
    (hm : RW.Path Δ m w u) : n = m := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨v, hv⟩ := det_path H.pf (C_wInv H hw).one hn hm h; exact H.stuck v hv
  · obtain ⟨v, hv⟩ := det_path H.pf (C_wInv H hw).one hm hn h; exact H.stuck v hv

open Classical in
theorem dist_eq {w : List RSym} (hw : C Δ u w) {n : ℕ} (hn : RW.Path Δ n w u) : dist Δ u w = n := by
  have hex : ∃ n, RW.Path Δ n w u := ⟨n, hn⟩
  rw [dist, dif_pos hex]
  exact path_unique H hw (Nat.find_spec hex) hn

theorem dist_succ {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) :
    dist Δ u w = dist Δ u (succ Δ w) + 1 := by
  obtain ⟨n, hn⟩ := RW.path_of_reach (C_succ H hw hne)
  rw [dist_eq H (C_succ H hw hne) hn]
  exact dist_eq H hw ⟨_, C_succ_step H hw hne, hn⟩

theorem dist_zero {w : List RSym} (hw : C Δ u w) (h0 : dist Δ u w = 0) : w = u := by
  obtain ⟨n, hn⟩ := RW.path_of_reach hw
  rw [dist_eq H hw hn] at h0
  subst h0; exact hn

end Tree

/-! ## Vertices along the words of `C` -/

/-- Vertices of the model: the ends `a`, `b`, the inner vertices `U p` of the path of `u`,
and the vertex `N w` created by (the inverse of) the step from `w`. -/
inductive Vtx
  | a | b | U (p : ℕ) | N (w : List RSym)
  deriving DecidableEq

section Verts

variable (Δ u : _)

/-- The vertex at position `p` of a word `n` steps away from `u`. -/
noncomputable def F (Δ : Instance) : ℕ → List RSym → ℕ → Vtx
  | 0, _, p => .U p
  | n + 1, w, p =>
    if two (sdat Δ w).1 = true ∧ p = (sdat Δ w).2.1.length + 1 then .N w else F Δ n (succ Δ w) p

/-- The vertex at position `p` of the path of the word `w`. -/
noncomputable def pv (Δ : Instance) (u w : List RSym) (p : ℕ) : Vtx :=
  if p = 0 then .a else if p = w.length then endv .a .b w else F Δ (dist Δ u w) w p

end Verts

theorem two_len {i : Instr} (h : two i = true) : i.lhs.length = 2 ∧ i.rhs.length = 2 := by
  cases i <;> simp_all [two, Instr.lhs, Instr.rhs]

theorem one_len {i : Instr} (h : two i = false) :
    ∃ x, i.lhs = [x] ∧ isEnd x = true ∧ i.rhs.length = 2 := by
  cases i <;> simp_all [two, Instr.lhs, Instr.rhs, isEnd]

theorem endv_two {V : Type} (a b : V) {i : Instr} (h : two i = true) (w1 w2 : List RSym) :
    endv a b (w1 ++ i.lhs ++ w2) = endv a b (w1 ++ i.rhs ++ w2) := by
  obtain ⟨x, y, x', y', hl, hr, -, -, -, py'⟩ := ruleOf_two h
  rw [hl, hr]
  rcases List.eq_nil_or_concat w2 with rfl | ⟨w', z, rfl⟩
  · simp only [List.append_nil]
    rw [show w1 ++ [x, y] = (w1 ++ [x]) ++ [y] by simp,
      show w1 ++ [x', y'] = (w1 ++ [x']) ++ [y'] by simp, endv_concat, endv_concat, py']
  · rw [endv_append_ne _ _ _ _ (by simp), endv_append_ne _ _ _ _ (by simp)]

section Compat

variable {Δ : Instance} {u : List RSym} (H : Halt Δ u)
include H

theorem pv_zero (w : List RSym) : pv Δ u w 0 = .a := by simp [pv]

theorem pv_len {w : List RSym} (hw : w ≠ []) : pv Δ u w w.length = endv .a .b w := by
  simp [pv, List.length_pos_iff.2 hw |>.ne']

theorem pv_inner {w : List RSym} {p : ℕ} (h0 : p ≠ 0) (hp : p < w.length) :
    pv Δ u w p = F Δ (dist Δ u w) w p := by
  simp [pv, h0, hp.ne]

/-- Notation for the step data. -/
theorem sdat_len {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) :
    w.length = (sdat Δ w).2.1.length + (sdat Δ w).1.lhs.length + (sdat Δ w).2.2.length ∧
      (succ Δ w).length =
        (sdat Δ w).2.1.length + (sdat Δ w).1.rhs.length + (sdat Δ w).2.2.length := by
  obtain ⟨-, h1, h2⟩ := sdat_spec H hw hne
  have a1 := congrArg List.length h1
  have a2 := congrArg List.length h2
  simp only [List.length_append] at a1 a2
  exact ⟨a1, a2⟩

theorem F_succ {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) (p : ℕ) :
    F Δ (dist Δ u w) w p = if two (sdat Δ w).1 = true ∧ p = (sdat Δ w).2.1.length + 1 then .N w
      else F Δ (dist Δ u (succ Δ w)) (succ Δ w) p := by
  rw [dist_succ H hw hne]; rfl

theorem pv_lo {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) {p : ℕ}
    (hp : p ≤ (sdat Δ w).2.1.length) : pv Δ u w p = pv Δ u (succ Δ w) p := by
  obtain ⟨l1, l2⟩ := sdat_len H hw hne
  have hl := List.length_pos_iff.2 (instr_lhs_ne (sdat Δ w).1)
  have hr := List.length_pos_iff.2 (instr_rhs_ne (sdat Δ w).1)
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp [pv]
  · rw [pv_inner H hp0.ne' (by omega), pv_inner H hp0.ne' (by omega), F_succ H hw hne,
      if_neg (by omega)]

theorem pv_mid {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) (h2 : two (sdat Δ w).1 = true) :
    pv Δ u w ((sdat Δ w).2.1.length + 1) = .N w := by
  obtain ⟨l1, -⟩ := sdat_len H hw hne
  have := (two_len h2).1
  rw [pv_inner H (by omega) (by omega), F_succ H hw hne, if_pos ⟨h2, rfl⟩]

theorem pv_hi {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) (h2 : two (sdat Δ w).1 = true) {p : ℕ}
    (hp : (sdat Δ w).2.1.length + 2 ≤ p) (hpl : p ≤ w.length) :
    pv Δ u w p = pv Δ u (succ Δ w) p := by
  obtain ⟨l1, l2⟩ := sdat_len H hw hne
  obtain ⟨t1, t2⟩ := two_len h2
  rcases Nat.lt_or_ge p w.length with hlt | hge
  · rw [pv_inner H (by omega) hlt, pv_inner H (by omega) (by omega), F_succ H hw hne,
      if_neg (by omega)]
  · have hpe : p = w.length := by omega
    have hpe' : p = (succ Δ w).length := by omega
    have hw0 : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hs0 : succ Δ w ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [hpe, pv_len H hw0, ← hpe, hpe', pv_len H hs0]
    obtain ⟨-, e1, e2⟩ := sdat_spec H hw hne
    rw [e2]; conv_lhs => rw [e1]
    exact endv_two _ _ h2 _ _

theorem pv_one {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) (h1 : two (sdat Δ w).1 = false) :
    (sdat Δ w).2.2 = [] ∧ w.length = (sdat Δ w).2.1.length + 1 := by
  obtain ⟨x, hx, hxe, -⟩ := one_len h1
  obtain ⟨-, e1, -⟩ := sdat_spec H hw hne
  have hok := (C_wInv H hw).ends
  have e1' : w = (sdat Δ w).2.1 ++ [x] ++ (sdat Δ w).2.2 := by rw [← hx]; exact e1
  rw [e1'] at hok
  have := endOK_end hok hxe
  refine ⟨this, ?_⟩
  have hl := congrArg List.length e1
  simp only [List.length_append, hx, this, List.length_cons, List.length_nil] at hl
  omega

end Compat

/-! ## Positions of the inner vertices -/

/-- The word that created the vertex at position `p` (`u` for the vertices `U p`). -/
noncomputable def cre (Δ : Instance) : ℕ → List RSym → ℕ → List RSym
  | 0, w, _ => w
  | n + 1, w, p =>
    if two (sdat Δ w).1 = true ∧ p = (sdat Δ w).2.1.length + 1 then w else cre Δ n (succ Δ w) p

section Pos

variable {Δ : Instance} {u : List RSym} (H : Halt Δ u)
include H

theorem succ_len_ge {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) :
    w.length ≤ (succ Δ w).length := by
  obtain ⟨l1, l2⟩ := sdat_len H hw hne
  have : (sdat Δ w).1.lhs.length ≤ (sdat Δ w).1.rhs.length := by
    cases h : two (sdat Δ w).1
    · obtain ⟨x, hx, -, hr⟩ := one_len h; rw [hx, hr]; simp
    · rw [(two_len h).1, (two_len h).2]
  omega

/-- The vertex of an inner position: `U p`, or `N c` for a word `c` whose step creates it. -/
theorem F_cases : ∀ n (w : List RSym), C Δ u w → dist Δ u w = n → ∀ p, 0 < p → p < w.length →
    (F Δ n w p = .U p ∧ cre Δ n w p = u) ∨
    (F Δ n w p = .N (cre Δ n w p) ∧ C Δ u (cre Δ n w p) ∧ cre Δ n w p ≠ u ∧
      two (sdat Δ (cre Δ n w p)).1 = true ∧ p = (sdat Δ (cre Δ n w p)).2.1.length + 1) := by
  intro n
  induction n with
  | zero =>
    intro w hw hd p _ _
    left; exact ⟨rfl, dist_zero H hw hd⟩
  | succ n ih =>
    intro w hw hd p hp0 hp
    have hne : w ≠ u := by rintro rfl; simp [dist_eq H hw (n := 0) rfl] at hd
    simp only [F, cre]
    split_ifs with hc
    · right; exact ⟨rfl, hw, hne, hc.1, hc.2⟩
    · have hd' : dist Δ u (succ Δ w) = n := by rw [dist_succ H hw hne] at hd; omega
      exact ih (succ Δ w) (C_succ H hw hne) hd' p hp0 (lt_of_lt_of_le hp (succ_len_ge H hw hne))

theorem pv_cases {w : List RSym} (hw : C Δ u w) {p : ℕ} (h0 : 0 < p) (hp : p < w.length) :
    pv Δ u w p = .U p ∨ ∃ c, pv Δ u w p = .N c ∧ C Δ u c ∧ c ≠ u ∧ two (sdat Δ c).1 = true ∧
      p = (sdat Δ c).2.1.length + 1 := by
  rw [pv_inner H h0.ne' hp]
  rcases F_cases H _ w hw rfl p h0 hp with ⟨h1, -⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl h1
  · exact Or.inr ⟨_, h1, h2, h3, h4, h5⟩

theorem pv_inner_ne {w : List RSym} (hw : C Δ u w) {p : ℕ} (h0 : 0 < p) (hp : p < w.length) :
    pv Δ u w p ≠ .a ∧ pv Δ u w p ≠ .b := by
  rcases pv_cases H hw h0 hp with h | ⟨c, h, -⟩ <;> rw [h] <;> simp

theorem pv_end {w : List RSym} (hw : w ≠ []) : pv Δ u w w.length = .a ∨ pv Δ u w w.length = .b := by
  rw [pv_len H hw]
  simp only [endv]
  split <;> [split <;> simp; simp]

/-- An inner vertex determines its position. -/
theorem pv_pos {w w' : List RSym} (hw : C Δ u w) (hw' : C Δ u w') {p p' : ℕ} (h0 : 0 < p)
    (hp : p < w.length) (h0' : 0 < p') (hp' : p' < w'.length) (h : pv Δ u w p = pv Δ u w' p') :
    p = p' := by
  rcases pv_cases H hw h0 hp with h1 | ⟨c, h1, -, -, -, hc⟩ <;>
    rcases pv_cases H hw' h0' hp' with h2 | ⟨c', h2, -, -, -, hc'⟩ <;>
    rw [h1, h2] at h <;> simp at h
  · exact h
  · subst h; omega

end Pos

/-! ## Heads and sides -/

/-- Position of the state symbol (the head). -/
def hd (w : List RSym) : ℕ := w.findIdx isState

theorem hd_split {A B : List RSym} {s : RSym} (hA : SF A) (hs : isState s = true) :
    hd (A ++ s :: B) = A.length := by
  induction A with
  | nil => simp [hd, List.findIdx_cons, hs]
  | cons x A ih =>
    simp only [sf_cons] at hA
    simp only [hd, List.cons_append, List.findIdx_cons, hA.1, Bool.false_eq_true, if_false,
      List.length_cons] at ih ⊢
    rw [ih hA.2]

theorem rhs_split (i : Instr) :
    ∃ x t y, i.rhs = x ++ t :: y ∧ SF x ∧ isState t = true ∧ SF y ∧ x.length ≤ 1 := by
  cases i
  · exact ⟨[gamma1], eta0, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[a0 _], eta1, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[], qL1 _, [omega0], rfl, by simp, rfl, by simp [isState], by simp⟩
  · exact ⟨[], qL1 _, [a0 _], rfl, by simp, rfl, by simp [isState], by simp⟩
  · exact ⟨[], qL0 _, [a1 _], rfl, by simp, rfl, by simp [isState], by simp⟩
  · exact ⟨[beta1], qG0 _, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[beta0], qG1 _, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[gamma1], qR0 _, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[gamma0], qR1 _, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[a1 _], qR0 _, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[a0 _], qR1 _, [], rfl, by simp [isState], rfl, by simp, by simp⟩
  · exact ⟨[a1 _], eta0, [], rfl, by simp [isState], rfl, by simp, by simp⟩

theorem pre_le (i : Instr) : i.pre.length ≤ 1 := by
  rw [i.pre_length]; cases i <;> simp [preLen, Instr.st]

theorem drop_app_ge {α : Type} {l1 l2 : List α} {n : ℕ} (h : l1.length ≤ n) :
    (l1 ++ l2).drop n = l2.drop (n - l1.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

section Side

variable {Δ : Instance} {u : List RSym} (H : Halt Δ u)
include H

/-- The heads of a word and of its successor are in the rewritten window. -/
theorem hd_step {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) :
    (sdat Δ w).2.1.length ≤ hd w ∧ hd w ≤ (sdat Δ w).2.1.length + 1 ∧
      (sdat Δ w).2.1.length ≤ hd (succ Δ w) ∧ hd (succ Δ w) ≤ (sdat Δ w).2.1.length + 1 ∧
      (two (sdat Δ w).1 = false → hd w = (sdat Δ w).2.1.length) := by
  obtain ⟨-, e1, e2⟩ := sdat_spec H hw hne
  set i := (sdat Δ w).1
  set w1 := (sdat Δ w).2.1
  set w2 := (sdat Δ w).2.2
  obtain ⟨A, s, B, hAB, hA, hs, hB⟩ := (C_wInv H hw).one
  have e1' : A ++ s :: B = (w1 ++ i.pre) ++ i.st :: (i.post ++ w2) := by
    rw [← hAB, e1, i.lhs_eq]; simp
  obtain ⟨f1, -, f3⟩ := split_unique hA hB i.isState_st e1'
  have sw1 : SF w1 := (sf_append.1 (f1 ▸ hA)).1
  have sw2 : SF w2 := (sf_append.1 (f3 ▸ hB)).2
  have hdw : hd w = w1.length + i.pre.length := by
    rw [hAB, hd_split hA hs, f1]; simp
  obtain ⟨x, t, y, hr, hx, ht, hy, hxl⟩ := rhs_split i
  have hds : hd (succ Δ w) = w1.length + x.length := by
    rw [e2, hr, show w1 ++ (x ++ t :: y) ++ w2 = (w1 ++ x) ++ t :: (y ++ w2) by simp,
      hd_split (sf_append.2 ⟨sw1, hx⟩) ht]; simp
  have hp := pre_le i
  refine ⟨by omega, by omega, by omega, by omega, fun h1 => ?_⟩
  rw [hdw]
  have : i.pre = [] := by cases hi : i <;> simp_all [two, Instr.pre]
  simp [this]

theorem step_side {w : List RSym} (hw : C Δ u w) (hne : w ≠ u) {p : ℕ} (h0 : 0 < p)
    (hp : p < w.length)
    (hnc : ¬ (two (sdat Δ w).1 = true ∧ p = (sdat Δ w).2.1.length + 1)) :
    (hd w < p ↔ hd (succ Δ w) < p) ∧
    (hd w < p → w.drop p = (succ Δ w).drop p ∧
      ∀ q, p ≤ q → q ≤ w.length → pv Δ u w q = pv Δ u (succ Δ w) q) ∧
    (p ≤ hd w → w.take p = (succ Δ w).take p ∧ ∀ q ≤ p, pv Δ u w q = pv Δ u (succ Δ w) q) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd_step H hw hne
  obtain ⟨-, e1, e2⟩ := sdat_spec H hw hne
  obtain ⟨l1, l2⟩ := sdat_len H hw hne
  set k := (sdat Δ w).2.1.length with hk
  have low : p ≤ k → (hd w < p ↔ hd (succ Δ w) < p) ∧
      (hd w < p → w.drop p = (succ Δ w).drop p ∧
        ∀ q, p ≤ q → q ≤ w.length → pv Δ u w q = pv Δ u (succ Δ w) q) ∧
      (p ≤ hd w → w.take p = (succ Δ w).take p ∧ ∀ q ≤ p, pv Δ u w q = pv Δ u (succ Δ w) q) := by
    intro hpk
    refine ⟨by omega, fun h => by omega, fun _ => ⟨?_, fun q hq => pv_lo H hw hne (by omega)⟩⟩
    rw [e2]; conv_lhs => rw [e1]
    rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
  cases h2 : two (sdat Δ w).1
  · obtain ⟨hw2, hlen⟩ := pv_one H hw hne h2
    exact low (by omega)
  · obtain ⟨t1, t2⟩ := two_len h2
    rcases Nat.lt_or_ge k p with hkp | hkp
    · have hp2 : k + 2 ≤ p := by
        rcases Nat.lt_or_ge (k + 1) p with h | h
        · omega
        · exact absurd ⟨h2, by omega⟩ hnc
      refine ⟨by omega, fun _ => ⟨?_, fun q hq hql => pv_hi H hw hne h2 (by omega) hql⟩,
        fun h => by omega⟩
      rw [e2]; conv_lhs => rw [e1]
      have g1 : ((sdat Δ w).2.1 ++ (sdat Δ w).1.lhs).length = k + 2 := by simp [t1, hk]
      have g2 : ((sdat Δ w).2.1 ++ (sdat Δ w).1.rhs).length = k + 2 := by simp [t2, hk]
      rw [drop_app_ge (by rw [g1]; omega), drop_app_ge (by rw [g2]; omega), g1, g2]
    · exact low hkp

/-- How a word through an inner vertex relates to the creator of the vertex. -/
def Side (w : List RSym) (p : ℕ) (c : List RSym) : Prop :=
  (hd w < p ↔ hd c < p) ∧
  (hd c < p → w.drop p = c.drop p ∧ ∀ q, p ≤ q → q ≤ w.length → pv Δ u w q = pv Δ u c q) ∧
  (p ≤ hd c → w.take p = c.take p ∧ ∀ q ≤ p, pv Δ u w q = pv Δ u c q)

theorem side_cre : ∀ n (w : List RSym), C Δ u w → dist Δ u w = n → ∀ p, 0 < p → p < w.length →
    Side (Δ := Δ) (u := u) w p (cre Δ n w p) := by
  intro n
  induction n with
  | zero =>
    intro w _ _ p _ _
    exact ⟨Iff.rfl, fun _ => ⟨rfl, fun _ _ _ => rfl⟩, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | succ n ih =>
    intro w hw hdn p hp0 hp
    have hne : w ≠ u := by rintro rfl; simp [dist_eq H hw (n := 0) rfl] at hdn
    simp only [cre]
    split_ifs with hc
    · exact ⟨Iff.rfl, fun _ => ⟨rfl, fun _ _ _ => rfl⟩, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    · have hd' : dist Δ u (succ Δ w) = n := by rw [dist_succ H hw hne] at hdn; omega
      have hl := succ_len_ge H hw hne
      obtain ⟨i1, i2, i3⟩ := ih (succ Δ w) (C_succ H hw hne) hd' p hp0 (by omega)
      obtain ⟨s1, s2, s3⟩ := step_side H hw hne hp0 hp hc
      refine ⟨s1.trans i1, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a1, a2⟩ := s2 (s1.2 (i1.2 h))
        obtain ⟨b1, b2⟩ := i2 h
        exact ⟨a1.trans b1, fun q hq hql => (a2 q hq hql).trans (b2 q hq (by omega))⟩
      · have h' : p ≤ hd (succ Δ w) := by
          by_contra hc'; exact absurd (i1.1 (by omega)) (by omega)
        have h'' : p ≤ hd w := by
          by_contra hc'; exact absurd (s1.1 (by omega)) (by omega)
        obtain ⟨a1, a2⟩ := s3 h''
        obtain ⟨b1, b2⟩ := i3 h
        exact ⟨a1.trans b1, fun q hq => (a2 q hq).trans (b2 q hq)⟩

/-- **The 2-path lemma**: an edge into an inner vertex and an edge out of it lie on one word. -/
theorem two_path {w w' : List RSym} (hw : C Δ u w) (hw' : C Δ u w') {p : ℕ} (h0 : 0 < p)
    (hp : p < w.length) (hp' : p < w'.length) (hx : pv Δ u w p = pv Δ u w' p) :
    ∃ w'', C Δ u w'' ∧ p < w''.length ∧ w''[p - 1]? = w[p - 1]? ∧
      pv Δ u w'' (p - 1) = pv Δ u w (p - 1) ∧ w''[p]? = w'[p]? ∧
      pv Δ u w'' (p + 1) = pv Δ u w' (p + 1) ∧ pv Δ u w'' p = pv Δ u w p := by
  have hc : cre Δ (dist Δ u w) w p = cre Δ (dist Δ u w') w' p := by
    have e1 := pv_inner H h0.ne' hp (u := u) (w := w)
    have e2 := pv_inner H h0.ne' hp' (u := u) (w := w')
    rcases F_cases H _ w hw rfl p h0 hp with ⟨f1, g1⟩ | ⟨f1, -⟩ <;>
      rcases F_cases H _ w' hw' rfl p h0 hp' with ⟨f2, g2⟩ | ⟨f2, -⟩ <;>
      rw [e1, e2, f1, f2] at hx <;> simp at hx
    · rw [g1, g2]
    · exact hx
  obtain ⟨a1, a2, a3⟩ := side_cre H _ w hw rfl p h0 hp
  obtain ⟨b1, b2, b3⟩ := side_cre H _ w' hw' rfl p h0 hp'
  rw [← hc] at b1 b2 b3
  by_cases hh : hd (cre Δ (dist Δ u w) w p) < p
  · obtain ⟨d1, d2⟩ := a2 hh
    obtain ⟨d3, d4⟩ := b2 hh
    refine ⟨w, hw, hp, rfl, rfl, ?_, ?_, rfl⟩
    · have := congrArg (fun l => l[0]?) (d1.trans d3.symm)
      simpa using this
    · rw [d2 (p + 1) (by omega) (by omega), d4 (p + 1) (by omega) (by omega)]
  · obtain ⟨d1, d2⟩ := a3 (by omega)
    obtain ⟨d3, d4⟩ := b3 (by omega)
    refine ⟨w', hw', hp', ?_, ?_, rfl, rfl, hx.symm⟩
    · have := congrArg (fun l => l[p - 1]?) (d3.trans d1.symm)
      simpa [show p - 1 < p by omega] using this
    · rw [d4 (p - 1) (by omega), d2 (p - 1) (by omega)]

end Side

/-! ## The green graph -/

/-- A PG-edge `s → v` reading `x` on the path of some word of `C`. -/
def InE (Δ : Instance) (u : List RSym) (x : RSym) (s v : Vtx) : Prop :=
  ∃ w, C Δ u w ∧ ∃ p < w.length, w[p]? = some x ∧ pv Δ u w p = s ∧ pv Δ u w (p + 1) = v

/-- The green graph `M`. -/
def GM (Δ : Instance) (u : List RSym) : GG Vtx := fun l s t =>
  match l with
  | none => s = .a ∧ t = .b
  | some l => ∃ x, l = rlab x ∧ ∃ s' v, InE Δ u x s' v ∧ (s, t) = ed (!par x) v s'

theorem GM_edge {Δ : Instance} {u : List RSym} (x : RSym) (s v : Vtx) :
    GM Δ u (some (rlab x)) (ed (!par x) v s).1 (ed (!par x) v s).2 ↔ InE Δ u x s v := by
  constructor
  · rintro ⟨x', hx, s', v', hE, he⟩
    obtain rfl := rlab_inj hx
    obtain ⟨rfl, rfl⟩ := Green.ed_inj' he.symm
    exact hE
  · intro h; exact ⟨x, rfl, s, v, h, rfl⟩

theorem GM_edge' {Δ : Instance} {u : List RSym} (x : RSym) (s v : Vtx) :
    GM Δ u (some (rlab x)) (ed (par x) v s).1 (ed (par x) v s).2 ↔ InE Δ u x v s := by
  rw [ed_flip]; exact GM_edge x v s

theorem split_at {w : List RSym} {p : ℕ} {x y : RSym} (h0 : 0 < p) (hx : w[p - 1]? = some x)
    (hy : w[p]? = some y) : w = w.take (p - 1) ++ [x, y] ++ w.drop (p + 1) := by
  obtain ⟨hp, hpx⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨hp', hpx'⟩ := List.getElem?_eq_some_iff.1 hx
  conv_lhs => rw [← List.take_append_drop (p - 1) w]
  rw [List.append_assoc]
  congr 1
  rw [List.drop_eq_getElem_cons hp', List.drop_eq_getElem_cons (by omega), hpx']
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
  constructor
  · simpa [show p - 1 + 1 = p by omega] using hpx
  · rw [show p - 1 + 1 + 1 = p + 1 by omega]

section Rules

variable {Δ : Instance} {u : List RSym} (H : Halt Δ u)
include H

theorem word_edges {w A B : List RSym} {x y : RSym} (hw : C Δ u w) (h : w = A ++ [x, y] ++ B) :
    InE Δ u x (pv Δ u w A.length) (pv Δ u w (A.length + 1)) ∧
      InE Δ u y (pv Δ u w (A.length + 1)) (pv Δ u w (A.length + 2)) := by
  have hl : A.length + 1 < w.length := by rw [h]; simp
  refine ⟨⟨w, hw, A.length, by omega, by rw [h]; simp, rfl, rfl⟩,
    ⟨w, hw, A.length + 1, hl, by rw [h]; simp, rfl, rfl⟩⟩

theorem match_word {x y : RSym} {s v s' : Vtx} (hy : y ≠ alpha) (h1 : InE Δ u x s v)
    (h2 : InE Δ u y v s') :
    ∃ w A B, C Δ u w ∧ w = A ++ [x, y] ++ B ∧ pv Δ u w A.length = s ∧
      pv Δ u w (A.length + 2) = s' ∧ pv Δ u w (A.length + 1) = v := by
  obtain ⟨w1, hw1, p1, hp1, hx1, hs1, hv1⟩ := h1
  obtain ⟨w2, hw2, p2, hp2, hy2, hv2, hs2⟩ := h2
  have hp20 : 0 < p2 := by
    rcases Nat.eq_zero_or_pos p2 with h | h
    · obtain ⟨r, hr, -⟩ := (C_wInv H hw2).alpha
      rw [h, hr] at hy2; simp at hy2; exact absurd hy2.symm hy
    · exact h
  have hin := pv_inner_ne H hw2 hp20 hp2
  have hp1' : p1 + 1 < w1.length := by
    rcases Nat.lt_or_ge (p1 + 1) w1.length with h | h
    · exact h
    · exfalso
      have he : p1 + 1 = w1.length := by omega
      have hw10 : w1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases pv_end H hw10 (u := u) with h' | h' <;> rw [← he, hv1, ← hv2] at h'
      · exact hin.1 h'
      · exact hin.2 h'
  have hpos := pv_pos H hw1 hw2 (by omega) hp1' hp20 hp2 (by rw [hv1, hv2])
  subst hpos
  obtain ⟨w3, hw3, hp3, e1, e2, e3, e4, e5⟩ :=
    two_path H hw1 hw2 (by omega) hp1' hp2 (by rw [hv1, hv2])
  simp only [Nat.add_sub_cancel] at e1 e2
  rw [hx1] at e1; rw [hy2] at e3
  refine ⟨w3, w3.take p1, w3.drop (p1 + 2), hw3, ?_, ?_, ?_, ?_⟩
  · have := split_at (w := w3) (p := p1 + 1) (by omega) (by simpa using e1) e3
    simpa using this
  · rw [List.length_take, min_eq_left (by omega), e2, hs1]
  · rw [List.length_take, min_eq_left (by omega), e4, hs2]
  · rw [List.length_take, min_eq_left (by omega), e5, hv1]

theorem ne_u_of_step {w v : List RSym} (h : Step Δ w v) : w ≠ u := by
  rintro rfl; exact H.stuck v h

/-- Vertices are kept around a step. -/
theorem keep_ends {w A B : List RSym} {i : Instr} (hi : i ∈ Δ) (h2 : two i = true)
    (hw : C Δ u w) (h : w = A ++ i.lhs ++ B) :
    succ Δ w = A ++ i.rhs ++ B ∧ pv Δ u (succ Δ w) A.length = pv Δ u w A.length ∧
      pv Δ u (succ Δ w) (A.length + 2) = pv Δ u w (A.length + 2) := by
  obtain ⟨hs, hsu⟩ := sdat_eq H hw hi h
  have hne : w ≠ u := ne_u_of_step H ⟨i, hi, A, B, h, rfl⟩
  have hl := (two_len h2).1
  refine ⟨hsu, (pv_lo H hw hne (by rw [hs])).symm, (pv_hi H hw hne (by rw [hs]; exact h2)
    (by rw [hs]) (by rw [h]; simp [hl])).symm⟩

theorem sat_two {i : Instr} (hi : i ∈ Δ) (h2 : two i = true) : (ruleOf i).Sat (GM Δ u) := by
  obtain ⟨x, y, x', y', hl, hr, hru, px, py, py'⟩ := ruleOf_two h2
  rw [hru]
  intro s s'
  have na := instr_noAlpha i
  rw [hl] at na; rw [hr] at na
  have hy : y ≠ alpha := fun h => na.1 (by simp [h])
  have hy' : y' ≠ alpha := fun h => na.2 (by simp [h])
  simp only [tw]
  have k1 : ∀ v, GM Δ u (some (rlab x)) (ed (!par x) v s).1 (ed (!par x) v s).2 ↔
      InE Δ u x s v := fun v => GM_edge x s v
  have k2 : ∀ v, GM Δ u (some (rlab y)) (ed (!par x) v s').1 (ed (!par x) v s').2 ↔
      InE Δ u y v s' := fun v => by rw [← py]; exact GM_edge' y s' v
  have k3 : ∀ v, GM Δ u (some (rlab x')) (ed (!par x) v s).1 (ed (!par x) v s).2 ↔
      InE Δ u x' s v := fun v => by rw [← px]; exact GM_edge x' s v
  have k4 : ∀ v, GM Δ u (some (rlab y')) (ed (!par x) v s').1 (ed (!par x) v s').2 ↔
      InE Δ u y' v s' := fun v => by rw [← py, ← py']; exact GM_edge' y' s' v
  simp only [k1, k2, k3, k4]
  constructor
  · rintro ⟨v, e1, e2⟩
    obtain ⟨w, A, B, hw, hwe, hs, hs', -⟩ := match_word H hy e1 e2
    have hwe' : w = A ++ i.lhs ++ B := by rw [hl]; exact hwe
    obtain ⟨hsu, g1, g2⟩ := keep_ends H hi h2 hw hwe'
    have hsu' : succ Δ w = A ++ [x', y'] ++ B := by rw [hsu, hr]
    obtain ⟨f1, f2⟩ := word_edges H (C_succ H hw (ne_u_of_step H ⟨i, hi, A, B, hwe', rfl⟩)) hsu'
    rw [g1, hs] at f1; rw [g2, hs'] at f2
    exact ⟨_, f1, f2⟩
  · rintro ⟨v, e1, e2⟩
    obtain ⟨w, A, B, hw, hwe, hs, hs', -⟩ := match_word H hy' e1 e2
    have hw4 : C Δ u (A ++ i.lhs ++ B) := ReflTransGen.head ⟨i, hi, A, B, rfl, by rw [hr, hwe]⟩ hw
    obtain ⟨hsu, g1, g2⟩ := keep_ends H hi h2 hw4 rfl
    have hsw : succ Δ (A ++ i.lhs ++ B) = w := by rw [hsu, hr, hwe]
    rw [hsw] at g1 g2
    obtain ⟨f1, f2⟩ := word_edges H hw4 (by rw [hl] : A ++ i.lhs ++ B = A ++ [x, y] ++ B)
    rw [← g1, hs] at f1; rw [← g2, hs'] at f2
    exact ⟨_, f1, f2⟩

/-- An edge reading an end symbol ends at the end of the word. -/
theorem InE_end {x : RSym} {s v : Vtx} (h : InE Δ u x s v) (hx : isEnd x = true) :
    v = (if par x then .a else .b) ∧ ∃ w A, C Δ u w ∧ w = A ++ [x] ∧ pv Δ u w A.length = s := by
  obtain ⟨w, hw, p, hp, hwx, hs, hv⟩ := h
  have hsplit : w = w.take p ++ [x] ++ w.drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p w]
    rw [List.append_assoc]; congr 1
    obtain ⟨_, hpx⟩ := List.getElem?_eq_some_iff.1 hwx
    rw [List.drop_eq_getElem_cons hp, hpx]; rfl
  have hB := endOK_end (hsplit ▸ (C_wInv H hw).ends) hx
  rw [hB, List.append_nil] at hsplit
  have hl : w.length = p + 1 := by
    have := congrArg List.length hsplit
    simp only [List.length_append, List.length_take, List.length_singleton] at this; omega
  have hw0 : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨?_, w, w.take p, hw, hsplit, ?_⟩
  · rw [← hv, ← hl, pv_len H hw0, hsplit, endv_concat]
  · rw [List.length_take, min_eq_left (by omega), hs]

theorem InE_alpha {s v : Vtx} (h : InE Δ u alpha s v) : s = .a := by
  obtain ⟨w, hw, p, hp, hwx, hs, -⟩ := h
  obtain ⟨r, hr, hna⟩ := (C_wInv H hw).alpha
  rcases p with _ | p
  · rw [← hs, pv_zero H]
  · rw [hr] at hwx; simp at hwx
    exact absurd (List.mem_of_getElem? hwx) hna

/-- Forward step of a one-letter instruction. -/
theorem fwd_one {i : Instr} (hi : i ∈ Δ) {z : RSym} (hz : i.lhs = [z]) {w A : List RSym}
    (hw : C Δ u w) (h : w = A ++ [z]) :
    C Δ u (A ++ i.rhs) ∧ pv Δ u (A ++ i.rhs) A.length = pv Δ u w A.length ∧
      pv Δ u (A ++ i.rhs) (A.length + 2) = endv .a .b (A ++ i.rhs) ∧ i.rhs.length = 2 := by
  have hw' : w = A ++ i.lhs ++ [] := by rw [hz, h]; simp
  obtain ⟨hs, hsu⟩ := sdat_eq H hw hi hw'
  have hne := ne_u_of_step H ⟨i, hi, A, [], hw', rfl⟩
  have hr2 : i.rhs.length = 2 := by
    cases h2 : two i
    · obtain ⟨_, _, _, h⟩ := one_len h2; exact h
    · exact (two_len h2).2
  rw [List.append_nil] at hsu
  refine ⟨hsu ▸ C_succ H hw hne, by rw [← hsu]; exact (pv_lo H hw hne (by rw [hs])).symm, ?_, hr2⟩
  have hlen : (A ++ i.rhs).length = A.length + 2 := by simp [hr2]
  rw [← hlen, pv_len H (List.ne_nil_of_length_pos (by omega))]

/-- Backward step of a one-letter instruction. -/
theorem bwd_one {i : Instr} (hi : i ∈ Δ) {z : RSym} (hz : i.lhs = [z]) {w A : List RSym}
    (hw : C Δ u w) (h : w = A ++ i.rhs) :
    C Δ u (A ++ [z]) ∧ pv Δ u (A ++ [z]) A.length = pv Δ u w A.length ∧
      pv Δ u (A ++ [z]) (A.length + 1) = endv .a .b (A ++ [z]) := by
  have hst : Step Δ (A ++ [z]) w := ⟨i, hi, A, [], by rw [hz]; simp, by rw [h]; simp⟩
  have hw4 : C Δ u (A ++ [z]) := ReflTransGen.head hst hw
  have hw4' : A ++ [z] = A ++ i.lhs ++ [] := by rw [hz]; simp
  obtain ⟨hs, hsu⟩ := sdat_eq H hw4 hi hw4'
  have hne := ne_u_of_step H hst
  rw [List.append_nil, ← h] at hsu
  refine ⟨hw4, by rw [← hsu]; exact pv_lo H hw4 hne (by rw [hs]), ?_⟩
  have hlen : (A ++ [z]).length = A.length + 1 := by simp
  rw [← hlen, pv_len H (by simp)]

theorem one_fwd {i : Instr} (hi : i ∈ Δ) {z t1 t2 : RSym} (hz : i.lhs = [z])
    (ht : i.rhs = [t1, t2]) (hze : isEnd z = true) {s v : Vtx} (h : InE Δ u z s v) :
    ∃ v', InE Δ u t1 s v' ∧ InE Δ u t2 v' (if par t2 then .a else .b) := by
  obtain ⟨-, w, A, hw, hwe, hs⟩ := InE_end H h hze
  obtain ⟨hw', g1, g2, -⟩ := fwd_one H hi hz hw hwe
  rw [ht] at hw' g1 g2
  obtain ⟨f1, f2⟩ := word_edges H hw' (by simp : A ++ [t1, t2] = A ++ [t1, t2] ++ [])
  rw [g1, hs] at f1
  have he : endv Vtx.a Vtx.b (A ++ [t1, t2]) = if par t2 then .a else .b := by
    rw [show A ++ [t1, t2] = (A ++ [t1]) ++ [t2] by simp, endv_concat]
  rw [g2, he] at f2
  exact ⟨_, f1, f2⟩

theorem one_bwd {i : Instr} (hi : i ∈ Δ) {z t1 t2 : RSym} (hz : i.lhs = [z])
    (ht : i.rhs = [t1, t2]) (hte : isEnd t2 = true) (hta : t2 ≠ alpha) {s v s' : Vtx}
    (h1 : InE Δ u t1 s v) (h2 : InE Δ u t2 v s') :
    InE Δ u z s (if par z then .a else .b) := by
  obtain ⟨w, A, B, hw, hwe, hs, -, -⟩ := match_word H hta h1 h2
  have hok : EndOK (A ++ [t1] ++ [t2] ++ B) := by
    have := (C_wInv H hw).ends; rw [hwe] at this; simpa using this
  have hB : B = [] := endOK_end hok hte
  subst hB
  rw [List.append_nil, ← ht] at hwe
  obtain ⟨hw4, g1, g2⟩ := bwd_one H hi hz hw hwe
  refine ⟨A ++ [z], hw4, A.length, by simp, by simp, by rw [g1, hs], ?_⟩
  rw [g2, endv_concat]

theorem sat_one {i : Instr} (hi : i ∈ Δ) (h1 : two i = false) : (ruleOf i).Sat (GM Δ u) := by
  cases i
  case d1 =>
    intro s s'
    simp only [ruleOf]
    have k1 := fun w => GM_edge (Δ := Δ) (u := u) eta11 s w
    have k2 := fun w => GM_edge (Δ := Δ) (u := u) gamma1 s w
    have k3 := fun w => GM_edge' (Δ := Δ) (u := u) eta0 s' w
    simp only [par, Bool.not_true] at k1 k2 k3
    simp only [k1, k2, k3]
    simp only [GM, ed, Bool.false_eq_true, if_false, Prod.mk.injEq]
    constructor
    · rintro ⟨w, e1, rfl, rfl⟩
      exact one_fwd H hi rfl rfl rfl e1
    · rintro ⟨w, e1, e2⟩
      obtain ⟨hs', -⟩ := InE_end H e2 rfl
      refine ⟨.a, ?_, rfl, by simpa [par] using hs'⟩
      simpa [par] using one_bwd H hi rfl rfl rfl (by simp) e1 e2
  case d2 c =>
    intro s s'
    simp only [ruleOf]
    have k1 := fun w => GM_edge (Δ := Δ) (u := u) eta0 s w
    have k2 := fun w => GM_edge (Δ := Δ) (u := u) (a0 c) s w
    have k3 := fun w => GM_edge' (Δ := Δ) (u := u) eta1 s' w
    simp only [par, Bool.not_false] at k1 k2 k3
    simp only [k1, k2, k3]
    simp only [GM, ed, if_true, Prod.mk.injEq]
    constructor
    · rintro ⟨w, e1, rfl, rfl⟩
      exact one_fwd H hi rfl rfl rfl e1
    · rintro ⟨w, e1, e2⟩
      obtain ⟨hs', -⟩ := InE_end H e2 rfl
      refine ⟨.b, ?_, by simpa [par] using hs', rfl⟩
      simpa [par] using one_bwd H hi rfl rfl rfl (by simp) e1 e2
  case d3 c =>
    intro s s'
    simp only [ruleOf]
    have k1 := fun w => GM_edge (Δ := Δ) (u := u) eta1 s w
    have k2 := fun w => GM_edge (Δ := Δ) (u := u) (qL1 c) s w
    have k3 := fun w => GM_edge' (Δ := Δ) (u := u) omega0 s' w
    simp only [par, Bool.not_true] at k1 k2 k3
    simp only [k1, k2, k3]
    simp only [GM, ed, Bool.false_eq_true, if_false, Prod.mk.injEq]
    constructor
    · rintro ⟨w, e1, rfl, rfl⟩
      exact one_fwd H hi rfl rfl rfl e1
    · rintro ⟨w, e1, e2⟩
      obtain ⟨hs', -⟩ := InE_end H e2 rfl
      refine ⟨.a, ?_, rfl, by simpa [par] using hs'⟩
      simpa [par] using one_bwd H hi rfl rfl rfl (by simp) e1 e2
  all_goals simp [two] at h1

theorem sat_init : initRule.Sat (GM Δ u) := by
  intro s s'
  simp only [initRule]
  have k1 := fun w => GM_edge (Δ := Δ) (u := u) alpha s w
  have k2 := fun w => GM_edge' (Δ := Δ) (u := u) eta11 s' w
  simp only [par, Bool.not_false] at k1 k2
  simp only [k1, k2]
  simp only [GM, ed, if_true, Prod.mk.injEq]
  constructor
  · rintro ⟨w, ⟨rfl, rfl⟩, ⟨rfl, -⟩⟩
    have hi : C Δ u initial := H.reach
    obtain ⟨f1, f2⟩ := word_edges H hi (A := []) (B := []) (x := alpha) (y := eta11) rfl
    have e0 : pv Δ u initial 0 = .a := pv_zero H _
    have e2 : pv Δ u initial 2 = .a := by
      rw [show (2 : ℕ) = initial.length from rfl, pv_len H (by simp [initial])]; rfl
    simp only [List.length_nil, Nat.zero_add] at f1 f2
    rw [e0] at f1; rw [e2] at f2
    exact ⟨_, f1, f2⟩
  · rintro ⟨w, e1, e2⟩
    have hs := InE_alpha H e1
    obtain ⟨hs', -⟩ := InE_end H e2 rfl
    simp only [par, if_true] at hs'
    exact ⟨.b, ⟨hs, rfl⟩, ⟨hs', rfl⟩⟩

end Rules

end L2
