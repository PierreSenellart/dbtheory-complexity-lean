import Proof.Items

/-!
# Values of the template are small; the number of bit positions
-/

open Problem Spec

namespace Proof

/-- All values of a tree are below `b`. -/
def AllSmall (b : ℕ) (t : RTree) : Prop := ∀ p, Valid t p → (sub t p).val < b

theorem allSmall_node (b : ℕ) (l : Lbl) (v : ℕ) (cs : List RTree) :
    AllSmall b (.node l v cs) ↔ v < b ∧ ∀ k (hk : k < cs.length), AllSmall b cs[k] := by
  constructor
  · intro h
    refine ⟨h [] trivial, fun k hk p hp => ?_⟩
    have := h (k :: p) ⟨hk, by rwa [List.getD_eq_getElem _ _ hk]⟩
    simp only [sub] at this
    rwa [List.getD_eq_getElem _ _ hk] at this
  · rintro ⟨h1, h2⟩ p hp
    match p, hp with
    | [], _ => exact h1
    | k :: p, ⟨hk, hp⟩ =>
      rw [List.getD_eq_getElem _ _ hk] at hp
      simp only [sub]
      rw [List.getD_eq_getElem _ _ hk]
      exact h2 k hk p hp

theorem allSmall_numsT (b : ℕ) (hb : 0 < b) (l : Lbl) (ns : List ℕ) (h : ∀ n ∈ ns, n < b) :
    AllSmall b (numsT l ns) := by
  rw [numsT, allSmall_node]
  refine ⟨hb, fun k hk => ?_⟩
  rw [List.getElem_map, numT, allSmall_node]
  exact ⟨h _ (List.getElem_mem (by simpa using hk)), fun k hk => by simp at hk⟩

/-- All numbers of an expression are below `b`. -/
def SmallE (b : ℕ) : Expr → Prop
  | .rel r => r < b
  | .ext l => l < b
  | .const a => ∀ n ∈ a, n < b
  | .union e f => SmallE b e ∧ SmallE b f
  | .diff e f => SmallE b e ∧ SmallE b f
  | .prod e f => SmallE b e ∧ SmallE b f
  | .sel i j e => i < b ∧ j < b ∧ SmallE b e
  | .proj s e => (∀ n ∈ s, n < b) ∧ SmallE b e

theorem allSmall_exprT (b : ℕ) (hb : 0 < b) : ∀ e : Expr, SmallE b e → AllSmall b (exprT e)
  | .rel r, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    simp at hk; subst hk; simp only [List.getElem_cons_zero]
    rw [numT, allSmall_node]; exact ⟨h, fun k hk => by simp at hk⟩
  | .ext l, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    simp at hk; subst hk; simp only [List.getElem_cons_zero]
    rw [numT, allSmall_node]; exact ⟨h, fun k hk => by simp at hk⟩
  | .const a, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    simp at hk; subst hk; exact allSmall_numsT b hb _ a h
  | .union e f, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    match k, hk with
    | 0, _ => exact allSmall_exprT b hb e h.1
    | 1, _ => exact allSmall_exprT b hb f h.2
  | .diff e f, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    match k, hk with
    | 0, _ => exact allSmall_exprT b hb e h.1
    | 1, _ => exact allSmall_exprT b hb f h.2
  | .prod e f, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    match k, hk with
    | 0, _ => exact allSmall_exprT b hb e h.1
    | 1, _ => exact allSmall_exprT b hb f h.2
  | .sel i j e, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    match k, hk with
    | 0, _ => rw [List.getElem_cons_zero, numT, allSmall_node]
              exact ⟨h.1, fun k hk => by simp at hk⟩
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              rw [numT, allSmall_node]; exact ⟨h.2.1, fun k hk => by simp at hk⟩
    | 2, _ => exact allSmall_exprT b hb e h.2.2
  | .proj s e, h => by
    rw [exprT, allSmall_node]; refine ⟨hb, fun k hk => ?_⟩
    match k, hk with
    | 0, _ => exact allSmall_numsT b hb _ s h.1
    | 1, _ => exact allSmall_exprT b hb e h.2

theorem smallE_pw : ∀ k, SmallE 32 (pw 4 k)
  | 0 => by simp [pw, SmallE]
  | k + 1 => by simp only [pw, SmallE]; exact ⟨by norm_num, smallE_pw k⟩

theorem smallE_selAll (e : Expr) (he : SmallE 32 e) :
    ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p.1 < 32 ∧ p.2 < 32) → SmallE 32 (selAll l e)
  | [], _ => he
  | (i, j) :: l, h => ⟨(h (i, j) (by simp)).1, (h (i, j) (by simp)).2,
      smallE_selAll e he l (fun p hp => h p (by simp [hp]))⟩

namespace Fml

/-- The constants of atoms are below `32`. -/
def CstSmall : Fml → Prop
  | atom _ ts => ∀ n, Tm.cst n ∈ ts → n < 32
  | eq _ _ => True
  | neg φ => CstSmall φ
  | and φ ψ => CstSmall φ ∧ CstSmall ψ
  | or φ ψ => CstSmall φ ∧ CstSmall ψ
  | ex _ φ => CstSmall φ

end Fml

theorem smallE_comp : ∀ φ : Fml, φ.Scoped 8 → φ.Ar S0 → φ.CstSmall → SmallE 32 (comp 4 8 φ)
  | .atom r ts, hs, har, hc => by
    have hr : r < 5 := har.1
    have hm : ts.length ≤ 4 := by
      rw [← har.2]
      match r, hr with
      | 0, _ => simp [S0]
      | 1, _ => simp [S0]
      | 2, _ => simp [S0]
      | 3, _ => simp [S0]
      | 4, _ => simp [S0]
    have hcv : ∀ n ∈ ts.map Tm.cv, n < 32 := by
      intro n hn
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
      cases t with
      | var _ => simp [Tm.cv]
      | cst n => exact hc n ht
    simp only [comp, atomE, SmallE]
    refine ⟨?_, smallE_selAll _ (by simp only [SmallE]; exact ⟨by omega, smallE_pw 8, hcv⟩) _ ?_⟩
    · intro n hn; simp only [List.mem_map, List.mem_range] at hn; omega
    · intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      refine ⟨by simp; omega, ?_⟩
      cases hts : ts.getD q (Tm.cst 0) with
      | var i =>
        have : i < 8 := by
          rw [List.getD_eq_getElem _ _ hq] at hts
          exact hs _ (List.getElem_mem hq) i hts
        simp only [tgt]; omega
      | cst n => simp only [tgt]; omega
  | .eq i j, hs, _, _ => ⟨by have := hs.1; omega, by have := hs.2; omega, smallE_pw 8⟩
  | .neg φ, hs, har, hc => ⟨smallE_pw 8, smallE_comp φ hs har hc⟩
  | .and φ ψ, hs, har, hc => ⟨smallE_pw 8, ⟨smallE_pw 8, smallE_comp φ hs.1 har.1 hc.1⟩,
      ⟨smallE_pw 8, smallE_comp ψ hs.2 har.2 hc.2⟩⟩
  | .or φ ψ, hs, har, hc => ⟨smallE_comp φ hs.1 har.1 hc.1, smallE_comp ψ hs.2 har.2 hc.2⟩
  | .ex i φ, hs, har, hc => by
    refine ⟨?_, smallE_comp φ hs.2 har hc, show 4 < 32 by norm_num⟩
    intro n hn
    simp only [exList, List.mem_map, List.mem_range] at hn
    obtain ⟨q, hq, rfl⟩ := hn
    split_ifs <;> omega

theorem cstSmall_Psi : Psi.CstSmall := by
  simp [Psi, W1, W2, W3, W4, W5, W6, S1, S2, S3, S4, S5, S6, S7, M1, M2, M3, M4, M5, M6,
    Fml.CstSmall, Fml.alls, Fml.all, Fml.imp, domA, uA, vA, leA, elA, dmA, oltA, mtA, occA, tpA,
    bpA, lexA]

theorem smallE_G : SmallE 32 Gexpr :=
  ⟨by simp, smallE_comp Psi scoped_Psi ar_Psi cstSmall_Psi⟩

theorem smallE_FE0 : SmallE 32 (wrap (FE [])) := by
  have := smallE_G
  simp only [Gexpr, SmallE] at this
  simp [wrap, FE, SmallE, litE, colsE, base, this]

theorem allSmall_inst0 : AllSmall 32 (instT (instOf [])) := by
  rw [instT, allSmall_node]
  refine ⟨by norm_num, fun k hk => ?_⟩
  match k, hk with
  | 0, _ => exact allSmall_numsT 32 (by norm_num) _ _ (by simp [instOf, S0])
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, instOf, accS, List.map_cons,
      List.map_nil]
    rw [allSmall_node]
    refine ⟨by norm_num, fun k hk => ?_⟩
    simp at hk; subst hk
    simp only [List.getElem_cons_zero, xpT]
    rw [allSmall_node]
    refine ⟨by norm_num, fun k hk => ?_⟩
    match k, hk with
    | 0, _ => simp only [List.getElem_cons_zero, numT]; rw [allSmall_node]
              exact ⟨by norm_num, fun k hk => by simp at hk⟩
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [allSmall_node]
              exact ⟨by norm_num, fun k hk => by simp at hk⟩
  | 2, _ => exact allSmall_exprT 32 (by norm_num) _ smallE_FE0

open HTree in
theorem tmpl_val_lt {p : List ℕ} {l : Lbl} {v : ℕ} {cs : List HTree}
    (h : hsub C p = some (node l v cs)) : v < 32 := by
  have hv : Valid (instT (instOf [])) p := by
    rw [instT_eq, valid_fill]; exact Or.inl ⟨l, v, cs, h⟩
  have := allSmall_inst0 p hv
  rw [instT_eq, sub_fill_node _ p C l v cs h] at this
  exact this

theorem foldr_max_mem : ∀ l : List ℕ, l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l
  | [] => Or.inl rfl
  | a :: l => by
    simp only [List.foldr_cons, List.mem_cons]
    rcases foldr_max_mem l with h | h
    · rw [h]; rcases Nat.eq_zero_or_pos a with ha | ha
      · left; simp [ha]
      · right; left; simp
    · rcases le_total a (l.foldr max 0) with h' | h'
      · right; right; rw [max_eq_right h']; exact h
      · right; left; exact max_eq_left h'

theorem size_le_mb : ∀ (p : List ℕ) (t : RTree), Valid t p → Nat.size (sub t p).val ≤ t.mb
  | [], .node l v cs, _ => by simp [sub, RTree.mb, RTree.val]
  | k :: p, .node l v cs, ⟨hk, hv⟩ => by
    rw [List.getD_eq_getElem _ _ hk] at hv
    have h1 := size_le_mb p _ hv
    have h2 := le_foldr_max cs RTree.mb cs[k] (List.getElem_mem hk)
    simp only [sub, List.getD_eq_getElem _ _ hk, RTree.mb]
    omega

theorem mb_attained : ∀ t : RTree, ∃ p, Valid t p ∧ Nat.size (sub t p).val = t.mb := by
  intro t
  induction t using RTree.ind with
  | h l v cs ih =>
    rcases foldr_max_mem (cs.map RTree.mb) with h | h
    · exact ⟨[], trivial, by simp [sub, RTree.mb, RTree.val, h]⟩
    · rcases le_total (Nat.size v) ((cs.map RTree.mb).foldr max 0) with h' | h'
      · obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨p, hp, e⟩ := ih _ hc
        refine ⟨k :: p, ⟨hk, by rwa [List.getD_eq_getElem _ _ hk]⟩, ?_⟩
        simp only [sub, List.getD_eq_getElem _ _ hk, RTree.mb, e, hce]
        omega
      · exact ⟨[], trivial, by simp [sub, RTree.mb, RTree.val]; omega⟩

end Proof
