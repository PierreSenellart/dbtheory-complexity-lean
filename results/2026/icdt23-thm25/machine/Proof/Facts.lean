import Proof.Construction

/-!
# Substitutions into the atoms of the rule, and the facts of the database
-/

namespace Proof

open Problem Turing

section Subst

variable {k : ℕ} (σ : Subst)

@[simp] theorem Term.subst_var (v : ℕ) : Term.subst σ (.var v) = σ v := rfl
@[simp] theorem Term.subst_const (c : ℕ) : Term.subst σ (.const c) = c := rfl

@[simp] theorem vT_subst (s i : ℕ) : Term.subst σ (vT k s i) = σ (vv k s i) := rfl

theorem cT_subst (s c0 i : ℕ) :
    Term.subst σ (cT k s c0 i) = if i = 0 then c0 else σ (vv k s i) := by
  unfold cT; split_ifs <;> rfl

theorem vecT_subst (s m : ℕ) :
    (vecT k s m).map (Term.subst σ) = (List.range m).map fun i => σ (vv k s i) := by
  simp [vecT, Function.comp_def]

theorem colA_subst (m ts zs v : ℕ) :
    (colA k m ts zs v).subst σ = ⟨pCOL, (List.range m).map (fun i => σ (vv k ts i)) ++
      (List.range m).map (fun i => σ (vv k zs i)) ++ [σ v]⟩ := by
  simp [colA, Atom.subst, vecT_subst]

theorem range_map_eq_bitsL {m A : ℕ} {f : ℕ → ℕ} :
    (List.range m).map f = bitsL m A ↔ ∀ i < m, f i = bit A i := by
  unfold bitsL
  constructor
  · intro h i hi
    have := congrArg (fun l => l[i]?) h
    simpa [List.getElem?_map, hi] using this
  · intro h
    apply List.map_congr_left
    intro i hi
    exact h i (List.mem_range.mp hi)

theorem colA_subst_eq_colFact_iff {m ts zs v τ z w : ℕ} :
    (colA k m ts zs v).subst σ = colFact m τ z w ↔
      (∀ i < m, σ (vv k ts i) = bit τ i) ∧ (∀ i < m, σ (vv k zs i) = bit z i) ∧ σ v = w := by
  rw [colA_subst, colFact, GAtom.mk.injEq]
  simp only [true_and]
  constructor
  · intro h
    have h1 := List.append_inj h (by simp [length_bitsL])
    have h2 := List.append_inj h1.1 (by simp [length_bitsL])
    refine ⟨range_map_eq_bitsL.mp h2.1, range_map_eq_bitsL.mp h2.2, ?_⟩
    simpa using h1.2
  · rintro ⟨h1, h2, h3⟩
    rw [range_map_eq_bitsL.mpr h1, range_map_eq_bitsL.mpr h2, h3]

end Subst

/-! ### The variable layout -/

section Layout

variable {k : ℕ}

theorem vv_inj {s i s' i' : ℕ} (hs : s < S k) (hs' : s' < S k) (h : vv k s i = vv k s' i') :
    s = s' ∧ i = i' := by
  unfold vv at h
  have h1 : (S k * (i + 1) + s) % S k = (S k * (i' + 1) + s') % S k := by rw [h]
  have h2 : (S k * (i + 1) + s) / S k = (S k * (i' + 1) + s') / S k := by rw [h]
  have hS : 0 < S k := by unfold S; omega
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hs'] at h1
  rw [Nat.mul_add_div hS, Nat.div_eq_of_lt hs, Nat.mul_add_div hS, Nat.div_eq_of_lt hs'] at h2
  omega

theorem le_vv (s i : ℕ) : S k ≤ vv k s i := by
  unfold vv
  have : S k ≤ S k * (i + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem vv_mod {s i : ℕ} (hs : s < S k) : vv k s i % S k = s := by
  unfold vv; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

theorem vv_div {s i : ℕ} (hs : s < S k) : vv k s i / S k - 1 = i := by
  have hS : 0 < S k := by unfold S; omega
  unfold vv; rw [Nat.mul_add_div hS, Nat.div_eq_of_lt hs]; omega

end Layout

/-! ### The facts of the database -/

section Tables

variable {k : ℕ} {State : Type} [Fintype State]

theorem baseTab_inc : ∀ g ∈ baseTab, g.pred = pINC →
    g.args ∈ [incRow 0 0, incRow 0 1, incRow 1 0, incRow 1 1] := by decide

theorem baseTab_gt : ∀ g ∈ baseTab, g.pred = pGT →
    g.args ∈ ([0, 1].flatMap fun z => [0, 1].flatMap fun kk => [0, 1].map fun g =>
      [z, kk, g, gtRow z kk g]) := by decide

theorem baseTab_bit : ∀ g ∈ baseTab, g.pred = pBIT → g.args ∈ [[0], [1]] := by decide

theorem baseTab_tb : ∀ g ∈ baseTab, g.pred = pTB →
    g.args ∈ ([0, 1, 2].flatMap fun M => [0, 1].map fun a => [M, a, if M = 0 then a else 0]) := by
  decide

theorem baseTab_zb : ∀ g ∈ baseTab, g.pred = pZB →
    g.args ∈ ([0, 1, 2].flatMap fun M => [0, 1].flatMap fun s => [0, 1].map fun f =>
      [M, s, f, if M = 0 then s else if M = 1 then f else 0]) := by decide

theorem baseTab_co : ∀ g ∈ baseTab, g.pred = pCO →
    g.args ∈ [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1]] := by decide

theorem baseTab_pred : ∀ g ∈ baseTab, g.pred ≠ pCOL ∧ g.pred ≠ pFIN ∧ g.pred ≠ pUPD := by decide

theorem mem_baseTab_inc {l : List ℕ} (h : (⟨pINC, l⟩ : GAtom) ∈ baseTab) :
    ∃ a ≤ 1, ∃ c ≤ 1, l = incRow a c := by
  have := baseTab_inc _ h rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h <;> exact ⟨_, by omega, _, by omega, h⟩

theorem mem_baseTab_gt {l : List ℕ} (h : (⟨pGT, l⟩ : GAtom) ∈ baseTab) :
    ∃ z ≤ 1, ∃ kk ≤ 1, ∃ g ≤ 1, l = [z, kk, g, gtRow z kk g] := by
  have := baseTab_gt _ h rfl
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h | h <;> exact ⟨_, by omega, _, by omega, _, by omega, h⟩

theorem mem_baseTab_bit {l : List ℕ} (h : (⟨pBIT, l⟩ : GAtom) ∈ baseTab) :
    ∃ b ≤ 1, l = [b] := by
  have := baseTab_bit _ h rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h <;> exact ⟨_, by omega, h⟩

theorem mem_baseTab_tb {l : List ℕ} (h : (⟨pTB, l⟩ : GAtom) ∈ baseTab) :
    ∃ M ≤ 2, ∃ a ≤ 1, l = [M, a, if M = 0 then a else 0] := by
  have := baseTab_tb _ h rfl
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h <;> exact ⟨_, by omega, _, by omega, h⟩

theorem mem_baseTab_zb {l : List ℕ} (h : (⟨pZB, l⟩ : GAtom) ∈ baseTab) :
    ∃ M ≤ 2, ∃ s ≤ 1, ∃ f ≤ 1, l = [M, s, f, if M = 0 then s else if M = 1 then f else 0] := by
  have := baseTab_zb _ h rfl
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact ⟨_, by omega, _, by omega, _, by omega, h⟩

theorem mem_baseTab_co {l : List ℕ} (h : (⟨pCO, l⟩ : GAtom) ∈ baseTab) :
    l = [0, 0] ∨ l = [1, 0] ∨ l = [1, 1] ∨ l = [2, 0] ∨ l = [2, 1] := by
  have := baseTab_co _ h rfl
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using this

theorem pred_of_mem_baseTab {g : GAtom} (h : g ∈ baseTab) :
    g.pred ≠ pCOL ∧ g.pred ≠ pFIN ∧ g.pred ≠ pUPD := baseTab_pred g h

theorem mem_finTab {q₀ : State} {g : GAtom} :
    g ∈ finTab (k := k) q₀ ↔ ∃ u c : ColVal k State, g ∈ finRowsOf q₀ u c := by
  simp [finTab]

theorem mem_updTab {tm : MultiTapeTM k Bool State} {g : GAtom} :
    g ∈ updTab tm ↔ ∃ vin vs vL vC vR, vin.inHead = true ∧ (∀ j, (vs j).heads j = true) ∧
      g = updFact tm vin vs vL vC vR := by
  classical
  simp only [updTab, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, c, d, e, ⟨h1, h2⟩, rfl⟩
    exact ⟨a, b, c, d, e, h1, h2, rfl⟩
  · rintro ⟨a, b, c, d, e, h1, h2, rfl⟩
    exact ⟨a, b, c, d, e, ⟨h1, h2⟩, rfl⟩

theorem pred_of_mem_finTab {q₀ : State} {g : GAtom} (h : g ∈ finTab (k := k) q₀) :
    g.pred = pFIN := by
  obtain ⟨u, c, h⟩ := mem_finTab.mp h
  unfold finRowsOf at h
  split_ifs at h <;> simp at h <;> rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem pred_of_mem_updTab {tm : MultiTapeTM k Bool State} {g : GAtom} (h : g ∈ updTab tm) :
    g.pred = pUPD := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := mem_updTab.mp h
  rfl

theorem pred_of_mem_constTab {tm : MultiTapeTM k Bool State} {g : GAtom} (h : g ∈ constTab tm) :
    g.pred ≠ pCOL := by
  simp only [constTab, List.mem_append] at h
  rcases h with (h | h) | h
  · exact (pred_of_mem_baseTab h).1
  · rw [pred_of_mem_finTab h]; decide
  · rw [pred_of_mem_updTab h]; decide

theorem mem_constTab_base {tm : MultiTapeTM k Bool State} {g : GAtom} (h : g ∈ constTab tm)
    (h1 : g.pred ≠ pFIN) (h2 : g.pred ≠ pUPD) : g ∈ baseTab := by
  simp only [constTab, List.mem_append] at h
  rcases h with (h | h) | h
  · exact h
  · exact absurd (pred_of_mem_finTab h) h1
  · exact absurd (pred_of_mem_updTab h) h2

theorem mem_constTab_fin {tm : MultiTapeTM k Bool State} {g : GAtom} (h : g ∈ constTab tm)
    (h1 : g.pred = pFIN) : g ∈ finTab (k := k) tm.q₀ := by
  simp only [constTab, List.mem_append] at h
  rcases h with (h | h) | h
  · exact absurd h1 (pred_of_mem_baseTab h).2.1
  · exact h
  · rw [pred_of_mem_updTab h] at h1; exact absurd h1 (by decide)

theorem mem_constTab_upd {tm : MultiTapeTM k Bool State} {g : GAtom} (h : g ∈ constTab tm)
    (h1 : g.pred = pUPD) : g ∈ updTab tm := by
  simp only [constTab, List.mem_append] at h
  rcases h with (h | h) | h
  · exact absurd h1 (pred_of_mem_baseTab h).2.2
  · rw [pred_of_mem_finTab h] at h1; exact absurd h1 (by decide)
  · exact h

/-- The rows of `FIN`. -/
theorem mem_finTab_iff {q₀ : State} {l : List ℕ} (h : (⟨pFIN, l⟩ : GAtom) ∈ finTab (k := k) q₀) :
    ∃ u c : ColVal k State, ∃ g e o : ℕ, l = [g, code u, code c, e, o] ∧
      ((g = 0 ∧ e ≤ 1 ∧ o = code u) ∨ (g = 1 ∧ e = 1 ∧ o = code (blankCol (k := k) q₀)) ∨
        (g = 2 ∧ Accepting c ∧ o = accCode k State)) := by
  obtain ⟨u, c, h⟩ := mem_finTab.mp h
  unfold finRowsOf at h
  split_ifs at h with hacc
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, GAtom.mk.injEq,
      true_and] at h
    rcases h with (rfl | rfl | rfl) | (rfl | rfl)
    · exact ⟨u, c, 0, 0, code u, rfl, Or.inl ⟨rfl, by simp, rfl⟩⟩
    · exact ⟨u, c, 0, 1, code u, rfl, Or.inl ⟨rfl, by simp, rfl⟩⟩
    · exact ⟨u, c, 1, 1, _, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨u, c, 2, 0, _, rfl, Or.inr (Or.inr ⟨rfl, hacc, rfl⟩)⟩
    · exact ⟨u, c, 2, 1, _, rfl, Or.inr (Or.inr ⟨rfl, hacc, rfl⟩)⟩
  · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false, GAtom.mk.injEq,
      true_and] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨u, c, 0, 0, code u, rfl, Or.inl ⟨rfl, by simp, rfl⟩⟩
    · exact ⟨u, c, 0, 1, code u, rfl, Or.inl ⟨rfl, by simp, rfl⟩⟩
    · exact ⟨u, c, 1, 1, _, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

theorem finRow_mem {q₀ : State} (u c : ColVal k State) {g : GAtom} (h : g ∈ finRowsOf q₀ u c) :
    g ∈ finTab (k := k) q₀ :=
  mem_finTab.mpr ⟨u, c, h⟩

end Tables

end Proof
