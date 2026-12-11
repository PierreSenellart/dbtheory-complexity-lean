import Proof.Hard.Interp2

/-!
# Hardness, part 7: the produced structure is well-formed
-/

namespace HWF

open Classical DescriptiveComplexity FirstOrder Language Structure Grid Tile HSpec Spec HInterp

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

theorem isMin_eq {a b : A} (ha : IsMin' a) (hb : IsMin' b) : a = b :=
  le_antisymm (ha b) (hb a)

/-- Elements are determined by their tag and their used coordinates. -/
theorem out_ext {e e' : Out A} (h1 : e.1.1 = e'.1.1)
    (h2 : ∀ k : Fin 4, k.1 < e.1.1.np → e.1.2 k = e'.1.2 k) : e = e' := by
  apply Subtype.ext
  apply Prod.ext h1
  funext k
  by_cases hk : k.1 < e.1.1.np
  · exact h2 k hk
  · exact isMin_eq ((condD_of e).1 k (by omega)) ((condD_of e').1 k (by rw [← h1]; omega))

/-- The element with a tag and a tuple satisfying the domain condition. -/
def mkE (τ : OT) (w : Fin 4 → A) (h : condD τ w) : Out A := ⟨(τ, w), (realize_domF τ id).mpr h⟩

@[simp] theorem mkE_tag (τ : OT) (w : Fin 4 → A) (h : condD τ w) : (mkE τ w h).1.1 = τ := rfl
@[simp] theorem mkE_tup (τ : OT) (w : Fin 4 → A) (h : condD τ w) : (mkE τ w h).1.2 = w := rfl

variable [Fintype A] [Nonempty A]

/-- The least element. -/
noncomputable def m0 (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem m0_min : IsMin' (m0 A) := fun y => Finset.min'_le _ _ (Finset.mem_univ y)

/-- A tuple whose coordinates from `n` on are least. -/
noncomputable def tupN (n : ℕ) (u : Fin 4 → A) : Fin 4 → A :=
  fun k => if k.1 < n then u k else m0 A

theorem tupN_nrm (n : ℕ) (u : Fin 4 → A) : ∀ k : Fin 4, n ≤ k.1 → IsMin' (tupN n u k) := by
  intro k hk
  simp only [tupN, show ¬k.1 < n by omega, if_false]
  exact m0_min

theorem tupN_lt {n : ℕ} {u : Fin 4 → A} {k : Fin 4} (h : k.1 < n) : tupN n u k = u k := by
  simp [tupN, h]

/-! ### Some elements -/

/-- The index elements. -/
noncomputable def idxE (k : IK) (a : A) : Out A :=
  mkE (.idx k) (tupN k.np ![a, a, a, a]) ⟨tupN_nrm _ _, trivial⟩

/-- The symbol elements. -/
noncomputable def symE (σ : SK) (p p' : A) (h : symCond σ p p') : Out A :=
  mkE (.num (.sym σ)) (tupN σ.np ![p, p', p, p]) ⟨tupN_nrm _ _, by
    show symCond σ _ _
    cases σ <;> simp_all [symCond, SK.np, tupN]⟩

theorem symE_iff {σ : SK} {p p' : A} (h : symCond σ p p') (e : Out A) (a : Out A) :
    RelS a.1.1 a.1.2 (symE σ p p' h).1.1 (symE σ p p' h).1.2 →
      (symE σ p p' h).1.1 = .num (.sym σ) := fun _ => rfl

theorem np_num_le (ν : NK) : ν.np ≤ 2 := by
  cases ν <;> simp [NK.np, SK.np_le]

theorem np_sym_le (σ : SK) : σ.np ≤ 2 := SK.np_le σ

/-! ### The clauses -/

theorem sorts (e : Out A) : Idx e ∨ Num e ∨ QAtom e ∨ CAtom e ∨ Ex e ∨ Fct e := by
  rw [idx_iff, num_iff, qatom_iff, catom_iff, ex_iff, fct_iff]
  rcases e with ⟨⟨τ, w⟩, h⟩
  cases τ <;> simp [OT.isIdx, OT.isNum, OT.isQA, OT.isCA, OT.isEx, OT.isFct]

theorem sorts_excl (e : Out A) : (Idx e → ¬Num e ∧ ¬QAtom e ∧ ¬CAtom e ∧ ¬Ex e ∧ ¬Fct e) ∧
    (Num e → ¬QAtom e ∧ ¬CAtom e ∧ ¬Ex e ∧ ¬Fct e) ∧ (QAtom e → ¬CAtom e ∧ ¬Ex e ∧ ¬Fct e) ∧
    (CAtom e → ¬Ex e ∧ ¬Fct e) ∧ (Ex e → ¬Fct e) := by
  rw [idx_iff, num_iff, qatom_iff, catom_iff, ex_iff, fct_iff]
  rcases e with ⟨⟨τ, w⟩, h⟩
  cases τ <;> simp [OT.isIdx, OT.isNum, OT.isQA, OT.isCA, OT.isEx, OT.isFct]

def NK.ofCode : ℕ → NK
  | 0 => .xv
  | 1 => .iv false false
  | 2 => .iv false true
  | 3 => .iv true false
  | 4 => .iv true true
  | 5 => .jv false
  | 6 => .jv true
  | 7 => .sym .S
  | 8 => .sym .EL
  | 9 => .sym .ER
  | 10 => .sym .TR
  | 11 => .sym .F
  | 12 => .sym .R1
  | 13 => .sym .R2
  | 14 => .sym .H
  | 15 => .sym .V
  | 16 => .sym .W
  | _ => .sym .T

theorem NK.ofCode_code (ν : NK) : NK.ofCode ν.code = ν := by
  rcases ν with _ | ⟨a, b⟩ | b | σ
  · rfl
  · cases a <;> cases b <;> rfl
  · cases b <;> rfl
  · cases σ <;> rfl

theorem NK.code_inj {ν ν' : NK} (h : ν.code = ν'.code) : ν = ν' := by
  rw [← NK.ofCode_code ν, ← NK.ofCode_code ν', h]

def IK.ofKey : ℕ → IK
  | 0 => .p0
  | 1 => .p1
  | 2 => .c0
  | 3 => .c1
  | n + 4 => .tb (NK.ofCode n)

theorem IK.ofKey_key (k : IK) : IK.ofKey k.key = k := by
  cases k with
  | tb ν =>
    show IK.ofKey (4 + ν.code) = _
    rw [Nat.add_comm]
    simp [IK.ofKey, NK.ofCode_code]
  | _ => rfl

theorem IK.key_inj {k k' : IK} (h : k.key = k'.key) : k = k' := by
  rw [← IK.ofKey_key k, ← IK.ofKey_key k', h]

theorem NK.code_le (ν : NK) : ν.code ≤ 17 := by
  rcases ν with _ | ⟨_ | _, _ | _⟩ | (_ | _) | σ <;> try (simp [NK.code])
  cases σ <;> simp [NK.code]

theorem lt_sorts (i j : Out A) (h : Lt i j) : Idx i ∧ Idx j := by
  rw [lt_iff] at h
  rw [idx_iff, idx_iff]
  rcases i with ⟨⟨τ, w⟩, hi⟩
  rcases j with ⟨⟨τ', w'⟩, hj⟩
  cases τ <;> cases τ' <;> simp_all [LtS, OT.isIdx]

theorem lt_irrefl' (i : Out A) : ¬Lt i i := by
  rw [lt_iff]
  rcases i with ⟨⟨τ, w⟩, hi⟩
  cases τ <;> simp [LtS]

theorem lt_trans' (i j k : Out A) (h1 : Lt i j) (h2 : Lt j k) : Lt i k := by
  rw [lt_iff] at h1 h2 ⊢
  rcases i with ⟨⟨τ, w⟩, hi⟩
  rcases j with ⟨⟨τ', w'⟩, hj⟩
  rcases k with ⟨⟨τ'', w''⟩, hk⟩
  cases τ <;> cases τ' <;> cases τ'' <;> simp only [LtS] at h1 h2 ⊢ <;> try (exact h1.elim)
  all_goals try (exact h2.elim)
  rename_i a b c
  rcases h1 with h1 | ⟨rfl, hn, h1⟩ <;> rcases h2 with h2 | ⟨rfl, hn', h2⟩
  · exact Or.inl (by omega)
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inr ⟨rfl, hn, lt_trans h1 h2⟩

theorem lt_total' (i j : Out A) (hi : Idx i) (hj : Idx j) : Lt i j ∨ i = j ∨ Lt j i := by
  rw [lt_iff, lt_iff]
  rw [idx_iff] at hi hj
  rcases i with ⟨⟨τ, w⟩, hi'⟩
  rcases j with ⟨⟨τ', w'⟩, hj'⟩
  cases τ <;> simp [OT.isIdx] at hi
  cases τ' <;> simp [OT.isIdx] at hj
  rename_i k k'
  simp only [LtS]
  rcases Nat.lt_trichotomy k.key k'.key with h | h | h
  · exact Or.inl (Or.inl h)
  · have e := IK.key_inj h
    subst e
    by_cases hn : k.np = 1
    · rcases lt_trichotomy (w 0) (w' 0) with h' | h' | h'
      · exact Or.inl (Or.inr ⟨rfl, hn, h'⟩)
      · refine Or.inr (Or.inl (out_ext rfl ?_))
        intro c hc
        simp only [OT.np] at hc
        have : c = 0 := Fin.ext (by omega)
        subst this; exact h'
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hn, h'⟩))
    · refine Or.inr (Or.inl (out_ext rfl ?_))
      intro c hc
      simp only [OT.np] at hc
      cases k <;> simp [IK.np] at hc hn
  · exact Or.inr (Or.inr (Or.inl h))

end HWF
