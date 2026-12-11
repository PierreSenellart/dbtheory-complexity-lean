import Proof.MForm2

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param}

section Builders

variable {γ : Type}

def lft {β : Type} {n : ℕ} (v : Fin n → γ) : Fin n → γ ⊕ β := fun k => Sum.inl (v k)

noncomputable def sameF (σ2 : Prog q) (z : Fin (NN q) → γ) (σ : Prog q) (v : Fin (NN q) → γ) :
    (L2 q).Formula γ := if σ2 = σ then eqTup z v else ⊥

noncomputable def frUpdF (rhs : ∀ σ2 : Prog q, Fin (σ2.1.body.length + 1) →
    (L2 q).Formula (γ ⊕ Fin (NN q))) : (L2 q).Formula γ :=
  Formula.iInf fun σ2 : Prog q => Formula.iInf fun j2 : Fin (σ2.1.body.length + 1) =>
    Formula.iAlls (Fin (NN q)) ((atF (sNxt (.inl ⟨σ2, j2⟩)) (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q)))).iff (rhs σ2 j2))

noncomputable def frRhsPop (σ : Prog q) (v : Fin (NN q) → γ) (σ2 : Prog q)
    (j2 : Fin (σ2.1.body.length + 1)) : (L2 q).Formula (γ ⊕ Fin (NN q)) :=
  atF (sCur (.inl ⟨σ2, j2⟩)) (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) ⊓ ∼(sameF σ2 (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) σ (lft v))

noncomputable def frRhsLeaf (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (σ2 : Prog q)
    (j2 : Fin (σ2.1.body.length + 1)) : (L2 q).Formula (γ ⊕ Fin (NN q)) :=
  frRhsPop σ v σ2 j2 ⊔
    (if σ2 = σ ∧ j2.val = j + 1 then eqTup (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) (lft v) else ⊥)

noncomputable def frRhsPush (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (σ' : Prog q)
    (y' : Fin (NN q) → γ) (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1)) :
    (L2 q).Formula (γ ⊕ Fin (NN q)) :=
  frRhsLeaf σ j v σ2 j2 ⊔
    (if σ2 = σ' ∧ j2.val = 0 then eqTup (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) (lft y') else ⊥)

def zA (k : Fin (NN q)) : γ ⊕ Fin (NN q + NN q) := Sum.inr (Fin.castAdd (NN q) k)
def zB (k : Fin (NN q)) : γ ⊕ Fin (NN q + NN q) := Sum.inr (Fin.natAdd (NN q) k)

noncomputable def ancUpdF (rhs : Prog q → Prog q → (L2 q).Formula (γ ⊕ Fin (NN q + NN q))) :
    (L2 q).Formula γ :=
  Formula.iInf fun σ1 : Prog q => Formula.iInf fun σ2 : Prog q =>
    Formula.iAlls (Fin (NN q + NN q))
      ((atF (sNxt (.inr (.inl (σ1, σ2)))) (fun k : Fin (NN q + NN q) => (Sum.inr k : γ ⊕ Fin (NN q + NN q)))).iff (rhs σ1 σ2))

noncomputable def ancCur (σ1 σ2 : Prog q) : (L2 q).Formula (γ ⊕ Fin (NN q + NN q)) :=
  atF (sCur (.inr (.inl (σ1, σ2)))) (fun k : Fin (NN q + NN q) => (Sum.inr k : γ ⊕ Fin (NN q + NN q)))

noncomputable def onPathF (σ1 : Prog q) (z : Fin (NN q) → γ) : (L2 q).Formula γ :=
  Formula.iSup fun j1 : Fin (σ1.1.body.length + 1) => atF (sCur (.inl ⟨σ1, j1⟩)) z

noncomputable def ancRhsPop (σ : Prog q) (v : Fin (NN q) → γ) (σ1 σ2 : Prog q) :
    (L2 q).Formula (γ ⊕ Fin (NN q + NN q)) :=
  ancCur σ1 σ2 ⊓ ∼(sameF σ2 zB σ (lft v))

noncomputable def ancRhsPush (σ' : Prog q) (y' : Fin (NN q) → γ) (σ1 σ2 : Prog q) :
    (L2 q).Formula (γ ⊕ Fin (NN q + NN q)) :=
  ancCur σ1 σ2 ⊔ (sameF σ2 zB σ' (lft y') ⊓ onPathF σ1 zA)

noncomputable def cntUpdF (rhs : ∀ p : Edb q, (L2 q).Formula (γ ⊕ Fin (arity q p + 1))) :
    (L2 q).Formula γ :=
  Formula.iInf fun p : Edb q => Formula.iAlls (Fin (arity q p + 1))
    ((atF (sNxt (.inr (.inr p))) (fun k : Fin (arity q p + 1) => (Sum.inr k : γ ⊕ Fin (arity q p + 1)))).iff (rhs p))

noncomputable def cntCur (p : Edb q) : (L2 q).Formula (γ ⊕ Fin (arity q p + 1)) :=
  atF (sCur (.inr (.inr p))) (fun k : Fin (arity q p + 1) => (Sum.inr k : γ ⊕ Fin (arity q p + 1)))

noncomputable def matchF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms)
    (p : Edb q) : (L2 q).Formula (γ ⊕ Fin (arity q p + 1)) :=
  if h : p.1 = a.pred then
    eqTup (fun k : Fin (arity q p) => Sum.inr (Fin.castSucc k))
      (lft (aargs σ v a ha) ∘ Fin.cast (congrArg (arity q) h))
  else ⊥

noncomputable def cntRhsLeaf (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms)
    (p : Edb q) : (L2 q).Formula (γ ⊕ Fin (arity q p + 1)) :=
  (matchF σ v a ha p ⊓ decF σ (lft v) a ha (Sum.inr (Fin.last _))) ⊔
    (∼(matchF σ v a ha p) ⊓ cntCur p)

noncomputable def notOnPathF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    (L2 q).Formula γ :=
  Formula.iInf fun σ2 : Prog q => Formula.iInf fun j2 : Fin (σ2.1.body.length + 1) =>
    Formula.iAlls (Fin (NN q)) ((atF (sCur (.inl ⟨σ2, j2⟩)) (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q)))).imp
      ∼(factEqF σ2 (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) σ (lft v) a ha))

noncomputable def topF (σ : Prog q) (v : Fin (NN q) → γ) : (L2 q).Formula γ :=
  Formula.iInf fun σ2 : Prog q => Formula.iAlls (Fin (NN q))
    ∼(atF (sCur (.inr (.inl (σ, σ2)))) (Fin.append (lft v) (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q)))))

end Builders

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Inhabited A]
variable {ρ ρ' : MSt q A} {γ : Type} {w : γ → A}

theorem lft_comp {β : Type} {n : ℕ} (v : Fin n → γ) (i : β → A) :
    Sum.elim w i ∘ (lft v : Fin n → γ ⊕ β) = w ∘ v := rfl

theorem R2_frCur (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1)) {δ : Type} {u : δ → A}
    (v : Fin (NN q) → δ) : R2 ρ ρ' (atF (sCur (.inl ⟨σ2, j2⟩)) v) u ↔ FrR ρ σ2 j2 (u ∘ v) :=
  R2_cur _ _
theorem R2_frNxt (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1)) {δ : Type} {u : δ → A}
    (v : Fin (NN q) → δ) : R2 ρ ρ' (atF (sNxt (.inl ⟨σ2, j2⟩)) v) u ↔ FrR ρ' σ2 j2 (u ∘ v) :=
  R2_nxt _ _
theorem R2_ancC (σ1 σ2 : Prog q) {δ : Type} {u : δ → A} (v : Fin (NN q + NN q) → δ) :
    R2 ρ ρ' (atF (sCur (.inr (.inl (σ1, σ2)))) v) u ↔ ρ (.inr (.inl (σ1, σ2))) (u ∘ v) :=
  R2_cur _ _
theorem R2_ancN (σ1 σ2 : Prog q) {δ : Type} {u : δ → A} (v : Fin (NN q + NN q) → δ) :
    R2 ρ ρ' (atF (sNxt (.inr (.inl (σ1, σ2)))) v) u ↔ ρ' (.inr (.inl (σ1, σ2))) (u ∘ v) :=
  R2_nxt _ _
theorem R2_cntC (p : Edb q) {δ : Type} {u : δ → A} (v : Fin (arity q p + 1) → δ) :
    R2 ρ ρ' (atF (sCur (.inr (.inr p))) v) u ↔ ρ (.inr (.inr p)) (u ∘ v) :=
  R2_cur _ _
theorem R2_cntN (p : Edb q) {δ : Type} {u : δ → A} (v : Fin (arity q p + 1) → δ) :
    R2 ρ ρ' (atF (sNxt (.inr (.inr p))) v) u ↔ ρ' (.inr (.inr p)) (u ∘ v) :=
  R2_nxt _ _

theorem R2_sameF (σ2 : Prog q) (z : Fin (NN q) → γ) (σ : Prog q) (v : Fin (NN q) → γ) :
    R2 ρ ρ' (sameF σ2 z σ v) w ↔ σ2 = σ ∧ w ∘ z = w ∘ v := by
  unfold sameF; split_ifs with h <;> simp [h]

theorem R2_frUpdF (rhs : ∀ σ2 : Prog q, Fin (σ2.1.body.length + 1) →
    (L2 q).Formula (γ ⊕ Fin (NN q))) :
    R2 ρ ρ' (frUpdF rhs) w ↔ ∀ σ2 j2 (z : Fin (NN q) → A),
      FrR ρ' σ2 j2 z ↔ R2 ρ ρ' (rhs σ2 j2) (Sum.elim w z) := by
  simp only [frUpdF, R2_iInf, R2_iAlls, R2_iff, R2_frNxt]
  rfl

theorem R2_frRhsPop (σ : Prog q) (v : Fin (NN q) → γ) (σ2 : Prog q)
    (j2 : Fin (σ2.1.body.length + 1)) (z : Fin (NN q) → A) :
    R2 ρ ρ' (frRhsPop σ v σ2 j2) (Sum.elim w z) ↔ FrR ρ σ2 j2 z ∧ ¬(σ2 = σ ∧ z = w ∘ v) := by
  simp only [frRhsPop, R2_inf, R2_not, R2_frCur, R2_sameF, lft_comp]
  rfl

theorem R2_frRhsLeaf (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (σ2 : Prog q)
    (j2 : Fin (σ2.1.body.length + 1)) (z : Fin (NN q) → A) :
    R2 ρ ρ' (frRhsLeaf σ j v σ2 j2) (Sum.elim w z) ↔
      (FrR ρ σ2 j2 z ∧ ¬(σ2 = σ ∧ z = w ∘ v)) ∨ (σ2 = σ ∧ j2.val = j + 1 ∧ z = w ∘ v) := by
  simp only [frRhsLeaf, R2_sup, R2_frRhsPop, R2_ite, R2_eqTup, lft_comp]
  have e : (Sum.elim w z ∘ (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) = w ∘ v) ↔
      z = w ∘ v := Iff.rfl
  by_cases h : σ2 = σ ∧ j2.val = j + 1
  · rw [if_pos h, e]; tauto
  · rw [if_neg h]; simp only [R2_bot]; tauto

theorem R2_frRhsPush (σ : Prog q) (j : ℕ) (v : Fin (NN q) → γ) (σ' : Prog q)
    (y' : Fin (NN q) → γ) (σ2 : Prog q) (j2 : Fin (σ2.1.body.length + 1)) (z : Fin (NN q) → A) :
    R2 ρ ρ' (frRhsPush σ j v σ' y' σ2 j2) (Sum.elim w z) ↔
      (FrR ρ σ2 j2 z ∧ ¬(σ2 = σ ∧ z = w ∘ v)) ∨ (σ2 = σ ∧ j2.val = j + 1 ∧ z = w ∘ v) ∨
        (σ2 = σ' ∧ j2.val = 0 ∧ z = w ∘ y') := by
  simp only [frRhsPush, R2_sup, R2_frRhsLeaf, R2_ite, R2_eqTup, lft_comp, or_assoc]
  have e : (Sum.elim w z ∘ (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q))) = w ∘ y') ↔
      z = w ∘ y' := Iff.rfl
  by_cases h : σ2 = σ' ∧ j2.val = 0
  · rw [if_pos h, e]; tauto
  · rw [if_neg h]; simp only [R2_bot]; tauto

theorem appendAB (i : Fin (NN q + NN q) → A) :
    Fin.append (i ∘ Fin.castAdd (NN q)) (i ∘ Fin.natAdd (NN q)) = i :=
  Fin.append_castAdd_natAdd

theorem R2_ancUpdF (rhs : Prog q → Prog q → (L2 q).Formula (γ ⊕ Fin (NN q + NN q))) :
    R2 ρ ρ' (ancUpdF rhs) w ↔ ∀ σ1 σ2 (z1 z2 : Fin (NN q) → A),
      AncR ρ' σ1 σ2 z1 z2 ↔ R2 ρ ρ' (rhs σ1 σ2) (Sum.elim w (Fin.append z1 z2)) := by
  simp only [ancUpdF, R2_iInf, R2_iAlls, R2_iff, R2_ancN]
  constructor
  · intro h σ1 σ2 z1 z2
    exact h σ1 σ2 (Fin.append z1 z2)
  · intro h σ1 σ2 i
    have := h σ1 σ2 (i ∘ Fin.castAdd (NN q)) (i ∘ Fin.natAdd (NN q))
    rw [appendAB] at this
    unfold AncR at this
    rw [appendAB] at this
    exact this

theorem zA_comp (z1 z2 : Fin (NN q) → A) :
    Sum.elim w (Fin.append z1 z2) ∘ (zA : Fin (NN q) → γ ⊕ Fin (NN q + NN q)) = z1 := by
  funext k; simp only [zA, Function.comp_apply, Sum.elim_inr, Fin.append_left]
theorem zB_comp (z1 z2 : Fin (NN q) → A) :
    Sum.elim w (Fin.append z1 z2) ∘ (zB : Fin (NN q) → γ ⊕ Fin (NN q + NN q)) = z2 := by
  funext k; simp only [zB, Function.comp_apply, Sum.elim_inr, Fin.append_right]

theorem R2_ancCur (σ1 σ2 : Prog q) (z1 z2 : Fin (NN q) → A) :
    R2 ρ ρ' (ancCur σ1 σ2) (Sum.elim w (Fin.append z1 z2)) ↔ AncR ρ σ1 σ2 z1 z2 := by
  simp only [ancCur, R2_ancC]; rfl

theorem R2_onPathF (σ1 : Prog q) (z : Fin (NN q) → γ) :
    R2 ρ ρ' (onPathF σ1 z) w ↔ ∃ j1, FrR ρ σ1 j1 (w ∘ z) := by
  simp only [onPathF, R2_iSup, R2_frCur]

theorem R2_ancRhsPop (σ : Prog q) (v : Fin (NN q) → γ) (σ1 σ2 : Prog q) (z1 z2 : Fin (NN q) → A) :
    R2 ρ ρ' (ancRhsPop σ v σ1 σ2) (Sum.elim w (Fin.append z1 z2)) ↔
      AncR ρ σ1 σ2 z1 z2 ∧ ¬(σ2 = σ ∧ z2 = w ∘ v) := by
  simp only [ancRhsPop, R2_inf, R2_not, R2_ancCur, R2_sameF, zB_comp, lft_comp]

theorem R2_ancRhsPush (σ' : Prog q) (y' : Fin (NN q) → γ) (σ1 σ2 : Prog q)
    (z1 z2 : Fin (NN q) → A) :
    R2 ρ ρ' (ancRhsPush σ' y' σ1 σ2) (Sum.elim w (Fin.append z1 z2)) ↔
      AncR ρ σ1 σ2 z1 z2 ∨ (σ2 = σ' ∧ z2 = w ∘ y' ∧ ∃ j1, FrR ρ σ1 j1 z1) := by
  simp only [ancRhsPush, R2_sup, R2_inf, R2_ancCur, R2_sameF, zB_comp, lft_comp, R2_onPathF,
    zA_comp, and_assoc]

theorem R2_cntUpdF (rhs : ∀ p : Edb q, (L2 q).Formula (γ ⊕ Fin (arity q p + 1))) :
    R2 ρ ρ' (cntUpdF rhs) w ↔ ∀ (p : Edb q) (c : Fin (arity q p) → A) (x : A),
      CntR ρ' p c x ↔ R2 ρ ρ' (rhs p) (Sum.elim w (Fin.snoc c x)) := by
  simp only [cntUpdF, R2_iInf, R2_iAlls, R2_iff, R2_cntN]
  constructor
  · intro h p c x
    exact h p (Fin.snoc c x)
  · intro h p i
    obtain ⟨c, x, rfl⟩ : ∃ c x, i = Fin.snoc c x :=
      ⟨Fin.init i, i (Fin.last _), (Fin.snoc_init_self i).symm⟩
    exact h p c x

theorem R2_cntCur (p : Edb q) (c : Fin (arity q p) → A) (x : A) :
    R2 ρ ρ' (cntCur p) (Sum.elim w (Fin.snoc c x)) ↔ CntR ρ p c x := by
  simp only [cntCur, R2_cntC]; rfl

theorem R2_matchF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) (p : Edb q)
    (c : Fin (arity q p) → A) (x : A) :
    R2 ρ ρ' (matchF σ v a ha p) (Sum.elim w (Fin.snoc c x)) ↔
      (p.1 = (instN σ (w ∘ v) a).pred ∧ List.ofFn c = (instN σ (w ∘ v) a).args) := by
  unfold matchF
  split_ifs with h
  · rw [R2_eqTup, ← ofFn_aargs σ v a ha w]
    have e1 : Sum.elim w (Fin.snoc c x) ∘ (fun k : Fin (arity q p) =>
        (Sum.inr (Fin.castSucc k) : γ ⊕ Fin (arity q p + 1))) = c := by
      funext k; simp
    have e2 : Sum.elim w (Fin.snoc c x) ∘ ((lft (aargs σ v a ha) : Fin (arity q a.pred) →
        γ ⊕ Fin (arity q p + 1)) ∘ Fin.cast (congrArg (arity q) h)) =
        (w ∘ aargs σ v a ha) ∘ Fin.cast (congrArg (arity q) h) := rfl
    rw [e1, e2]
    have e3 : List.ofFn (w ∘ aargs σ v a ha) =
        List.ofFn ((w ∘ aargs σ v a ha) ∘ Fin.cast (congrArg (arity q) h)) := by
      rw [List.ofFn_congr (congrArg (arity q) h).symm]; rfl
    rw [e3, List.ofFn_inj]
    exact ⟨fun he => ⟨h, he⟩, fun he => he.2⟩
  · simp only [R2_bot, false_iff, not_and]
    intro h'; exact absurd h' h

theorem R2_cntRhsLeaf (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms)
    (p : Edb q) (c : Fin (arity q p) → A) (x : A) :
    R2 ρ ρ' (cntRhsLeaf σ v a ha p) (Sum.elim w (Fin.snoc c x)) ↔
      ((p.1 = (instN σ (w ∘ v) a).pred ∧ List.ofFn c = (instN σ (w ∘ v) a).args) ∧
          Dec (LeRel q) (IsPos q) (CntF ρ (instN σ (w ∘ v) a)) x) ∨
        (¬(p.1 = (instN σ (w ∘ v) a).pred ∧ List.ofFn c = (instN σ (w ∘ v) a).args) ∧
          CntR ρ p c x) := by
  simp only [cntRhsLeaf, R2_sup, R2_inf, R2_not, R2_matchF, R2_decF, R2_cntCur, lft_comp,
    Sum.elim_inr, Fin.snoc_last]

theorem R2_notOnPathF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    R2 ρ ρ' (notOnPathF σ v a ha) w ↔
      ∀ σ2 j2 z, FrR ρ σ2 j2 z → factN σ2 z ≠ instN σ (w ∘ v) a := by
  simp only [notOnPathF, R2_iInf, R2_iAlls, R2_imp, R2_not, R2_frCur, R2_factEqF, lft_comp]
  rfl

theorem R2_topF (σ : Prog q) (v : Fin (NN q) → γ) :
    R2 ρ ρ' (topF σ v) w ↔ ∀ σ2 y2, ¬ AncR ρ σ σ2 (w ∘ v) y2 := by
  simp only [topF, R2_iInf, R2_iAlls, R2_not, R2_ancC]
  have e : ∀ y2 : Fin (NN q) → A, (Sum.elim w y2 ∘ Fin.append (lft v)
      (fun k : Fin (NN q) => (Sum.inr k : γ ⊕ Fin (NN q)))) = Fin.append (w ∘ v) y2 := by
    intro y2; funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [Function.comp_apply, Fin.append_left, Fin.append_right, lft, Sum.elim_inl,
        Sum.elim_inr]
  refine ⟨fun h σ2 y2 => ?_, fun h σ2 y2 => ?_⟩
  · have := h σ2 y2
    exact fun h' => this (by unfold AncR at h'; exact (iff_of_eq (congrArg
      (ρ (.inr (.inl (σ, σ2)))) (e y2))).mpr h')
  · have := h σ2 y2
    exact fun h' => this (by unfold AncR; exact (iff_of_eq (congrArg
      (ρ (.inr (.inl (σ, σ2)))) (e y2))).mp h')

end Mem
