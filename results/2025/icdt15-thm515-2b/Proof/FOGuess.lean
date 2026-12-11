import Proof.FOBase

/-!
# The constraints on the guessed relations, and the formulas reading them
-/

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

section Rel

variable {b : ℕ} {w : List Sym} (ρ : (blk b).Assignment (Fin (wordPres w).card))

/-- `Z`, on positions. -/
def Zn (p : ℕ) : Prop := ∃ hp : p < w.length, ρ (Sum.inl 1) ![(⟨p, hp⟩ : Fin (wordPres w).card)]

/-- `V`, on positions. -/
def Vn (p q : ℕ) : Prop := ∃ (hp : p < w.length) (hq : q < w.length),
  ρ (Sum.inl 0) ![(⟨p, hp⟩ : Fin (wordPres w).card), ⟨q, hq⟩]

/-- `I`, on positions. -/
def In (p q : ℕ) : Prop := ∃ (hp : p < w.length) (hq : q < w.length),
  ρ (Sum.inl 2) ![(⟨p, hp⟩ : Fin (wordPres w).card), ⟨q, hq⟩]

/-- `H m`, on positions. -/
def Hn (m : Fin (b + 1)) (us : Fin m → ℕ) (l y : ℕ) : Prop :=
  ∃ hb : ∀ j, (Fin.addCases (motive := fun _ => ℕ) us ![l, y] j) < w.length,
    ρ (Sum.inr m) fun j => (⟨Fin.addCases (motive := fun _ => ℕ) us ![l, y] j, hb j⟩ :
      Fin (wordPres w).card)

/-- The guessed relations `V` and `I` are the intended ones. -/
def Good : Prop :=
  (∀ p < w.length, ∀ q < w.length, Vn ρ p q ↔ valFrom w p = valFrom w q) ∧
  (∀ u < w.length, ∀ u' < w.length, In ρ u u' ↔ ixRun w u = ixRun w u')

end Rel

section Realize

variable {b : ℕ} {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)} {α : Type}
  {v : α → WS b w ρ}

theorem WS.eta (x : WS b w ρ) : (⟨x.pos, x.pos_lt⟩ : Fin (wordPres w).card) = x := rfl

theorem realize_zA' (x : α) : (zA (b := b) x).Realize v ↔ Zn ρ (v x).pos := by
  rw [realize_zA]
  exact ⟨fun h => ⟨(v x).pos_lt, h⟩, fun ⟨_, h⟩ => h⟩

theorem realize_vA' (x y : α) : (vA (b := b) x y).Realize v ↔ Vn ρ (v x).pos (v y).pos := by
  rw [realize_vA]
  exact ⟨fun h => ⟨(v x).pos_lt, (v y).pos_lt, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem realize_iA' (x y : α) : (iA (b := b) x y).Realize v ↔ In ρ (v x).pos (v y).pos := by
  rw [realize_iA]
  exact ⟨fun h => ⟨(v x).pos_lt, (v y).pos_lt, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem addCases_pos (m : ℕ) (us : Fin m → α) (l y : α) (j : Fin (m + 2)) :
    (v (Fin.addCases us ![l, y] j)).pos =
      Fin.addCases (motive := fun _ => ℕ) (fun i => (v (us i)).pos) ![(v l).pos, (v y).pos] j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.addCases_left]
  · simp only [Fin.addCases_right]
    fin_cases i <;> rfl

theorem realize_hA' (m : Fin (b + 1)) (us : Fin m → α) (l y : α) :
    (hA (b := b) m us l y).Realize v ↔ Hn ρ m (fun i => (v (us i)).pos) (v l).pos (v y).pos := by
  rw [realize_hA]
  have hb : ∀ j, (Fin.addCases (motive := fun _ => ℕ) (fun i => (v (us i)).pos)
      ![(v l).pos, (v y).pos] j) < w.length := fun j => by
    rw [← addCases_pos]
    exact WS.pos_lt _
  have e : (fun j => v (Fin.addCases us ![l, y] j)) = fun j =>
      (⟨Fin.addCases (motive := fun _ => ℕ) (fun i => (v (us i)).pos) ![(v l).pos, (v y).pos] j,
        hb j⟩ : Fin (wordPres w).card) := by
    funext j
    exact Fin.ext (addCases_pos m us l y j)
  constructor
  · intro h
    exact ⟨hb, e ▸ h⟩
  · rintro ⟨_, h⟩
    exact e ▸ h

end Realize

section Formulas

variable {b : ℕ} {α : Type}

/-- `x` is the last position. -/
noncomputable def lastA (x : α) : (KL b).Formula α := fo%[x] ∀ z, ¬ ltA⟨x, z⟩

/-- `y` is the position after `x`. -/
noncomputable def succA (x y : α) : (KL b).Formula α :=
  fo%[x, y] ltA⟨x, y⟩ ∧ ∀ z, ¬ (ltA⟨x, z⟩ ∧ ltA⟨z, y⟩)

/-- `Z` holds at the position after `x`. -/
noncomputable def zNextA (x : α) : (KL b).Formula α := fo%[x] ∃ y, succA⟨x, y⟩ ∧ zA⟨y⟩

/-- The constraint on `Z`. -/
noncomputable def constrZ : (KL b).Sentence :=
  fo% ∀ p, zA⟨p⟩ ↔ (¬ digA⟨p⟩ ∨ ((letA .zero)⟨p⟩ ∧ (lastA⟨p⟩ ∨ zNextA⟨p⟩)))

/-- The condition beyond the current digits. -/
noncomputable def nxA (p q : α) : (KL b).Formula α :=
  fo%[p, q] (lastA⟨p⟩ ∧ lastA⟨q⟩) ∨ (lastA⟨p⟩ ∧ zNextA⟨q⟩) ∨ (lastA⟨q⟩ ∧ zNextA⟨p⟩) ∨
    ∃ p' q', succA⟨p, p'⟩ ∧ succA⟨q, q'⟩ ∧ vA⟨p', q'⟩

/-- The constraint on `V`. -/
noncomputable def constrV : (KL b).Sentence :=
  fo% ∀ p q, vA⟨p, q⟩ ↔ ((¬ digA⟨p⟩ ∧ ¬ digA⟨q⟩) ∨ (digA⟨p⟩ ∧ ¬ digA⟨q⟩ ∧ zA⟨p⟩) ∨
    (¬ digA⟨p⟩ ∧ digA⟨q⟩ ∧ zA⟨q⟩) ∨
    (digA⟨p⟩ ∧ digA⟨q⟩ ∧ ((letA .one)⟨p⟩ ↔ (letA .one)⟨q⟩) ∧ nxA⟨p, q⟩))

/-- The constraint on `I`. -/
noncomputable def constrI : (KL b).Sentence :=
  fo% ∀ u u', iA⟨u, u'⟩ ↔ (((¬ ∃ x, prevNumA⟨x, u⟩) ∧ (¬ ∃ x', prevNumA⟨x', u'⟩)) ∨
    ∃ x x', prevNumA⟨x, u⟩ ∧ prevNumA⟨x', u'⟩ ∧ iA⟨x, x'⟩)

/-- Equal values. -/
noncomputable def vEqA (x y : α) : (KL b).Formula α :=
  fo%[x, y] ∃ s s', rsA⟨x, s⟩ ∧ rsA⟨y, s'⟩ ∧ vA⟨s, s'⟩

end Formulas

section RealizeF

variable {b : ℕ} {w : List Sym} {ρ : (blk b).Assignment (Fin (wordPres w).card)} {α : Type}
  {v : α → WS b w ρ}

@[simp] theorem realize_lastA (x : α) :
    (lastA (b := b) x).Realize v ↔ (v x).pos + 1 = w.length := by
  simp only [lastA, Formula.realize_iAlls, forall_fin1, Formula.realize_not, realize_ltA,
    Sum.elim_inl, Sum.elim_inr, not_lt]
  rw [ws_forall (P := fun r => r ≤ (v x).pos)]
  have := (v x).pos_lt
  constructor
  · intro h
    by_contra hne
    have := h ((v x).pos + 1) (by omega)
    omega
  · intro h r hr
    omega

@[simp] theorem realize_succA (x y : α) :
    (succA (b := b) x y).Realize v ↔ (v y).pos = (v x).pos + 1 := by
  simp only [succA, Formula.realize_inf, realize_ltA, Formula.realize_iAlls, forall_fin1,
    Formula.realize_not, Sum.elim_inl, Sum.elim_inr, not_and, not_lt]
  rw [ws_forall (P := fun r => (v x).pos < r → (v y).pos ≤ r)]
  have := (v y).pos_lt
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have := h2 ((v x).pos + 1) (by omega) (by omega)
    omega
  · intro h
    exact ⟨by omega, fun r _ hr => by omega⟩

@[simp] theorem realize_zNextA (x : α) :
    (zNextA (b := b) x).Realize v ↔ (v x).pos + 1 < w.length ∧ Zn ρ ((v x).pos + 1) := by
  simp only [zNextA, Formula.realize_iExs, exists_fin1, Formula.realize_inf, realize_succA,
    realize_zA', Sum.elim_inl, Sum.elim_inr]
  rw [ws_exists (P := fun r => r = (v x).pos + 1 ∧ Zn ρ r)]
  constructor
  · rintro ⟨r, hr, rfl, h⟩
    exact ⟨hr, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, rfl, h2⟩

theorem realize_constrZ : (Sentence.Realize (WS b w ρ) (constrZ (b := b))) ↔ ZOK w (Zn ρ) := by
  simp only [Sentence.Realize, constrZ, Formula.realize_iAlls, forall_fin1, Formula.realize_iff,
    realize_zA', Formula.realize_sup, Formula.realize_not, realize_digA, Formula.realize_inf,
    realize_letA, realize_lastA, realize_zNextA, Sum.elim_inr, Bool.not_eq_true]
  rw [ws_forall (P := fun p => Zn ρ p ↔ (digAt w p = false ∨ w[p]? = some Sym.zero ∧
    (p + 1 = w.length ∨ p + 1 < w.length ∧ Zn ρ (p + 1))))]
  rfl

theorem realize_constrV :
    (Sentence.Realize (WS b w ρ) (constrV (b := b))) ↔ VOK w (Zn ρ) (Vn ρ) := by
  simp only [Sentence.Realize, constrV, nxA, Formula.realize_iAlls, forall_fin1,
    Formula.realize_iff, realize_vA', Formula.realize_sup, Formula.realize_not, realize_digA,
    Formula.realize_inf, realize_letA, realize_lastA, realize_zNextA, realize_zA',
    Formula.realize_iExs, exists_fin2, forall_fin2, realize_succA, Sum.elim_inr, Sum.elim_inl,
    Bool.not_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold VOK NX
  simp only [ws_exists_succ2 (b := b) (ρ := ρ) _ _ (Vn ρ)]
  rw [← ws_forall2]

theorem ws_exists_prev (u : ℕ) :
    (∃ a : WS b w ρ, PrevNum w a.pos u) ↔ ∃ x, PrevNum w x u :=
  ⟨fun ⟨a, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ =>
    ⟨show Fin (wordPres w).card from ⟨x, prevNum_lt w h⟩, h⟩⟩

theorem ws_exists_prev2 (u u' : ℕ) :
    (∃ a c : WS b w ρ, PrevNum w a.pos u ∧ PrevNum w c.pos u' ∧ In ρ a.pos c.pos) ↔
      ∃ x x', PrevNum w x u ∧ PrevNum w x' u' ∧ In ρ x x' :=
  ⟨fun ⟨a, c, h⟩ => ⟨_, _, h⟩, fun ⟨x, x', h1, h2, h3⟩ =>
    ⟨show Fin (wordPres w).card from ⟨x, prevNum_lt w h1⟩,
      show Fin (wordPres w).card from ⟨x', prevNum_lt w h2⟩, h1, h2, h3⟩⟩

theorem realize_constrI :
    (Sentence.Realize (WS b w ρ) (constrI (b := b))) ↔ IOK w (In ρ) := by
  simp only [Sentence.Realize, constrI, Formula.realize_iAlls, forall_fin2, Formula.realize_iff,
    realize_iA', Formula.realize_sup, Formula.realize_not, Formula.realize_inf,
    Formula.realize_iExs, exists_fin1, exists_fin2, realize_prevNumA, Sum.elim_inr, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [ws_exists_prev, ws_exists_prev2]
  unfold IOK
  rw [← ws_forall2]

theorem good_of_constr (hZ : ZOK w (Zn ρ)) (hV : VOK w (Zn ρ) (Vn ρ)) (hI : IOK w (In ρ)) :
    Good ρ :=
  ⟨vOK_unique w hZ hV, iOK_unique w hI⟩

theorem realize_vEqA (hg : Good ρ) (x y : α) :
    (vEqA (b := b) x y).Realize v ↔ VEq w (v x).pos (v y).pos := by
  simp only [vEqA, Formula.realize_iExs, exists_fin2, Formula.realize_inf, realize_rsA,
    realize_vA', Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, rs_iff]
  unfold VEq runVal
  constructor
  · rintro ⟨a, c, ha, hc, h⟩
    rw [← ha, ← hc]
    exact (hg.1 _ a.pos_lt _ c.pos_lt).mp h
  · intro h
    have h1 := (runStart_le w (v x).pos).trans_lt (v x).pos_lt
    have h2 := (runStart_le w (v y).pos).trans_lt (v y).pos_lt
    exact ⟨show Fin (wordPres w).card from ⟨_, h1⟩, show Fin (wordPres w).card from ⟨_, h2⟩, rfl,
      rfl, (hg.1 _ h1 _ h2).mpr h⟩

theorem realize_iA_good (hg : Good ρ) (x y : α) :
    (iA (b := b) x y).Realize v ↔ IEq w (v x).pos (v y).pos := by
  rw [realize_iA', hg.2 _ (v x).pos_lt _ (v y).pos_lt]
  rfl

end RealizeF

end Spec
