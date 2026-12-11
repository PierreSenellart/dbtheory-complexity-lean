import Proof.Factor

namespace FCD

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Defs

variable {A : Type} [Spec.L.Structure A]

/-- `q` begins a head argument of the rule whose head begins at `r`. -/
def HArg (r q : A) : Prop := InRule r q ∧ TS q ∧ KindIs .harg q

/-- `p` begins a relation atom of the body of the rule whose head begins at `r`. -/
def BodyRel (r p : A) : Prop := InRule r p ∧ TS p ∧ KindIs .rsym p

/-- `p` begins a pattern equation of the body of the rule whose head begins at `r`. -/
def BodyEq (r p : A) : Prop := InRule r p ∧ TS p ∧ KindIs .eqv p

/-- `q` begins an item of the atom beginning at `p`. -/
def ItemOf (p q : A) : Prop := InAtom p q ∧ TS q

/-- `q` begins an occurrence of a variable in the rule whose head begins at `r`. -/
def VarOcc (r q : A) : Prop :=
  InRule r q ∧ TS q ∧ (KindIs .harg q ∨ KindIs .eqv q ∨ KindIs .pvar q ∨ KindIs .rarg q)

end Defs

section Forms

variable {n : ℕ} {α : Type}

noncomputable def fHArg (r q : α) : (LX n).Formula α :=
  fo%[r, q] fInRule⟨r, q⟩ ∧ fTS⟨q⟩ ∧ (fKind .harg)⟨q⟩
noncomputable def fBodyRel (r p : α) : (LX n).Formula α :=
  fo%[r, p] fInRule⟨r, p⟩ ∧ fTS⟨p⟩ ∧ (fKind .rsym)⟨p⟩
noncomputable def fBodyEq (r p : α) : (LX n).Formula α :=
  fo%[r, p] fInRule⟨r, p⟩ ∧ fTS⟨p⟩ ∧ (fKind .eqv)⟨p⟩
noncomputable def fItemOf (p q : α) : (LX n).Formula α :=
  fo%[p, q] fInAtom⟨p, q⟩ ∧ fTS⟨q⟩
noncomputable def fVarOcc (r q : α) : (LX n).Formula α :=
  fo%[r, q] fInRule⟨r, q⟩ ∧ fTS⟨q⟩ ∧ ((fKind .harg)⟨q⟩ ∨ (fKind .eqv)⟨q⟩ ∨ (fKind .pvar)⟨q⟩ ∨
    (fKind .rarg)⟨q⟩)

variable {A : Type} [Spec.L.Structure A] [LinearOrder A] (ρs : Fin n → blk.Assignment A)
  (v : α → A)

@[simp, fo_rw] theorem realize_fHArg (r q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fHArg r q) v ↔ HArg (v r) (v q) := by
  unfold fHArg; fo_simp; rfl
@[simp, fo_rw] theorem realize_fBodyRel (r q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fBodyRel r q) v ↔ BodyRel (v r) (v q) := by
  unfold fBodyRel; fo_simp; rfl
@[simp, fo_rw] theorem realize_fBodyEq (r q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fBodyEq r q) v ↔ BodyEq (v r) (v q) := by
  unfold fBodyEq; fo_simp; rfl
@[simp, fo_rw] theorem realize_fItemOf (r q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fItemOf r q) v ↔ ItemOf (v r) (v q) := by
  unfold fItemOf; fo_simp; rfl
@[simp, fo_rw] theorem realize_fVarOcc (r q : α) :
    @Formula.Realize (LX n) A (strX ρs) α (fVarOcc r q) v ↔ VarOcc (v r) (v q) := by
  unfold fVarOcc; fo_simp; rfl

end Forms

section View

variable {A : Type} [Spec.L.Structure A] {j : Instance} (e : A ≃[L] Fin (wordPres (ser j)).card)

theorem kind_key_harg (q : A) (h : (tk e q).kind = some .harg) : ∃ r i, kk e q = [3, r, 1, i] :=
  valid_kind_key (valid_kk e q) (fun K k => K = some .harg → ∃ r i, k = [3, r, 1, i])
    (by simp) (by simp) (by simp) (by simp) (by simp) (fun r i _ => ⟨r, i, rfl⟩) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) h

theorem kind_key_atom (q : A) (h : (tk e q).kind = some .eqv ∨ (tk e q).kind = some .rsym) :
    ∃ r a, kk e q = [3, r, 2, a, 0] :=
  valid_kind_key (valid_kk e q)
    (fun K k => K = some .eqv ∨ K = some .rsym → ∃ r a, k = [3, r, 2, a, 0])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (fun r a _ => ⟨r, a, rfl⟩)
    (fun r a _ => ⟨r, a, rfl⟩) (by simp) (by simp) (by simp) (by simp) h

theorem kind_key_item (q : A)
    (h : (tk e q).kind = some .pterm ∨ (tk e q).kind = some .pvar ∨ (tk e q).kind = some .rarg) :
    ∃ r a i, kk e q = [3, r, 2, a, 1, i] :=
  valid_kind_key (valid_kk e q)
    (fun K k => K = some .pterm ∨ K = some .pvar ∨ K = some .rarg → ∃ r a i, k = [3, r, 2, a, 1, i])
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun r a i _ => ⟨r, a, i, rfl⟩) (fun r a i _ => ⟨r, a, i, rfl⟩) (fun r a i _ => ⟨r, a, i, rfl⟩)
    (by simp) h

theorem hArg_iff (r q : A) : HArg r q ↔ ∃ ri ρ i x, j.program.rules[ri]? = some ρ ∧
    ρ.headArgs[i]? = some x ∧ kk e r = [3, ri, 0] ∧ dg e r = 0 ∧ kk e q = [3, ri, 1, i] ∧
    dg e q = 0 ∧ tk e q = .num .harg x := by
  unfold HArg
  rw [inRule_iff e, ts_iff e, kindIs_iff e]
  constructor
  · rintro ⟨⟨ri, hr, hr0, rest, hq⟩, hq0, hk⟩
    obtain ⟨r', i, hq'⟩ := kind_key_harg e q hk
    rw [hq'] at hq
    simp only [List.cons.injEq] at hq
    obtain ⟨-, rfl, rfl⟩ := hq
    have hv := valid_kk e q
    rw [hq', valid_k3r1i] at hv
    obtain ⟨ρ, x, hρ, hx, ht⟩ := hv
    exact ⟨r', ρ, i, x, hρ, hx, hr, hr0, hq', hq0, ht⟩
  · rintro ⟨ri, ρ, i, x, hρ, hx, hr, hr0, hq, hq0, ht⟩
    exact ⟨⟨ri, hr, hr0, [1, i], hq⟩, hq0, by rw [ht]; rfl⟩

theorem itemOf_iff (p q : A) : ItemOf p q ↔ ∃ ri a i ρ φ t, j.program.rules[ri]? = some ρ ∧
    ρ.body[a]? = some φ ∧ (atomIt φ)[i]? = some t ∧ kk e p = [3, ri, 2, a, 0] ∧ dg e p = 0 ∧
    kk e q = [3, ri, 2, a, 1, i] ∧ dg e q = 0 ∧ tk e q = t ∧ tk e p = atomHd φ := by
  unfold ItemOf
  rw [inAtom_iff e, ts_iff e]
  constructor
  · rintro ⟨⟨ri, a, hp, hp0, i, hq⟩, hq0⟩
    have hv := valid_kk e q
    rw [hq, valid_k3r2a1i] at hv
    obtain ⟨ρ, φ, hρ, hφ, hit⟩ := hv
    have hv' := valid_kk e p
    rw [hp, valid_k3r2a0] at hv'
    obtain ⟨ρ', φ', hρ', hφ', hd⟩ := hv'
    rw [hρ] at hρ'; cases hρ'
    rw [hφ] at hφ'; cases hφ'
    exact ⟨ri, a, i, ρ, φ, _, hρ, hφ, hit, hp, hp0, hq, hq0, rfl, hd⟩
  · rintro ⟨ri, a, i, ρ, φ, t, hρ, hφ, hit, hp, hp0, hq, hq0, -, -⟩
    exact ⟨⟨ri, a, hp, hp0, i, hq⟩, hq0⟩

theorem bodyAtom_iff (r p : A) (K : Kind) (hK : K = .eqv ∨ K = .rsym) :
    (InRule r p ∧ TS p ∧ KindIs K p) ↔ ∃ ri a ρ φ, j.program.rules[ri]? = some ρ ∧
      ρ.body[a]? = some φ ∧ kk e r = [3, ri, 0] ∧ dg e r = 0 ∧ kk e p = [3, ri, 2, a, 0] ∧
      dg e p = 0 ∧ tk e p = atomHd φ ∧ (atomHd φ).kind = some K := by
  rw [inRule_iff e, ts_iff e, kindIs_iff e]
  constructor
  · rintro ⟨⟨ri, hr, hr0, rest, hq⟩, hp0, hk⟩
    obtain ⟨r', a, hp'⟩ := kind_key_atom e p (by rcases hK with rfl | rfl <;> simp [hk])
    rw [hp'] at hq
    simp only [List.cons.injEq] at hq
    obtain ⟨-, rfl, rfl⟩ := hq
    have hv := valid_kk e p
    rw [hp', valid_k3r2a0] at hv
    obtain ⟨ρ, φ, hρ, hφ, ht⟩ := hv
    exact ⟨r', a, ρ, φ, hρ, hφ, hr, hr0, hp', hp0, ht, ht ▸ hk⟩
  · rintro ⟨ri, a, ρ, φ, hρ, hφ, hr, hr0, hp, hp0, ht, hk⟩
    exact ⟨⟨ri, hr, hr0, [2, a, 0], hp⟩, hp0, by rw [ht]; exact hk⟩

end View

end FCD
