import Mathlib
import Problem
import Proof.CQ.Comb
import Proof.CQ.Hom

/-!
# The queries `β_s` and `β_b` of Section 10, as concrete `Problem.CQ`s

Relation symbols: `V = 0`, `R = 1`, `X_i = i + 2` (unary).
Variables: `0, 1` for `η₁`; alien `j` is `pair j 0 + 2`; the `l`-th variable of the monomial
watched by alien `j` is `pair j (l+1) + 2`.
-/

open Problem Finset Function

namespace CQRed

def alienVar (j : ℕ) : ℕ := Nat.pair j 0 + 2
def posVar (j l : ℕ) : ℕ := Nat.pair j (l + 1) + 2

def atomV (s t : Term) : Atom := ⟨0, [s, t]⟩
def atomR (s t : Term) : Atom := ⟨1, [s, t]⟩
def atomX (i : ℕ) (t : Term) : Atom := ⟨i + 2, [t]⟩

/-- `x_j ↠ rep(M)`, without the planet condition: `X_{M_l}(y_{j,l}) ∧ V(x_j, y_{j,l})`. -/
def posAtoms (j : ℕ) (M : List ℕ) : List Atom :=
  (List.range M.length).flatMap fun l =>
    [atomX (M.getD l 0) (.var (posVar j l)), atomV (.var (alienVar j)) (.var (posVar j l))]

/-- The clique constraints `R(x_j, x_j')` for `j' ≠ j`. -/
def cliqueAtoms (k j : ℕ) : List Atom :=
  ((List.range k).filter (fun j' => j' ≠ j)).map fun j' =>
    atomR (.var (alienVar j)) (.var (alienVar j'))

def alienAtoms (k j : ℕ) (M : List ℕ) : List Atom :=
  [atomR .venus (.var (alienVar j)), atomR (.var (alienVar j)) .venus] ++ cliqueAtoms k j ++
    posAtoms j M

/-- `cq(rep(P))`. -/
def cqAtoms (P : List (List ℕ)) : List Atom :=
  (List.range P.length).flatMap fun j => alienAtoms P.length j (P.getD j [])

/-- `Good`: `V(♀,♀) ∧ R(♀,♀) ∧ ⋀ X_i(♀)`. -/
def goodAtoms (Ps Pb : List (List ℕ)) : List Atom :=
  [atomV .venus .venus, atomR .venus .venus] ++ (Ps ++ Pb).flatten.map fun i => atomX i .venus

/-- `Planet(♂)`. -/
def marsAtoms : List Atom := [atomR .venus .mars, atomR .mars .venus]

/-- `η₁ = V(♀, w) ∧ R(v, v)`. -/
def etaAtoms : List Atom := [atomV .venus (.var 0), atomR (.var 1) (.var 1)]

/-- `β_s = Good ∧ Planet(♂) ∧ cq(rep(P_s))`. -/
def phiS (Ps Pb : List (List ℕ)) : CQ := goodAtoms Ps Pb ++ marsAtoms ++ cqAtoms Ps

/-- `β_b = η₁ ∧ cq(rep(P_b))`. -/
def phiB (Pb : List (List ℕ)) : CQ := etaAtoms ++ cqAtoms Pb

def mkInstance (Ps Pb : List (List ℕ)) : Instance := ⟨phiS Ps Pb, phiB Pb⟩

/-! ### Variables -/

/-- Index type of the variables of `cq(rep(P))`. -/
abbrev Idx (P : List (List ℕ)) : Type := Fin P.length ⊕ (Σ j : Fin P.length, Fin P[j].length)

def eIdx (P : List (List ℕ)) : Idx P → ℕ
  | .inl j => alienVar j
  | .inr ⟨j, l⟩ => posVar j l

theorem eIdx_injective (P : List (List ℕ)) : Injective (eIdx P) := by
  rintro (j | ⟨j, l⟩) (j' | ⟨j', l'⟩) h <;>
    simp only [eIdx, alienVar, posVar, add_left_inj, Nat.pair_eq_pair] at h
  · rw [Fin.ext h.1]
  · omega
  · omega
  · obtain ⟨h1, h2⟩ := h
    have hj : j = j' := Fin.ext h1
    subst hj
    have hl : l = l' := Fin.ext (by omega)
    subst hl
    rfl

theorem eIdx_ge (P : List (List ℕ)) (i : Idx P) : 2 ≤ eIdx P i := by
  rcases i with j | ⟨j, l⟩ <;> simp [eIdx, alienVar, posVar]

theorem mem_args_atomR {s t : Term} {x : ℕ} :
    Term.var x ∈ (atomR s t).args ↔ Term.var x = s ∨ Term.var x = t := by simp [atomR]

theorem mem_args_atomV {s t : Term} {x : ℕ} :
    Term.var x ∈ (atomV s t).args ↔ Term.var x = s ∨ Term.var x = t := by simp [atomV]

theorem mem_args_atomX {i : ℕ} {t : Term} {x : ℕ} :
    Term.var x ∈ (atomX i t).args ↔ Term.var x = t := by simp [atomX]

theorem vars_cqAtoms (P : List (List ℕ)) (x : ℕ) :
    x ∈ CQ.vars (cqAtoms P) ↔ ∃ i, eIdx P i = x := by
  rw [mem_vars]
  constructor
  · rintro ⟨a, ha, hx⟩
    simp only [cqAtoms, List.mem_flatMap, List.mem_range] at ha
    obtain ⟨j, hj, ha⟩ := ha
    simp only [alienAtoms, cliqueAtoms, posAtoms, List.mem_append, List.mem_cons,
      List.mem_map, List.mem_filter, List.mem_range, List.mem_flatMap, List.not_mem_nil,
      or_false] at ha
    rcases ha with ((rfl | rfl) | ⟨j', ⟨hj', -⟩, rfl⟩) | ⟨l, hl, (rfl | rfl)⟩
    · simp only [mem_args_atomR, Term.var.injEq, reduceCtorEq, false_or] at hx
      exact ⟨.inl ⟨j, hj⟩, hx.symm⟩
    · simp only [mem_args_atomR, Term.var.injEq, reduceCtorEq, or_false] at hx
      exact ⟨.inl ⟨j, hj⟩, hx.symm⟩
    · simp only [mem_args_atomR, Term.var.injEq] at hx
      rcases hx with hx | hx
      · exact ⟨.inl ⟨j, hj⟩, hx.symm⟩
      · exact ⟨.inl ⟨j', hj'⟩, hx.symm⟩
    · simp only [mem_args_atomX, Term.var.injEq] at hx
      have hl' : l < P[j].length := by rw [List.getD_eq_getElem _ _ hj] at hl; exact hl
      exact ⟨.inr ⟨⟨j, hj⟩, ⟨l, hl'⟩⟩, hx.symm⟩
    · simp only [mem_args_atomV, Term.var.injEq] at hx
      rcases hx with hx | hx
      · exact ⟨.inl ⟨j, hj⟩, hx.symm⟩
      · have hl' : l < P[j].length := by rw [List.getD_eq_getElem _ _ hj] at hl; exact hl
        exact ⟨.inr ⟨⟨j, hj⟩, ⟨l, hl'⟩⟩, hx.symm⟩
  · rintro ⟨i, rfl⟩
    rcases i with ⟨j, hj⟩ | ⟨⟨j, hj⟩, ⟨l, hl⟩⟩
    · refine ⟨atomR .venus (.var (alienVar j)), ?_, by simp [atomR, eIdx]⟩
      simp only [cqAtoms, List.mem_flatMap, List.mem_range]
      exact ⟨j, hj, by simp [alienAtoms]⟩
    · refine ⟨atomX ((P.getD j []).getD l 0) (.var (posVar j l)), ?_, by simp [atomX, eIdx]⟩
      simp only [cqAtoms, List.mem_flatMap, List.mem_range]
      refine ⟨j, hj, ?_⟩
      simp only [alienAtoms, posAtoms, List.mem_append, List.mem_flatMap, List.mem_range]
      right
      refine ⟨l, by rw [List.getD_eq_getElem _ _ hj]; exact hl, by simp⟩

/-! ### Satisfaction -/

section Sat

variable {V : Type} (D : Structure V)

/-- `V(a, b)` holds in `D`. -/
def Vr (a b : V) : Prop := ((0 : ℕ), [a, b]) ∈ D.facts
/-- `R(a, b)` holds in `D`. -/
def Rr (a b : V) : Prop := ((1 : ℕ), [a, b]) ∈ D.facts
/-- `X_i(a)` holds in `D`. -/
def Xr (i : ℕ) (a : V) : Prop := (i + 2, [a]) ∈ D.facts

instance [DecidableEq V] : DecidableRel (Vr D) := fun _ _ => by unfold Vr; infer_instance
instance [DecidableEq V] : DecidableRel (Rr D) := fun _ _ => by unfold Rr; infer_instance
instance [DecidableEq V] (i : ℕ) : DecidablePred (Xr D i) := fun _ => by unfold Xr; infer_instance

@[simp] theorem fact_atomV (g : ℕ → V) (s t : Term) :
    ((atomV s t).rel, (atomV s t).args.map (Term.eval D g)) ∈ D.facts ↔
      Vr D (Term.eval D g s) (Term.eval D g t) := Iff.rfl
@[simp] theorem fact_atomR (g : ℕ → V) (s t : Term) :
    ((atomR s t).rel, (atomR s t).args.map (Term.eval D g)) ∈ D.facts ↔
      Rr D (Term.eval D g s) (Term.eval D g t) := Iff.rfl
@[simp] theorem fact_atomX (g : ℕ → V) (i : ℕ) (t : Term) :
    ((atomX i t).rel, (atomX i t).args.map (Term.eval D g)) ∈ D.facts ↔
      Xr D i (Term.eval D g t) := Iff.rfl

/-- The conditions expressed by `cq(rep(P))` on an assignment `τ` of its variables. -/
def CondCQ (P : List (List ℕ)) (τ : Idx P → V) : Prop :=
  (∀ j, Rr D D.venusVal (τ (.inl j)) ∧ Rr D (τ (.inl j)) D.venusVal) ∧
  (∀ j j', j ≠ j' → Rr D (τ (.inl j)) (τ (.inl j'))) ∧
  (∀ (j : Fin P.length) (l : Fin P[j].length),
    Xr D P[j][l] (τ (.inr ⟨j, l⟩)) ∧ Vr D (τ (.inl j)) (τ (.inr ⟨j, l⟩)))

theorem sat_cqAtoms (P : List (List ℕ)) (g : ℕ → V) :
    Satisfies D g (cqAtoms P) ↔ CondCQ D P (fun i => g (eIdx P i)) := by
  simp only [cqAtoms, sat_flatMap, List.mem_range, alienAtoms, sat_append, sat_cons, sat_nil,
    fact_atomR, cliqueAtoms, sat_map, List.mem_filter, decide_eq_true_eq, posAtoms, fact_atomX,
    fact_atomV, and_true, Term.eval, CondCQ, eIdx]
  constructor
  · intro h
    refine ⟨fun j => ⟨(h j j.isLt).1.1.1, (h j j.isLt).1.1.2⟩,
      fun j j' hne => (h j j.isLt).1.2 j' ⟨j'.isLt, fun e => hne (Fin.ext e.symm)⟩,
      fun j l => ?_⟩
    have := (h j j.isLt).2 l (by rw [List.getD_eq_getElem _ _ j.isLt]; exact l.isLt)
    simp only [List.getD_eq_getElem _ _ j.isLt] at this
    rw [List.getD_eq_getElem _ _ (show (l : ℕ) < P[(j : ℕ)].length from l.isLt)] at this
    exact this
  · rintro ⟨h1, h2, h3⟩ j hj
    refine ⟨⟨h1 ⟨j, hj⟩, fun j' ⟨hj', hne⟩ => h2 ⟨j, hj⟩ ⟨j', hj'⟩
      (fun e => hne (congrArg Fin.val e).symm)⟩, fun l hl => ?_⟩
    rw [List.getD_eq_getElem _ _ hj] at hl ⊢
    rw [List.getD_eq_getElem _ _ hl]
    exact h3 ⟨j, hj⟩ ⟨l, hl⟩

end Sat

end CQRed
