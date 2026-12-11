import Proof.Grid

/-!
# Product homomorphisms and wide tilings

The examples of the hardness reduction, abstractly: one positive example `A_j` per digit `j`
(elements: pairs of bits, the `j`-th bit of the column and of the row), the canonical example
of a query with one loop per symbol, and one negative example `B` whose elements are tiles with
an acceptance flag. Relation symbols (`Proof.Sym`) are named injectively (`Proof.Enc`).

The product of the positive examples with `e_q` is the grid; it maps to `B` exactly when the
square can be tiled (`Proof.prodHom_iff_wideTiling`).
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure

variable {A : Type} [Language.wtile.Structure A]

/-- The relation symbols of the reduction. -/
inductive Sym (A : Type) where
  | cell | st | tr | el | er
  | h (i : A) | v (i : A) | w (i : A)
  | s (d : A) | nz (z : A) | nyy (y y' : A)

/-- The arity of a symbol. -/
def Sym.arity : Sym A → ℕ
  | .h _ => 2 | .v _ => 2 | .w _ => 2 | _ => 1

/-- The symbols that occur. -/
def Valid : Sym A → Prop
  | .cell | .st | .tr | .el | .er => True
  | .h i | .v i | .w i => WTDig i
  | .s d => WTHasFirst d ∧ ∀ y, WTHasFirst y → WTLe y d → WTDig y
  | .nz z => WTDig z ∧ ¬WTHasFirst z
  | .nyy y y' => WTHasFirst y ∧ WTDig y' ∧ WMLt WTLe y y'

/-- A coordinate of an increment, on bits. -/
def IncrB (j i : A) (b b' : Bool) : Prop := IncrP j i (b = true) (b' = true)

/-- The facts of `A_j`: the argument lists (pairs of bits) a symbol holds of. -/
def PAllowed (j : A) : Sym A → List (Bool × Bool) → Prop
  | .cell, l => ∃ e, l = [e]
  | .st, l => l = [(false, false)]
  | .tr, l => l = [(true, true)]
  | .el, l => ∃ b, l = [(false, b)]
  | .er, l => ∃ b, l = [(true, b)]
  | .h i, l => ∃ b b' y, l = [(b, y), (b', y)] ∧ IncrB j i b b'
  | .v i, l => ∃ x b b', l = [(x, b), (x, b')] ∧ IncrB j i b b'
  | .w i, l => ∃ b b', l = [(true, b), (false, b')] ∧ IncrB j i b b'
  | .s d, l => ∃ b, l = [(b, false)] ∧ (b = true ↔ (WTLe j d ∧ WTHasFirst j))
  | .nz z, l => ∃ b, l = [(b, false)] ∧ (j = z → b = true)
  | .nyy y y', l => ∃ b, l = [(b, false)] ∧ (j = y' → b = true) ∧ (j = y → b = false)

/-- The facts of `B`: the argument lists (tiles with a flag) a symbol holds of. -/
def NAllowed : Sym A → List (A × Bool) → Prop
  | .cell, l => ∃ t f, l = [(t, f)] ∧ WTTile t
  | .st, l => ∃ t f, l = [(t, f)] ∧ WTTile t ∧ WTStart t ∧ (f = true ↔ WTAcc t)
  | .tr, l => ∃ t, l = [(t, true)] ∧ WTTile t
  | .el, l => ∃ t f, l = [(t, f)] ∧ WTTile t ∧ WTEdgeL t
  | .er, l => ∃ t f, l = [(t, f)] ∧ WTTile t ∧ WTEdgeR t
  | .h _, l => ∃ t f t' f', l = [(t, f), (t', f')] ∧ WTTile t ∧ WTTile t' ∧ WTHoriz t t' ∧
      (f' = true ↔ (f = true ∨ WTAcc t'))
  | .v _, l => ∃ t f t' f', l = [(t, f), (t', f')] ∧ WTTile t ∧ WTTile t' ∧ WTVert t t'
  | .w _, l => ∃ t f t' f', l = [(t, f), (t', f')] ∧ WTTile t ∧ WTTile t' ∧
      (f' = true ↔ (f = true ∨ WTAcc t'))
  | .s d, l => ∃ t f, l = [(t, f)] ∧ WTTile t ∧ WTFirst d t
  | .nz _, l => ∃ t f, l = [(t, f)] ∧ WTTile t ∧ WTBase t
  | .nyy _ _, l => ∃ t f, l = [(t, f)] ∧ WTTile t ∧ WTBase t

/-- An injective naming of symbols and elements. -/
structure Enc (A : Type) where
  nm : Sym A → ℕ
  nm_inj : Function.Injective nm
  V : Bool × Bool → ℕ
  V_inj : Function.Injective V
  W : A × Bool → ℕ
  W_inj : Function.Injective W

variable (E : Enc A)

/-- The factors: `e_q` (at `none`) and the examples `A_j`. -/
def Fam : Option (Dg A) → SEx
  | none => ⟨{α | ∃ σ : Sym A, Valid σ ∧ α = (E.nm σ, List.replicate σ.arity 0)}, []⟩
  | some j => ⟨{α | ∃ σ l, Valid σ ∧ PAllowed j.1 σ l ∧ α = (E.nm σ, l.map E.V)}, []⟩

/-- The negative example `B`, empty unless the order of the instance is linear. -/
def Bex : SEx :=
  ⟨{α | IsLinOrd (WTLe (A := A)) ∧ ∃ σ l, Valid σ ∧ NAllowed σ l ∧ α = (E.nm σ, l.map E.W)}, []⟩

theorem pAllowed_length {j : A} {σ : Sym A} {l : List (Bool × Bool)} (h : PAllowed j σ l) :
    l.length = σ.arity := by
  cases σ <;> simp only [PAllowed] at h
  all_goals first
    | (obtain ⟨_, _, _, rfl, _⟩ := h; rfl)
    | (obtain ⟨_, _, rfl, _⟩ := h; rfl)
    | (obtain ⟨_, rfl, _⟩ := h; rfl)
    | (obtain ⟨_, rfl⟩ := h; rfl)
    | (subst h; rfl)

/-- The choice of facts given by a symbol and an argument list per digit. -/
def cOf (σ : Sym A) (L : Dg A → List (Bool × Bool)) : Option (Dg A) → Problem.Atom
  | none => (E.nm σ, List.replicate σ.arity 0)
  | some j => (E.nm σ, (L j).map E.V)

theorem isChoice_cOf {σ : Sym A} (hv : Valid σ) {L : Dg A → List (Bool × Bool)}
    (hL : ∀ j, PAllowed j.1 σ (L j)) : IsChoice (Fam E) (E.nm σ) σ.arity (cOf E σ L) := by
  rintro (_ | j)
  · exact ⟨⟨σ, hv, rfl⟩, rfl, by simp [cOf]⟩
  · exact ⟨⟨σ, L j, hv, hL j, rfl⟩, rfl, by simp [cOf, pAllowed_length (hL j)]⟩

theorem choice_decomp {R m : ℕ} {c : Option (Dg A) → Problem.Atom}
    (hc : IsChoice (Fam E) R m c) :
    ∃ σ L, Valid σ ∧ (∀ j : Dg A, PAllowed j.1 σ (L j)) ∧ R = E.nm σ ∧ m = σ.arity ∧
      c = cOf E σ L := by
  obtain ⟨⟨σ, hv, he⟩, hR, hm⟩ := hc none
  have hR' : R = E.nm σ := by rw [← hR, he]
  have hm' : m = σ.arity := by rw [← hm, he]; simp
  have hj : ∀ j : Dg A, ∃ l, PAllowed j.1 σ l ∧ c (some j) = (E.nm σ, l.map E.V) := by
    intro j
    obtain ⟨⟨σ', l, hv', hl, he'⟩, hR2, -⟩ := hc (some j)
    have : σ' = σ := E.nm_inj (by rw [← hR', ← hR2, he'])
    subst this
    exact ⟨l, hl, he'⟩
  choose L hL hcL using hj
  refine ⟨σ, L, hv, hL, hR', hm', funext fun o => ?_⟩
  cases o with
  | none => exact he
  | some j => exact hcL j

end Proof

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure

variable {A : Type} [Language.wtile.Structure A] (E : Enc A)

/-- A product element given by one pair of bits per digit. -/
def posB (e : Dg A → Bool × Bool) : Option (Dg A) → ℕ
  | none => 0
  | some j => E.V (e j)

open Classical in
/-- The grid cell `(X, Y)` as a product element. -/
noncomputable def pos (X Y : Dg A → Prop) : Option (Dg A) → ℕ :=
  posB E fun j => (decide (X j), decide (Y j))

theorem argOf_cOf {σ : Sym A} {L : Dg A → List (Bool × Bool)} {p : ℕ} {e : Dg A → Bool × Bool}
    (hp : ∀ j, (L j)[p]? = some (e j)) : argOf (cOf E σ L) p = posB E e := by
  funext o
  cases o with
  | none => simp only [argOf, cOf, posB, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | some j => simp [argOf, cOf, posB, List.getD_eq_getElem?_getD, hp j]

theorem posB_eq_pos (e : Dg A → Bool × Bool) :
    posB E e = pos E (fun j => (e j).1 = true) (fun j => (e j).2 = true) := by
  funext o
  cases o with
  | none => rfl
  | some j => simp [pos, posB]

theorem pos_injective {X Y X' Y' : Dg A → Prop} (h : pos E X Y = pos E X' Y') :
    X = X' ∧ Y = Y' := by
  classical
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · have := E.V_inj (congrFun h (some j))
    simp only [Prod.mk.injEq, decide_eq_decide] at this
    exact propext this.1
  · have := E.V_inj (congrFun h (some j))
    simp only [Prod.mk.injEq, decide_eq_decide] at this
    exact propext this.2

end Proof
