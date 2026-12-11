import Proof.Paths
import Proof.Pump

/-!
# The gadget of an arc

The constants of the database are `κ x = x + M0` for codes `x` built with `Nat.pair` and a tag,
so that they avoid the constants of the query when `M0` exceeds them.

The gadget of an arc `u → v` with `L ≥ 1` layers is a chain `u = X 0, X 1, …, X L = v`, where
`X ℓ` and `X (ℓ + 1)` are joined by two internally disjoint paths labelled `β β`. It has `2 ^ L`
simple walks from `u` to `v` (`card_gadget`), all labelled by a power of `β` (`lab_gadget`).
-/

namespace Proof

open Problem

namespace DB

variable (M0 : ℕ)

/-- A vertex of the arc skeleton (`tag 0`). -/
def vH (h : ℕ) : ℕ := Nat.pair 0 h + M0

/-- An inner chain vertex of the gadget of the arc `E` (`tag 1`). -/
def vX (E ℓ : ℕ) : ℕ := Nat.pair 1 (Nat.pair E ℓ) + M0

/-- An inner vertex of a path of the gadget of the arc `E` (`tag 2`). -/
def vY (E ℓ b j : ℕ) : ℕ := Nat.pair 2 (Nat.pair (Nat.pair E ℓ) (Nat.pair b j)) + M0

/-- An inner vertex of the `α`-path (`tag 3`). -/
def vA (j : ℕ) : ℕ := Nat.pair 3 j + M0

/-- An inner vertex of the `γ`-path (`tag 4`). -/
def vG (j : ℕ) : ℕ := Nat.pair 4 j + M0

variable {M0}

@[simp] lemma vH_inj {h h' : ℕ} : vH M0 h = vH M0 h' ↔ h = h' := by
  simp [vH, Nat.pair_eq_pair]
@[simp] lemma vX_inj {E ℓ E' ℓ' : ℕ} : vX M0 E ℓ = vX M0 E' ℓ' ↔ E = E' ∧ ℓ = ℓ' := by
  simp [vX, Nat.pair_eq_pair]
@[simp] lemma vY_inj {E ℓ b j E' ℓ' b' j' : ℕ} :
    vY M0 E ℓ b j = vY M0 E' ℓ' b' j' ↔ E = E' ∧ ℓ = ℓ' ∧ b = b' ∧ j = j' := by
  simp [vY, Nat.pair_eq_pair, and_assoc]
@[simp] lemma vA_inj {j j' : ℕ} : vA M0 j = vA M0 j' ↔ j = j' := by simp [vA, Nat.pair_eq_pair]
@[simp] lemma vG_inj {j j' : ℕ} : vG M0 j = vG M0 j' ↔ j = j' := by simp [vG, Nat.pair_eq_pair]
@[simp] lemma vH_ne_vX {h E ℓ : ℕ} : vH M0 h ≠ vX M0 E ℓ := by simp [vH, vX, Nat.pair_eq_pair]
@[simp] lemma vH_ne_vY {h E ℓ b j : ℕ} : vH M0 h ≠ vY M0 E ℓ b j := by
  simp [vH, vY, Nat.pair_eq_pair]
@[simp] lemma vH_ne_vA {h j : ℕ} : vH M0 h ≠ vA M0 j := by simp [vH, vA, Nat.pair_eq_pair]
@[simp] lemma vH_ne_vG {h j : ℕ} : vH M0 h ≠ vG M0 j := by simp [vH, vG, Nat.pair_eq_pair]
@[simp] lemma vX_ne_vY {E ℓ E' ℓ' b j : ℕ} : vX M0 E ℓ ≠ vY M0 E' ℓ' b j := by
  simp [vX, vY, Nat.pair_eq_pair]
@[simp] lemma vX_ne_vA {E ℓ j : ℕ} : vX M0 E ℓ ≠ vA M0 j := by simp [vX, vA, Nat.pair_eq_pair]
@[simp] lemma vX_ne_vG {E ℓ j : ℕ} : vX M0 E ℓ ≠ vG M0 j := by simp [vX, vG, Nat.pair_eq_pair]
@[simp] lemma vY_ne_vA {E ℓ b j j' : ℕ} : vY M0 E ℓ b j ≠ vA M0 j' := by
  simp [vY, vA, Nat.pair_eq_pair]
@[simp] lemma vY_ne_vG {E ℓ b j j' : ℕ} : vY M0 E ℓ b j ≠ vG M0 j' := by
  simp [vY, vG, Nat.pair_eq_pair]
@[simp] lemma vA_ne_vG {j j' : ℕ} : vA M0 j ≠ vG M0 j' := by simp [vA, vG, Nat.pair_eq_pair]

lemma le_vH (h : ℕ) : M0 ≤ vH M0 h := by simp [vH]
lemma le_vX (E ℓ : ℕ) : M0 ≤ vX M0 E ℓ := by simp [vX]
lemma le_vY (E ℓ b j : ℕ) : M0 ≤ vY M0 E ℓ b j := by simp [vY]
lemma le_vA (j : ℕ) : M0 ≤ vA M0 j := by simp [vA]
lemma le_vG (j : ℕ) : M0 ≤ vG M0 j := by simp [vG]

/-! ### The gadget of an arc -/

variable (M0) (βs : List ℕ)

/-- The chain vertices of the gadget of `u → v` with `L` layers. -/
def chX (u v L ℓ : ℕ) : ℕ := if ℓ = 0 then u else if ℓ = L then v else vX M0 (Nat.pair u v) ℓ

/-- The vertices of copy `b` of the path between `X ℓ` and `X (ℓ + 1)`. -/
def dY (u v L ℓ b i : ℕ) : ℕ :=
  if i = 0 then chX M0 u v L ℓ else if i = 2 * βs.length then chX M0 u v L (ℓ + 1)
  else vY M0 (Nat.pair u v) ℓ b i

/-- The labels `β β`. -/
def lsB : List ℕ := βs ++ βs

/-- Copy `b` of the path of layer `ℓ`. -/
def dPath (u v L ℓ b : ℕ) : List Fact := pathFacts (lsB βs) (dY M0 βs u v L ℓ b)

/-- The facts of layer `ℓ`. -/
def layer (u v L ℓ : ℕ) : List Fact :=
  (List.range 2).flatMap fun b => dPath M0 βs u v L ℓ b

/-- The facts of the gadget of `u → v` with `L` layers. -/
def gadget (u v L : ℕ) : List Fact := (List.range L).flatMap fun ℓ => layer M0 βs u v L ℓ

/-- The inner vertices of the gadget. -/
def Igad (u v L : ℕ) : Set ℕ :=
  {z | (∃ ℓ, 0 < ℓ ∧ ℓ < L ∧ z = vX M0 (Nat.pair u v) ℓ) ∨
    (∃ ℓ b i, ℓ < L ∧ b < 2 ∧ 0 < i ∧ i < 2 * βs.length ∧ z = vY M0 (Nat.pair u v) ℓ b i)}

/-- `z` is not an inner vertex of any gadget. -/
def NotInt (z : ℕ) : Prop := (∀ E ℓ, z ≠ vX M0 E ℓ) ∧ (∀ E ℓ b j, z ≠ vY M0 E ℓ b j)

variable {M0 βs}

lemma notInt_vH (h : ℕ) : NotInt M0 (vH M0 h) := ⟨fun _ _ => vH_ne_vX, fun _ _ _ _ => vH_ne_vY⟩

lemma notInt_of_lt {z : ℕ} (hz : z < M0) : NotInt M0 z :=
  ⟨fun E ℓ h => by have := le_vX (M0 := M0) E ℓ; omega,
    fun E ℓ b j h => by have := le_vY (M0 := M0) E ℓ b j; omega⟩

section Gadget

variable {u v L : ℕ} (hβ : βs ≠ []) (hu : NotInt M0 u) (hv : NotInt M0 v) (huv : u ≠ v)

lemma length_lsB : (lsB βs).length = 2 * βs.length := by simp [lsB]; ring

include hu hv huv in
lemma chX_inj {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ L) (hℓ' : ℓ' ≤ L) (h : chX M0 u v L ℓ = chX M0 u v L ℓ') :
    ℓ = ℓ' := by
  unfold chX at h
  split_ifs at h <;> first | omega | (subst_vars; omega) | skip
  all_goals first
    | exact absurd h huv
    | exact absurd h.symm huv
    | exact absurd h (hu.1 _ _)
    | exact absurd h.symm (hu.1 _ _)
    | exact absurd h (hv.1 _ _)
    | exact absurd h.symm (hv.1 _ _)
    | (simp only [vX_inj] at h; omega)

include hu hv in
lemma chX_ne_vY {ℓ E ℓ' b j : ℕ} : chX M0 u v L ℓ ≠ vY M0 E ℓ' b j := by
  unfold chX
  split_ifs
  · exact hu.2 _ _ _ _
  · exact hv.2 _ _ _ _
  · exact vX_ne_vY

include hβ hu hv huv in
lemma dY_inj {ℓ b i j : ℕ} (hℓ : ℓ < L) (hi : i ≤ 2 * βs.length) (hj : j ≤ 2 * βs.length)
    (h : dY M0 βs u v L ℓ b i = dY M0 βs u v L ℓ b j) : i = j := by
  have hβ' : 0 < βs.length := List.length_pos_of_ne_nil hβ
  unfold dY at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 <;> first | omega | skip
  all_goals first
    | (have := chX_inj hu hv huv (by omega) (by omega) h; omega)
    | exact absurd h (chX_ne_vY hu hv)
    | exact absurd h.symm (chX_ne_vY hu hv)
    | (simp only [vY_inj] at h; omega)

include hβ hu hv huv in
lemma sw_dPath {ℓ b : ℕ} (hℓ : ℓ < L) :
    SW (chX M0 u v L ℓ) (dPath M0 βs u v L ℓ b) (chX M0 u v L (ℓ + 1)) := by
  have hβ' : 0 < βs.length := List.length_pos_of_ne_nil hβ
  have := sw_pathFacts (ls := lsB βs) (vtx := dY M0 βs u v L ℓ b) (by simp [lsB, hβ])
    (fun i j hi hj h => dY_inj hβ hu hv huv hℓ (by rw [length_lsB] at hi; omega)
      (by rw [length_lsB] at hj; omega) h)
  rw [length_lsB] at this
  simpa [dPath, dY, show 2 * βs.length ≠ 0 by omega] using this

/-- A fact of copy `b` of layer `ℓ`. -/
lemma mem_dPath {ℓ b : ℕ} {g : Fact} :
    g ∈ dPath M0 βs u v L ℓ b ↔ ∃ i < 2 * βs.length,
      g = ((lsB βs).getD i 0, dY M0 βs u v L ℓ b i, dY M0 βs u v L ℓ b (i + 1)) := by
  rw [dPath, mem_pathFacts, length_lsB]

end Gadget

end DB

end Proof
