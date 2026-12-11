import Proof.HardSem
import Spec
import DescriptiveComplexity.Problems.ThreeColorability.Defs

/-!
# The hardness gadget as a structure

For a finite linearly ordered graph `V` with `n` vertices, the gadget query `gq V`
(`Hard.query`, the vertex `v` named `2^(2 + rank v)`) is encoded by `Spec.encoding` on
`n + 2` positions. This file describes the encoded structure through *tagged pairs of
vertices* (`Elt V`): this is the universe the first-order interpretation of the reduction
produces, and `eltEquiv` is the bijection with the encoding's universe `Spec.Univ (gq V)`.
-/

open FirstOrder Language Structure

namespace Problem

namespace Hard

/-- The tags of the interpretation: one per kind of atom, and three kinds of positions
(`p0`, `p1` for the positions of rank `0` and `1`, `pv` for the position `2 + rank v`). -/
inductive Tg
  | P
  | A
  | D
  | E
  | Ac (i : Fin 3)
  | Dc (i : Fin 3)
  | Ec (i j : Fin 3)
  | N
  | p0
  | p1
  | pv
  deriving DecidableEq, Fintype

section Gadget

variable (V : Type) [Language.graph.Structure V] [LinearOrder V] [Fintype V]

/-- The order isomorphism with `Fin n`. -/
noncomputable def ordE : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm

/-- The rank of a vertex. -/
noncomputable def rk (v : V) : ℕ := (ordE V v : ℕ)

/-- The name of the variable of a vertex. -/
noncomputable def xnm (v : V) : ℕ := 2 ^ (2 + rk V v)

/-- Adjacency. -/
def gadj (u v : V) : Prop := RelMap Language.adj ![u, v]

/-- The gadget query of the graph. -/
noncomputable def gq : Query := query (gadj V) (xnm V)

variable {V}

theorem rk_lt (v : V) : rk V v < Fintype.card V := (ordE V v).2

theorem rk_injective : Function.Injective (rk V) := by
  intro u v h
  exact (ordE V).injective (Fin.ext h)

theorem rk_lt_iff {u v : V} : rk V u < rk V v ↔ u < v := by
  unfold rk
  rw [← Fin.lt_def]
  exact (ordE V).lt_iff_lt

theorem xnm_injective : Function.Injective (xnm V) := by
  intro u v h
  apply rk_injective
  have := Nat.pow_right_injective (le_refl 2) h
  simpa using this

theorem xnm_ge (v : V) : 4 ≤ xnm V v := by
  unfold xnm
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (2 + rk V v) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem xnm_even (v : V) : xnm V v % 2 = 0 := by
  unfold xnm
  rw [pow_add]
  simp [Nat.mul_mod]

theorem gq_isYes_iff : IsYes 1 (gq V) ↔ DescriptiveComplexity.ThreeColorable V :=
  isYes_iff xnm_injective xnm_ge xnm_even

/-! ### The width of the encoding -/

theorem numSize_pow (r : ℕ) : numSize (2 ^ r) = r + 1 := by
  simp [numSize, Nat.size_pow]

theorem numSize_le_two {n : ℕ} (h : n < 4) : numSize n ≤ 2 := by
  unfold numSize
  refine max_le (by norm_num) ?_
  exact Nat.size_le.mpr (by simpa using h)

theorem foldr_max_le' {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, x ≤ m) : l.foldr max 0 ≤ m := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem le_foldr_max' {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

theorem atomWidth_le_of {a : Atom} {W : ℕ} (hp : numSize a.pred ≤ W) (hl : a.args.length ≤ W)
    (hn : ∀ t ∈ a.args, numSize (Spec.termName t) ≤ W) : Spec.atomWidth a ≤ W := by
  unfold Spec.atomWidth
  refine max_le hp (max_le hl (foldr_max_le' ?_))
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact hn t ht

/-- The name of a vertex variable needs `rank + 3` bits. -/
theorem numSize_xnm (v : V) : numSize (xnm V v) = rk V v + 3 := by
  unfold xnm; rw [numSize_pow]; omega

theorem gq_atomWidth_le {a : Atom} (ha : a ∈ (gq V).pos ∨ a ∈ (gq V).neg) :
    Spec.atomWidth a ≤ Fintype.card V + 2 := by
  have hv : ∀ v : V, numSize (xnm V v) ≤ Fintype.card V + 2 := by
    intro v; rw [numSize_xnm]; have := rk_lt v; omega
  have h1 : numSize 0 ≤ Fintype.card V + 2 := le_trans (numSize_le_two (by norm_num)) (by omega)
  have h2 : numSize 1 ≤ Fintype.card V + 2 := le_trans (numSize_le_two (by norm_num)) (by omega)
  have hc : ∀ i : Fin 3, numSize i ≤ Fintype.card V + 2 :=
    fun i => le_trans (numSize_le_two (by omega)) (by omega)
  rcases ha with ha | ha
  · simp only [gq, query, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact atomWidth_le_of h1 (by simp [P1]) (by simp [P1, Spec.termName, h1])
    · obtain ⟨b, -, rfl⟩ := (mem_body _).mp ha
      cases b <;>
        refine atomWidth_le_of ?_ (by simp [inst]) ?_ <;>
        simp [inst, xv, cT, Spec.termName, hv, hc, h1, h2] <;>
        exact le_trans (numSize_le_two (by norm_num)) (by omega)
  · simp only [gq, query, Finset.mem_singleton] at ha
    subst ha
    exact atomWidth_le_of h1 (by simp [P1]) (by simp [P1, Spec.termName, h2])

variable [Nonempty V]

theorem card_pos : 0 < Fintype.card V := Fintype.card_pos

/-- The largest vertex. -/
noncomputable def vmax : V := (ordE V).symm ⟨Fintype.card V - 1, by have := card_pos (V := V); omega⟩

theorem rk_vmax : rk V (vmax (V := V)) = Fintype.card V - 1 := by
  simp [rk, vmax]

theorem width_gq : Spec.width (gq V) = Fintype.card V + 2 := by
  apply le_antisymm
  · unfold Spec.width
    refine max_le (by omega) (max_le (Finset.sup_le fun a ha => gq_atomWidth_le (Or.inl ha))
      (Finset.sup_le fun a ha => gq_atomWidth_le (Or.inr ha)))
  · have hmem : inst (.var 0) (.var 1) (xv (xnm V)) (.A vmax) ∈ (gq V).pos :=
      Finset.mem_insert_of_mem ((mem_body _).mpr ⟨BA.A vmax, trivial, rfl⟩)
    have h1 : Spec.atomWidth (inst (.var 0) (.var 1) (xv (xnm V)) (.A vmax)) ≤ Spec.width (gq V) := by
      unfold Spec.width
      exact le_trans (Finset.le_sup (f := Spec.atomWidth) hmem)
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have h2 : Fintype.card V + 2 ≤ Spec.atomWidth (inst (.var 0) (.var 1) (xv (xnm V)) (.A vmax)) := by
      unfold Spec.atomWidth
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_foldr_max' (x := numSize (xnm V vmax)) ?_)
      · rw [numSize_xnm, rk_vmax]; have := card_pos (V := V); omega
      · simp [inst, xv, Spec.termName]
    exact le_trans h2 h1

end Gadget

/-! ### Tagged pairs of vertices -/

/-- The kind of a term of an atom: the variables `x`, `y`, the vertex variable of a
coordinate, a constant. -/
inductive TK
  | x
  | y
  | xv (k : Fin 2)
  | c (i : Fin 3)

/-- The predicate name of an atom tag. -/
def predOf : Tg → Option ℕ
  | .P => some 0
  | .N => some 0
  | .A => some 1
  | .Ac _ => some 1
  | .D => some 2
  | .Dc _ => some 2
  | .E => some 3
  | .Ec _ _ => some 3
  | _ => none

/-- The rank of a small position tag. -/
def bitOf : Tg → Option ℕ
  | .p0 => some 0
  | .p1 => some 1
  | _ => none

/-- The kinds of the arguments of an atom tag. -/
def tkOf : Tg → ℕ → Option TK
  | .P, 0 => some .x
  | .N, 0 => some .y
  | .A, 0 => some .x
  | .A, 1 => some (.xv 0)
  | .D, 0 => some (.xv 0)
  | .D, 1 => some .y
  | .E, 0 => some (.xv 0)
  | .E, 1 => some (.xv 1)
  | .Ac _, 0 => some .x
  | .Ac i, 1 => some (.c i)
  | .Dc i, 0 => some (.c i)
  | .Dc _, 1 => some .y
  | .Ec i _, 0 => some (.c i)
  | .Ec _ j, 1 => some (.c j)
  | _, _ => none

/-- Whether a kind of term is a variable. -/
def TK.isVar : TK → Bool
  | .c _ => false
  | _ => true

/-- Whether bit `b` (a small position tag) of the constant `cᵢ` is set. -/
def cbit (t : Tg) (i : Fin 3) : Bool :=
  match bitOf t with
  | some b => (i : ℕ).testBit b
  | none => false

section Elt

variable {V : Type} [Language.graph.Structure V] [LinearOrder V] [Fintype V]

variable (V) in
/-- The domain of each tag. -/
def dom : Tg → (Fin 2 → V) → Prop
  | .A, w => w 0 = w 1
  | .D, w => w 0 = w 1
  | .pv, w => w 0 = w 1
  | .E, w => gadj V (w 0) (w 1)
  | .Ec i j, w => i ≠ j ∧ w 0 = w 1 ∧ ∀ z, w 0 ≤ z
  | _, w => w 0 = w 1 ∧ ∀ z, w 0 ≤ z

variable (V) in
/-- The atoms of the gadget, as built by `inst`. -/
noncomputable abbrev inst' : BA V → Atom := inst (.var 0) (.var 1) (xv (xnm V))

variable (V) in
/-- The atom an element stands for. -/
noncomputable def atomM : Tg → (Fin 2 → V) → Option Atom
  | .P, _ => some (P1 (.var 0))
  | .A, w => some (inst' V (.A (w 0)))
  | .D, w => some (inst' V (.D (w 0)))
  | .E, w => some (inst' V (.E (w 0) (w 1)))
  | .Ac i, _ => some (inst' V (.Ac i))
  | .Dc i, _ => some (inst' V (.Dc i))
  | .Ec i j, _ => some (inst' V (.Ec i j))
  | .N, _ => some (P1 (.var 1))
  | _, _ => none

variable (V) in
/-- The index a position element stands for. -/
noncomputable def posM : Tg → (Fin 2 → V) → Option ℕ
  | .p0, _ => some 0
  | .p1, _ => some 1
  | .pv, w => some (2 + rk V (w 0))
  | _, _ => none

/-- The term of a kind, for the vertices `w`. -/
noncomputable def TK.term (w : Fin 2 → V) : TK → Term
  | .x => .var 0
  | .y => .var 1
  | .xv k => .var (xnm V (w k))
  | .c i => .const i

theorem mem_P : P1 (.var 0) ∈ (gq V).pos := Finset.mem_insert_self _ _

theorem mem_b (b : BA V) (hb : ok (gadj V) b) : inst' V b ∈ (gq V).pos :=
  Finset.mem_insert_of_mem ((mem_body _).mpr ⟨b, hb, rfl⟩)

theorem mem_N : P1 (.var 1) ∈ (gq V).neg := Finset.mem_singleton_self _

variable [Nonempty V]

/-- The element of the encoding an element of the interpretation stands for. -/
noncomputable def toU : (t : Tg) → (w : Fin 2 → V) → dom V t w → Spec.Univ (gq V)
  | .P, _, _ => .inl ⟨_, mem_P⟩
  | .A, w, _ => .inl ⟨_, mem_b (.A (w 0)) trivial⟩
  | .D, w, _ => .inl ⟨_, mem_b (.D (w 0)) trivial⟩
  | .E, w, h => .inl ⟨_, mem_b (.E (w 0) (w 1)) h⟩
  | .Ac i, _, _ => .inl ⟨_, mem_b (.Ac i) trivial⟩
  | .Dc i, _, _ => .inl ⟨_, mem_b (.Dc i) trivial⟩
  | .Ec i j, _, h => .inl ⟨_, mem_b (.Ec i j) h.1⟩
  | .N, _, _ => .inr (.inl ⟨_, mem_N⟩)
  | .p0, _, _ => .inr (.inr ⟨0, by rw [width_gq]; omega⟩)
  | .p1, _, _ => .inr (.inr ⟨1, by rw [width_gq]; omega⟩)
  | .pv, w, _ => .inr (.inr ⟨2 + rk V (w 0), by rw [width_gq]; have := rk_lt (w 0); omega⟩)

variable (V) in
/-- The universe of the interpretation, described in Lean. -/
abbrev Elt : Type := {x : Tg × (Fin 2 → V) // dom V x.1 x.2}

/-- The element of the encoding an element of the interpretation stands for. -/
noncomputable def toUE (x : Elt V) : Spec.Univ (gq V) := toU x.1.1 x.1.2 x.2

theorem atomOf_toU (t : Tg) (w : Fin 2 → V) (h : dom V t w) :
    Spec.atomOf (toU t w h) = atomM V t w := by
  cases t <;> rfl

theorem posOf_toU (t : Tg) (w : Fin 2 → V) (h : dom V t w) :
    Spec.posOf (toU t w h) = posM V t w := by
  cases t <;> rfl

theorem pair_ext {w w' : Fin 2 → V} (h0 : w 0 = w' 0) (h1 : w 1 = w' 1) : w = w' := by
  funext i; fin_cases i; exacts [h0, h1]

theorem min_unique {a b : V} (ha : ∀ z, a ≤ z) (hb : ∀ z, b ≤ z) : a = b :=
  le_antisymm (ha b) (hb a)

theorem toUE_injective : Function.Injective (toUE (V := V)) := by
  rintro ⟨⟨t, w⟩, h⟩ ⟨⟨t', w'⟩, h'⟩ he
  simp only [toUE] at he
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  cases t <;> cases t' <;>
    simp [toU, inst, P1, xv, cT, Fin.ext_iff] at he <;> simp only [dom] at h h'
  all_goals first
    | exact ⟨rfl, pair_ext (min_unique h.2 h'.2) (by rw [← h.1, ← h'.1]; exact min_unique h.2 h'.2)⟩
    | exact ⟨rfl, pair_ext (xnm_injective he) (by rw [← h, ← h']; exact xnm_injective he)⟩
    | exact ⟨rfl, pair_ext (xnm_injective he.1) (xnm_injective he.2)⟩
    | exact ⟨by simp [Fin.ext_iff, he], pair_ext (min_unique h.2 h'.2)
        (by rw [← h.1, ← h'.1]; exact min_unique h.2 h'.2)⟩
    | exact ⟨by simp [Fin.ext_iff, he], pair_ext (min_unique h.2.2 h'.2.2)
        (by rw [← h.2.1, ← h'.2.1]; exact min_unique h.2.2 h'.2.2)⟩
    | exact ⟨rfl, pair_ext (rk_injective he) (by rw [← h, ← h']; exact rk_injective he)⟩
    | (exfalso; have := xnm_ge (V := V); omega)
    | skip

/-- The least vertex. -/
noncomputable def vmin : V := (ordE V).symm ⟨0, card_pos⟩

theorem vmin_le (z : V) : (vmin : V) ≤ z := by
  rw [← (ordE V).le_iff_le]
  simp [vmin, Fin.le_def]

theorem toUE_surjective : Function.Surjective (toUE (V := V)) := by
  have hm : ∀ t : Tg, (t ≠ .A ∧ t ≠ .D ∧ t ≠ .pv ∧ t ≠ .E ∧ ∀ i j, t ≠ .Ec i j) →
      dom V t (fun _ => vmin) := by
    intro t ht
    rcases ht with ⟨h1, h2, h3, h4, h5⟩
    cases t <;> simp_all [dom, vmin_le]
  rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨j, hj⟩)
  · rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨⟨(.P, fun _ => vmin), hm .P (by simp)⟩, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := (mem_body _).mp ha
      cases b with
      | A v => exact ⟨⟨(.A, fun _ => v), rfl⟩, rfl⟩
      | D v => exact ⟨⟨(.D, fun _ => v), rfl⟩, rfl⟩
      | E u v => exact ⟨⟨(.E, ![u, v]), hb⟩, rfl⟩
      | Ac i => exact ⟨⟨(.Ac i, fun _ => vmin), hm _ (by simp)⟩, rfl⟩
      | Dc i => exact ⟨⟨(.Dc i, fun _ => vmin), hm _ (by simp)⟩, rfl⟩
      | Ec i j => exact ⟨⟨(.Ec i j, fun _ => vmin), hb, rfl, vmin_le⟩, rfl⟩
  · simp only [gq, query, Finset.mem_singleton] at ha
    subst ha
    exact ⟨⟨(.N, fun _ => vmin), hm .N (by simp)⟩, rfl⟩
  · have hj' : j < Fintype.card V + 2 := by rwa [width_gq] at hj
    rcases j with _ | _ | k
    · exact ⟨⟨(.p0, fun _ => vmin), hm .p0 (by simp)⟩, rfl⟩
    · exact ⟨⟨(.p1, fun _ => vmin), hm .p1 (by simp)⟩, rfl⟩
    · refine ⟨⟨(.pv, fun _ => (ordE V).symm ⟨k, by omega⟩), rfl⟩, ?_⟩
      simp only [toUE, toU, rk, OrderIso.apply_symm_apply]
      congr 2
      rw [Fin.mk.injEq]
      omega

/-- The bijection between the universe of the interpretation and that of the encoding. -/
noncomputable def eltEquiv : Elt V ≃ Spec.Univ (gq V) :=
  Equiv.ofBijective toUE ⟨toUE_injective, toUE_surjective⟩

theorem eltEquiv_apply (x : Elt V) : eltEquiv x = toU x.1.1 x.1.2 x.2 := rfl

end Elt

end Hard

end Problem
