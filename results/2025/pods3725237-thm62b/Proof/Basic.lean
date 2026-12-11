import Spec
import DescriptiveComplexity.Problems.Wide.CorridorHard
import DescriptiveComplexity.Relativized
import DescriptiveComplexity.Exponential.Inclusions
import DescriptiveComplexity.OrderWalk

/-!
# Basic tools: letters, runs of automata, guards

* `Proof.Lt`: the ten letters of the fixed alphabet `Fin 10`.
* `Proof.Reach`: runs of a Mathlib `NFA`.
* `Proof.Gd`: a small syntax of first-order guards over wide tile systems, with a
  semantics and a translation to formulas of `Language.wtile.sum Language.order`.
-/

open FirstOrder Language Structure DescriptiveComplexity

namespace Proof

/-! ### Letters -/

/-- The letters: `start` (▷), `stop` (◁), `sep` (#), `cel` (the cell delimiter),
two poison letters, and the block letters `bl b m` (address bit `b`, tile mark `m`). -/
inductive Lt
  | start | stop | sep | cel | z1 | z2
  | bl (b m : Bool)
  deriving DecidableEq

/-- The letters, as `Fin 10`. -/
def Lt.toFin : Lt → Fin 10
  | .start => 0 | .stop => 1 | .sep => 2 | .cel => 3 | .z1 => 4 | .z2 => 5
  | .bl false false => 6 | .bl false true => 7 | .bl true false => 8 | .bl true true => 9

/-- Letters of `Fin 10`, as `Lt`. -/
def Lt.ofFin (c : Fin 10) : Lt :=
  match c with
  | 0 => .start | 1 => .stop | 2 => .sep | 3 => .cel | 4 => .z1 | 5 => .z2
  | 6 => .bl false false | 7 => .bl false true | 8 => .bl true false | _ => .bl true true

@[simp] theorem Lt.ofFin_toFin (x : Lt) : Lt.ofFin x.toFin = x := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨_ | _, _ | _⟩ <;> rfl

@[simp] theorem Lt.toFin_ofFin (c : Fin 10) : (Lt.ofFin c).toFin = c := by
  fin_cases c <;> rfl

theorem Lt.toFin_injective : Function.Injective Lt.toFin :=
  fun x y h => by simpa using congrArg Lt.ofFin h

/-- Being a block letter. -/
def Lt.isBl : Lt → Prop
  | .bl _ _ => True
  | _ => False

@[simp] theorem Lt.isBl_bl (b m : Bool) : (Lt.bl b m).isBl := trivial

/-! ### Runs of automata -/

section Runs

variable {α σ : Type} (M : NFA α σ)

/-- `t` is reachable from `s` reading `w`. -/
def Reach (s : σ) (w : List α) (t : σ) : Prop := t ∈ M.evalFrom {s} w

variable {M}

@[simp] theorem reach_nil {s t : σ} : Reach M s [] t ↔ s = t := by
  simp [Reach, NFA.evalFrom_nil, eq_comm]

theorem reach_cons {s t : σ} {a : α} {w : List α} :
    Reach M s (a :: w) t ↔ ∃ s', s' ∈ M.step s a ∧ Reach M s' w t := by
  unfold Reach
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton]
  rw [NFA.evalFrom_eq_biUnion_singleton]
  simp

theorem reach_append {s t : σ} {w1 w2 : List α} :
    Reach M s (w1 ++ w2) t ↔ ∃ m, Reach M s w1 m ∧ Reach M m w2 t := by
  induction w1 generalizing s with
  | nil => simp
  | cons a w1 ih =>
    simp only [List.cons_append, reach_cons, ih]
    constructor
    · rintro ⟨s', h1, m, h2, h3⟩; exact ⟨m, ⟨s', h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨s', h1, h2⟩, h3⟩; exact ⟨s', h1, m, h2, h3⟩

theorem reach_single {s t : σ} {a : α} : Reach M s [a] t ↔ t ∈ M.step s a := by
  rw [reach_cons]; simp

theorem reach_trans {s m t : σ} {w1 w2 : List α} (h1 : Reach M s w1 m) (h2 : Reach M m w2 t) :
    Reach M s (w1 ++ w2) t := reach_append.mpr ⟨m, h1, h2⟩

theorem reach_step {s m t : σ} {a : α} {w : List α} (h1 : m ∈ M.step s a)
    (h2 : Reach M m w t) : Reach M s (a :: w) t := reach_cons.mpr ⟨m, h1, h2⟩

theorem mem_accepts_iff {w : List α} :
    w ∈ M.accepts ↔ ∃ s ∈ M.start, ∃ t ∈ M.accept, Reach M s w t := by
  rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton]
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, s, hs, hr⟩; exact ⟨s, hs, t, ht, hr⟩
  · rintro ⟨s, hs, t, ht, hr⟩; exact ⟨t, ht, s, hs, hr⟩

/-- A sink: a state with no outgoing transition. -/
def Sink (q : σ) : Prop := ∀ a, M.step q a = ∅

theorem reach_sink {q t : σ} (hq : Sink (M := M) q) {w : List α} :
    Reach M q w t ↔ w = [] ∧ t = q := by
  cases w with
  | nil => simp [eq_comm]
  | cons a w =>
    simp only [reach_cons, hq a, Set.mem_empty_iff_false, false_and, exists_false,
      reduceCtorEq, false_and]

end Runs

/-- Reading an automaton over `Lt` as one over `Fin 10`. -/
def comap {σ : Type} (M : NFA Lt σ) : NFA (Fin 10) σ where
  step s c := M.step s (Lt.ofFin c)
  start := M.start
  accept := M.accept

theorem reach_comap {σ : Type} (M : NFA Lt σ) (s t : σ) (w : List (Fin 10)) :
    Reach (comap M) s w t ↔ Reach M s (w.map Lt.ofFin) t := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, reach_cons, ih]
    rfl

theorem mem_comap_accepts {σ : Type} (M : NFA Lt σ) (w : List (Fin 10)) :
    w ∈ (comap M).accepts ↔ w.map Lt.ofFin ∈ M.accepts := by
  simp only [mem_accepts_iff, reach_comap]
  rfl

/-- The disjoint union of two automata. -/
def NFA.sum' {α σ τ : Type} (M : NFA α σ) (N : NFA α τ) : NFA α (σ ⊕ τ) where
  step s a := match s with
    | Sum.inl s => Sum.inl '' M.step s a
    | Sum.inr s => Sum.inr '' N.step s a
  start := Sum.inl '' M.start ∪ Sum.inr '' N.start
  accept := Sum.inl '' M.accept ∪ Sum.inr '' N.accept

theorem reach_sum_inl {α σ τ : Type} (M : NFA α σ) (N : NFA α τ) (s : σ) (w : List α)
    (t : σ ⊕ τ) : Reach (NFA.sum' M N) (Sum.inl s) w t ↔ ∃ t', t = Sum.inl t' ∧ Reach M s w t' := by
  induction w generalizing s with
  | nil => simp [eq_comm]
  | cons a w ih =>
    simp only [reach_cons, NFA.sum', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s', hs', rfl⟩, h⟩
      obtain ⟨t', rfl, ht'⟩ := (ih s').mp h
      exact ⟨t', rfl, s', hs', ht'⟩
    · rintro ⟨t', rfl, s', hs', ht'⟩
      exact ⟨_, ⟨s', hs', rfl⟩, (ih s').mpr ⟨t', rfl, ht'⟩⟩

theorem reach_sum_inr {α σ τ : Type} (M : NFA α σ) (N : NFA α τ) (s : τ) (w : List α)
    (t : σ ⊕ τ) : Reach (NFA.sum' M N) (Sum.inr s) w t ↔ ∃ t', t = Sum.inr t' ∧ Reach N s w t' := by
  induction w generalizing s with
  | nil => simp [eq_comm]
  | cons a w ih =>
    simp only [reach_cons, NFA.sum', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s', hs', rfl⟩, h⟩
      obtain ⟨t', rfl, ht'⟩ := (ih s').mp h
      exact ⟨t', rfl, s', hs', ht'⟩
    · rintro ⟨t', rfl, s', hs', ht'⟩
      exact ⟨_, ⟨s', hs', rfl⟩, (ih s').mpr ⟨t', rfl, ht'⟩⟩

theorem mem_accepts_sum' {α σ τ : Type} (M : NFA α σ) (N : NFA α τ) (w : List α) :
    w ∈ (NFA.sum' M N).accepts ↔ w ∈ M.accepts ∨ w ∈ N.accepts := by
  simp only [mem_accepts_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hr⟩
    rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t', rfl, hr'⟩ := (reach_sum_inl M N s w t).mp hr
      refine Or.inl ⟨s, hs, t', ?_, hr'⟩
      rcases ht with ⟨t'', ht'', he⟩ | ⟨t'', -, he⟩
      · cases he; exact ht''
      · cases he
    · obtain ⟨t', rfl, hr'⟩ := (reach_sum_inr M N s w t).mp hr
      refine Or.inr ⟨s, hs, t', ?_, hr'⟩
      rcases ht with ⟨t'', -, he⟩ | ⟨t'', ht'', he⟩
      · cases he
      · cases he; exact ht''
  · rintro (⟨s, hs, t, ht, hr⟩ | ⟨s, hs, t, ht, hr⟩)
    · exact ⟨Sum.inl s, Or.inl ⟨s, hs, rfl⟩, Sum.inl t, Or.inl ⟨t, ht, rfl⟩,
        (reach_sum_inl M N s w _).mpr ⟨t, rfl, hr⟩⟩
    · exact ⟨Sum.inr s, Or.inr ⟨s, hs, rfl⟩, Sum.inr t, Or.inr ⟨t, ht, rfl⟩,
        (reach_sum_inr M N s w _).mpr ⟨t, rfl, hr⟩⟩

/-! ### Guards -/

/-- First-order guards over wide tile systems with an ambient order, on the variables
`V`. -/
inductive Gd (V : Type) : Type
  | tt | ff
  | and (g h : Gd V) | or (g h : Gd V) | not (g : Gd V)
  | r1 (r : Language.wtile.Relations 1) (x : V)
  | r2 (r : Language.wtile.Relations 2) (x y : V)
  | eq (x y : V)
  | succW (x y : V)
  | minW (x : V)
  | maxW (x : V)
  | hasFirst (x : V)
  | lin
  | amin (x : V)

/-- The strict order of the instance. -/
def WLt {A : Type} [Language.wtile.Structure A] (a b : A) : Prop := WTLe a b ∧ ¬WTLe b a

/-- `b` immediately follows `a` in the order of the instance. -/
def SuccW {A : Type} [Language.wtile.Structure A] (a b : A) : Prop :=
  WLt a b ∧ ∀ z, ¬(WLt a z ∧ WLt z b)

namespace Gd

variable {V : Type} {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The meaning of a guard. -/
def sem : Gd V → (V → A) → Prop
  | tt, _ => True
  | ff, _ => False
  | and g h, v => g.sem v ∧ h.sem v
  | or g h, v => g.sem v ∨ h.sem v
  | not g, v => ¬g.sem v
  | r1 r x, v => RelMap r ![v x]
  | r2 r x y, v => RelMap r ![v x, v y]
  | eq x y, v => v x = v y
  | succW x y, v => SuccW (v x) (v y)
  | minW x, v => ∀ z, WTLe (v x) z
  | maxW x, v => ∀ z, WTLe z (v x)
  | hasFirst x, v => ∃ t, WTFirst (v x) t
  | lin, _ => IsLinOrd (WTLe (A := A))
  | amin x, v => ∀ z, v x ≤ z

/-- The underlying language of the interpretations. -/
abbrev LS : Language := Language.wtile.sum Language.order

/-- A relation symbol of the instance, in the ordered expansion. -/
def wr {n : ℕ} (r : Language.wtile.Relations n) : LS.Relations n := Sum.inl r

/-- An atomic formula of the instance's vocabulary, unary. -/
noncomputable def f1 {W : Type} (r : Language.wtile.Relations 1) (x : W) : LS.Formula W :=
  Relations.formula₁ (wr r) (Term.var x)

/-- An atomic formula of the instance's vocabulary, binary. -/
noncomputable def f2 {W : Type} (r : Language.wtile.Relations 2) (x y : W) : LS.Formula W :=
  Relations.formula₂ (wr r) (Term.var x) (Term.var y)

@[simp] theorem realize_f1 {W : Type} (r : Language.wtile.Relations 1) (x : W) (v : W → A) :
    (f1 r x).Realize v ↔ RelMap r ![v x] := by
  unfold f1
  rw [Formula.realize_rel₁]
  exact Iff.rfl

@[simp] theorem realize_f2 {W : Type} (r : Language.wtile.Relations 2) (x y : W) (v : W → A) :
    (f2 r x y).Realize v ↔ RelMap r ![v x, v y] := by
  unfold f2
  rw [Formula.realize_rel₂]
  exact Iff.rfl

/-- The strict order of the instance, as a formula. -/
noncomputable def fLt {W : Type} (x y : W) : LS.Formula W := f2 wtLe x y ⊓ ∼(f2 wtLe y x)

@[simp] theorem realize_fLt {W : Type} (x y : W) (v : W → A) :
    (fLt x y).Realize v ↔ WLt (v x) (v y) := by
  simp [fLt, WLt, WTLe]

/-- The translation of a guard into a first-order formula. -/
noncomputable def toF : Gd V → LS.Formula V
  | tt => ⊤
  | ff => ⊥
  | and g h => g.toF ⊓ h.toF
  | or g h => g.toF ⊔ h.toF
  | not g => ∼g.toF
  | r1 r x => f1 r x
  | r2 r x y => f2 r x y
  | eq x y => Term.equal (Term.var x) (Term.var y)
  | succW x y => fLt x y ⊓
      Formula.iAlls (Fin 1) (∼(fLt (Sum.inl x) (Sum.inr 0) ⊓ fLt (Sum.inr 0) (Sum.inl y)))
  | minW x => Formula.iAlls (Fin 1) (f2 wtLe (Sum.inl x) (Sum.inr 0))
  | maxW x => Formula.iAlls (Fin 1) (f2 wtLe (Sum.inr 0) (Sum.inl x))
  | hasFirst x => Formula.iExs (Fin 1) (f2 wtFirst (Sum.inl x) (Sum.inr 0))
  | lin =>
    Formula.iAlls (Fin 3) (f2 wtLe (Sum.inr 0) (Sum.inr 0) : LS.Formula (V ⊕ Fin 3)) ⊓
    Formula.iAlls (Fin 3) (∼(f2 wtLe (Sum.inr 0) (Sum.inr 1)) ⊔ ∼(f2 wtLe (Sum.inr 1) (Sum.inr 2)) ⊔
      f2 wtLe (Sum.inr 0) (Sum.inr 2) : LS.Formula (V ⊕ Fin 3)) ⊓
    Formula.iAlls (Fin 3) (∼(f2 wtLe (Sum.inr 0) (Sum.inr 1)) ⊔ ∼(f2 wtLe (Sum.inr 1) (Sum.inr 0)) ⊔
      Term.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) : LS.Formula (V ⊕ Fin 3)) ⊓
    Formula.iAlls (Fin 3) (f2 wtLe (Sum.inr 0) (Sum.inr 1) ⊔ f2 wtLe (Sum.inr 1) (Sum.inr 0) :
      LS.Formula (V ⊕ Fin 3))
  | amin x => minF x

theorem realize_toF (g : Gd V) (v : V → A) : g.toF.Realize v ↔ g.sem v := by
  induction g with
  | tt => simp [toF, sem]
  | ff => simp [toF, sem]
  | and g h ihg ihh => simp [toF, sem, ihg, ihh]
  | or g h ihg ihh => simp [toF, sem, ihg, ihh]
  | not g ihg => simp [toF, sem, ihg]
  | r1 r x => simp [toF, sem]
  | r2 r x y => simp [toF, sem]
  | eq x y => simp [toF, sem]
  | succW x y =>
    simp only [toF, sem, Formula.realize_inf, realize_fLt, Formula.realize_iAlls,
      Formula.realize_not, Sum.elim_inl, Sum.elim_inr, SuccW]
    exact and_congr Iff.rfl ⟨fun h z => h fun _ => z, fun h i => h (i 0)⟩
  | minW x =>
    simp only [toF, sem, Formula.realize_iAlls, realize_f2, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h z => h fun _ => z, fun h i => h (i 0)⟩
  | maxW x =>
    simp only [toF, sem, Formula.realize_iAlls, realize_f2, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun h z => h fun _ => z, fun h i => h (i 0)⟩
  | hasFirst x =>
    simp only [toF, sem, Formula.realize_iExs, realize_f2, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨i, h⟩ => ⟨i 0, h⟩, fun ⟨t, h⟩ => ⟨fun _ => t, h⟩⟩
  | lin =>
    simp only [toF, sem, Formula.realize_inf, Formula.realize_sup, Formula.realize_iAlls,
      Formula.realize_not, realize_f2, Sum.elim_inr, Formula.realize_equal, Term.realize_var]
    unfold IsLinOrd WTLe
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨fun a => h1 fun _ => a, fun a b c hab hbc => ?_, fun a b hab hba => ?_,
        fun a b => h4 ![a, b, a]⟩
      · rcases h2 ![a, b, c] with (h | h) | h
        · exact absurd hab h
        · exact absurd hbc h
        · exact h
      · rcases h3 ![a, b, a] with (h | h) | h
        · exact absurd hab h
        · exact absurd hba h
        · exact h
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨fun i => h1 (i 0), fun i => ?_⟩, fun i => ?_⟩, fun i => h4 (i 0) (i 1)⟩
      · by_cases ha : RelMap wtLe ![i 0, i 1]
        · by_cases hb : RelMap wtLe ![i 1, i 2]
          · exact Or.inr (h2 _ _ _ ha hb)
          · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl ha)
      · by_cases ha : RelMap wtLe ![i 0, i 1]
        · by_cases hb : RelMap wtLe ![i 1, i 0]
          · exact Or.inr (h3 _ _ ha hb)
          · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl ha)
  | amin x => simp [toF, sem]

/-- A finite disjunction of guards. -/
def any : List (Gd V) → Gd V
  | [] => ff
  | g :: l => or g (any l)

@[simp] theorem sem_any (l : List (Gd V)) (v : V → A) : (any l).sem v ↔ ∃ g ∈ l, g.sem v := by
  induction l with
  | nil => simp [any, sem]
  | cons g l ih => simp [any, sem, ih]

/-- A finite conjunction of guards. -/
def all : List (Gd V) → Gd V
  | [] => tt
  | g :: l => and g (all l)

@[simp] theorem sem_all (l : List (Gd V)) (v : V → A) : (all l).sem v ↔ ∀ g ∈ l, g.sem v := by
  induction l with
  | nil => simp [all, sem]
  | cons g l ih => simp [all, sem, ih]

/-- Renaming the variables of a guard. -/
def map {W : Type} (f : V → W) : Gd V → Gd W
  | tt => tt
  | ff => ff
  | and g h => and (g.map f) (h.map f)
  | or g h => or (g.map f) (h.map f)
  | not g => not (g.map f)
  | r1 r x => r1 r (f x)
  | r2 r x y => r2 r (f x) (f y)
  | eq x y => eq (f x) (f y)
  | succW x y => succW (f x) (f y)
  | minW x => minW (f x)
  | maxW x => maxW (f x)
  | hasFirst x => hasFirst (f x)
  | lin => lin
  | amin x => amin (f x)

@[simp] theorem sem_map {W : Type} (f : V → W) (g : Gd V) (v : W → A) :
    (g.map f).sem v ↔ g.sem (v ∘ f) := by
  induction g with
  | and g h ihg ihh => simp [map, sem, ihg, ihh]
  | or g h ihg ihh => simp [map, sem, ihg, ihh]
  | not g ihg => simp [map, sem, ihg]
  | _ => simp [map, sem]

/-- The guard `b` or its negation, according to a Boolean. -/
def iff (b : Bool) (g : Gd V) : Gd V := if b then g else not g

@[simp] theorem sem_iff (b : Bool) (g : Gd V) (v : V → A) :
    (iff b g).sem v ↔ (b = true ↔ g.sem v) := by
  cases b <;> simp [iff, sem]

/-- A constant guard. -/
def ofBool (b : Bool) : Gd V := if b then tt else ff

@[simp] theorem sem_ofBool (b : Bool) (v : V → A) : (ofBool b : Gd V).sem v ↔ b = true := by
  cases b <;> simp [ofBool, sem]

end Gd

end Proof
