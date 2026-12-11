import Proof.Auto
import Spec

/-! # The first-order interpretation producing the encoded automata

The output universe has one element per automaton (`aut o`, with owner coordinate), one bit
position per state (`pos σ` with two coordinates), three positions for the letter bits (`lb i`),
a top position (`top`, set in every number of states), and one entry per transition, initial
state and final state of each automaton. States are one-hot numbers. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

/-- The tags of the output. -/
inductive OutTag
  | aut (o : OTag)
  | pos (σ : StTag)
  | lb (i : Fin 3)
  | top
  | tr (o : OTag) (σ : StTag) (c : Fin 8) (σ' : StTag)
  | ini (o : OTag) (σ : StTag)
  | fin (o : OTag) (σ : StTag)
  deriving DecidableEq

instance : Finite OutTag :=
  Finite.of_surjective
    (fun x : OTag ⊕ StTag ⊕ Fin 3 ⊕ Unit ⊕ (OTag × StTag × Fin 8 × StTag) ⊕ (OTag × StTag) ⊕
        (OTag × StTag) => match x with
      | .inl o => OutTag.aut o
      | .inr (.inl σ) => .pos σ
      | .inr (.inr (.inl i)) => .lb i
      | .inr (.inr (.inr (.inl _))) => .top
      | .inr (.inr (.inr (.inr (.inl (o, σ, c, σ'))))) => .tr o σ c σ'
      | .inr (.inr (.inr (.inr (.inr (.inl (o, σ)))))) => .ini o σ
      | .inr (.inr (.inr (.inr (.inr (.inr (o, σ)))))) => .fin o σ)
    (by
      intro t
      cases t
      exacts [⟨.inl _, rfl⟩, ⟨.inr (.inl _), rfl⟩, ⟨.inr (.inr (.inl _)), rfl⟩,
        ⟨.inr (.inr (.inr (.inl ()))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inl (_, _, _, _))))), rfl⟩,
        ⟨.inr (.inr (.inr (.inr (.inr (.inl (_, _)))))), rfl⟩,
        ⟨.inr (.inr (.inr (.inr (.inr (.inr (_, _)))))), rfl⟩])

/-- An index of state tags. -/
noncomputable def stIdx (σ : StTag) : ℕ := (Finite.equivFin StTag σ).val

theorem stIdx_injective : Function.Injective stIdx := by
  intro a b h
  exact (Finite.equivFin StTag).injective (Fin.ext h)

/-- The owner constraint on the owner coordinate. -/
def ownerC : OTag → Cond (Fin 5)
  | .K => .amin 0
  | .L0 => .amin 0
  | .Ly => .tru

/-- Renaming the variables of a state condition into those of a tuple. -/
def emb3 : Fin 3 → Fin 5 := Fin.castLE (by decide)

/-- The domain condition of each tag. -/
def domCond : OutTag → Cond (Fin 5)
  | .aut o => ownerC o ⋏ .amin 1 ⋏ .amin 2 ⋏ .amin 3 ⋏ .amin 4
  | .pos _ => .amin 2 ⋏ .amin 3 ⋏ .amin 4
  | .lb _ => .amin 0 ⋏ .amin 1 ⋏ .amin 2 ⋏ .amin 3 ⋏ .amin 4
  | .top => .amin 0 ⋏ .amin 1 ⋏ .amin 2 ⋏ .amin 3 ⋏ .amin 4
  | .tr o σ c σ' => ownerC o ⋏ stepCond o σ c σ'
  | .ini o σ => ownerC o ⋏ (initCond o σ).map emb3 ⋏ .amin 3 ⋏ .amin 4
  | .fin o σ => ownerC o ⋏ (finalCond o σ).map emb3 ⋏ .amin 3 ⋏ .amin 4

/-- The lexicographic order on two pairs of coordinates. -/
def lexLe {α : Type} (a1 a2 b1 b2 : α) : Cond α :=
  .or (.and (.aLe a1 b1) (.not (.eq a1 b1))) (.and (.eq a1 b1) (.aLe a2 b2))

/-- The order of the positions. -/
noncomputable def leCond (s t : OutTag) : Cond (Fin 2 × Fin 5) :=
  match s, t with
  | .lb i, .lb j => if i ≤ j then .tru else .fal
  | .lb _, .pos _ => .tru
  | .lb _, .top => .tru
  | .pos σ, .pos σ' =>
      if stIdx σ < stIdx σ' then .tru
      else if σ = σ' then lexLe (0, 0) (0, 1) (1, 0) (1, 1) else .fal
  | .pos _, .top => .tru
  | .top, .top => .tru
  | _, _ => .fal

/-- Two coordinates of an argument equal two of another. -/
def eq2 {n : ℕ} (i : Fin n) (a b : Fin 5) (j : Fin n) : Cond (Fin n × Fin 5) :=
  .and (.eq (i, a) (j, 0)) (.eq (i, b) (j, 1))

/-- The relations of the output. -/
noncomputable def relCond : ∀ {n : ℕ}, Language.crpqCont.Relations n → (Fin n → OutTag) →
    Cond (Fin n × Fin 5)
  | _, .aut => fun t => match t 0 with
    | .aut _ => .tru
    | _ => .fal
  | _, .isK => fun t => match t 0 with
    | .aut .K => .tru
    | _ => .fal
  | _, .trans => fun t => match t 0, t 1 with
    | .tr o _ _ _, .aut o' => if o = o' then .eq (0, 0) (1, 0) else .fal
    | _, _ => .fal
  | _, .init => fun t => match t 0, t 1 with
    | .ini o _, .aut o' => if o = o' then .eq (0, 0) (1, 0) else .fal
    | _, _ => .fal
  | _, .final => fun t => match t 0, t 1 with
    | .fin o _, .aut o' => if o = o' then .eq (0, 0) (1, 0) else .fal
    | _, _ => .fal
  | _, .pos => fun t => match t 0 with
    | .pos _ => .tru
    | .lb _ => .tru
    | .top => .tru
    | _ => .fal
  | _, .le => fun t => leCond (t 0) (t 1)
  | _, .bit => fun t => match t 0, t 1 with
    | .aut _, .top => .tru
    | .tr _ σ _ _, .pos σ'' => if σ = σ'' then eq2 0 1 2 1 else .fal
    | .ini _ σ, .pos σ'' => if σ = σ'' then eq2 0 1 2 1 else .fal
    | .fin _ σ, .pos σ'' => if σ = σ'' then eq2 0 1 2 1 else .fal
    | _, _ => .fal
  | _, .lbit => fun t => match t 0, t 1 with
    | .tr _ _ c _, .lb i => if c.val.testBit i.val then .tru else .fal
    | _, _ => .fal
  | _, .tbit => fun t => match t 0, t 1 with
    | .tr _ _ _ σ', .pos σ'' => if σ' = σ'' then eq2 0 3 4 1 else .fal
    | _, _ => .fal

/-- The interpretation. -/
noncomputable def interp : RelFOInterpretation Cond.LIn Language.crpqCont OutTag 5 where
  relFormula R t := (relCond R t).toFormula
  domFormula t := (domCond t).toFormula

end Proof

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

section Sem

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A]

/-- The ambient minimum. -/
noncomputable def m0 (A : Type) [LinearOrder A] [Finite A] [Nonempty A] : A :=
  Classical.choose (Finite.exists_min (fun x : A => x))

omit [Language.wtile.Structure A] in
theorem m0_le [Finite A] [Nonempty A] (z : A) : m0 A ≤ z := Classical.choose_spec (Finite.exists_min (fun x : A => x)) z

omit [Language.wtile.Structure A] in
theorem amin_iff [Finite A] [Nonempty A] (a : A) : (∀ z, a ≤ z) ↔ a = m0 A :=
  ⟨fun h => le_antisymm (h _) (m0_le a), fun h z => h ▸ m0_le z⟩

/-- The output structure. -/
abbrev Out (A : Type) [Language.wtile.Structure A] [LinearOrder A] := interp.MapRel A

theorem dom_iff (t : OutTag) (w : Fin 5 → A) :
    (interp.domFormula t).Realize w ↔ (domCond t).eval w :=
  Cond.realize_toFormula w _

theorem relMap_iff {n : ℕ} (R : Language.crpqCont.Relations n) (xs : Fin n → Out A) :
    RelMap R xs ↔ (relCond R (fun i => (xs i).1.1)).eval (fun p => (xs p.1).1.2 p.2) :=
  Cond.realize_toFormula _ _

/-- The tag of an element. -/
abbrev tg (x : Out A) : OutTag := x.1.1
/-- The coordinates of an element. -/
abbrev co (x : Out A) : Fin 5 → A := x.1.2

theorem dom (x : Out A) : (domCond (tg x)).eval (co x) := (dom_iff _ _).mp x.2

/-- Being a position tag. -/
def IsPosTag : OutTag → Prop
  | .pos _ => True
  | .lb _ => True
  | .top => True
  | _ => False

theorem aut_iff (x : Out A) : RelMap Language.ccAut ![x] ↔ ∃ o, tg x = .aut o := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  cases t <;> simp [relCond, tg, co]

theorem isK_iff (x : Out A) : RelMap Language.ccIsK ![x] ↔ tg x = .aut .K := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  cases t with
  | aut o => cases o <;> simp [relCond, tg, co]
  | _ => simp [relCond, tg, co]

theorem pos_iff (x : Out A) : RelMap Language.ccPos ![x] ↔ IsPosTag (tg x) := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  cases t <;> simp [relCond, IsPosTag, tg, co]

theorem trans_iff (x a : Out A) : RelMap Language.ccTrans ![x, a] ↔
    ∃ o σ c σ', tg x = .tr o σ c σ' ∧ tg a = .aut o ∧ co x 0 = co a 0 := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases a with ⟨⟨t', w'⟩, ha⟩
  cases t <;> cases t' <;> simp [relCond, tg, co]
  split_ifs with h <;> simp_all [tg, co] <;> exact fun h' => absurd h'.symm h

theorem init_iff (x a : Out A) : RelMap Language.ccInit ![x, a] ↔
    ∃ o σ, tg x = .ini o σ ∧ tg a = .aut o ∧ co x 0 = co a 0 := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases a with ⟨⟨t', w'⟩, ha⟩
  cases t <;> cases t' <;> simp [relCond, tg, co]
  split_ifs with h <;> simp_all [tg, co] <;> exact fun h' => absurd h'.symm h

theorem final_iff (x a : Out A) : RelMap Language.ccFinal ![x, a] ↔
    ∃ o σ, tg x = .fin o σ ∧ tg a = .aut o ∧ co x 0 = co a 0 := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases a with ⟨⟨t', w'⟩, ha⟩
  cases t <;> cases t' <;> simp [relCond, tg, co]
  split_ifs with h <;> simp_all [tg, co] <;> exact fun h' => absurd h'.symm h

/-- The lexicographic order on keys. -/
def KeyLe (k k' : ℕ × A × A) : Prop := toLex (k.1, toLex k.2) ≤ toLex (k'.1, toLex k'.2)

theorem keyLe_iff (k k' : ℕ × A × A) :
    KeyLe k k' ↔ k.1 < k'.1 ∨ (k.1 = k'.1 ∧ (k.2.1 < k'.2.1 ∨ (k.2.1 = k'.2.1 ∧ k.2.2 ≤ k'.2.2))) := by
  unfold KeyLe
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]

theorem stIdx_lt (σ : StTag) : stIdx σ < Nat.card StTag := by
  unfold stIdx
  exact (Finite.equivFin StTag σ).isLt

variable [Finite A] [Nonempty A]

/-- The sort key of a position: positions are ordered lexicographically by their keys. -/
noncomputable def key (x : Out A) : ℕ × A × A :=
  match tg x with
  | .lb i => (i.val, m0 A, m0 A)
  | .pos σ => (3 + stIdx σ, co x 0, co x 1)
  | .top => (3 + Nat.card StTag, m0 A, m0 A)
  | _ => (0, m0 A, m0 A)

theorem coords_lb {x : Out A} {i : Fin 3} (h : tg x = .lb i) : ∀ j, co x j = m0 A := by
  have hd := dom x
  rw [h] at hd
  simp only [domCond, Cond.eval_and, Cond.eval_amin, amin_iff] at hd
  intro j
  fin_cases j <;> simp_all

theorem coords_top {x : Out A} (h : tg x = .top) : ∀ j, co x j = m0 A := by
  have hd := dom x
  rw [h] at hd
  simp only [domCond, Cond.eval_and, Cond.eval_amin, amin_iff] at hd
  intro j
  fin_cases j <;> simp_all

theorem coords_pos {x : Out A} {σ : StTag} (h : tg x = .pos σ) :
    co x 2 = m0 A ∧ co x 3 = m0 A ∧ co x 4 = m0 A := by
  have hd := dom x
  rw [h] at hd
  simpa only [domCond, Cond.eval_and, Cond.eval_amin, amin_iff] using hd

theorem coords_aut {x : Out A} {o : OTag} (h : tg x = .aut o) :
    (ownerC o).eval (co x) ∧ co x 1 = m0 A ∧ co x 2 = m0 A ∧ co x 3 = m0 A ∧ co x 4 = m0 A := by
  have hd := dom x
  rw [h] at hd
  simpa only [domCond, Cond.eval_and, Cond.eval_amin, amin_iff] using hd

theorem out_ext {x y : Out A} (ht : tg x = tg y) (hc : ∀ j, co x j = co y j) : x = y := by
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases y with ⟨⟨t', w'⟩, hy⟩
  simp only [tg, co] at ht hc
  subst ht
  have : w = w' := funext hc
  subst this
  rfl

theorem le_iff (x y : Out A) : RelMap Language.ccLe ![x, y] ↔
    IsPosTag (tg x) ∧ IsPosTag (tg y) ∧ KeyLe (key x) (key y) := by
  rw [relMap_iff, keyLe_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases y with ⟨⟨t', w'⟩, hy⟩
  have hx' := dom ⟨⟨t, w⟩, hx⟩
  have hy' := dom ⟨⟨t', w'⟩, hy⟩
  cases t <;> cases t' <;>
    simp [relCond, leCond, IsPosTag, key, tg, co, domCond, amin_iff] at hx' hy' ⊢
  case pos.pos σ σ' =>
    split_ifs with h1 h2
    · simp [h1]
    · subst h2
      simp [lexLe, lt_iff_le_and_ne]
    · simp only [Cond.eval_fal, false_iff, not_or, not_and]
      exact ⟨by omega, fun h => absurd (stIdx_injective h) h2⟩
  case pos.lb σ i => have := i.isLt; constructor <;> omega
  case pos.top σ => exact Or.inl (stIdx_lt σ)
  case lb.pos i σ => have := i.isLt; left; omega
  case lb.lb i j =>
    have key : (i ≤ j) ↔ (i.val < j.val ∨ i.val = j.val) := by
      rw [Fin.le_iff_val_le_val]; omega
    split_ifs with h
    · simpa using key.mp h
    · simpa using fun h' => h (key.mpr h')
  case lb.top i => have := i.isLt; left; omega
  case top.pos σ =>
    have := stIdx_lt σ
    exact ⟨by omega, fun h => by omega⟩
  case top.lb i => have := i.isLt; constructor <;> omega

/-- A state position. -/
noncomputable def mkPos (σ : StTag) (u1 u2 : A) : Out A :=
  ⟨(.pos σ, ![u1, u2, m0 A, m0 A, m0 A]), by
    rw [dom_iff]; simp [domCond, amin_iff]⟩

/-- A letter-bit position. -/
noncomputable def mkLb (i : Fin 3) : Out A :=
  ⟨(.lb i, fun _ => m0 A), by rw [dom_iff]; simp [domCond, amin_iff]⟩

/-- The top position. -/
noncomputable def mkTop : Out A :=
  ⟨(.top, fun _ => m0 A), by rw [dom_iff]; simp [domCond, amin_iff]⟩

/-- The automaton of an owner. -/
noncomputable def mkAut (o : OTag) (y : A) (hy : (ownerC o).eval ![y, m0 A, m0 A, m0 A, m0 A]) :
    Out A :=
  ⟨(.aut o, ![y, m0 A, m0 A, m0 A, m0 A]), by rw [dom_iff]; simp [domCond, amin_iff]; exact hy⟩

theorem bit_iff (x p : Out A) : RelMap Language.ccBit ![x, p] ↔
    (∃ o, tg x = .aut o) ∧ tg p = .top ∨
    (∃ σ, IsPosTag (tg p) ∧ tg p = .pos σ ∧ co p 0 = co x 1 ∧ co p 1 = co x 2 ∧
      ((∃ o c σ', tg x = .tr o σ c σ') ∨ (∃ o, tg x = .ini o σ) ∨ (∃ o, tg x = .fin o σ))) := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases p with ⟨⟨t', w'⟩, hy⟩
  cases t <;> cases t' <;> simp [relCond, eq2, tg, co, IsPosTag]
  all_goals split_ifs with h <;> simp_all [eq_comm]

theorem lbit_iff (x p : Out A) : RelMap Language.ccLbit ![x, p] ↔
    ∃ o σ c σ' i, tg x = .tr o σ c σ' ∧ tg p = .lb i ∧ c.val.testBit i.val := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases p with ⟨⟨t', w'⟩, hy⟩
  cases t <;> cases t' <;> simp [relCond, tg, co]
  split_ifs with h <;> simp_all

theorem tbit_iff (x p : Out A) : RelMap Language.ccTbit ![x, p] ↔
    ∃ o σ c σ', tg x = .tr o σ c σ' ∧ tg p = .pos σ' ∧ co p 0 = co x 3 ∧ co p 1 = co x 4 := by
  rw [relMap_iff]
  rcases x with ⟨⟨t, w⟩, hx⟩
  rcases p with ⟨⟨t', w'⟩, hy⟩
  cases t <;> cases t' <;> simp [relCond, eq2, tg, co]
  split_ifs with h <;> simp_all [eq_comm]

theorem ownerC_eval (o : OTag) (w : Fin 5 → A) :
    (ownerC o).eval w ↔ (o ≠ .Ly → w 0 = m0 A) := by
  cases o <;> simp [ownerC, amin_iff]

/-- The owner of an entry. -/
noncomputable def owner (o : OTag) (x : Out A) (h : (ownerC o).eval (co x)) : Out A :=
  mkAut o (co x 0) (by rw [ownerC_eval] at h ⊢; simpa using h)

theorem tg_owner (o : OTag) (x : Out A) (h) : tg (owner o x h) = .aut o := rfl
theorem co_owner (o : OTag) (x : Out A) (h) : co (owner o x h) 0 = co x 0 := rfl

theorem ownerC_of_tr {x : Out A} {o σ c σ'} (h : tg x = .tr o σ c σ') : (ownerC o).eval (co x) := by
  have hd := dom x
  rw [h] at hd
  exact hd.1

theorem ownerC_of_ini {x : Out A} {o σ} (h : tg x = .ini o σ) : (ownerC o).eval (co x) := by
  have hd := dom x
  rw [h] at hd
  exact hd.1

theorem ownerC_of_fin {x : Out A} {o σ} (h : tg x = .fin o σ) : (ownerC o).eval (co x) := by
  have hd := dom x
  rw [h] at hd
  exact hd.1

theorem aut_ext {x y : Out A} {o : OTag} (hx : tg x = .aut o) (hy : tg y = .aut o)
    (h0 : co x 0 = co y 0) : x = y := by
  obtain ⟨-, h1, h2, h3, h4⟩ := coords_aut hx
  obtain ⟨-, h1', h2', h3', h4'⟩ := coords_aut hy
  refine out_ext (hx.trans hy.symm) fun j => ?_
  fin_cases j <;> simp_all

theorem key_inj {x y : Out A} (hx : IsPosTag (tg x)) (hy : IsPosTag (tg y)) (h : key x = key y) :
    x = y := by
  rcases x with ⟨⟨t, w⟩, hxd⟩
  rcases y with ⟨⟨t', w'⟩, hyd⟩
  have cx := @coords_lb A _ _ _ _ ⟨⟨t, w⟩, hxd⟩
  have cy := @coords_lb A _ _ _ _ ⟨⟨t', w'⟩, hyd⟩
  have tx := @coords_top A _ _ _ _ ⟨⟨t, w⟩, hxd⟩
  have ty := @coords_top A _ _ _ _ ⟨⟨t', w'⟩, hyd⟩
  have px := @coords_pos A _ _ _ _ ⟨⟨t, w⟩, hxd⟩
  have py := @coords_pos A _ _ _ _ ⟨⟨t', w'⟩, hyd⟩
  simp only [tg, co] at cx cy tx ty px py
  cases t <;> cases t' <;> simp [IsPosTag, key, tg, co] at hx hy h
  case pos.pos σ σ' =>
    obtain ⟨h1, h2, h3⟩ := h
    have := stIdx_injective h1
    subst this
    obtain ⟨a2, a3, a4⟩ := px rfl
    obtain ⟨b2, b3, b4⟩ := py rfl
    refine out_ext (x := ⟨⟨_, w⟩, hxd⟩) (y := ⟨⟨_, w'⟩, hyd⟩) rfl ?_
    intro j
    fin_cases j <;> simp_all [co]
  case lb.lb i j =>
    have := Fin.ext h
    subst this
    refine out_ext (x := ⟨⟨_, w⟩, hxd⟩) (y := ⟨⟨_, w'⟩, hyd⟩) rfl ?_
    intro j
    simp [co, cx rfl j, cy rfl j]
  case top.top =>
    refine out_ext (x := ⟨⟨_, w⟩, hxd⟩) (y := ⟨⟨_, w'⟩, hyd⟩) rfl ?_
    intro j
    simp [co, tx rfl j, ty rfl j]
  all_goals exfalso
  all_goals first
    | (rename_i σ i; have := stIdx_lt σ; have := i.isLt; omega)
    | (rename_i i σ; have := stIdx_lt σ; have := i.isLt; omega)
    | (rename_i σ; have := stIdx_lt σ; omega)
    | (rename_i i; have := i.isLt; omega)

end Sem

end Proof
