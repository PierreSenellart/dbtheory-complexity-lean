import Proof.SoundMain
import Proof.FOReal3

/-!
# The SO(TC) specification: block, vocabularies, and reading of assignments
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

/-- The relation variables of the walk. -/
inductive RV where
  | D | E | T | Act | Par | Pend | Th
  deriving DecidableEq

instance : Fintype RV :=
  ⟨⟨{.D, .E, .T, .Act, .Par, .Pend, .Th}, by decide⟩, fun x => by cases x <;> decide⟩

def RV.arity : RV → ℕ
  | .D => 2 | .E => 4 | .T => 2 | .Act => 1 | .Par => 2 | .Pend => 1 | .Th => 3

/-- The block of the walk. -/
def blk : SOBlock where
  ι := RV
  arity := RV.arity

abbrev L₁ : FirstOrder.Language.{0, 0} := Spec.L.sum blk.lang
abbrev L₂ : FirstOrder.Language.{0, 0} := L₁.sum blk.lang

/-- A relation variable as a symbol of the block's vocabulary. -/
def bsym (i : RV) : blk.lang.Relations i.arity := ⟨i, rfl⟩

/-- The symbols of the source and target sentences. -/
def S₁ : Syms L₁ where
  lt := Sum.inl ltSym
  kd κ := Sum.inl (kindSym κ)
  one := Sum.inl oneSym
  D := Sum.inr (bsym .D)
  E := Sum.inr (bsym .E)
  T := Sum.inr (bsym .T)
  Act := Sum.inr (bsym .Act)
  Par := Sum.inr (bsym .Par)
  Pend := Sum.inr (bsym .Pend)
  Th := Sum.inr (bsym .Th)

/-- The symbols of the current state in the step sentence. -/
def S₂c : Syms L₂ where
  lt := Sum.inl (Sum.inl ltSym)
  kd κ := Sum.inl (Sum.inl (kindSym κ))
  one := Sum.inl (Sum.inl oneSym)
  D := Sum.inl (Sum.inr (bsym .D))
  E := Sum.inl (Sum.inr (bsym .E))
  T := Sum.inl (Sum.inr (bsym .T))
  Act := Sum.inl (Sum.inr (bsym .Act))
  Par := Sum.inl (Sum.inr (bsym .Par))
  Pend := Sum.inl (Sum.inr (bsym .Pend))
  Th := Sum.inl (Sum.inr (bsym .Th))

/-- The symbols of the next state in the step sentence. -/
def S₂n : Syms L₂ where
  lt := Sum.inl (Sum.inl ltSym)
  kd κ := Sum.inl (Sum.inl (kindSym κ))
  one := Sum.inl (Sum.inl oneSym)
  D := Sum.inr (bsym .D)
  E := Sum.inr (bsym .E)
  T := Sum.inr (bsym .T)
  Act := Sum.inr (bsym .Act)
  Par := Sum.inr (bsym .Par)
  Pend := Sum.inr (bsym .Pend)
  Th := Sum.inr (bsym .Th)

/-- The word structure of a token string on its positions. -/
@[instance_reducible]
def wsStr (l : List Token) : Spec.L.Structure (Fin l.length) where
  funMap f := isEmptyElim f
  RelMap R x := wordRel l R x = true

section Lift

variable {n : ℕ}

/-- The relations of an assignment, on natural-number positions. -/
def lift (ρ : blk.Assignment (Fin n)) : St where
  D p q := ∃ hp : p < n, ∃ hq : q < n, ρ RV.D ![⟨p, hp⟩, ⟨q, hq⟩]
  E a b c d := ∃ ha : a < n, ∃ hb : b < n, ∃ hc : c < n, ∃ hd : d < n,
    ρ RV.E ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]
  T p q := ∃ hp : p < n, ∃ hq : q < n, ρ RV.T ![⟨p, hp⟩, ⟨q, hq⟩]
  Act p := ∃ hp : p < n, ρ RV.Act ![⟨p, hp⟩]
  Par p q := ∃ hp : p < n, ∃ hq : q < n, ρ RV.Par ![⟨p, hp⟩, ⟨q, hq⟩]
  Pend p := ∃ hp : p < n, ρ RV.Pend ![⟨p, hp⟩]
  Th a b c := ∃ ha : a < n, ∃ hb : b < n, ∃ hc : c < n, ρ RV.Th ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]

/-- The assignment holding the given relations. -/
def unlift (σ : St) : blk.Assignment (Fin n)
  | .D, x => let y : Fin 2 → Fin n := x; σ.D (y 0) (y 1)
  | .E, x => let y : Fin 4 → Fin n := x; σ.E (y 0) (y 1) (y 2) (y 3)
  | .T, x => let y : Fin 2 → Fin n := x; σ.T (y 0) (y 1)
  | .Act, x => let y : Fin 1 → Fin n := x; σ.Act (y 0)
  | .Par, x => let y : Fin 2 → Fin n := x; σ.Par (y 0) (y 1)
  | .Pend, x => let y : Fin 1 → Fin n := x; σ.Pend (y 0)
  | .Th, x => let y : Fin 3 → Fin n := x; σ.Th (y 0) (y 1) (y 2)

theorem bounded_lift {l : List Token} (ρ : blk.Assignment (Fin l.length)) : Bounded l (lift ρ) :=
  ⟨fun _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun _ _ _ _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩,
    fun _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun _ ⟨h1, _⟩ => h1, fun _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
    fun _ ⟨h1, _⟩ => h1, fun _ _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩⟩

theorem lift_unlift {l : List Token} {σ : St} (hb : Bounded l σ) :
    lift (unlift (n := l.length) σ) = σ := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  cases σ with
  | mk D E T Act Par Pend Th =>
  simp only [lift, unlift, St.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext <;> apply propext
  · exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(b1 _ _ h).1, (b1 _ _ h).2, h⟩⟩
  · exact ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨(b2 _ _ _ _ h).1, (b2 _ _ _ _ h).2.1,
      (b2 _ _ _ _ h).2.2.1, (b2 _ _ _ _ h).2.2.2, h⟩⟩
  · exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(b3 _ _ h).1, (b3 _ _ h).2, h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨b4 _ h, h⟩⟩
  · exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(b5 _ _ h).1, (b5 _ _ h).2, h⟩⟩
  · exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨b6 _ h, h⟩⟩
  · exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨(b7 _ _ _ h).1, (b7 _ _ _ h).2.1,
      (b7 _ _ _ h).2.2, h⟩⟩

end Lift

section Interp

variable (l : List Token)

theorem ws_lt (i j : Fin l.length) : @RelMap Spec.L _ (wsStr l) 2 ltSym ![i, j] ↔ i.val < j.val := by
  change wordRel l Rel.lt ![i, j] = true ↔ _
  simp [wordRel]

theorem ws_kd (κ : Kind) (i : Fin l.length) :
    @RelMap Spec.L _ (wsStr l) 1 (kindSym κ) ![i] ↔ kk l i.val = κ := by
  change wordRel l (Rel.kind κ) ![i] = true ↔ _
  simp [wordRel, kk_eq i.2]

theorem ws_one (i : Fin l.length) : @RelMap Spec.L _ (wsStr l) 1 oneSym ![i] ↔ bt l i.val := by
  change wordRel l Rel.one ![i] = true ↔ _
  simp [wordRel, bt, tk_eq i.2]

theorem fin_eta2 {n : ℕ} (i j : Fin n) : (![⟨i.val, i.2⟩, ⟨j.val, j.2⟩] : Fin 2 → Fin n) = ![i, j] := rfl

theorem interp₁ (ρ : blk.Assignment (Fin l.length)) :
    Interp S₁ l (lift ρ) (@SOBlock.structure₁ Spec.L blk (Fin l.length) (wsStr l) ρ) := by
  letI := wsStr l
  refine ⟨fun i j => ws_lt l i j, fun κ i => ws_kd l κ i, fun i => ws_one l i, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro a b c d; exact ⟨fun h => ⟨a.2, b.2, c.2, d.2, h⟩, fun ⟨_, _, _, _, h⟩ => h⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro i; exact ⟨fun h => ⟨i.2, h⟩, fun ⟨_, h⟩ => h⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro i; exact ⟨fun h => ⟨i.2, h⟩, fun ⟨_, h⟩ => h⟩
  · intro a b c; exact ⟨fun h => ⟨a.2, b.2, c.2, h⟩, fun ⟨_, _, _, h⟩ => h⟩

theorem interp₂c (ρ σ : blk.Assignment (Fin l.length)) :
    Interp S₂c l (lift ρ) (@SOBlock.structure₂ Spec.L blk (Fin l.length) (wsStr l) ρ σ) := by
  letI := wsStr l
  refine ⟨fun i j => ws_lt l i j, fun κ i => ws_kd l κ i, fun i => ws_one l i, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro a b c d; exact ⟨fun h => ⟨a.2, b.2, c.2, d.2, h⟩, fun ⟨_, _, _, _, h⟩ => h⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro i; exact ⟨fun h => ⟨i.2, h⟩, fun ⟨_, h⟩ => h⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro i; exact ⟨fun h => ⟨i.2, h⟩, fun ⟨_, h⟩ => h⟩
  · intro a b c; exact ⟨fun h => ⟨a.2, b.2, c.2, h⟩, fun ⟨_, _, _, h⟩ => h⟩

theorem interp₂n (ρ σ : blk.Assignment (Fin l.length)) :
    Interp S₂n l (lift σ) (@SOBlock.structure₂ Spec.L blk (Fin l.length) (wsStr l) ρ σ) := by
  letI := wsStr l
  refine ⟨fun i j => ws_lt l i j, fun κ i => ws_kd l κ i, fun i => ws_one l i, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro a b c d; exact ⟨fun h => ⟨a.2, b.2, c.2, d.2, h⟩, fun ⟨_, _, _, _, h⟩ => h⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro i; exact ⟨fun h => ⟨i.2, h⟩, fun ⟨_, h⟩ => h⟩
  · intro i j; exact ⟨fun h => ⟨i.2, j.2, h⟩, fun ⟨_, _, h⟩ => h⟩
  · intro i; exact ⟨fun h => ⟨i.2, h⟩, fun ⟨_, h⟩ => h⟩
  · intro a b c; exact ⟨fun h => ⟨a.2, b.2, c.2, h⟩, fun ⟨_, _, _, h⟩ => h⟩

end Interp

end FCD
