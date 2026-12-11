import Spec
import Proof.Guards
import Proof.Events

/-!
# Evaluation of guards and predicates on their token streams

The tokens of `Spec.encClockCond` and `Spec.encPred` are mirrored by the inductive types `CTok`
and `PTok`, whose `enc_inductive` encodings give the same words, so that case analysis on tokens
has polynomial-time rules. A guard or a predicate is evaluated by a fold over its reversed token
stream with a stack of Booleans.
-/

namespace Memb

open Turing.MultiTapeTM Problem Spec

inductive CTok
  | top
  | atom (z : ℕ) (op : Cmp) (num den : ℕ)
  | and
  | or

enc_inductive encCTok : CTok where
  | top
  | atom : encNat, encCmp, encNat, encNat
  | and
  | or

def toCTok : ClockTok → CTok
  | Sum.inl () => .top
  | Sum.inr (Sum.inl (z, op, num, den)) => .atom z op num den
  | Sum.inr (Sum.inr (Sum.inl ())) => .and
  | Sum.inr (Sum.inr (Sum.inr ())) => .or

theorem encCTok_toCTok (t : ClockTok) : encCTok (toCTok t) = encClockCondTokenEncoding t := by
  rcases t with ⟨⟩ | ⟨z, op, num, den⟩ | ⟨⟩ | ⟨⟩ <;> rfl

inductive PTok
  | top
  | typeIs (R : ℕ)
  | attr (a : ℕ × Cmp × ℤ × ℕ)
  | inter
  | compl

enc_inductive encPTok : PTok where
  | top
  | typeIs : encNat
  | attr : (encPair encNat (encPair encCmp (encPair encIntBin encNat)))
  | inter
  | compl

def toPTok : PredTok → PTok
  | Sum.inl () => .top
  | Sum.inr (Sum.inl R) => .typeIs R
  | Sum.inr (Sum.inr (Sum.inl a)) => .attr a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .inter
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .compl

theorem encPTok_toPTok (t : PredTok) : encPTok (toPTok t) = encPredTokenEncoding t := by
  rcases t with ⟨⟩ | R | a | ⟨⟩ | ⟨⟩ <;> rfl

def ctoks (γ : ClockCond) : List CTok := (encClockCond_tokens γ).map toCTok

def ptoks (P : Pred) : List PTok := (encPred_tokens P).map toPTok

theorem ctoks_top : ctoks .top = [.top] := by simp [ctoks, encClockCond_tokens, toCTok]
theorem ctoks_atom (z : ℕ) (op : Cmp) (num den : ℕ) :
    ctoks (.atom z op num den) = [.atom z op num den] := by
  simp [ctoks, encClockCond_tokens, toCTok]
theorem ctoks_and (a b : ClockCond) : ctoks (.and a b) = .and :: (ctoks a ++ ctoks b) := by
  simp [ctoks, encClockCond_tokens, toCTok]
theorem ctoks_or (a b : ClockCond) : ctoks (.or a b) = .or :: (ctoks a ++ ctoks b) := by
  simp [ctoks, encClockCond_tokens, toCTok]

theorem ptoks_top : ptoks .top = [.top] := by simp [ptoks, encPred_tokens, toPTok]
theorem ptoks_typeIs (R : ℕ) : ptoks (.typeIs R) = [.typeIs R] := by
  simp [ptoks, encPred_tokens, toPTok]
theorem ptoks_attr (A : ℕ) (op : Cmp) (num : ℤ) (den : ℕ) :
    ptoks (.attr A op num den) = [.attr (A, op, num, den)] := by
  simp [ptoks, encPred_tokens, toPTok]
theorem ptoks_inter (a b : Pred) : ptoks (.inter a b) = .inter :: (ptoks a ++ ptoks b) := by
  simp [ptoks, encPred_tokens, toPTok]
theorem ptoks_compl (a : Pred) : ptoks (.compl a) = .compl :: ptoks a := by
  simp [ptoks, encPred_tokens, toPTok]

/-! ### Folds with a stack -/

/-- One step of the evaluation of clock tokens in reverse order. -/
def stepC (f : ℕ × Cmp × ℕ × ℕ → Bool) (st : List Bool) (t : CTok) : List Bool :=
  encCTok_elim t (fun _ => true :: st) (fun a => f a :: st)
    (fun _ => (st.headD false && st.tail.headD false) :: st.tail.tail)
    (fun _ => (st.headD false || st.tail.headD false) :: st.tail.tail)

def evalC (f : ℕ × Cmp × ℕ × ℕ → Bool) : ClockCond → Bool
  | .top => true
  | .atom z op num den => f (z, op, num, den)
  | .and a b => evalC f a && evalC f b
  | .or a b => evalC f a || evalC f b

theorem fold_ctoks (f : ℕ × Cmp × ℕ × ℕ → Bool) (γ : ClockCond) (st : List Bool) :
    (ctoks γ).reverse.foldl (stepC f) st = evalC f γ :: st := by
  induction γ generalizing st with
  | top => rw [ctoks_top]; rfl
  | atom z op num den => rw [ctoks_atom]; rfl
  | and a b iha ihb =>
    rw [ctoks_and, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      ihb, iha]
    rfl
  | or a b iha ihb =>
    rw [ctoks_or, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      ihb, iha]
    rfl

def evalCT (f : ℕ × Cmp × ℕ × ℕ → Bool) (toks : List CTok) : Bool :=
  (toks.reverse.foldl (stepC f) []).headD false

theorem evalCT_ctoks (f : ℕ × Cmp × ℕ × ℕ → Bool) (γ : ClockCond) :
    evalCT f (ctoks γ) = evalC f γ := by
  rw [evalCT, fold_ctoks]; rfl

/-- The atoms of a clock token. -/
def ctokAtoms (t : CTok) : List (ℕ × Cmp × ℕ × ℕ) :=
  encCTok_elim t (fun _ => []) (fun a => [a]) (fun _ => []) (fun _ => [])

theorem atoms_ctoks (γ : ClockCond) : (ctoks γ).flatMap ctokAtoms = γ.atoms := by
  induction γ with
  | top => rw [ctoks_top]; rfl
  | atom z op num den => rw [ctoks_atom]; rfl
  | and a b iha ihb =>
    rw [ctoks_and, List.flatMap_cons, List.flatMap_append, iha, ihb]; rfl
  | or a b iha ihb =>
    rw [ctoks_or, List.flatMap_cons, List.flatMap_append, iha, ihb]; rfl

/-- One step of the evaluation of predicate tokens in reverse order. -/
def stepP (f : ℕ → Bool) (g : ℕ × Cmp × ℤ × ℕ → Bool) (st : List Bool) (t : PTok) : List Bool :=
  encPTok_elim t (fun _ => true :: st) (fun R => f R :: st) (fun a => g a :: st)
    (fun _ => (st.headD false && st.tail.headD false) :: st.tail.tail)
    (fun _ => (!st.headD false) :: st.tail)

def evalP (f : ℕ → Bool) (g : ℕ × Cmp × ℤ × ℕ → Bool) : Pred → Bool
  | .top => true
  | .typeIs R => f R
  | .attr A op num den => g (A, op, num, den)
  | .inter a b => evalP f g a && evalP f g b
  | .compl a => !evalP f g a

theorem fold_ptoks (f : ℕ → Bool) (g : ℕ × Cmp × ℤ × ℕ → Bool) (P : Pred) (st : List Bool) :
    (ptoks P).reverse.foldl (stepP f g) st = evalP f g P :: st := by
  induction P generalizing st with
  | top => rw [ptoks_top]; rfl
  | typeIs R => rw [ptoks_typeIs]; rfl
  | attr A op num den => rw [ptoks_attr]; rfl
  | inter a b iha ihb =>
    rw [ptoks_inter, List.reverse_cons, List.reverse_append, List.foldl_append, List.foldl_append,
      ihb, iha]
    rfl
  | compl a ih =>
    rw [ptoks_compl, List.reverse_cons, List.foldl_append, ih]
    rfl

def evalPT (f : ℕ → Bool) (g : ℕ × Cmp × ℤ × ℕ → Bool) (toks : List PTok) : Bool :=
  (toks.reverse.foldl (stepP f g) []).headD false

theorem evalPT_ptoks (f : ℕ → Bool) (g : ℕ × Cmp × ℤ × ℕ → Bool) (P : Pred) :
    evalPT f g (ptoks P) = evalP f g P := by
  rw [evalPT, fold_ptoks]; rfl

/-- The attribute atoms and the types of a predicate token. -/
def ptokAttrs (t : PTok) : List (ℕ × Cmp × ℤ × ℕ) :=
  encPTok_elim t (fun _ => []) (fun _ => []) (fun a => [a]) (fun _ => []) (fun _ => [])

def ptokTypes (t : PTok) : List ℕ :=
  encPTok_elim t (fun _ => []) (fun R => [R]) (fun _ => []) (fun _ => []) (fun _ => [])

theorem attrs_ptoks (P : Pred) : (ptoks P).flatMap ptokAttrs = P.attrs := by
  induction P with
  | top => rw [ptoks_top]; rfl
  | typeIs R => rw [ptoks_typeIs]; rfl
  | attr A op num den => rw [ptoks_attr]; rfl
  | inter a b iha ihb =>
    rw [ptoks_inter, List.flatMap_cons, List.flatMap_append, iha, ihb]; rfl
  | compl a ih => rw [ptoks_compl, List.flatMap_cons, ih]; rfl

theorem types_ptoks (P : Pred) : (ptoks P).flatMap ptokTypes = P.types := by
  induction P with
  | top => rw [ptoks_top]; rfl
  | typeIs R => rw [ptoks_typeIs]; rfl
  | attr A op num den => rw [ptoks_attr]; rfl
  | inter a b iha ihb =>
    rw [ptoks_inter, List.flatMap_cons, List.flatMap_append, iha, ihb]; rfl
  | compl a ih => rw [ptoks_compl, List.flatMap_cons, ih]; rfl

/-! ### Semantics of the evaluations -/

theorem evalC_iff {ν : Valuation} (f : ℕ × Cmp × ℕ × ℕ → Bool) (γ : ClockCond)
    (hf : ∀ a ∈ γ.atoms, f a = true ↔
      ∃ v, ν a.1 = some v ∧ a.2.1.holds v ((a.2.2.1 : ℚ) / a.2.2.2)) :
    evalC f γ = true ↔ ClockCond.eval ν γ := by
  induction γ with
  | top => simp [evalC, ClockCond.eval]
  | atom z op num den => exact hf _ (by simp [ClockCond.atoms])
  | and a b iha ihb =>
    simp only [evalC, Bool.and_eq_true, ClockCond.eval]
    rw [iha (fun x hx => hf x (by simp [ClockCond.atoms, hx])),
      ihb (fun x hx => hf x (by simp [ClockCond.atoms, hx]))]
  | or a b iha ihb =>
    simp only [evalC, Bool.or_eq_true, ClockCond.eval]
    rw [iha (fun x hx => hf x (by simp [ClockCond.atoms, hx])),
      ihb (fun x hx => hf x (by simp [ClockCond.atoms, hx]))]

theorem evalP_iff {e : Event} (f : ℕ → Bool) (g : ℕ × Cmp × ℤ × ℕ → Bool)
    (hf : ∀ R, f R = true ↔ e.type = R)
    (P : Pred)
    (hg' : ∀ a ∈ P.attrs, g a = true ↔
      ∃ v, e.val a.1 = some v ∧ a.2.1.holds v ((a.2.2.1 : ℚ) / a.2.2.2)) :
    evalP f g P = true ↔ Pred.Sat e P := by
  induction P with
  | top => simp [evalP, Pred.Sat]
  | typeIs R => exact hf R
  | attr A op num den => exact hg' _ (by simp [Pred.attrs])
  | inter a b iha ihb =>
    simp only [evalP, Bool.and_eq_true, Pred.Sat]
    rw [iha (fun x hx => hg' x (by simp [Pred.attrs, hx])),
      ihb (fun x hx => hg' x (by simp [Pred.attrs, hx]))]
  | compl a ih =>
    simp only [evalP, Bool.not_eq_true', Pred.Sat]
    rw [← ih (fun x hx => hg' x (by simp [Pred.attrs, hx]))]
    simp

end Memb
