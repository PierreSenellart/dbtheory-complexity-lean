import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# A wrapper around a Mathlib stack machine with binary input and output

The wrapper reads its input over `Option Bool`, translating `some b` to `true, b` and `none` to
`false` (the framing of the binary encodings), runs the inner machine, and translates its
binary output back.
-/

namespace Thm57.Wrap

open Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (T : FinTM2) (eqIn : T.Γ T.k₀ ≃ Bool) (eqOut : T.Γ T.k₁ ≃ Bool)

/-- Stacks: those of `T`, plus the new input (`false`) and output (`true`) stacks. -/
abbrev K := T.K ⊕ Bool

/-- Stack alphabets. -/
abbrev Γw : K T → Type
  | .inl k => T.Γ k
  | .inr _ => Option Bool

/-- Labels of the extra phases. -/
inductive Ph | pre1 | pre2 | post1 | post1b | post2
  deriving DecidableEq

instance : Fintype Ph := ⟨{.pre1, .pre2, .post1, .post1b, .post2}, by intro x; cases x <;> simp⟩

abbrev Λw := T.Λ ⊕ Ph

abbrev σw := T.σ × Option (Option Bool)

abbrev Stm := TM2.Stmt (Γw T) (Λw T) (σw T)

/-- The new input stack. -/
abbrev I : K T := .inr false
/-- The new output stack. -/
abbrev O : K T := .inr true

variable {T} in
/-- Statements of `T`, acting on the first component of the state; halting goes to `post1`. -/
def liftStmt : TM2.Stmt T.Γ T.Λ T.σ → Stm T
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftStmt q)
  | .peek k f q => .peek (.inl k) (fun v a => (f v.1 a, v.2)) (liftStmt q)
  | .pop k f q => .pop (.inl k) (fun v a => (f v.1 a, v.2)) (liftStmt q)
  | .load f q => .load (fun v => (f v.1, v.2)) (liftStmt q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStmt q₁) (liftStmt q₂)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .post1)

/-- Reset the scratch register. -/
def reset (q : Stm T) : Stm T := .load (fun v => (v.1, none)) q

def gotoP (p : Ph) : Stm T := .goto (fun _ => .inr p)

/-- The program of the wrapper. -/
def prog : Λw T → Stm T
  | .inl l => liftStmt (T.m l)
  | .inr .pre1 => .pop (I T) (fun v a => (v.1, a))
      (.branch (fun v => v.2.isNone) (gotoP T .pre2)
        (.branch (fun v => v.2 == some none)
          (.push (O T) (fun _ => some false) (reset T (gotoP T .pre1)))
          (.push (O T) (fun _ => some true) (.push (O T) (fun v => v.2.getD none)
            (reset T (gotoP T .pre1))))))
  | .inr .pre2 => .pop (O T) (fun v a => (v.1, a))
      (.branch (fun v => v.2.isNone) (.goto fun _ => .inl T.main)
        (.push (.inl T.k₀) (fun v => eqIn.symm ((v.2.getD none).getD false))
          (reset T (gotoP T .pre2))))
  | .inr .post1 => .pop (.inl T.k₁) (fun v a => (v.1, a.map fun g => some (eqOut g)))
      (.branch (fun v => v.2.isNone) (gotoP T .post2)
        (.branch (fun v => v.2 == some (some true)) (reset T (gotoP T .post1b))
          (.push (I T) (fun _ => none) (reset T (gotoP T .post1)))))
  | .inr .post1b => .pop (.inl T.k₁) (fun v a => (v.1, a.map fun g => some (eqOut g)))
      (.push (I T) (fun v => some ((v.2.getD none).getD false)) (reset T (gotoP T .post1)))
  | .inr .post2 => .pop (I T) (fun v a => (v.1, a))
      (.branch (fun v => v.2.isNone) .halt
        (.push (O T) (fun v => v.2.getD none) (reset T (gotoP T .post2))))

/-- The wrapper machine. -/
def W : FinTM2 where
  K := K T
  k₀ := I T
  k₁ := O T
  Γ := Γw T
  Λ := Λw T
  main := .inr .pre1
  σ := σw T
  initialState := (T.initialState, none)
  Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
  m := prog T eqIn eqOut

/-! ### Stacks -/

variable {T}

/-- Stacks of the wrapper from stacks of `T` and the two new stacks. -/
def embed (S : ∀ k, List (T.Γ k)) (i o : List (Option Bool)) : ∀ k : K T, List (Γw T k)
  | .inl k => S k
  | .inr false => i
  | .inr true => o

@[simp] theorem embed_I (S : ∀ k, List (T.Γ k)) (i o : List (Option Bool)) :
    embed S i o (I T) = i := rfl
@[simp] theorem embed_O (S : ∀ k, List (T.Γ k)) (i o : List (Option Bool)) :
    embed S i o (O T) = o := rfl
@[simp] theorem embed_inl (S : ∀ k, List (T.Γ k)) (i o : List (Option Bool)) (k : T.K) :
    embed S i o (.inl k) = S k := rfl

theorem embed_update_inl (S : ∀ k, List (T.Γ k)) (i o : List (Option Bool)) (k : T.K)
    (x : List (T.Γ k)) :
    Function.update (embed S i o) (.inl k) x = embed (Function.update S k x) i o := by
  funext j
  rcases j with j | (_ | _)
  · by_cases h : j = k
    · subst h; simp [Function.update, embed]
    · simp [Function.update, embed, h]
  · simp [Function.update, embed]
  · simp [Function.update, embed]

theorem embed_update_I (S : ∀ k, List (T.Γ k)) (i o x : List (Option Bool)) :
    Function.update (embed S i o) (I T) x = embed S x o := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, embed]

theorem embed_update_O (S : ∀ k, List (T.Γ k)) (i o x : List (Option Bool)) :
    Function.update (embed S i o) (O T) x = embed S i x := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, embed]

/-- The configuration of the wrapper simulating a configuration of `T`. -/
def liftC (c : TM2.Cfg T.Γ T.Λ T.σ) (s : Option (Option Bool)) (i o : List (Option Bool)) :
    TM2.Cfg (Γw T) (Λw T) (σw T) :=
  ⟨some (c.l.elim (.inr .post1) .inl), (c.var, s), embed c.stk i o⟩

theorem stepAux_lift (q : TM2.Stmt T.Γ T.Λ T.σ) (v : T.σ) (s : Option (Option Bool))
    (S : ∀ k, List (T.Γ k)) (i o : List (Option Bool)) :
    TM2.stepAux (liftStmt q) (v, s) (embed S i o) = liftC (TM2.stepAux q v S) s i o := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [show (f v :: embed S i o (.inl k) : List (Γw T (.inl k))) = (f v :: S k : List (T.Γ k))
      from rfl, embed_update_inl, ih]
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux]
    rw [show ((embed S i o (.inl k)).tail : List (Γw T (.inl k))) = ((S k).tail : List (T.Γ k))
      from rfl, embed_update_inl]
    exact ih _ _
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases f v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

/-! ### Running the phases -/

/-- The framing of a symbol. -/
def tau : Option Bool → List Bool
  | some b => [true, b]
  | none => [false]

abbrev Cfgw := TM2.Cfg (Γw T) (Λw T) (σw T)

def stepW : Cfgw (T := T) → Option (Cfgw (T := T)) := TM2.step (prog T eqIn eqOut)

theorem W_step : (W T eqIn eqOut).step = stepW eqIn eqOut := rfl

/-- One step. -/
def one {c c' : Cfgw (T := T)} (h : stepW eqIn eqOut c = some c') :
    StateTransition.EvalsToInTime (stepW eqIn eqOut) c (some c') 1 :=
  ⟨⟨1, by simp [h, flip]⟩, le_rfl⟩

def trans' {a b : Cfgw (T := T)} {c : Option (Cfgw (T := T))} {m₁ m₂ : ℕ}
    (h₁ : StateTransition.EvalsToInTime (stepW eqIn eqOut) a (some b) m₁)
    (h₂ : StateTransition.EvalsToInTime (stepW eqIn eqOut) b c m₂) :
    StateTransition.EvalsToInTime (stepW eqIn eqOut) a c (m₁ + m₂) := by
  have := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂
  rwa [Nat.add_comm] at this

def cast' {a : Cfgw (T := T)} {c c' : Option (Cfgw (T := T))} {m m' : ℕ}
    (h : StateTransition.EvalsToInTime (stepW eqIn eqOut) a c m) (hc : c = c') (hm : m = m') :
    StateTransition.EvalsToInTime (stepW eqIn eqOut) a c' m' := hc ▸ hm ▸ h

theorem step_pre1_cons (v : T.σ) (S : ∀ k, List (T.Γ k)) (a : Option Bool)
    (i o : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .pre1), (v, none), embed S (a :: i) o⟩ =
      some ⟨some (.inr .pre1), (v, none), embed S i ((tau a).reverse.map some ++ o)⟩ := by
  cases a with
  | none => simp [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP, embed, embed_update_I,
      embed_update_O, tau]
  | some b => simp [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP, embed, embed_update_I,
      embed_update_O, tau]

theorem step_pre1_nil (v : T.σ) (S : ∀ k, List (T.Γ k)) (o : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .pre1), (v, none), embed S [] o⟩ =
      some ⟨some (.inr .pre2), (v, none), embed S [] o⟩ := by
  simp [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP, embed, embed_update_I]

def run_pre1 (v : T.σ) (S : ∀ k, List (T.Γ k)) :
    ∀ (i o : List (Option Bool)), StateTransition.EvalsToInTime (stepW eqIn eqOut)
      ⟨some (.inr .pre1), (v, none), embed S i o⟩
      (some ⟨some (.inr .pre2), (v, none),
        embed S [] ((i.flatMap tau).reverse.map some ++ o)⟩) (i.length + 1)
  | [], o => cast' eqIn eqOut (one eqIn eqOut (step_pre1_nil eqIn eqOut v S o)) (by simp) rfl
  | a :: i, o => cast' eqIn eqOut
      (trans' eqIn eqOut (one eqIn eqOut (step_pre1_cons eqIn eqOut v S a i o))
        (run_pre1 v S i _)) (by simp [List.flatMap_cons, List.reverse_append])
        (by simp; omega)

theorem step_pre2_cons (v : T.σ) (S : ∀ k, List (T.Γ k)) (b : Bool)
    (i o : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .pre2), (v, none), embed S i (some b :: o)⟩ =
      some ⟨some (.inr .pre2), (v, none),
        embed (Function.update S T.k₀ (eqIn.symm b :: S T.k₀)) i o⟩ := by
  simp only [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP]
  simp only [embed_O, List.head?_cons, List.tail_cons, Option.isNone_some,
    Bool.false_eq_true, cond_false, Option.getD_some, embed_update_O, embed_inl]
  rw [embed_update_inl]

theorem step_pre2_nil (v : T.σ) (S : ∀ k, List (T.Γ k)) (i : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .pre2), (v, none), embed S i []⟩ =
      some ⟨some (.inl T.main), (v, none), embed S i []⟩ := by
  simp [stepW, TM2.step, prog, TM2.stepAux, embed, embed_update_O]

def run_pre2 (v : T.σ) (i : List (Option Bool)) :
    ∀ (l : List Bool) (S : ∀ k, List (T.Γ k)), StateTransition.EvalsToInTime (stepW eqIn eqOut)
      ⟨some (.inr .pre2), (v, none), embed S i (l.map some)⟩
      (some ⟨some (.inl T.main), (v, none),
        embed (Function.update S T.k₀ (l.reverse.map eqIn.symm ++ S T.k₀)) i []⟩) (l.length + 1)
  | [], S => cast' eqIn eqOut (one eqIn eqOut (step_pre2_nil eqIn eqOut v S i))
      (by simp) rfl
  | b :: l, S => cast' eqIn eqOut
      (trans' eqIn eqOut (one eqIn eqOut (step_pre2_cons eqIn eqOut v S b i _))
        (run_pre2 v i l _)) (by simp [Function.update_idem]) (by simp; omega)

/-! ### The inner machine -/

theorem step_lift (c c' : TM2.Cfg T.Γ T.Λ T.σ) (h : TM2.step T.m c = some c')
    (s : Option (Option Bool)) (i o : List (Option Bool)) :
    stepW eqIn eqOut (liftC c s i o) = some (liftC c' s i o) := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [TM2.step] at h
  · simp only [TM2.step, Option.some.injEq] at h
    subst h
    simp only [stepW, liftC, TM2.step, Option.elim, prog]
    rw [stepAux_lift]
    rfl

theorem iter_none {α : Type} (f : α → Option α) (n : ℕ) : (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_lift (s : Option (Option Bool)) (i o : List (Option Bool)) :
    ∀ (n : ℕ) (c c' : TM2.Cfg T.Γ T.Λ T.σ), (flip bind (TM2.step T.m))^[n] (some c) = some c' →
      (flip bind (stepW eqIn eqOut))^[n] (some (liftC c s i o)) = some (liftC c' s i o)
  | 0, c, c', h => by simp at h; subst h; rfl
  | n + 1, c, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    have e1 : (flip bind (TM2.step T.m)) (some c) = TM2.step T.m c := rfl
    have e2 : (flip bind (stepW eqIn eqOut)) (some (liftC c s i o)) =
      stepW eqIn eqOut (liftC c s i o) := rfl
    rw [e1] at h
    rw [e2]
    cases hc : TM2.step T.m c with
    | none =>
      rw [hc, iter_none] at h; cases h
    | some c₁ =>
      rw [hc] at h
      rw [step_lift eqIn eqOut c c₁ hc]
      exact iter_lift s i o n c₁ c' h

def run_inner {c c' : TM2.Cfg T.Γ T.Λ T.σ} {m : ℕ}
    (h : StateTransition.EvalsToInTime (TM2.step T.m) c (some c') m)
    (s : Option (Option Bool)) (i o : List (Option Bool)) :
    StateTransition.EvalsToInTime (stepW eqIn eqOut) (liftC c s i o) (some (liftC c' s i o)) m :=
  ⟨⟨h.steps, iter_lift eqIn eqOut s i o h.steps c c' h.evals_in_steps⟩, h.steps_le_m⟩

/-! ### Decoding the output -/

theorem step_post1_false (v : T.σ) (S : ∀ k, List (T.Γ k)) (g : T.Γ T.k₁)
    (rest : List (T.Γ T.k₁)) (hS : S T.k₁ = g :: rest) (hg : eqOut g = false)
    (i : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .post1), (v, none), embed S i []⟩ =
      some ⟨some (.inr .post1), (v, none), embed (Function.update S T.k₁ rest) (none :: i) []⟩ := by
  simp only [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP]
  rw [show (embed S i [] (.inl T.k₁) : List (Γw T (.inl T.k₁))) = (S T.k₁ : List (T.Γ T.k₁))
    from rfl, hS]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, hg, Option.isNone_some,
    Bool.false_eq_true, cond_false]
  rw [show ((rest : List (T.Γ T.k₁)) : List (Γw T (.inl T.k₁))) = rest from rfl, embed_update_inl]
  simp [embed_update_I, embed]

theorem step_post1_true (v : T.σ) (S : ∀ k, List (T.Γ k)) (g : T.Γ T.k₁)
    (rest : List (T.Γ T.k₁)) (hS : S T.k₁ = g :: rest) (hg : eqOut g = true)
    (i : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .post1), (v, none), embed S i []⟩ =
      some ⟨some (.inr .post1b), (v, none), embed (Function.update S T.k₁ rest) i []⟩ := by
  simp only [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP]
  rw [show (embed S i [] (.inl T.k₁) : List (Γw T (.inl T.k₁))) = (S T.k₁ : List (T.Γ T.k₁))
    from rfl, hS]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, hg, Option.isNone_some,
    Bool.false_eq_true, cond_false]
  rw [show ((rest : List (T.Γ T.k₁)) : List (Γw T (.inl T.k₁))) = rest from rfl, embed_update_inl]
  simp

theorem step_post1b (v : T.σ) (S : ∀ k, List (T.Γ k)) (g : T.Γ T.k₁)
    (rest : List (T.Γ T.k₁)) (hS : S T.k₁ = g :: rest)
    (i : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .post1b), (v, none), embed S i []⟩ =
      some ⟨some (.inr .post1), (v, none),
        embed (Function.update S T.k₁ rest) (some (eqOut g) :: i) []⟩ := by
  simp only [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP]
  rw [show (embed S i [] (.inl T.k₁) : List (Γw T (.inl T.k₁))) = (S T.k₁ : List (T.Γ T.k₁))
    from rfl, hS]
  simp only [List.head?_cons, List.tail_cons, Option.map_some]
  rw [show ((rest : List (T.Γ T.k₁)) : List (Γw T (.inl T.k₁))) = rest from rfl, embed_update_inl]
  simp [embed_update_I, embed]

theorem step_post1_nil (v : T.σ) (S : ∀ k, List (T.Γ k)) (hS : S T.k₁ = [])
    (i : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .post1), (v, none), embed S i []⟩ =
      some ⟨some (.inr .post2), (v, none), embed S i []⟩ := by
  simp only [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP]
  rw [show (embed S i [] (.inl T.k₁) : List (Γw T (.inl T.k₁))) = (S T.k₁ : List (T.Γ T.k₁))
    from rfl, hS]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isNone_none, cond_true]
  rw [show (([] : List (T.Γ T.k₁)) : List (Γw T (.inl T.k₁))) = [] from rfl, embed_update_inl,
    ← hS, Function.update_eq_self]

def run_post1 (v : T.σ) :
    ∀ (ys : List (Option Bool)) (S : ∀ k, List (T.Γ k)) (acc : List (Option Bool)),
      S T.k₁ = (ys.flatMap tau).map eqOut.symm →
      StateTransition.EvalsToInTime (stepW eqIn eqOut)
        ⟨some (.inr .post1), (v, none), embed S acc []⟩
        (some ⟨some (.inr .post2), (v, none),
          embed (Function.update S T.k₁ []) (ys.reverse ++ acc) []⟩)
        ((ys.flatMap tau).length + 1)
  | [], S, acc, hS => cast' eqIn eqOut
      (one eqIn eqOut (step_post1_nil eqIn eqOut v S (by simpa using hS) acc))
      (by
        have : Function.update S T.k₁ [] = S := by
          rw [Function.update_eq_self_iff]; simpa using hS.symm
        rw [this]; rfl) (by simp)
  | none :: ys, S, acc, hS => cast' eqIn eqOut
      (trans' eqIn eqOut
        (one eqIn eqOut (step_post1_false eqIn eqOut v S (eqOut.symm false) _
          (by simpa [tau] using hS) (by simp) acc))
        (run_post1 v ys _ _ (by simp)))
      (by simp [Function.update_idem]) (by simp [tau]; omega)
  | some b :: ys, S, acc, hS => cast' eqIn eqOut
      (trans' eqIn eqOut
        (one eqIn eqOut (step_post1_true eqIn eqOut v S (eqOut.symm true)
          (eqOut.symm b :: (ys.flatMap tau).map eqOut.symm)
          (by simpa [tau] using hS) (by simp) acc))
        (trans' eqIn eqOut
          (one eqIn eqOut (step_post1b eqIn eqOut v
            (Function.update S T.k₁ (eqOut.symm b :: (ys.flatMap tau).map eqOut.symm))
            (eqOut.symm b) ((ys.flatMap tau).map eqOut.symm) (by simp) acc))
          (run_post1 v ys _ _ (by simp))))
      (by simp [Function.update_idem]) (by simp [tau]; omega)

theorem step_post2_cons (v : T.σ) (S : ∀ k, List (T.Γ k)) (y : Option Bool)
    (i o : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .post2), (v, none), embed S (y :: i) o⟩ =
      some ⟨some (.inr .post2), (v, none), embed S i (y :: o)⟩ := by
  simp [stepW, TM2.step, prog, TM2.stepAux, reset, gotoP, embed_update_I, embed_update_O]

theorem step_post2_nil (v : T.σ) (S : ∀ k, List (T.Γ k)) (o : List (Option Bool)) :
    stepW eqIn eqOut ⟨some (.inr .post2), (v, none), embed S [] o⟩ =
      some ⟨none, (v, none), embed S [] o⟩ := by
  simp [stepW, TM2.step, prog, TM2.stepAux, embed_update_I]

def run_post2 (v : T.σ) (S : ∀ k, List (T.Γ k)) :
    ∀ (i o : List (Option Bool)), StateTransition.EvalsToInTime (stepW eqIn eqOut)
      ⟨some (.inr .post2), (v, none), embed S i o⟩
      (some ⟨none, (v, none), embed S [] (i.reverse ++ o)⟩) (i.length + 1)
  | [], o => cast' eqIn eqOut (one eqIn eqOut (step_post2_nil eqIn eqOut v S o)) (by simp) rfl
  | y :: i, o => cast' eqIn eqOut
      (trans' eqIn eqOut (one eqIn eqOut (step_post2_cons eqIn eqOut v S y i o))
        (run_post2 v S i _)) (by simp) (by simp; omega)

/-! ### The whole run -/

theorem initList_W (w : List (Option Bool)) :
    (initList (W T eqIn eqOut) w : Cfgw (T := T)) = ⟨some (.inr .pre1), (T.initialState, none),
      embed (fun _ => []) w []⟩ := by
  unfold initList
  congr 1
  funext k
  rcases k with k | (_ | _) <;> simp [W, embed] <;> rfl

theorem haltList_W (ys : List (Option Bool)) :
    (haltList (W T eqIn eqOut) ys : Cfgw (T := T)) = ⟨none, (T.initialState, none),
      embed (fun _ => []) [] ys⟩ := by
  unfold haltList
  congr 1
  funext k
  rcases k with k | (_ | _) <;> simp [W, embed] <;> rfl

theorem initList_T (input : List (T.Γ T.k₀)) :
    initList T input = ⟨some T.main, T.initialState,
      Function.update (fun _ => []) T.k₀ input⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = T.k₀
  · subst h; simp
  · simp [h]

theorem haltList_T (out : List (T.Γ T.k₁)) :
    haltList T out = ⟨none, T.initialState, Function.update (fun _ => []) T.k₁ out⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = T.k₁
  · subst h; simp
  · simp [h]

theorem update_nil (k : T.K) :
    Function.update (fun j => ([] : List (T.Γ j))) k [] = fun j => ([] : List (T.Γ j)) := by
  rw [Function.update_eq_self_iff]

/-- The wrapper computes the translated function of the inner machine. -/
def W_outputs (w ys : List (Option Bool)) (m : ℕ)
    (h : TM2OutputsInTime T ((w.flatMap tau).map eqIn.symm)
      (some ((ys.flatMap tau).map eqOut.symm)) m) :
    TM2OutputsInTime (W T eqIn eqOut) w (some ys)
      (w.length + 1 + ((w.flatMap tau).length + 1) + m + ((ys.flatMap tau).length + 1) +
        (ys.length + 1)) := by
  unfold TM2OutputsInTime at h ⊢
  show StateTransition.EvalsToInTime (stepW eqIn eqOut) (initList (W T eqIn eqOut) w)
    (some (haltList (W T eqIn eqOut) ys)) _
  rw [initList_W, haltList_W]
  have h1 := run_pre1 eqIn eqOut T.initialState (fun _ => []) w []
  have h2 := run_pre2 eqIn eqOut T.initialState [] (w.flatMap tau).reverse (fun _ => [])
  have h3 := run_inner eqIn eqOut h none [] []
  rw [initList_T, haltList_T] at h3
  have h4 := run_post1 eqIn eqOut T.initialState ys
    (Function.update (fun _ => []) T.k₁ ((ys.flatMap tau).map eqOut.symm)) [] (by simp)
  have h5 := run_post2 eqIn eqOut T.initialState
    (Function.update (Function.update (fun _ => []) T.k₁ ((ys.flatMap tau).map eqOut.symm))
      T.k₁ []) ys.reverse []
  simp only [List.append_nil, List.reverse_reverse, Function.update_idem, update_nil, liftC,
    Option.elim] at h1 h2 h3 h4 h5
  exact cast' eqIn eqOut
    (trans' eqIn eqOut (trans' eqIn eqOut (trans' eqIn eqOut (trans' eqIn eqOut h1 h2) h3) h4) h5)
    rfl (by simp)

end Thm57.Wrap
