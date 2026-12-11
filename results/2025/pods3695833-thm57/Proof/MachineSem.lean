import Proof.Machine

/-!
# Semantics infrastructure for the machine
-/

namespace Proof.TM

open Turing

/-- Configurations. -/
abbrev Cfg := Turing.TM2.Cfg Γ Lab St

/-- The ten stacks, as a record. -/
structure Stk where
  i : List (Option Bool)
  o : List (Option Bool)
  g : List (Option Bool)
  h : List (Option Bool)
  p : List (Option Bool)
  q : List (Option Bool)
  x : List (Option Bool)
  ah : List (Option Bool)
  al : List (Option Bool)
  t : List (Option Bool)

/-- The stacks as a function. -/
def Stk.f (s : Stk) : ∀ k : K, List (Γ k)
  | .I => s.i
  | .O => s.o
  | .G => s.g
  | .H => s.h
  | .P => s.p
  | .Q => s.q
  | .X => s.x
  | .AH => s.ah
  | .AL => s.al
  | .T => s.t

@[simp] theorem f_I (s : Stk) : s.f K.I = s.i := rfl
@[simp] theorem f_O (s : Stk) : s.f K.O = s.o := rfl
@[simp] theorem f_G (s : Stk) : s.f K.G = s.g := rfl
@[simp] theorem f_H (s : Stk) : s.f K.H = s.h := rfl
@[simp] theorem f_P (s : Stk) : s.f K.P = s.p := rfl
@[simp] theorem f_Q (s : Stk) : s.f K.Q = s.q := rfl
@[simp] theorem f_X (s : Stk) : s.f K.X = s.x := rfl
@[simp] theorem f_AH (s : Stk) : s.f K.AH = s.ah := rfl
@[simp] theorem f_AL (s : Stk) : s.f K.AL = s.al := rfl
@[simp] theorem f_T (s : Stk) : s.f K.T = s.t := rfl

@[simp] theorem upd_I (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.I v = ({ s with i := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_O (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.O v = ({ s with o := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_G (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.G v = ({ s with g := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_H (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.H v = ({ s with h := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_P (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.P v = ({ s with p := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_Q (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.Q v = ({ s with q := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_X (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.X v = ({ s with x := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_AH (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.AH v = ({ s with ah := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_AL (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.AL v = ({ s with al := v } : Stk).f := by funext k; cases k <;> rfl
@[simp] theorem upd_T (s : Stk) (v : List (Option Bool)) :
    Function.update s.f K.T v = ({ s with t := v } : Stk).f := by funext k; cases k <;> rfl

/-- A configuration from a label, a state and the stacks. -/
def cfg (l : Option Lab) (v : St) (s : Stk) : Cfg := ⟨l, v, s.f⟩

/-- The step function. -/
def stepc : Cfg → Option Cfg := TM2.step prog

theorem stepc_cfg (l : Lab) (v : St) (s : Stk) :
    stepc (cfg (some l) v s) = some (TM2.stepAux (prog l) v s.f) := rfl

/-! ### Counted reachability -/

/-- `b` is reached from `a` in at most `n` steps. -/
def Reach (a b : Cfg) (n : ℕ) : Prop := ∃ m ≤ n, (flip bind stepc)^[m] (some a) = some b

theorem Reach.refl (a : Cfg) : Reach a a 0 := ⟨0, le_rfl, rfl⟩

theorem Reach.mono {a b : Cfg} {n m : ℕ} (h : Reach a b n) (hnm : n ≤ m) : Reach a b m := by
  obtain ⟨k, hk, e⟩ := h; exact ⟨k, le_trans hk hnm, e⟩

theorem Reach.trans {a b c : Cfg} {n m : ℕ} (h1 : Reach a b n) (h2 : Reach b c m) :
    Reach a c (n + m) := by
  obtain ⟨k1, hk1, e1⟩ := h1
  obtain ⟨k2, hk2, e2⟩ := h2
  refine ⟨k2 + k1, by omega, ?_⟩
  rw [Function.iterate_add_apply, e1, e2]

theorem Reach.single {a b : Cfg} (h : stepc a = some b) : Reach a b 1 :=
  ⟨1, le_rfl, by simp [flip, h]⟩

theorem Reach.head {a b c : Cfg} {n : ℕ} (h : stepc a = some b) (h2 : Reach b c n) :
    Reach a c (n + 1) := by
  have := (Reach.single h).trans h2; rwa [Nat.add_comm] at this

/-- One step, at a label, to a new label. -/
theorem Reach.step {l l' : Lab} {v v' : St} {s s' : Stk} {c : Cfg} {n : ℕ}
    (h : TM2.stepAux (prog l) v s.f = cfg (some l') v' s')
    (h2 : Reach (cfg (some l') v' s') c n) : Reach (cfg (some l) v s) c (n + 1) :=
  Reach.head (by rw [stepc_cfg, h]) h2

/-- One step, at a label, to a halting configuration. -/
theorem Reach.last {l : Lab} {v v' : St} {s s' : Stk}
    (h : TM2.stepAux (prog l) v s.f = cfg none v' s') :
    Reach (cfg (some l) v s) (cfg none v' s') 1 :=
  Reach.single (by rw [stepc_cfg, h])

end Proof.TM
