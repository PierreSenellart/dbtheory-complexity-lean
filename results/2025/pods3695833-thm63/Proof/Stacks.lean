import Proof.TMBase

/-!
# Five stacks of `Option Bool`

The stack indices and stack contents shared by the machines Children and Dist, and lemmas on
items written with end markers.
-/

namespace Proof

open Turing Problem

/-- Five stacks: the input `k0`, the output `out`, and three work stacks. -/
inductive K5 | k0 | out | a | b | c
  deriving DecidableEq

instance : Fintype K5 := ⟨⟨{.k0, .out, .a, .b, .c}, by simp⟩, fun x => by cases x <;> simp⟩

/-- All stacks hold `Option Bool`. -/
abbrev Γ5 : K5 → Type := fun _ => Option Bool

/-- The contents of the five stacks. -/
def stk5 (s0 so sa sb sc : List (Option Bool)) : ∀ k : K5, List (Γ5 k)
  | .k0 => s0 | .out => so | .a => sa | .b => sb | .c => sc

section
variable (s0 so sa sb sc x : List (Option Bool))
@[simp] theorem stk5_k0 : stk5 s0 so sa sb sc .k0 = s0 := rfl
@[simp] theorem stk5_out : stk5 s0 so sa sb sc .out = so := rfl
@[simp] theorem stk5_a : stk5 s0 so sa sb sc .a = sa := rfl
@[simp] theorem stk5_b : stk5 s0 so sa sb sc .b = sb := rfl
@[simp] theorem stk5_c : stk5 s0 so sa sb sc .c = sc := rfl
@[simp] theorem upd5_k0 : Function.update (stk5 s0 so sa sb sc) K5.k0 x = stk5 x so sa sb sc := by
  funext k; cases k <;> rfl
@[simp] theorem upd5_out :
    Function.update (stk5 s0 so sa sb sc) K5.out x = stk5 s0 x sa sb sc := by
  funext k; cases k <;> rfl
@[simp] theorem upd5_a : Function.update (stk5 s0 so sa sb sc) K5.a x = stk5 s0 so x sb sc := by
  funext k; cases k <;> rfl
@[simp] theorem upd5_b : Function.update (stk5 s0 so sa sb sc) K5.b x = stk5 s0 so sa x sc := by
  funext k; cases k <;> rfl
@[simp] theorem upd5_c : Function.update (stk5 s0 so sa sb sc) K5.c x = stk5 s0 so sa sb x := by
  funext k; cases k <;> rfl
end

/-- The popped value is a letter. -/
def isBit : Option (Option Bool) → Bool
  | some (some _) => true
  | _ => false

@[simp] theorem isBit_some_some (b : Bool) : isBit (some (some b)) = true := rfl
@[simp] theorem isBit_some_none : isBit (some none) = false := rfl
@[simp] theorem isBit_none : isBit none = false := rfl

/-! ### Items -/

theorem splitOn_none_items (ws : List Bool) (rest : List (Option Bool)) :
    (ws.map some ++ none :: rest).splitOn none = ws.map some :: rest.splitOn none := by
  induction ws with
  | nil => simp [List.splitOn, List.splitOnP_cons_eq_ite_modifyHead]
  | cons w ws ih =>
    simp only [List.splitOn] at ih ⊢
    rw [List.map_cons, List.cons_append, List.splitOnP_cons_eq_ite_modifyHead, ih]
    simp

theorem reduceOption_map_some (ws : List Bool) : (ws.map some).reduceOption = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.reduceOption_cons_of_some, ih]

theorem outputItems_two (w₁ w₂ : List Bool) :
    outputItems (w₁.map some ++ none :: (w₂.map some ++ [none])) = [w₁, w₂] := by
  unfold outputItems
  rw [splitOn_none_items, splitOn_none_items]
  simp [List.splitOn, reduceOption_map_some]

theorem outputItems_noNone (ws : List Bool) : outputItems (ws.map some) = [] := by
  unfold outputItems
  have : (ws.map some).splitOn none = [ws.map some] := by
    induction ws with
    | nil => simp [List.splitOn]
    | cons w ws ih =>
      simp only [List.splitOn] at ih ⊢
      rw [List.map_cons, List.splitOnP_cons_eq_ite_modifyHead, ih]
      simp
  rw [this]; rfl

/-- `natOfBits` of `0^(2l) 1` is `4^l`. -/
theorem natOfBits_pow4 (l : ℕ) :
    natOfBits (List.replicate (2 * l) false ++ [true]) = 4 ^ l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, natOfBits, List.foldr_cons] at ih ⊢
    rw [ih]; simp; ring

end Proof
