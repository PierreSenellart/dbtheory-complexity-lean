import Proof.Mem.Defs

/-!
# The game of single-bit moves is a game of rounds
-/

open Problem Cslib.Complexity

namespace Mem

open GeneralizedGeography

/-- **The value of the game of rounds**: with `f` rounds left, the existential player wins from
goal `g` when some move `x` wins against every move `y`. -/
def WinB (n : ℕ) (I : Instance) : ℕ → Goal → Prop
  | 0, _ => False
  | f + 1, g => ∃ x : List Bool, x.length = blockLen n ∧ ∀ y : List Bool, y.length = blockLen n →
      (next n I g x y).1 = some true ∨ ((next n I g x y).1 = none ∧ WinB n I f (next n I g x y).2)

theorem moverBits_take' (B m : ℕ) (first : Bool) (z : List Bool) (h : 2 * B ≤ m) :
    moverBits B first (z.take m) = moverBits B first z := by
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by split <;> omega)]

theorem rounds_succ (B R : ℕ) (z : List Bool) :
    rounds B (R + 1) z = z.take (4 * B) :: rounds B R (z.drop (4 * B)) := by
  simp only [rounds, List.range_succ_eq_map, List.map_cons, Nat.mul_zero, List.drop_zero]
  congr 1
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
  congr 2
  ring

theorem foldl_roundStep_some (n : ℕ) (I : Instance) (b : Bool) (g : Goal) :
    ∀ bs : List (List Bool), bs.foldl (roundStep n I) (some b, g) = (some b, g)
  | [] => rfl
  | _ :: bs => by
    rw [List.foldl_cons, roundStep]
    simp only [Option.isSome_some, ite_true]
    exact foldl_roundStep_some n I b g bs

/-- **The game of single-bit moves is the game of rounds.** -/
theorem alternation_rounds (n : ℕ) (I : Instance) : ∀ (f : ℕ) (g : Goal),
    Alternation true (List.replicate (4 * blockLen n * f) 1) (fun z =>
      ((rounds (blockLen n) f z).foldl (roundStep n I) (none, g)).1.getD false = true) ↔
      WinB n I f g
  | 0, g => by simp [rounds, WinB]
  | f + 1, g => by
    set B := blockLen n
    have hP (z : List Bool) :
        ((rounds B (f + 1) z).foldl (roundStep n I) (none, g)).1.getD false = true ↔
          ((rounds B f ((z.drop (2 * B)).drop (2 * B))).foldl (roundStep n I)
            (next n I g (moverBits B true z) (moverBits B false (z.drop (2 * B))))).1.getD false
            = true := by
      rw [rounds_succ, List.foldl_cons, roundStep, ite_eq_right_iff.2 (by simp),
        moverBits_take' _ _ _ _ (by omega), List.drop_take, moverBits_take' _ _ _ _ (by omega),
        List.drop_drop]
      congr! 4
      ring_nf
    rw [show 4 * B * (f + 1) = 2 * B + (2 * B + 4 * B * f) by ring, List.replicate_add,
      List.replicate_add, alternation_congr hP,
      alternation_moverBits_true (F := fun x rest => ((rounds B f (rest.drop (2 * B))).foldl
        (roundStep n I) (next n I g x (moverBits B false rest))).1.getD false = true)]
    simp only [WinB]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [alternation_moverBits_false (F := fun y rest => ((rounds B f rest).foldl
        (roundStep n I) (next n I g x y)).1.getD false = true)]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    rcases h : next n I g x y with ⟨_ | b, g'⟩
    · rw [alternation_rounds n I f g']
      simp
    · simp only [foldl_roundStep_some, Option.getD_some, alternation_const]
      cases b <;> simp

end Mem
