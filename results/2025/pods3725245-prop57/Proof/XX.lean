import Proof.WGadget

/-!
# The gadget for a word `xx` in `reduce(L)`

The gadget of Figure 3b (proof of Proposition 4.1): with `t_e,1`, `t_e,2`, `t_e,3` the
internal nodes, the facts are `tin -x-> 1`, `1 -x-> 2`, `2 -x-> 3`, `tout -x-> 2`, and the
endpoint facts are labelled `x`. As in the proof of Proposition 5.7, only the letter `x`
occurs, and the walks of the encoding read words `x^m`; the only words of `L` that matter
are then `xx ∈ L` and `ε, x ∉ L`.
-/

namespace Proof

open Problem

/-- Internal nodes. -/
inductive XJ | e1 | e2 | e3
  deriving DecidableEq

instance : Fintype XJ := ⟨{.e1, .e2, .e3}, by intro x; cases x <;> simp⟩

/-- Edges. -/
inductive XW | b | c | d | ee
  deriving DecidableEq

instance : Fintype XW := ⟨{.b, .c, .d, .ee}, by intro x; cases x <;> simp⟩

variable {n : ℕ}

/-- The gadget for `xx`. -/
abbrev xxGadget (x : Fin n) : WGadget n where
  J := XJ
  W := XW
  src
    | .b => .tin
    | .c => .int .e1
    | .d => .int .e2
    | .ee => .tout
  tgt
    | .b => .e1
    | .c => .e2
    | .d => .e3
    | .ee => .e2
  word _ := [x]
  word_ne _ := by simp
  a := x

theorem safe_of_strict {L : Set (List (Fin n))} {v w : List (Fin n)} (hv : v ∈ reduce L)
    (hw : w <:+: v) (hl : w.length < v.length) : Safe L w := by
  intro τ hτ
  exact reduce_strict hv (hτ.trans hw) (lt_of_le_of_lt hτ.length_le hl)

theorem xxGadget_good {L : Set (List (Fin n))} (x : Fin n) (hx : [x, x] ∈ reduce L) :
    (xxGadget x).toGadget.Good L 2 := by
  have hs0 : Safe L [] := safe_of_strict hx List.nil_infix (by simp)
  have hs1 : Safe L [x] := safe_of_strict hx ⟨[], [x], rfl⟩ (by simp)
  have hL : [x, x] ∈ L := hx.1
  refine (xxGadget x).good_of (L := L) (j := 2) ?_ hs0.not_mem hs1.not_mem
    ({XW.c, XW.ee} : Set XW)
    (fun y => match y with | .e1 => [[x]] | .e2 => [[]] | .e3 => [[x]]) ?_
    (by show Set.ncard ({XW.c, XW.ee} : Set XW) ≤ 2; rw [Set.ncard_pair (by decide)])
    ({XW.b, XW.d} : Set XW)
    (fun y => match y with | .e1 => [[]] | .e2 => [[x]] | .e3 => [[]]) ?_
    (by show Set.ncard ({XW.b, XW.d} : Set XW) ≤ 2; rw [Set.ncard_pair (by decide)])
    ![⟨none, .tin, [XW.b, XW.c]⟩, ⟨none, .tout, [XW.ee, XW.d]⟩] ?_ ?_
    ![⟨some true, .tin, [XW.b]⟩, ⟨none, .int XJ.e1, [XW.c, XW.d]⟩, ⟨some false, .tout, [XW.ee]⟩]
    ?_ ?_
  · intro w w' hs ht
    cases w <;> cases w' <;> simp_all [xxGadget]
  · refine ⟨?_, ?_, hs0, hs1, ?_, ?_⟩
    · intro y; cases y <;> simp
    · intro y b hb; cases y <;> simp at hb <;> subst hb <;> assumption
    · intro w hw; simp [xxGadget]
    · intro w hw b hb
      cases w <;> simp [WGadget.baseAt] at hw hb ⊢ <;> subst hb <;> simp
  · refine ⟨?_, ?_, hs1, hs0, ?_, ?_⟩
    · intro y; cases y <;> simp
    · intro y b hb; cases y <;> simp at hb <;> subst hb <;> assumption
    · intro w hw; simp [xxGadget]
    · intro w hw b hb
      cases w <;> simp [WGadget.baseAt] at hw hb ⊢ <;> subst hb <;> simp
  · intro k
    fin_cases k <;>
      simp [WGadget.LChain.Valid, WGadget.LChain.read, WGadget.IsChain, xxGadget, hL]
  · intro k k' hne w hw hw'
    fin_cases k <;> fin_cases k' <;> (try exact absurd rfl hne) <;> (cases w <;> simp_all)
  · intro k
    fin_cases k <;>
      simp [WGadget.LChain.Valid, WGadget.LChain.read, WGadget.IsChain, xxGadget, hL]
  · intro k k' hne w hw hw'
    fin_cases k <;> fin_cases k' <;> (try exact absurd rfl hne) <;> (cases w <;> simp_all)

end Proof
