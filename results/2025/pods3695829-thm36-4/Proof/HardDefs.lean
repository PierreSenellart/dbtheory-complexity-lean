import Proof.Basic

/-!
# The linear Datalog query of the hardness proof

The query walks the pairs `(s, x)` of a finite linearly ordered set in lexicographic order.
At each block `s` it chooses a state, *take* (`RT`) or *skip* (`RS`), kept along the block.
At each pair it consumes the fact `In(s, x)` or `NotIn(s, x)`, and, in state *take* with
`In(s, x)`, also `U(x)`. With every database fact required exactly once, the blocks in state
*take* form an exact cover.

Predicates: `0 Init(s,x)`, `1 Fin(s,x)`, `2 StepIn(s,x,x')`, `3 StepOut(s,x,s',x')`,
`4 In(s,x)`, `5 NotIn(s,x)`, `6 U(x)` (extensional); `7 RT(s,x)`, `8 RS(s,x)`, `9 Done()`
(intensional).
-/

open Problem

namespace ProofDC.Hard

/-- The two Booleans. -/
def bools : List Bool := [true, false]

/-- The intensional predicate of a state: `RT` for *take*, `RS` for *skip*. -/
def stP (b : Bool) : ℕ := if b then 7 else 8

/-- The facts consumed at a pair in state `b`, with alternative `k` (`In` or `NotIn`). -/
def memAlt (b k : Bool) (s x : ℕ) : List Atom :=
  if k then (⟨4, [s, x]⟩ :: if b then [⟨6, [x]⟩] else []) else [⟨5, [s, x]⟩]

/-- Starting at the first pair. -/
def startRule (b k : Bool) : Rule := ⟨⟨stP b, [0, 1]⟩, ⟨0, [0, 1]⟩ :: memAlt b k 0 1⟩

/-- A step inside a block. -/
def innerRule (b k : Bool) : Rule :=
  ⟨⟨stP b, [0, 2]⟩, ⟨stP b, [0, 1]⟩ :: ⟨2, [0, 1, 2]⟩ :: memAlt b k 0 2⟩

/-- A step to the next block, choosing its state. -/
def outerRule (b b' k : Bool) : Rule :=
  ⟨⟨stP b', [3, 2]⟩, ⟨stP b, [0, 1]⟩ :: ⟨3, [0, 1, 3, 2]⟩ :: memAlt b' k 3 2⟩

/-- Done at the last pair. -/
def doneRule (b : Bool) : Rule := ⟨⟨9, []⟩, [⟨stP b, [0, 1]⟩, ⟨1, [0, 1]⟩]⟩

/-- The rules. -/
def rules : List Rule :=
  (bools.flatMap fun b => bools.map fun k => startRule b k) ++
  (bools.flatMap fun b => bools.map fun k => innerRule b k) ++
  (bools.flatMap fun b => bools.flatMap fun b' => bools.map fun k => outerRule b b' k) ++
  bools.map doneRule

/-- The program. -/
def prog : Program := ⟨rules⟩

/-- The query. -/
def query : Query := ⟨prog, 9⟩

/-- The arities of the predicates. -/
def arOf : ℕ → ℕ
  | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 2 | 8 => 2
  | _ => 0

theorem mem_rules {r : Rule} : r ∈ prog.rules ↔
    (∃ b k, r = startRule b k) ∨ (∃ b k, r = innerRule b k) ∨
      (∃ b b' k, r = outerRule b b' k) ∨ ∃ b, r = doneRule b := by
  simp only [prog, rules, bools, List.mem_append, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false, List.append_nil,
    Bool.exists_bool]
  tauto

theorem query_wf : query.WellFormed := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hall : ∀ a ∈ prog.atoms, a.args.length = arOf a.pred := by decide
    intro a ha b hb hab
    rw [hall a ha, hall b hb, hab]
  · intro r hr
    rcases mem_rules.mp hr with ⟨b, k, rfl⟩ | ⟨b, k, rfl⟩ | ⟨b, b', k, rfl⟩ | ⟨b, rfl⟩ <;>
      cases b <;> (try cases k) <;> (try cases b') <;> (unfold Program.RuleWF; decide)
  · exact ⟨doneRule true, mem_rules.mpr (Or.inr (Or.inr (Or.inr ⟨true, rfl⟩))), rfl⟩

theorem prog_linear : prog.IsLinear := by
  unfold Program.IsLinear
  decide

/-- The fixed part for a given class: the query above, which is linear. -/
def param (c : Case) : Param where
  case := c
  query := query
  wf := query_wf
  inClass := by
    cases c
    · trivial
    · exact prog_linear

theorem arity_eq (P : ℕ) : prog.arity P =
    match P with
    | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 2 | 8 => 2
    | _ => 0 := by
  rcases P with _ | _ | _ | _ | _ | _ | _ | _ | _ | P
  all_goals try rfl
  -- predicates from 9 on
  unfold Program.arity
  have : prog.atoms.find? (fun a => a.pred == P + 9) =
      if P = 0 then some ⟨9, []⟩ else none := by
    rcases P with _ | P
    · rfl
    · rw [List.find?_eq_none.mpr]
      · simp
      · intro a ha
        have : a.pred ≤ 9 := by
          revert a
          decide
        simp only [beq_iff_eq]
        omega
  rw [this]
  split_ifs <;> rfl

theorem mem_sch_iff (P : ℕ) : P ∈ prog.sch ↔ P ≤ 9 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    revert a
    decide
  · intro h
    have : ∀ P ≤ 9, ∃ a ∈ prog.atoms, a.pred = P := by decide
    exact this P h

theorem mem_idb_iff (P : ℕ) : P ∈ prog.idb ↔ P = 7 ∨ P = 8 ∨ P = 9 := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases mem_rules.mp hr with ⟨b, k, rfl⟩ | ⟨b, k, rfl⟩ | ⟨b, b', k, rfl⟩ | ⟨b, rfl⟩ <;>
      cases b <;> (try cases b') <;> simp [startRule, innerRule, outerRule, doneRule, stP]
  · rintro (rfl | rfl | rfl)
    · exact ⟨startRule true true, mem_rules.mpr (Or.inl ⟨true, true, rfl⟩), rfl⟩
    · exact ⟨startRule false true, mem_rules.mpr (Or.inl ⟨false, true, rfl⟩), rfl⟩
    · exact ⟨doneRule true, mem_rules.mpr (Or.inr (Or.inr (Or.inr ⟨true, rfl⟩))), rfl⟩

theorem mem_edbF_iff (P : ℕ) : P ∈ Spec.edbF prog ↔ P ≤ 6 := by
  rw [Spec.mem_edbF]
  change P ∈ prog.sch ∧ P ∉ prog.idb ↔ _
  rw [mem_sch_iff, mem_idb_iff]
  omega

end ProofDC.Hard
