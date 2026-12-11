import Spec

/-!
# The fixed Datalog query of the hardness proof

Predicates (natural numbers):
IDB: `R = 0` (1), `P = 1` (1), `A = 2` (2), `Chk = 3` (1), `Sat = 4` (1), `Sc = 5` (1), `Sd = 6` (1).
EDB: `St = 10` (2), `St0 = 11` (2), `QE = 12` (3), `QA = 13` (3), `F = 14` (4), `FL = 15` (4),
`ChkN = 16` (2), `ChkE = 17` (1), `OccF = 18` (2), `Oc = 19` (4), `OcW = 20` (3), `CEnd = 21` (1).
-/

namespace Hard
open Problem

/-- Variables: `s=0, x=1, c=2, z=3, o=4, y=5, b=6, c'=7, u=8 (occurrence), u'=9`. -/
def r1 : Rule := ⟨⟨0, [0]⟩, [⟨10, [0, 1]⟩, ⟨1, [1]⟩]⟩
def r2 : Rule := ⟨⟨0, [0]⟩, [⟨11, [0, 2]⟩, ⟨3, [2]⟩]⟩
def r3 : Rule := ⟨⟨1, [1]⟩, [⟨12, [1, 3, 4]⟩, ⟨2, [1, 3]⟩]⟩
def r4 : Rule := ⟨⟨1, [1]⟩, [⟨12, [1, 3, 4]⟩, ⟨2, [1, 4]⟩]⟩
def r5 : Rule := ⟨⟨1, [1]⟩, [⟨13, [1, 3, 4]⟩, ⟨2, [1, 3]⟩, ⟨2, [1, 4]⟩]⟩
def r6 : Rule := ⟨⟨2, [1, 3]⟩, [⟨14, [1, 3, 4, 5]⟩, ⟨1, [5]⟩]⟩
def r7 : Rule := ⟨⟨2, [1, 4]⟩, [⟨14, [1, 3, 4, 5]⟩, ⟨1, [5]⟩]⟩
def r8 : Rule := ⟨⟨2, [1, 3]⟩, [⟨15, [1, 3, 4, 2]⟩, ⟨3, [2]⟩]⟩
def r9 : Rule := ⟨⟨2, [1, 4]⟩, [⟨15, [1, 3, 4, 2]⟩, ⟨3, [2]⟩]⟩
def r10 : Rule := ⟨⟨3, [2]⟩, [⟨16, [2, 7]⟩, ⟨4, [2]⟩, ⟨3, [7]⟩]⟩
def r11 : Rule := ⟨⟨3, [2]⟩, [⟨17, [2]⟩]⟩
def r12 : Rule := ⟨⟨4, [2]⟩, [⟨18, [2, 8]⟩, ⟨5, [8]⟩]⟩
def r13 : Rule := ⟨⟨5, [8]⟩, [⟨19, [8, 1, 6, 9]⟩, ⟨20, [8, 1, 6]⟩, ⟨5, [9]⟩]⟩
def r14 : Rule := ⟨⟨5, [8]⟩, [⟨19, [8, 1, 6, 9]⟩, ⟨2, [1, 6]⟩, ⟨6, [9]⟩]⟩
def r15 : Rule := ⟨⟨6, [8]⟩, [⟨19, [8, 1, 6, 9]⟩, ⟨20, [8, 1, 6]⟩, ⟨6, [9]⟩]⟩
def r16 : Rule := ⟨⟨6, [2]⟩, [⟨21, [2]⟩]⟩
def r17 : Rule := ⟨⟨2, [1, 6]⟩, [⟨20, [8, 1, 6]⟩]⟩

def prog : Finset Rule :=
  {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17}

def qH : Param where
  program := prog
  answer := 0
  body_nonempty := by decide
  safe := by decide
  arity_consistent := by decide
  answer_idb := by decide

theorem har0 : HasArity qH 0 1 := by unfold HasArity; decide
theorem har1 : HasArity qH 1 1 := by unfold HasArity; decide
theorem har2 : HasArity qH 2 2 := by unfold HasArity; decide
theorem har3 : HasArity qH 3 1 := by unfold HasArity; decide
theorem har4 : HasArity qH 4 1 := by unfold HasArity; decide
theorem har5 : HasArity qH 5 1 := by unfold HasArity; decide
theorem har6 : HasArity qH 6 1 := by unfold HasArity; decide
theorem har10 : HasArity qH 10 2 := by unfold HasArity; decide
theorem har11 : HasArity qH 11 2 := by unfold HasArity; decide
theorem har12 : HasArity qH 12 3 := by unfold HasArity; decide
theorem har13 : HasArity qH 13 3 := by unfold HasArity; decide
theorem har14 : HasArity qH 14 4 := by unfold HasArity; decide
theorem har15 : HasArity qH 15 4 := by unfold HasArity; decide
theorem har16 : HasArity qH 16 2 := by unfold HasArity; decide
theorem har17 : HasArity qH 17 1 := by unfold HasArity; decide
theorem har18 : HasArity qH 18 2 := by unfold HasArity; decide
theorem har19 : HasArity qH 19 4 := by unfold HasArity; decide
theorem har20 : HasArity qH 20 3 := by unfold HasArity; decide
theorem har21 : HasArity qH 21 1 := by unfold HasArity; decide

theorem r1_mem : r1 ∈ prog := by decide
theorem r2_mem : r2 ∈ prog := by decide
theorem r3_mem : r3 ∈ prog := by decide
theorem r4_mem : r4 ∈ prog := by decide
theorem r5_mem : r5 ∈ prog := by decide
theorem r6_mem : r6 ∈ prog := by decide
theorem r7_mem : r7 ∈ prog := by decide
theorem r8_mem : r8 ∈ prog := by decide
theorem r9_mem : r9 ∈ prog := by decide
theorem r10_mem : r10 ∈ prog := by decide
theorem r11_mem : r11 ∈ prog := by decide
theorem r12_mem : r12 ∈ prog := by decide
theorem r13_mem : r13 ∈ prog := by decide
theorem r14_mem : r14 ∈ prog := by decide
theorem r15_mem : r15 ∈ prog := by decide
theorem r16_mem : r16 ∈ prog := by decide
theorem r17_mem : r17 ∈ prog := by decide

theorem ar10 : Spec.arity qH 10 = 2 := by decide
theorem ar11 : Spec.arity qH 11 = 2 := by decide
theorem ar12 : Spec.arity qH 12 = 3 := by decide
theorem ar13 : Spec.arity qH 13 = 3 := by decide
theorem ar14 : Spec.arity qH 14 = 4 := by decide
theorem ar15 : Spec.arity qH 15 = 4 := by decide
theorem ar16 : Spec.arity qH 16 = 2 := by decide
theorem ar17 : Spec.arity qH 17 = 1 := by decide
theorem ar18 : Spec.arity qH 18 = 2 := by decide
theorem ar19 : Spec.arity qH 19 = 4 := by decide
theorem ar20 : Spec.arity qH 20 = 3 := by decide
theorem ar21 : Spec.arity qH 21 = 1 := by decide
theorem arAns : Spec.arity qH qH.answer = 1 := by decide
theorem edb_eq : Spec.edbPreds qH = {10,11,12,13,14,15,16,17,18,19,20,21} := by decide

macro "har_tac" : tactic => `(tactic| first | exact Hard.har0 | exact Hard.har1 | exact Hard.har2 | exact Hard.har3 | exact Hard.har4 | exact Hard.har5 | exact Hard.har6 | exact Hard.har10 | exact Hard.har11 | exact Hard.har12 | exact Hard.har13 | exact Hard.har14 | exact Hard.har15 | exact Hard.har16 | exact Hard.har17 | exact Hard.har18 | exact Hard.har19 | exact Hard.har20 | exact Hard.har21)

end Hard
