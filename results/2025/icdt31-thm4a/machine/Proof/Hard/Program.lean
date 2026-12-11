import Problem

/-!
# The fixed program of the hardness proof

A binary counter runs along the timeline from time `1`; at each time, the clauses of a CNF are
evaluated under the assignment given by the counter, and the values of the quantifier prefix are
accumulated level by level as the blocks of the counter end.
-/

namespace Proof.Hard
open Problem

/-! ### Relation symbols -/

abbrev rBit : ℕ := 0
abbrev rSucc : ℕ := 1
abbrev rLast : ℕ := 2
abbrev rRoot : ℕ := 3
abbrev rQEx : ℕ := 4
abbrev rQAll : ℕ := 5
abbrev rCStart : ℕ := 6
abbrev rCNext : ℕ := 7
abbrev rCLast : ℕ := 8
abbrev rPos : ℕ := 9
abbrev rNeg : ℕ := 10
abbrev rVar : ℕ := 11
abbrev rOne : ℕ := 20
abbrev rZero : ℕ := 21
abbrev rBE : ℕ := 22
abbrev rNBE : ℕ := 23
abbrev rSat : ℕ := 24
abbrev rSatUpTo : ℕ := 25
abbrev rFin : ℕ := 26
abbrev rAcc : ℕ := 27
abbrev rDone : ℕ := 28
abbrev rG : ℕ := 29

/-! ### Variables of the rules -/

abbrev vk : ℕ := 0
abbrev vk' : ℕ := 1
abbrev vc : ℕ := 2
abbrev vc' : ℕ := 3
abbrev vv : ℕ := 4

def lit (ops : List Op) (R : ℕ) (args : List ℕ) : Literal := ⟨ops, ⟨R, args⟩⟩
def P := [Op.past]
def Y := [Op.prev]

def r1 : Rule := ⟨⟨rZero, [vk]⟩, [lit Y rBit [vk]]⟩
def r2 : Rule := ⟨⟨rOne, [vk]⟩, [lit Y rZero [vk], lit Y rBE [vk]]⟩
def r3 : Rule := ⟨⟨rZero, [vk]⟩, [lit Y rOne [vk], lit Y rBE [vk]]⟩
def r4 : Rule := ⟨⟨rOne, [vk]⟩, [lit Y rOne [vk], lit Y rNBE [vk]]⟩
def r5 : Rule := ⟨⟨rZero, [vk]⟩, [lit Y rZero [vk], lit Y rNBE [vk]]⟩
def r6 : Rule := ⟨⟨rBE, [vk]⟩, [lit P rLast [vk]]⟩
def r7 : Rule := ⟨⟨rBE, [vk]⟩, [lit P rSucc [vk, vk'], lit [] rOne [vk'], lit [] rBE [vk']]⟩
def r8 : Rule := ⟨⟨rNBE, [vk]⟩, [lit P rSucc [vk, vk'], lit [] rZero [vk']]⟩
def r9 : Rule := ⟨⟨rNBE, [vk]⟩, [lit P rSucc [vk, vk'], lit [] rNBE [vk']]⟩
def r10 : Rule := ⟨⟨rSat, [vc]⟩, [lit P rPos [vc, vv], lit P rVar [vk, vv], lit [] rOne [vk]]⟩
def r11 : Rule := ⟨⟨rSat, [vc]⟩, [lit P rNeg [vc, vv], lit P rVar [vk, vv], lit [] rZero [vk]]⟩
def r12 : Rule := ⟨⟨rSatUpTo, [vc]⟩, [lit P rCStart [vc]]⟩
def r13 : Rule := ⟨⟨rSatUpTo, [vc']⟩,
  [lit [] rSatUpTo [vc], lit P rCNext [vc, vc'], lit [] rSat [vc']]⟩
def r14 : Rule := ⟨⟨rFin, [vk]⟩, [lit [] rSatUpTo [vc], lit P rCLast [vc], lit P rLast [vk]]⟩
def r15 : Rule := ⟨⟨rAcc, [vk]⟩, [lit Y rFin [vk'], lit Y rZero [vk'], lit P rSucc [vk, vk']]⟩
def r16 : Rule := ⟨⟨rAcc, [vk]⟩, [lit Y rAcc [vk], lit Y rNBE [vk]]⟩
def r17 : Rule := ⟨⟨rFin, [vk]⟩, [lit P rQEx [vk], lit [] rBE [vk], lit [] rAcc [vk]]⟩
def r18 : Rule := ⟨⟨rFin, [vk]⟩,
  [lit P rQEx [vk], lit P rSucc [vk, vk'], lit [] rBE [vk], lit [] rFin [vk']]⟩
def r19 : Rule := ⟨⟨rFin, [vk]⟩,
  [lit P rQAll [vk], lit P rSucc [vk, vk'], lit [] rBE [vk], lit [] rAcc [vk], lit [] rFin [vk']]⟩
def r20 : Rule := ⟨⟨rDone, []⟩, [lit [] rFin [vk], lit P rRoot [vk]]⟩
def r21 : Rule := ⟨⟨rG, []⟩, [lit [Op.future] rDone []]⟩

def prog : Query :=
  ⟨[r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21],
    rG⟩

set_option maxRecDepth 100000 in
theorem prog_wellFormed : prog.WellFormed := by
  unfold Query.WellFormed
  refine ⟨?_, ?_, ?_⟩ <;> decide

end Proof.Hard
