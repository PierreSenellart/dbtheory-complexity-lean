import Mathlib

/-!
# Hardness: the elements of the constructed program

The program built from a quantified Boolean formula, over the word `w = 0`:

* `Ans() ← start(X⃗)`, where `start` is `S` of the first variable (or `M` if there is none);
* for each variable `x`, if `x` is existential, `S_x(X⃗) ← next_x(X⃗[x := Y₀]), X_x ≐ X_x`,
  and if `x` is universal,
  `S_x(X⃗) ← next_x(X⃗[x := Y₀]), next_x(X⃗[x := Y₁]), Y₀ ≐ ε, Y₁ ≐ 0, X_x ≐ X_x`, where
  `next_x` is `S` of the next variable (or `M` after the last one);
* `M(X⃗) ← K_c(X⃗) (for every clause c), X_y ≐ X_y (for every variable y), U ≐ U`;
* for every positive (negative) occurrence of `x` in the clause `c`,
  `K_c(X⃗) ← X_x ≐ 0 (resp. X_x ≐ ε), X_y ≐ X_y (for every variable y)`.

Every argument list is the list `X⃗` of all the variables, in the order of the input. The
elements of the encoding are tagged triples of input elements; the unused coordinates of a
tag are padded with the least element.
-/

namespace FCProof

/-- The tags of the elements of the constructed structure. -/
inductive Tag
  -- variables
  | tX | tU | tY0 | tY1
  -- relation symbols
  | tAns | tM | tS | tK
  -- bit positions
  | tBX | tBK | tBU | tBY0 | tBY1
  -- declarations
  | tDAns | tDM | tDS | tDK
  -- units
  | tUM | tUS | tUK
  -- rules
  | tRAns | tRM | tRS | tRL | tRN
  -- pattern equations
  | tE0 | tE1 | tXX | tXM | tUU | tLp | tLn | tXL | tXN
  -- relation atoms
  | tA1 | tN0 | tN1 | tKA
  -- positions
  | tPA1 | tPN0 | tPN1 | tPE1 | tPXX | tPKA | tPXM | tPUU | tPLp | tPXL | tPXN
  | tHS | tHM | tHL | tHN
  deriving DecidableEq

open Tag

/-- All the tags. -/
def allTags : List Tag :=
  [tX, tU, tY0, tY1, tAns, tM, tS, tK, tBX, tBK, tBU, tBY0, tBY1, tDAns, tDM, tDS, tDK,
    tUM, tUS, tUK, tRAns, tRM, tRS, tRL, tRN, tE0, tE1, tXX, tXM, tUU, tLp, tLn, tXL, tXN,
    tA1, tN0, tN1, tKA, tPA1, tPN0, tPN1, tPE1, tPXX, tPKA, tPXM, tPUU, tPLp, tPXL, tPXN,
    tHS, tHM, tHL, tHN]

instance : Fintype Tag :=
  ⟨⟨allTags, by decide⟩, fun t => by cases t <;> decide⟩

/-- The sort of a tag (the index of `Spec.sortRel`). -/
def sortT : Tag → Fin 9
  | tX | tU | tY0 | tY1 => 0
  | tAns | tM | tS | tK => 1
  | tBX | tBK | tBU | tBY0 | tBY1 => 2
  | tDAns | tDM | tDS | tDK => 3
  | tUM | tUS | tUK => 4
  | tRAns | tRM | tRS | tRL | tRN => 5
  | tE0 | tE1 | tXX | tXM | tUU | tLp | tLn | tXL | tXN => 6
  | tA1 | tN0 | tN1 | tKA => 7
  | tPA1 | tPN0 | tPN1 | tPE1 | tPXX | tPKA | tPXM | tPUU | tPLp | tPXL | tPXN
  | tHS | tHM | tHL | tHN => 8

/-- The number of meaningful coordinates of a tag. -/
def arT : Tag → ℕ
  | tX => 1 | tU => 0 | tY0 => 0 | tY1 => 0
  | tAns => 0 | tM => 0 | tS => 1 | tK => 1
  | tBX => 1 | tBK => 1 | tBU => 0 | tBY0 => 0 | tBY1 => 0
  | tDAns => 0 | tDM => 0 | tDS => 1 | tDK => 1
  | tUM => 1 | tUS => 2 | tUK => 2
  | tRAns => 0 | tRM => 0 | tRS => 1 | tRL => 2 | tRN => 2
  | tE0 => 1 | tE1 => 1 | tXX => 1 | tXM => 1 | tUU => 0 | tLp => 2 | tLn => 2 | tXL => 3
  | tXN => 3
  | tA1 => 0 | tN0 => 1 | tN1 => 1 | tKA => 1
  | tPA1 => 1 | tPN0 => 2 | tPN1 => 2 | tPE1 => 1 | tPXX => 1 | tPKA => 2 | tPXM => 1
  | tPUU => 0 | tPLp => 2 | tPXL => 3 | tPXN => 3
  | tHS => 2 | tHM => 1 | tHL => 3 | tHN => 3

/-- A coordinate selection: each coordinate of the target is a coordinate of the source, or
padding. -/
abbrev SelT : Type := Fin 3 → Option (Fin 3)

def sN : SelT := ![none, none, none]
def s0 : SelT := ![some 0, none, none]
def s1 : SelT := ![some 1, none, none]
def s2 : SelT := ![some 2, none, none]
def s01 : SelT := ![some 0, some 1, none]
def s012 : SelT := ![some 0, some 1, some 2]

/-- The functional links of the structure. -/
inductive LinkR
  | bit | declSym | unitOf | headSym | inBody | eqLhs | atomSym | posOf | posVar
  deriving DecidableEq

open LinkR

/-- The target of a link, by tag. The links `atomSym` of `tA1`, `tN0`, `tN1` and `posVar`
of `tPN0`, `tPN1` are not selections; they are handled separately. -/
def lk : LinkR → Tag → Option (Tag × SelT)
  | bit, tX => some (tBX, s0)
  | bit, tU => some (tBU, sN)
  | bit, tY0 => some (tBY0, sN)
  | bit, tY1 => some (tBY1, sN)
  | bit, tS => some (tBX, s0)
  | bit, tK => some (tBK, s0)
  | bit, tAns => some (tBU, sN)
  | bit, tM => some (tBY0, sN)
  | declSym, tDAns => some (tAns, sN)
  | declSym, tDM => some (tM, sN)
  | declSym, tDS => some (tS, s0)
  | declSym, tDK => some (tK, s0)
  | unitOf, tUM => some (tDM, sN)
  | unitOf, tUS => some (tDS, s0)
  | unitOf, tUK => some (tDK, s0)
  | headSym, tRAns => some (tAns, sN)
  | headSym, tRM => some (tM, sN)
  | headSym, tRS => some (tS, s0)
  | headSym, tRL => some (tK, s0)
  | headSym, tRN => some (tK, s0)
  | inBody, tA1 => some (tRAns, sN)
  | inBody, tN0 => some (tRS, s0)
  | inBody, tN1 => some (tRS, s0)
  | inBody, tE0 => some (tRS, s0)
  | inBody, tE1 => some (tRS, s0)
  | inBody, tXX => some (tRS, s0)
  | inBody, tKA => some (tRM, sN)
  | inBody, tXM => some (tRM, sN)
  | inBody, tUU => some (tRM, sN)
  | inBody, tLp => some (tRL, s01)
  | inBody, tLn => some (tRN, s01)
  | inBody, tXL => some (tRL, s01)
  | inBody, tXN => some (tRN, s01)
  | eqLhs, tE0 => some (tY0, sN)
  | eqLhs, tE1 => some (tY1, sN)
  | eqLhs, tXX => some (tX, s0)
  | eqLhs, tXM => some (tX, s0)
  | eqLhs, tUU => some (tU, sN)
  | eqLhs, tLp => some (tX, s1)
  | eqLhs, tLn => some (tX, s1)
  | eqLhs, tXL => some (tX, s2)
  | eqLhs, tXN => some (tX, s2)
  | atomSym, tKA => some (tK, s0)
  | posOf, tPA1 => some (tA1, sN)
  | posOf, tPN0 => some (tN0, s0)
  | posOf, tPN1 => some (tN1, s0)
  | posOf, tPE1 => some (tE1, s0)
  | posOf, tPXX => some (tXX, s0)
  | posOf, tPKA => some (tKA, s0)
  | posOf, tPXM => some (tXM, s0)
  | posOf, tPUU => some (tUU, sN)
  | posOf, tPLp => some (tLp, s01)
  | posOf, tPXL => some (tXL, s012)
  | posOf, tPXN => some (tXN, s012)
  | posOf, tHS => some (tRS, s0)
  | posOf, tHM => some (tRM, sN)
  | posOf, tHL => some (tRL, s01)
  | posOf, tHN => some (tRN, s01)
  | posVar, tPA1 => some (tX, s0)
  | posVar, tPXX => some (tX, s0)
  | posVar, tPKA => some (tX, s1)
  | posVar, tPXM => some (tX, s0)
  | posVar, tPUU => some (tU, sN)
  | posVar, tPXL => some (tX, s2)
  | posVar, tPXN => some (tX, s2)
  | posVar, tHS => some (tX, s1)
  | posVar, tHM => some (tX, s0)
  | posVar, tHL => some (tX, s2)
  | posVar, tHN => some (tX, s2)
  | _, _ => none

end FCProof
