# Structure of the proof of `MainStatement`

`MainStatement = PSPACE.Complete (wellFormed ⊓ problem)` is proved in `Proof.lean` as
`⟨FCD.member, FCD.hard⟩`.

## Membership (`FCD.member : SOTCDefinable (wellFormed ⊓ problem)`, `Proof/Complete7.lean`)

An SO(TC) walk over the word structure of the instance runs the nondeterministic evaluation of a
linear program (Lemma 3.13 of the paper). State relations: `D` (index correspondence of sibling
items, used to compare binary names and list lengths), `E` (equal distances between word
boundaries, used to compare factors), `T` (a closed relation on rules, used to check linearity),
`Act`/`Par`/`Pend`/`Th` (stack of frames keyed by rule markers, parent atoms, pending relation
atoms, factors of the slots). Steps: push, replace (tail call on the recursive atom of a linear
rule), pop.

* `Split`, `Bits`, `Grammar`, `View`, `ViewMain`: `parse l = viewInst l` on strings of the grammar.
* `Pos`, `Sem1`–`Sem6`: position-level predicates and their meaning (names, factors, frames).
* `Walk`: the walk on natural-number positions; `FOBase`, `FOReal*`: its first-order sentences
  and their realization; `Member1`–`Member4`: the SO(TC) specification and transport.
* `Sound`, `SoundMain`, `ChecksWF`, `ChecksLin`: soundness (an accepting walk gives a yes-instance).
* `Complete1`–`Complete7`: completeness (a derivation gives an accepting walk; linearity bounds the
  stack because pushed frames go strictly down the reachability order).

## Hardness (`FCD.hard : PSPACE.Hard (wellFormed ⊓ problem)`, `Proof/Hard11.lean`)

Relativized ordered FO reduction from `SUCCINCTREACH` (PSPACE-hard in the library): a linear
program over the word `[0]` with relations `Ans`, `Reach` and one clause relation per element.

* `Lay`, `Lay2`, `Lay3`: generic layouts (token strings written by nested loops) and the theorem
  that their interpretation spells the generated string.
* `Hard1`: the instance; `Hard2`: well-formed and linear; `Hard3`–`Hard6`: it accepts iff a target
  state is reachable; `Hard7`–`Hard10`: the layout writes exactly `serialize (inst A)`;
  `Hard11`: the reduction.
