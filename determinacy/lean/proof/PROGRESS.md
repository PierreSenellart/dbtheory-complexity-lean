# PROGRESS — proof of `MainStatement` (Theorem 1, CQfDP undecidable)

## *** COMPLETE: `scripts/check.sh` prints CHECK PASSED; `main` depends only on
## propext, Classical.choice, Quot.sound; no `sorry` anywhere. ***

Theorem 5 (CQfDP.3 undecidable) was already fully proved in Proof/ (see Proof/CQ3/NOTES.md):
`cqRed : Nat.Partrec.Code → CQ3.Instance`, `cqRed_iff : CQ3.IsYes (cqRed c) ↔ ¬ (c.eval 0).Dom`,
`computable_cqRed` (Proof/Final.lean).

## Proof of Theorem 1 (this session)
Reduction CQfDP.3 → CQfDP (paper §IV.B, CQfDP ⇔ CQfDP.2 ⇔ CQfDP.3, Lemma 4) by the
translation `Trans.tr : CQ3.Instance → Problem.Instance`. It keeps the arities, turns the
constants into `List.range numConsts`, and leaves terms, atoms and queries unchanged.
* The equivalence does NOT hold for every instance. In `Problem.view`, a free variable that does
  not occur in the body ranges over the domain. Example: no views and Q0(x) = true is a
  CQfDP.3 yes-instance but a CQfDP no-instance. So the proof is restricted to `Trans.InstOK`:
  every free variable of every query occurs as a `var` in some body atom. Spider instances
  satisfy it (`Main1.instOK_instOf`).
* Transfer (`Trans.view_iff`): under `Emb D col S e`, `a ∈ view (trCQ q) S ↔ ∃ b, a = b.map e ∧
  D.SatCQ col q b`. Here `e` is injective and fixes the constants, S's facts are the images of
  the facts of colour `col`, and the arguments of facts lie in `S.dom`.
* CQ3 ⇒ CQfDP: `mk2 D1 D2` is the coloured structure on `{x // x ∈ D1.dom ∪ D2.dom}`, with
  D1 green and D2 red (`subset_of_cq3`, applied twice).
* CQfDP ⇒ CQ3: `emb D` sends the constants to their indices and the other elements to
  `numConsts + index`; `img D col` is the image structure.

## Files (new)
* Proof/Trans.lean — tr, well-formedness (`wf_trCQ`), transfer, `isYes_tr_iff`.
* Proof/TransComp.lean — `primrec_tr` (CQ3Spec coding → Spec coding).
* Proof/Main1.lean — `instOK_cqRed`, `red1_iff`, `computable_red1`, `main_thm1 : MainStatement`.
* Proof.lean — `theorem main : MainStatement := Main1.main_thm1`.

## Lemmas still `sorry`
(none)
