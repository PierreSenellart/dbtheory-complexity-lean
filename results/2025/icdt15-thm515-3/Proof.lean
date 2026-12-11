import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Theorem 5.15(3) of ten Cate, Kolaitis, Lutz, *Query Repairs* (ICDT 2025)

`⪯^edit-dist`-repair verification is in `Σ₃ᵖ` (`PF.MEM.mem`) and `Π₂ᵖ`-hard
(`PF.HW.hard`).

* **Hardness** (`Proof/HardSem.lean`, `Proof/WordProg.lean`, `Proof/HardWord.lean`,
  `Proof/Hardness.lean`): an ordered first-order reduction from `QBFPi 2`
  (`∀∃`-QBF, `Π₂ᵖ`-complete in the library). As in the paper, the input query is
  the empty Boolean query `q∅`, so that the edit distance to a CQ is the size of
  its core; the positive example offers, for every universal variable, a choice
  between two facts, and the negative example is a gadget encoding the clauses
  plus one copy of the positive example per removable fact, so that a fitting CQ
  with a small core exists iff some assignment of the universal variables
  falsifies the formula for all assignments of the existential ones. The
  instance is written as a word by a first-order *word program*
  (`Proof/WordProg.lean`).
* **Membership** (`Proof/MemCQ.lean` to `Proof/Membership.lean`): a
  `Σ₃` second-order sentence. The first block guesses digit offsets and number
  indices (verified by a first-order recursion), a core `C` of `q`, a core `Q'`
  equivalent to `q'` written relative to `C`, and the homomorphisms witnessing
  these and the positive fits of `q'`; the second block ranges over the
  competitors `Q` written relative to `C` with `|C ⊕ Q| < |C ⊕ Q'|` (counted by an
  injection), over the endomorphisms of `C` and `Q'` and the maps of `q'` to the
  negative examples; the third block guesses the witnesses that a competitor is
  not a fitting core. Correctness goes through a reformulation of repairs
  (`PF.isRepair_iff`), following the paper's upper-bound argument.
-/

theorem main : MainStatement := ⟨PF.MEM.mem, PF.HW.hard⟩
