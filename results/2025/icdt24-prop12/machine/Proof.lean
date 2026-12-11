import Spec
import Proof.HardCost
import Proof.Member

/-!
# Proof of Proposition 12

* Membership in NP (`Proof.isYes_mem_NP`): the encoding of an instance is, bit for bit, the
  encoding of the preorder token lists of its four trees (`Proof.enc_eq_encX`). On token lists, a
  witness gives the preorder position of the matched node and the values of the variables of the
  body; the verifier (`Proof.checkF`) checks the syntax, instantiates both patterns with a stack
  (`Proof.inst`) and compares the results with the source and target trees around that position.
* NP-hardness (`Proof.isYes_npHard`): a reduction from exact-one 3SAT (`Proof.red`), in the
  spirit of the paper's reduction from StringPatternMembership: interval variables are used as
  Boolean variables, a node `1(Z_{2v}, Z_{2v+1})` matched against `1(0)` forces exactly one of
  `Z_{2v}, Z_{2v+1}` to be the leaf `0`, and a clause node `2(Z_l, l ∈ c)` matched against `2(0)`
  forces exactly one literal of the clause to be true.
-/

theorem main : MainStatement := ⟨Proof.isYes_mem_NP, Proof.isYes_npHard⟩
