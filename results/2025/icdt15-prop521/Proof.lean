import Spec
import Proof.Membership
import Proof.Hardness

/-!
# Proposition 5.21: testing `sdi-dist(q, q') ≤ 1/k` is in `Π₂ᵖ` and NP-hard

* Membership (`Proof.mem_piP`): `sdi-dist(q, q') ≤ 1/k` iff the queries agree on all
  instances with fewer than `k` facts, iff for every valuation `h` of one query whose image
  has fewer than `k` facts, the other query maps into that image with the same head (the
  smallest distinguishing instance can be taken to be a homomorphic image of one query). This
  is a `∀∃` second-order sentence over the encoding.
* Hardness (`Proof.np_hard`): an ordered relativized first-order reduction from
  3-colorability. A graph `G` becomes `q() :- K₃ ∧ G` (the six atoms of the symmetric
  triangle on `a, b, c` and one atom per edge), `q'() :- K₃`, and `k = 7`; since a smallest
  distinguishing instance has at most six facts, the test holds iff `q ≡ q'`, iff `G` is
  3-colorable. (The paper reduces from CQ equivalence, choosing `k > max(|q|, |q'|)`; this is
  the same argument with the classical reduction from 3-colorability to CQ equivalence
  composed in.)
-/

theorem main : MainStatement := ⟨Proof.mem_piP, Proof.np_hard⟩
