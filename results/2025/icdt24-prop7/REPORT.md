# Report: Proposition 7 (`MainStatement`) not proved

## Verdict

**What blocks the proof: the paper's proof has a gap that I could not repair.** The gap is in
the converse direction of the reduction ("a solution set Γ for `f(φ)` gives a satisfying
assignment of `φ`"). Claim 19 and the closing case analysis in Appendix A.2.1.2 of the full
version assume that the "big" transformation `ρ1` is applied **exactly once** in each clause
example. Nothing in the paper justifies this, and I could neither prove it nor get around it.

What I am **not** claiming:

* I am not claiming that `MainStatement` is false, or that Proposition 7 is false. I found no
  counterexample, either to the proposition or to the paper's reduction.
* I am not claiming that `Problem.lean` / `Spec.lean` misformalize the paper. The forward
  direction of the paper's reduction holds under the formal semantics (checked
  numerically, see below).
* I am not claiming that the library lacks anything. A relativized ordered FO reduction from
  `ThreeSAT` (`threeSat_NP_hard`, `RelOrderedFOReduction`) looks sufficient for the
  first-order part, with labels written in binary through digits indexed by input elements
  under the order. That part would be long, but I see no obstacle to it.

`Proof.lean` is unchanged: `main` is still `sorry`, and `scripts/check.sh` does not pass.

Everything below is a paper-and-pencil argument (a **sketch**) unless it says otherwise.
Nothing in this report was checked in Lean. Two small claims were checked by Python scripts
that implement the semantics of `Problem.lean` (`report-scripts/`).

## The paper's reduction (as I read it)

From a 3-CNF `φ` over variables `p1..pn`, the paper builds:

* one pair `(tC, t⋆C)` per clause `C`;
  * `tC` is a "d-snake": path nodes `v1..vn`, all labelled `d`. Node `vk` has children
    `(v(k+1), Vk)`, and `vn` has children `(a, Vn)`, where `a` is a leaf.
  * The variable subtree `Vi` is `d(aC,i, bC,i)` if `pi` occurs positively in `C`,
    `d(bC,i, aC,i)` if it occurs negatively, and `d(aC,i, aC,i)` if it does not occur.
  * `t⋆C` is the "e-snake⋆" with `e` everywhere and variable subtrees `e(aC,i, bC,i)` or
    `e(aC,i, aC,i)`.
* two pairs `TS`: `h1(h2,h3) → h1(h3,h2)` and `h4(h5,h6) → h4(h6,h5)`.

Intended solution: `Γα = {ρα, ρswap}`. Here `ρα` maps the snake to the snake⋆ and swaps the
leaves of `Vi` exactly when `α(pi) = 0`; `ρswap = x(y,z) ⇝ x(z,y)`.

**Forward direction, checked numerically** (`report-scripts/forward_example8.py`, a direct
implementation of `MatchesAtRoot` / `Transforms` / `StepsAtMost`). On the paper's Example 8
(`n = 4`, three clauses), for all 16 assignments, `Γα` explains every pair within 3 steps
exactly when `α` satisfies `φ`. Patterns in the script use node variables, tree variables and
labels as in `PLabel`. The leaves of `ρswap` are node variables.

## Gaps in the converse direction, and how far I got

Let Γ be a solution for `f(φ)`: at most 2 valid transformations, each pair explained in at
most 3 steps.

### G1. Observation (2′): wrong as stated, but repairable

The paper argues that a shrinking `ρ↓` and a growing `ρ↑` "can copy at most three different
labels". That is false: a tree variable copies a whole subtree, with arbitrarily many labels.

**Repair (sketch).** Call a *fresh event* for a label `ℓ` a step that outputs a node labelled
`ℓ` whose parent changed. Such a node is a head node with a node variable bound to `ℓ`, or the
root of a copied tree variable.

* In `tC`, every leaf label `aC,i` / `bC,i` has a `d` parent. In `t⋆C` it has an `e` parent.
* So each of the `n + 3` distinct leaf labels of a clause example needs a fresh event in some
  step.
* A fresh event for `ℓ` needs a body node matched at a node labelled `ℓ` and a head node
  producing `ℓ`. Body and head nodes map injectively to tree positions.
* Hence one step produces at most `min(|body|, |head|)` fresh events.

With at most 3 steps, some transformation `ρ1` has `min(|body|, |head|) ≥ (n+3)/3`. This
replaces (1) and (2′).

### G2. Claim 18 (`ρ2` is a swap): no argument for the key step, but repairable

The claim rests on "`ρ1` cannot be applied to these examples, not even after applying
`ρ2`", for which the paper gives no argument.

**Repair (sketch).**

* In a TS example, the first step's body and the last step's head have at most 3 nodes. So
  both steps use the other transformation `ρ2`, which therefore has `|body|, |head| ≤ 3`.
* After one `ρ2` step, a TS tree has at most about 10 nodes. If `n ≥ 30`, `ρ1`'s body is too
  big to match anywhere in a TS derivation, so the TS pairs are explained by `ρ2` alone.
* The two TS pairs have disjoint labels, so `ρ2` contains no labels from Σ: a body label must
  occur in both sources, and a head label in both targets.
* A brute-force enumeration of all label-free patterns with at most 3 nodes in body and head,
  over all derivations of at most 3 steps (`report-scripts/enumerate_rho2.py`), leaves exactly
  four transformations: `x(u,v) ⇝ x(v,u)`, with `u` and `v` each a node or a tree variable.
  This was checked by computer, not in Lean.
* Every one of these preserves the tree as an *unordered* labelled tree.

### G3. Claim 19 and the final case analysis: assumes `ρ1` is applied exactly once — NOT repaired

The paper's final step says: "Since ρ1 has to be applied once to each pair …, the above three
cases cover all possible sequences". The three cases (`ρ1ρ2ρ2`, `ρ2ρ1ρ2`, `ρ2ρ2ρ1`) are only
the sequences with exactly one `ρ1`. The sequences `ρ1ρ1`, `ρ1ρ1ρ2`, `ρ1ρ2ρ1`, `ρ2ρ1ρ1` and
`ρ1ρ1ρ1` are never considered.

The proof of Claim 19 (the paper calls it "a rough sketch") rests on the same assumption, in
"neither ρ2 nor ρ1 would be able to restore this subtree" and in fixing the "bottom" of `ρ1`
from a single application.

**What I can prove (sketch).** Say a clause example is *once-mode* if some derivation for it
applies `ρ1` exactly once.

1. **`ρ1` lands at the root.** Swaps never change labels, so the single `ρ1` step must be at
   the root (the root label goes from `d` to `e`).
2. **Labels of `ρ1`.** Using two clause examples, the body labels of `ρ1` are in `{d, a}` and
   its head labels are in `{e}`.
3. **Exact shape.** Every internal node of the input must be matched by a node of the body
   that is not a tree variable. Otherwise a `d` would be copied into the output, or a unique
   leaf label would be lost. So the body has exactly the shape of the snake (`4n+1` nodes),
   with tree variables only at leaves, and the head has `4n−1` nodes.
4. **Dichotomy.** By the node counts in 3, in every other clause example `ρ1` can then be
   applied only once: after one application the tree has `4n−1 < 4n+1` nodes. So **either
   all clause examples are once-mode, or none is.**
5. **Once-mode case.** Here the paper's argument goes through rigorously:
   * the path swaps before and after `ρ1` are the same set for all examples;
   * `α(pi)` can be read off the head as "the leaves of `Vi` are kept in order";
   * a falsified clause needs three distinct swap steps plus `ρ1`, i.e. four steps.

**What I could not settle: the multi-mode case.** Here every clause example applies `ρ1` two
or three times and uses at most one swap. The obstacle is that a body can test label equality
with a repeated node variable. That separates absent variables (leaves `a, a`) from present
ones (`a, b`), so where `ρ1` can match, and how it lines up with the positions `1..n`, may
depend on the clause. A single global assignment can then no longer be read off `ρ1` the way
the paper does.

* Several partial arguments rule out the simple cases: two root applications with the same
  alignment; splitting the snake into a top and a bottom half; and anything that keeps the
  leaf `a` alive.
* I found neither a general argument nor a cheating Γ for an unsatisfiable `φ`.
* No alternative construction I considered kills the multi-application case cleanly.
  Equal-leaf gadgets for absent variables cannot be avoided: the target of an absent position
  must be correct whether or not `ρα` swaps it.

## Why I stopped

A complete Lean proof would need all of the following:

* a position, subtree and replacement theory for the nested inductive `OTree`, tied to
  `AtSomeNode` / `MatchesAtRoot`;
* the fresh-event counting (G1) and the size bounds (G2);
* a Lean proof of the 4-swap classification, which is a symbolic enumeration;
* the once-/multi-mode analysis (G3), whose multi-mode half I could not do even on paper;
* the counting, and the forward direction;
* the relativized ordered FO reduction into `Spec.L`, with binary labels, a proof of `Spec.WF`
  for its output, and `Represents` / `TreeAt` for the snake trees.

With a mathematical gap still open in the converse direction, I judged that I could not
finish this.

## Files

* `REPORT.md` — this report.
* `report-scripts/enumerate_rho2.py` — the enumeration behind G2: label-free transformations
  with at most 3 nodes in body and head that explain `h1(h2,h3) → h1(h3,h2)` within 3 steps.
  Output: exactly the four swap variants.
* `report-scripts/forward_example8.py` — the formal semantics in Python, and the forward
  direction on Example 8.
* `Proof.lean` — unchanged (`sorry`).
