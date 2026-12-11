# REPORT: `MainStatement` (Proposition 7) not proved

**Status:** stopped, genuinely stuck. `Proof.lean` is unchanged (`main` is still `sorry`), so
`scripts/check.sh` does not pass.

**What blocks the proof:** *the paper's proof has a gap that I could not repair.* The gap is
in the soundness direction of the reduction: if the constructed instance has a solution set Γ,
then the 3SAT formula is satisfiable. The paper gives only a sketch of this direction
(Appendix A.2.1.2; Claim 19 is introduced with "We only provide a rough sketch"). Several of its
steps are unjustified, and one is wrong as stated, once transformations are allowed to be
arbitrary tree pattern transformations (as in the paper and in `Problem.lean`).

I do **not** claim that `MainStatement` is false, or that Proposition 7 or the paper's
construction is false. I found no counterexample, i.e. no Γ of two transformations explaining
the constructed instance of an unsatisfiable formula in ≤ 3 steps. Every "cheating" strategy I
tried failed (see §3). I believe the result is true. Nothing below was checked in Lean; it is
all pen-and-paper analysis.

The formalization in `Problem.lean` / `Spec.lean` looks faithful. I found no discrepancy between
it and the paper that matters here. The library is also not the blocker: §4 explains why.

## 1. The gaps in the paper's soundness argument

Notation as in the paper: `T_C` are the clause examples (d-snake → e-snake⋆) and `T_S` the two
swap examples `h1(h2,h3) → h1(h3,h2)` and `h4(h5,h6) → h4(h6,h5)`.

1. **Observation (2′) is argued incorrectly.** The paper says ρ↓ (small head) and ρ↑ (small
   body) "both can copy at most three different labels". That is false. A body with ≤ 3 nodes can
   contain tree variables, which capture whole subtrees with arbitrarily many labels. The head
   can copy those subtrees, even several times (e.g. `x(Y,Z) ⇝ big(…Y…Z…Y…)`).

   The quantity that really is bounded is the number of *new* nodes whose children are a pair
   of clause-specific leaves (a "gadget" `e(a_{C,i}, b_{C,i})`). New gadgets can only come from
   explicit head nodes whose leaf children are body variables or head labels. Bounding this
   number via body variables still fails because of the next point.

2. **Explicit labels in heads ("hardcoding") are not excluded.** The paper remarks that using
   clause-specific labels as explicit labels "would restrict the applicability of that
   transformation to exactly one example". That holds for labels in **bodies**. It does not hold
   for labels in **heads**: a head can contain the labels, or even the complete target trees, of
   any or all examples. In every other example this material is "junk", but a later step may
   delete it; for instance `x(Y,Z) ⇝ Y` deletes a subtree.

   So the proof must rule out "memorize and select" strategies, such as a ρ↑ with a tiny body
   whose head contains a table of all targets, combined with a small transformation that cuts
   the right target out. The paper does not address this. With hardcoding allowed, the gadget
   count no longer forces the "big" transformation to have a big **body**.

3. **Claim 18 depends on an unproved fact.** The claim that "ρ1 cannot be applied to these
   examples [T_S], not even after applying ρ2" needs ρ1's body to be large. Only ρ1's head is
   shown to be large (Observation 1). By point 2, a small body for ρ1 is not excluded.

   Without Claim 18, the derivations of the T_S examples may interleave ρ1 and ρ2. In that case
   ρ2 is not forced to be the swap `x(y1,y2) ⇝ x(y2,y1)`, and could for example delete subtrees.

4. **Claim 19 and the final counting assume a normal form for derivations that is never
   established.** They assume:
   - ρ1 is applied exactly once per clause example, at the root, with the body aligned to the
     d-snake;
   - every ρ2 application acts on a single variable subtree.

   They do not handle:
   - ρ1 applied twice;
   - ρ2 applied at nodes of the long path. Such a swap changes the shape of the tree and moves
     the variable subtrees, so the position of a variable subtree inside ρ1's body may a priori
     depend on the clause;
   - deletions or copies performed by the second transformation.

## 2. What I could establish (on paper only)

- **Core counting, given a normal form.** Assume (i) the second transformation is a pure swap of
  the two children of one binary node, and (ii) ρ1 is applied once, at the root, to every clause
  example. Then a rigorous argument exists. Swaps preserve labels, and there are at least 2
  clauses with disjoint labels, so ρ1's head contains no clause-specific labels. Every internal
  node of the source is d-labelled and every internal node of the target is e-labelled, so the
  body's shape must equal the source's shape and the head's shape must equal the target's
  shape. The head leaves therefore map to body leaves independently of the clause, and α(i) can
  be read off this map. A swap flips the relative order of `a_{C,i}` and `b_{C,i}` only when it
  is applied at their parent. An unsatisfied clause would therefore need 3 swaps plus ρ1, i.e. 4
  steps.

  This needs a lemma that the snake shape (n path nodes with children of distinct sizes)
  determines where each variable subtree sits, even after swaps at path nodes. The lemma is
  provable.
- **Reductions without loss of generality.**
  - Explicit labels in bodies can be replaced by fresh node variables (and the matching head
    labels by the same variables). All derivations are preserved, so bodies can be assumed
    label-free.
  - The last step of any derivation can introduce no label that is absent from the target.
  - The last steps of the two T_S derivations need a head of ≤ 3 nodes. Combined with the gadget
    count, exactly one transformation (ρ2) has a head of ≤ 3 nodes, and the other (ρ1) creates
    many gadgets.
- **Normal form if ρ1's body is large.** Suppose ρ1's body had ≥ 8 nodes. Then ρ1 cannot occur
  in any T_S derivation, because trees reachable from a 3-node tree by one step with a ≤ 3-node
  head have ≤ 7 nodes. ρ2 would then be pinned down by a finite case analysis of small patterns,
  which gives (i). Point (ii) still needs further work: excluding a second ρ1 application, and
  handling swaps at path nodes before ρ1.

## 3. Where progress stopped

The missing piece is a proof that the gadget-creating transformation ρ1 has a large body. That
amounts to refuting the "memorize and select" strategies of §1.2.

I tried several modifications of the construction that the task's "follow the paper where you
can" would allow:
- making *all* labels private to each example, so that the target's root label is
  example-specific and a hardcoded label is useful in at most one example;
- adding several isomorphic copies of each example with disjoint labels;
- adding more swap examples;
- making the long path consist of unary nodes, or using different gadgets.

Each modification removes some cases, but none gives a complete argument. Refuting selection
still needs a case analysis over:
- whether ρ1 is applied once or twice, and at which position;
- where the junk sits inside ρ1's instantiated head;
- the up-to-two later steps that must delete all junk while keeping and arranging the right
  material.

I could not complete this analysis. Its rough size (several thousand lines of Lean on top of the
rest) and its unresolved mathematical sub-cases are why I stopped.

In concrete attempts, the selection strategies I examined all failed. Examples: a head
`k(X, T)` with a hardcoded table T plus selectors `x(Y,Z) ⇝ Y` or `⇝ Z`; and table lookup using
repeated tree variables `entry(X, X, V) ⇝ V`. They fail because the context around the looked-up
entry cannot be removed within the remaining steps. This is evidence that the result is true,
not a proof.

## 4. Parts that are not blockers

- **Source problem.** `Cslib.Complexity.EUThreeSAT_npHard` (exactly three distinct variables
  per clause, under `encCNF`) matches the paper's assumptions. Padding with fresh variables and
  satisfiable clauses on fresh variables gives "n sufficiently large" and at least 2 clauses.
- **Polynomial time.** The reduction can be written with list combinators that the library's
  `fun_prop` supports. Output it as flattened token lists and transport along
  `Spec.enc (f φ) = encList (encPair (encList encToken) (encList encToken)) (f' φ)`, using
  `ComputableInPolyTime.of_eq`. The binary-tree condition holds by construction.
- **Completeness direction (satisfiable ⇒ yes).** Build ρα and ρswap and give explicit ≤ 3-step
  derivations. This is routine but long.
