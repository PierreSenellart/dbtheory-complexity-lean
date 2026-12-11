# Report: `MainStatement` (Corollary 4.15(1), ⪯^cod-specialization-existence is ExpTime-complete) was not proved

**What blocks the proof:** the paper's proof has an error that I could not repair. Membership in
EXP, for queries of arbitrary arity, rests on a theorem that is false for non-Boolean queries. The
authors withdraw that theorem in the full version and say the unrestricted-arity case is open.
Hardness has a further problem: the full version's argument covers only the Boolean case, and
it relies on constructions from another paper ([CDFL23]) that this project does not contain.

I do **not** claim that `MainStatement` is false. Its truth is an open research question, as
explained below. `Proof.lean` is unchanged, still contains `sorry`, and `scripts/check.sh` does not pass.

## 1. What `MainStatement` requires

`MainStatement` is `PolyTimeComplete @EXP Spec.enc {i | Problem.IsYes i}`. Following
`Problem.NOTES.md`, the problem includes annotated CQs of **every arity k**, as the
published Corollary 4.15 does. Proving it needs two parts:

* (membership) a multi-tape Turing machine that decides `IsYes` in time `2^(n^c)`;
* (hardness) a polynomial-time many-one reduction to `IsYes` from every problem in EXP. In
  practice this means a reduction from an EXP-complete problem; the library has
  `BoundedHalting.polyTimeComplete_EXP`.

## 2. The membership argument of the paper is broken for unrestricted arity

* The **published version** (`paper.txt`, lines 455–503) gives no proof of Corollary 4.15. It
  says it "obtain[s] a number of complexity results" from [CDFL23] "and the above reductions".
  Those reductions are Theorem 4.11 (⪯^cod-specializations ↔ `q ∧ q''` with `q''` weakly
  most-general fitting for `(E⁺, E'⁻)`) and Theorem 4.12. Membership in ExpTime goes through
  Theorem 4.11, combined with the ExpTime algorithm of [CDFL23] for the existence of weakly
  most-general fitting CQs.
* The **full version** (`full-version.txt`, footnote 2 at lines 650–651) says that this
  characterization "was erroneously stated for CQs of unrestricted arity", and that "also
  Corollary 4.16 [= published 4.15] was stated in the conference version of queries of
  unrestricted arity". Its Theorem 4.12 (= published 4.11) and Corollary 4.16 are restricted to
  **Boolean** queries. Example 4.13 there is a counterexample for unary queries. After its
  proof (line 873), the full version says: "We consider it likely that all complexities listed
  in Corollary 4.16 also hold for queries of unrestricted arity. One way to show that would be
  to reuse and adapt the (somewhat intricate) algorithms from [CDFL23]." So, by the authors'
  own account, no proof of the published statement for k ≥ 1 is known.

### Counterexample to the conference Theorem 4.11, checked in Lean

`report/Thm411Counterexample.lean` formalizes Example 4.13 of the full version against the exact
definitions of `Problem.lean` (it is outside the build; check it with
`lake env lean report/Thm411Counterexample.lean`). It uses only `propext`,
`Classical.choice` and `Quot.sound`. With R = 0 (binary), S = 1 (unary), a = 0, b = 1:

* the instance `x` has `q(x) :- R(x,x)`, positive example `({R(a,a), S(a)}, a)` and negative
  example `({R(a,a), S(b)}, a)`. It is well-formed (`Thm411.wellFormed`);
* condition 2 of the conference Theorem 4.11 holds for `q'(x) :- R(x,x), S(x)` (`Thm411.cond2`):
  * `q` fits E⁺;
  * `q' = q ∧ q''` with `q''(x) :- S(x)`;
  * `q''` is weakly most-general fitting for `(E⁺, E'⁻)` among the CQs of the instance, with
    `E'⁻ = {e ∈ E⁻ | q holds on e}`;
* yet `q'` is **not** a ⪯^cod-specialization (`Thm411.not_specialization`). The query
  `p(x) :- R(x,x), R(x,y), S(y)` satisfies condition (i) and `p ≺^cod_q q'`.

So the reduction from ⪯^cod-specialization-existence to weakly-most-general-fitting existence,
which the published membership proof relies on, is wrong for unary queries in this
formalization. I found no other route to membership in EXP for k ≥ 1.

The full version suggests adapting the tree-automata algorithms of [CDFL23]. That would mean
designing a new decision procedure for an open case. It would also need to be formalized down
to multi-tape Turing machines with an exponential time bound. Neither is within reach of this
task.

## 3. Hardness

The full version's hardness proof (Corollary 4.16(1), lines 795–833) is for Boolean queries.
Boolean instances are a sub-case of the problem in `Problem.lean`, so that reduction would
also serve for `MainStatement`. However, it is not self-contained:

* it adapts the proof of [CDFL23, Theorem D.14], an encoding of a fixed halting alternating
  linear-space Turing machine into examples;
* it also uses [CDFL23, Definition B.14] and the properties of that construction (the auxiliary
  CQ `p₀`, the fact that `p` is weakly most-general fitting).

None of this appears in the paper. Formalizing it would mean reconstructing that paper's
hardness proof. On top of that, one would have to:

* connect alternating linear space to EXP in the library;
* implement the reduction as a polynomial-time Turing machine over `Spec.enc`.

Hardness alone, though, would not prove `MainStatement`, because membership (Section 2) remains
unsolved.

## 4. Summary

| Part | Status |
|---|---|
| Membership in EXP, arbitrary arity (required by `MainStatement`) | The published proof is wrong: the conference Theorem 4.11 fails for k ≥ 1, which I checked in Lean. The authors call the case open; I could not repair it. |
| Membership in EXP, Boolean case | Proof depends on the [CDFL23] tree-automata algorithm; not attempted. |
| EXP-hardness | Proof in the full version (Boolean case) depends on [CDFL23, Thm D.14 / Def B.14]; not attempted. |

Files added: `REPORT.md` and `report/Thm411Counterexample.lean`. `Problem.lean`, `Spec.lean`,
their notes, `Proof.lean` and the library are unchanged.
