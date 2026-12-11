# Report: `MainStatement` (Corollary 26, "Deciding CQ¬_HT membership is EXPTIME-hard") not proved

## Verdict

I stopped without a proof. `Proof.lean` is unchanged and still has its `sorry`, so
`scripts/check.sh` does not pass.

**What blocks the proof: the library lacks something, and the paper's own proof leaves a gap that I
could not close here.** The paper's proof of Corollary 26 is a chain of reductions. Its source
problem, and one step of the chain, are not proved in the paper:

1. **The source of hardness is an outside result that the library does not have.** Section 6.1
   reduces from *full-tgd (single-rule datalog / "sirup") fact entailment in combined complexity*.
   It cites Gottlob and Papadimitriou, *On the complexity of single-rule datalog queries* (Inf.
   Comput. 2003), for its EXPTIME-hardness. cslib-frontier has no datalog, tgd or sirup problem and
   no such hardness result. The only EXP-hard problems it proves hard under `PolyTimeReducible` are
   the raw machine problems `Cslib.Complexity.BoundedHalting` and `BoundedTermination`
   (`polyTimeHard_EXP`). These are about the multi-tape machines of
   `Turing.MultiTapeTM`, with a step bound written in binary.
2. **Proposition 31 is used but not proved in the paper.** The proof of Theorem 25 needs it "w.l.o.g.":
   entailment can be reduced in polynomial time to instances `⟨t′, D′⟩ ⊨ a′` where `D′` already
   shows that `t′` is not uniformly one-bounded. The paper says (Appendix A, Remark) that its proof is
   only in the supplementary material (doi:10.5281/zenodo.18010617), which is not part of this paper.
   The step is needed. Without it, when `t` happens to be one-bounded on `D` and `⟨t, D⟩ ⊭ a`, the ded
   `t₂ = d₁ ∧ … ∧ d_|D| ∧ p₁ ∧ … ∧ pₙ → n ∨ a` may still be one-bounded, and the reduction fails.

So a Lean proof cannot "follow the paper's proof" from what the library provides. It would first have
to formalise, from scratch:

* (a) an EXPTIME-hardness proof for sirup entailment (Gottlob–Papadimitriou) or for some other
  datalog/ded problem, by simulating exponential-time `MultiTapeTM` runs (binary counters of
  polynomial arity for time and tape cells, all inside a single rule) and proving the simulation
  correct against the library's machine semantics;
* (b) Proposition 31, or a variant of the construction that does not need it;
* (c) the parts of Theorems 16, 23 and 25 that the reduction uses, at the level of the Lean
  definitions (`Contained`, `Hom`, `InCQHT` over all safe `q₁`). This needs the chase and
  universal-model-set reasoning for deds, which the paper only sketches;
* (d) a multi-tape Turing machine computing the whole reduction (machine description and input ↦
  query) in polynomial time with respect to `encBits`/`Spec.enc`, i.e. `ComputableInPolyTime`.

Each of (a)–(d) is a large formalisation project in its own right. (a) alone is a research-level
simulation argument that the paper does not give. I did not find a shortcut in the library.

## What I checked in the library

* `CslibFrontier/Computability/Complexity/Problems/BoundedHalting.lean`: `polyTimeHard_EXP :
  PolyTimeHard @EXP encBits BoundedHalting`. This is the only usable EXP-hard source, together with
  `BoundedTermination`, and `PolyTimeHard.trans` would compose with it. But we would still need
  (a)–(d) to get `PolyTimeReducible encBits Spec.enc BoundedHalting {q | IsYes q}`.
* A search for datalog, Horn-style rules, tgds, chase, sirups and succinct problems turned up nothing
  usable. `HornSAT` is propositional and in P.
* `CslibFrontier/Computability/Circuit/Boolean/Tableau/{Succinct,Decoder/*}.lean` builds a succinct
  tableau CNF and a linear-size decoder circuit for multi-tape machines (Williams' sketch). That
  could in principle be a starting point for a different hardness route via Succinct-SAT, which
  gives EXP-hardness because `EXP ⊆ NEXP` and EXP is closed under complement. But the library
  proves no `PolyTimeReducible`/`ComputableInPolyTime` statement for building the decoder, and
  Succinct-SAT is not stated as an NEXP-hard problem. A reduction from Succinct-SAT to CQ¬_HT
  membership would also be new mathematics, not the paper's proof.

## Is `MainStatement` false as formalized? No evidence of that

I looked for mismatches between `Problem.lean`/`Spec.lean` and the paper, or degenerate cases, and
found none that would make the statement false:

* `{q | IsYes q}` is non-trivial. The empty query `⟨[], []⟩` is a yes-instance: it holds in every
  database, and the identity substitution is a `Hom` to every `q₁`. Any unsafe query is a
  no-instance. So hardness is not ruled out by the set being `∅` or everything. Both points are
  short arguments that I did not check in Lean.
* `PolyTimeHard @EXP Spec.enc` is the standard notion (many-one polynomial-time reductions on
  multi-tape machines), and `Spec.enc` is within a constant factor of the textbook size.
* Constants in queries, nulls only in databases, contradiction queries `P(x̄) ∧ ¬P(x̄)` with
  distinct variables, and `q₁` ranging over safe queries all match Definition 3 and Section 3 of the
  paper. The paper's reduction (Section 6.1) only uses constants and variables in queries, which
  the formalisation supports.

I believe the statement is true if the cited results are, i.e. if sirup entailment is
EXPTIME-hard and Proposition 31 holds. But I did not prove it, and could not with the resources
here.

## Further weaknesses in the paper's argument (for the record; these are not the main blocker)

* **Definition 20, read literally, is too strong.** It asks that *every* atom `a ∈ M` of a model in
  the universal model set be `RHS(t)[σ]` for some trigger `σ` on `D`. Since `M ⊇ D`, this fails for
  any atom of `D` whose predicate does not occur in the RHS. Read this way, no ded with such a `D`
  is uniformly one-bounded, and Theorem 23 would make CQ¬_HT empty. That is false: the empty query,
  and every negation-free CQ, are in CQ¬_HT. The intended reading is clearly `a ∈ M \ D`. The fix is
  easy, but it is needed.
* **The soundness half of Theorem 23 is a sketch.** It builds "partial models" by picking one RHS
  atom for each trigger of `ded(q₂)` on `freeze(q₁)`. It then argues by induction that some choice
  avoids every contradiction `Pᵢ ∧ notPᵢ`. It does not show that the resulting set is a model:
  the chosen atoms may create new triggers, and the universal-model-set homomorphisms may move the
  nulls of `freeze(q₁)`. One-boundedness constrains the *minimal* models, not arbitrary choice
  sets. So an extra argument is needed to get a contradiction-free model. I did not find a
  counterexample, but a formal proof would need to supply that argument.
* **The Theorem 25 proof** depends on Proposition 31 (see above) and on informal facts about the
  universal model sets of `⟨t₂, D′⟩`. The minimality and uniqueness arguments I checked by hand
  look correct once Definition 20 is read as `M \ D`.

## Where progress stopped

I read the paper's proof chain (Corollary 26 ⇐ Theorem 25 + Theorem 23 ⇐ Proposition 31 +
Gottlob–Papadimitriou), the problem and spec files with their notes, and the library's complexity
API (`PolyTimeHard`, `EXP`, `BoundedHalting`, the tableau and succinct-tableau modules). I checked
the formalisation for discrepancies and found none. I wrote no Lean beyond what was given. The
missing source result (a) is not in the library and not in the paper, and step (b) is outside the
paper. Together they make a faithful formal proof infeasible here.
