# Notes on `Problem.lean`

Paper: D. Figueira, R. Morvan, M. Romero, *Minimizing Conjunctive Regular Path
Queries* (PODS'25; full version arXiv:2504.00612). The formalized problems are the
ones in Corollary 6.4, item 3: the CRPQ and UCRPQ minimization problems
restricted to input queries over simple regular expressions (CRPQ(SRE), and
UCRPQ(SRE), i.e. UCRPQs whose every disjunct is in CRPQ(SRE)).

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `Param` (`crpq`, `ucrpq`) | The two problems of the Introduction (“Minimization problem for CRPQs”, “Minimization problem for UCRPQs”). The fixed part is which of the two is considered. |
| `SREFactor`, `SRE` | Simple regular expressions (Introduction, item on SREs; Section 5.3): concatenations of expressions of the form (i) `a⁺` with `a ∈ A`, or (ii) `a₁ + ⋯ + aₘ` with `a₁, …, aₘ ∈ A`. |
| `SREFactor.lang`, `sreLang` | The language of an SRE (concatenation of `{a}⁺` and `{a₁,…,aₘ}`). |
| `SREAtom`, `SRECRPQ` | A CRPQ (Section 2, “Conjunctive regular path queries”) whose atoms `x —L→ y` have `L` given by an SRE: CRPQ(SRE) of Section 5.3. |
| `Instance` | The input “a finite alphabet A, a (U)CRPQ over A and `k ∈ ℕ`”, with the query in (U)CRPQ(SRE). |
| `size` | Standard encoding size of the instance (see below). |
| `Database`, `Database.Path` | Graph databases `G = ⟨V(G), E(G)⟩`, `E(G) ⊆ V(G) × A × V(G)`, and labelled directed paths (the empty path is labelled `ε`) (Section 2). |
| `CRPQ`, `CRPQ.IsRegular` | A CRPQ over `A`: a tuple of output variables and a conjunction of atoms `x —L→ y` with `L` a regular language (Section 2). Used for the target query `δ` / disjuncts of `Δ`. |
| `CRPQ.Sat` | “`ū` satisfies `γ` on `G`”: a mapping `f : vars(γ) → V(G)` with `f(z̄) = ū` and, for each atom, a path from `f(x)` to `f(y)` labelled by a word of `L` (Section 2). |
| `CRPQ.numAtoms` | Number of atoms `‖γ‖_at`, the size measure of the paper. |
| `UCRPQ`, `UCRPQ.HasArity`, `UCRPQ.Sat` | A UCRPQ: finite set of CRPQs (disjuncts) of the same arity; its evaluation is the union of the evaluations (Section 2). |
| `UCRPQ.Equiv` | Query equivalence `Γ ≡ Δ` (containment both ways, i.e. same answers on every database) (Section 2). |
| `IsYes .crpq` | “Is there a CRPQ `δ` over `A` with at most `k` atoms such that `γ ≡ δ`?” |
| `IsYes .ucrpq` | “Is there a UCRPQ `Δ` over `A` whose every CRPQ has at most `k` atoms s.t. `Γ ≡ Δ`?” |

## Modeling choices

1. **Fixed vs. measured part.** As requested, `Param` only selects the problem
   (CRPQ or UCRPQ minimization). The alphabet, the query and `k` are all part of
   the measured `Instance`, as in the paper's problem statements (the alphabet is
   part of the input there).

2. **One instance type for both problems.** The input query is stored as a list
   of disjuncts (`Instance.query`). For the CRPQ problem, `IsYes .crpq` requires
   the list to consist of exactly one CRPQ; any other list is a no-instance. For
   the UCRPQ problem the list is the UCRPQ (a finite set of CRPQs in the paper;
   repetitions in the list do not change the semantics). The empty union is
   allowed for UCRPQs, as the paper only says “finite set”.

3. **Well-formedness conditions are in `IsYes`, not in `Instance`.** An input is
   a no-instance unless:
   * every letter index in an SRE is `< alphabetSize` (letters belong to `A`);
   * every SRE is a *non-empty* concatenation and every disjunction
     `a₁ + ⋯ + aₘ` has `m ≥ 1`. The paper does not spell out these two bounds
     explicitly; we take them as part of the definition of SRE, consistent with
     the paper's use of SREs (proof of Lemma E.17: “by definition of simple
     regular expressions, no language labelling an atom … contains the empty
     word”);
   * for UCRPQs, all disjuncts have the same arity `r` (existentially
     quantified in `IsYes .ucrpq`; for an empty union any `r` works).

4. **Alphabet.** The alphabet `A` is `{0, …, n-1}` (`Fin n` in the semantics),
   given by `alphabetSize = n`. Letters in SREs are natural-number indices.

5. **Variables** are natural numbers. Output tuples may repeat variables and need
   not be disjoint from / included in the atom variables (footnotes 4 and 5 of the
   paper). The set of variables of a query is implicit (those occurring in
   outputs or atoms); `CRPQ.Sat` uses a partial map `ℕ → Option V(G)` that must
   be defined on all those variables, which is equivalent to a total mapping
   `vars(γ) → V(G)` and also handles the empty database correctly.

6. **Target queries are unrestricted.** The target `δ` (resp. the disjuncts of
   `Δ`) ranges over all CRPQs over `A` whose atoms carry arbitrary *regular*
   languages (Mathlib's `Language.IsRegular`), as in the paper's problem
   statements; the SRE restriction applies to the input query only (footnote 12:
   “the minimization problem for UCRPQs whose input instances are
   UCRPQ(SRE)”). The target is required to have the same arity as the input,
   since the paper only defines containment/equivalence for queries of equal
   arity. The number of atoms of a target is the length of its atom list; since
   an existentially quantified list can be chosen without duplicates, this is
   the same as bounding the size of the set `atoms(δ)`.

7. **Databases are finite**, with nodes `Fin N` (`N = 0` allowed) and an
   arbitrary edge relation `Fin N → Fin n → Fin N → Prop`. The paper does not
   state finiteness explicitly; graph databases are standardly finite.

8. **`k`** is a natural number written in binary. The paper (footnote 1) remarks
   that unary vs. binary does not matter for this input; we use binary as the
   default.

9. **Size.** `size` counts: 1 + `alphabetSize` (the alphabet written letter by
   letter), plus for each disjunct 1 + the binary lengths of its output
   variables + for each atom 1 + binary lengths of its two variables + the SRE
   size; the SRE size is 1 + for each factor 1 + the binary length(s) of its
   letter(s); plus the binary length of `k`. Binary length is
   `bitLen m = ⌊log₂ m⌋ + 1` (so `bitLen 0 = 1`).

10. **Decision problems.** The paper defines minimization directly as decision
    problems (with the bound `k` in the input); these are the problems
    formalized, no other decision version is introduced.
