# Report: `MainStatement` (Theorem 5.15(2), ⪯^edit-dist-specialization-existence is coNExpTime-complete) — not proved

## Verdict

**What blocks the proof: the library lacks something.** cslib-frontier has no NEXP-hard or
coNEXP-hard problem of any kind. It has no exponential-size (succinct) Cook–Levin or tiling
theorem, and nothing on the product homomorphism problem. The hardness half of
`MainStatement` has to show that *every* problem `A` with `Aᶜ ∈ NEXP enc` reduces in
polynomial time to `{i | IsYes i}`. So it needs a generic NEXP-hardness proof for the library's
multi-tape NTM model, built from scratch. The paper does not prove this either. Its hardness
argument (proof of Theorem 5.17 in the full version, p. 28–29) is one sentence that cites
[CD15] (ten Cate–Dalmau, *The product homomorphism problem and applications*, ICDT 2015):
fitting-CQ existence is coNExpTime-complete.

I found no evidence that `MainStatement` is false as formalized, or that the paper's result is
false. As far as I can tell the formal statement is a faithful and true rendering (see below).
I stopped because of the size of the missing infrastructure, not because of a mathematical
obstruction. `Proof.lean` is unchanged and still contains `sorry`, so `scripts/check.sh` does
not pass.

## What was checked in Lean

`Proof/Partial.lean` (not imported by `Proof.lean`; compile it with
`lake env lean Proof/Partial.lean`) proves the combinatorial core of the paper's argument
without `sorry`. Its axioms are only `propext`, `Classical.choice` and `Quot.sound`:

```lean
theorem Problem.isYes_iff (x : Instance) :
    IsYes x ↔ x.WellFormed ∧ (∀ e ∈ x.pos, Answers x.query e.facts.toFinset e.tuple) ∧
      ∃ r, x.InL r ∧ Fits r x.pos x.neg
```

In words, a well-formed `(q, E)` has a ⪯^edit-dist-specialization exactly when:

- `q` fits `E⁺`, and
- some CQ of the query language `L` fits `E`.

This is the paper's characterisation, "(i) there is a CQ over S that fits E, and (ii) q fits
E⁺". The proof has three parts:

- `isSpecialization_exists_of`: edit distances are natural numbers, so a fitting CQ below `q`
  of least edit distance is a specialization. This is the well-foundedness argument (Theorem 5.9).
- `conj`, `answers_conj`, `answers_of_answers_conj`, `conj_contained`: the CQ `q ∧ r`, with
  `r`'s existential variables renamed apart and its answer variables identified with `q`'s. It
  is in `L`, fits `E` and is contained in `q`.
- The converse: a specialization `q' ⊆ q` that fits `E⁺` forces `q` to fit `E⁺`.

So `MainStatement` is equivalent to the coNExpTime-completeness, under `Spec.enc`, of
"well-formed, `q` fits `E⁺`, and some safe CQ over the schema of `(q, E)`, with the arity of
`q` and a repetition-free head, fits `E`".

## What remains, and why it was not done

### 1. Membership: `{i | ¬ IsYes i} ∈ NEXP Spec.enc`

This is feasible in principle with the library, but it is a substantial machine-level
development. The complement is the union of three sets:

- the ill-formed instances (polynomial time);
- the instances where `q` fails on some positive example. A deterministic check enumerates all
  assignments of `q`'s variables, within time 2^{poly(n)};
- the instances where no CQ in `L` fits `E`. By the product construction, this holds iff
  either:
  - the product Π E⁺ is not "safe" (some coordinate of the distinguished tuple occurs in no
    fact of the product restricted to the schema), or
  - there is a homomorphism from Π E⁺, restricted to the schema, to some negative example.

  The product and a guessed homomorphism have size 2^{poly(n)}.

For Lean, this means:

- formalizing direct products of data examples, and the "most specific fitting CQ" lemma
  [CDFL23];
- writing the exponential-certificate verifier as a polynomial-time function in the
  `fun_prop`/`polytime` framework, checked on exponentially padded inputs;
- lifting it to `NTIME (2^{n^k})` through the padding/upward-translation API
  (`Classes/Padding.lean`; compare `preimage_pad_mem_NEXP` in `Classes/MIP/NEXP.lean`).

None of these pieces is in the library for this problem.

### 2. Hardness: every coNEXP problem reduces to `IsYes` — the real blocker

The library's hardness tooling stops at NP. Its only generic hardness result is Cook–Levin:

- `CookLevin/*.lean` (about 2,300 lines) on top of the feature/tableau infrastructure;
- the tableau has polynomially many variables, written out explicitly.

There is no NEXP-complete problem to reduce from (`grep -r NEXP` finds only class
definitions, inclusions, padding, hierarchy and MIP ⊆ NEXP). A proof would need all of the
following:

1. **Generic NEXP-hardness for the library's machines.** For an NTM that decides `Aᶜ` in time
   2^{n^k}, the accepting runs on `enc a` must be described *succinctly*: an exponential grid
   of configurations with local window constraints (an exponential tiling or succinct
   Cook–Levin). This would be a new, exponential-scale analogue of `CookLevin.Tableau` and its
   correctness proof.
2. **The [CD15] encoding.** The grid must be encoded as the existence of a homomorphism from a
   product of polynomially many small positive examples to a negative example:
   - binary counters over the product coordinates;
   - horizontal and vertical successor relations simulated via the product;
   - tile constraints in the negative example.

   Then one shows that no fitting CQ exists iff the machine accepts. The paper gives none of
   this; it is cited. The [CD15] hardness proof is the technically hardest part of the whole
   theorem.
3. **The reduction as a function.** The reduction `a ↦ (q, E)`, with `q` for instance the
   empty-body Boolean query (it is well formed, in `L`, and fits every positive example), has
   to be written as a function proved `ComputableInPolyTime` from the arbitrary `enc` to
   `Spec.enc`.
4. **Composition** with `Problem.isYes_iff` above, and the complement bookkeeping
   (`PolyTimeReducible.compl`).

Items 1–3 are a research-scale formalization, many thousands of lines of new Lean beyond
Cook–Levin. I could not complete it in this session, so I stopped here rather than leave a
partial development that does not build.

## Sanity checks on the formalization (sketch, not in Lean)

- **Boolean queries.** For arity 0, the empty-body Boolean query is safe and lies in `L`. So
  hardness of Boolean CQ fitting existence would transfer directly through `isYes_iff`.
- **Edit distance.** `editDist` is `sInf` over a set that may be empty. This does not matter
  for existence: only the well-foundedness of `ℕ` is used.
- **Encoding.** `Spec.enc` length and `Problem.size` are linearly related
  (`Spec.enc_length_le`, `Spec.size_le_enc`). So `NEXP Spec.enc` is the paper's class.

I found no counterexample to `MainStatement`. Every reason I have to believe it is true goes
through the cited result [CD15], which I did not check in Lean.
