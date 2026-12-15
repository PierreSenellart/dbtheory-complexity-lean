# Machine-checking two years of database theory complexity results: results and data

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25094249.svg)](https://doi.org/10.5281/zenodo.25094249)
[![arXiv](https://img.shields.io/badge/arXiv-2612.18682-b31b1b)](https://arxiv.org/abs/2612.18682)

This repository has the Lean files and the data of the study reported in the paper
“Machine-Checking Two Years of Database Theory Complexity Results, with Logic and with
Machines” ([arXiv:2612.18682](https://arxiv.org/abs/2612.18682)), by Pierre Senellart
and Anton Gnatenko: every hardness or completeness result of PODS and ICDT 2025 and 2026
stated for a class that both libraries of the study define, formalized in Lean by a
language model from the published text, in two settings.

The logical setting uses the library
[DescriptiveComplexity](https://github.com/PierreSenellart/descriptive-complexity) at
version v1.5.0, of 18 November 2026, and the machine setting uses
[cslib-frontier](https://github.com/cslib-community/cslib-frontier).

    results/     for every result: the problem definition, the statement, and the proof
                 or the report of its run, in both settings (machine/ under each result)
    data.tsv     one line per result and setting: outcome, cost (the column `$`, to which the paper adds
                 `problem $`, the cost of the problem definition), durations, sizes, and tokens
    repeats.tsv  one line per repeat of a proof run: the result, the setting, how it
                 ended, its cost, and its duration
    check-result the check of a stored proof against the library, with the files
                 of checks/
    machine/     the version of the machine library used, and the patch that makes it
                 compile on the releases of Lean and Mathlib of the study; under lint/,
                 the two linters of the machine setting with their tests
    determinacy/ a result outside the sample, formalized apart from the study (see
                 the last section)
    PAPERS.md    the papers of the sample: the reference of each, its full version, and
                 its results

The papers of the sample are not included; `PAPERS.md` cites them all, each with its
license. The notes and the reports of the results quote them; a quotation remains under
the license of the paper it is taken from.

In `data.tsv`, `finding` is `yes` when the run of that setting established a point that
the appendix of the paper on findings describes for the result: for a result that is
proved, the proof corrects the published one. `second statement` is `yes` when
the linter of encoders and decoders rejected an earlier statement than the one given here.
The columns `closure …` are the sizes, in lines, of what the proof depends on: in the
files of the result, in the library, and below it.

## A result

`results/<year>/<result>/` has `Problem.lean` and `Spec.lean` with their notes, and
what the proof run left: `Proof.lean` and `Proof/`, or `REPORT.md` when the run stopped,
with the files that the report refers to. `machine/` has the same for the machine
setting. `repeat/` has what the repeat of a proof run left, which is apart from the
study: a proof, or a report. `finding/` has the report, and the files it refers to, of a
proof run on an earlier statement of the result, when the paper describes a finding of
that run and the run on the statement given here does not repeat it.

## Checking a proof again

With a checkout of the library at version v1.5.0, built with Lean 4.36.0 (`elan` reads
its `lean-toolchain`):

    git clone --branch v1.5.0 https://github.com/PierreSenellart/descriptive-complexity
    (cd descriptive-complexity && lake exe cache get && lake build)
    ./check-result results/2025/pods3725245-prop78b descriptive-complexity

The last command copies the files of the result to a temporary project that depends
on the library and runs the check of a proof run there. The proofs of the machine
setting need the machine library at the version given in `machine/`, with its patch.

## The linters and the tool

The tool that runs the protocol on a result of a paper is in the library's repository,
under [`formalize/`](https://github.com/PierreSenellart/descriptive-complexity/tree/master/formalize),
with the prompts, the checks, and the linter of the logical setting with its tests; its
`README.md` describes it. `checks/` here has the four files of the tool that
`check-result` uses.

`machine/lint/` has the linters of the machine setting. `EncodingLint.lean` accepts an
encoding that only writes the instance down; its rules are at the top of the file. For
any other encoding the statement gives a decoder `Spec.dec` with a proof `Spec.dec_enc`
that it inverts the encoding, which `CheckDecoder.lean` checks, and
`EncodingTimeLint.lean`, which has the rules of the linter of the logical setting, reads
the decoder and the encoder. Such a statement imports `Coding.lean`, the recursion on a
budget, which is the file of `checks/`. Each linter is run with `lean`
in a directory that has the compiled `Problem.lean` and `Spec.lean` of a result.

    bash machine/lint/tests/run <machine-library>

runs their tests, on a built checkout of the machine library at the version of
`machine/`.

## A result outside the sample

`determinacy/` is apart from the study: a theorem of a paper outside the sample, which
the conclusion of the paper mentions, proved in Lean with the protocol of the study and
three changes. `determinacy/README.md` describes it, the Lean files, and the report on
the proof that comes with them, which was generated by a language model.

## Archive

The repository is archived on Zenodo. The DOI
[10.5281/zenodo.25094249](https://doi.org/10.5281/zenodo.25094249) stands for all its
versions; version 1.0.0, which the paper cites, is
[10.5281/zenodo.25094250](https://doi.org/10.5281/zenodo.25094250).

## License

The files of this repository are under the Apache 2.0 license (`LICENSE`), as the
library is. `machine/port436.patch` modifies files of the machine library, which is
under the same license; `machine/NOTICE` is the notice file of that library. The
passages that the files quote from the papers of the sample remain under the license
of their paper: see `PAPERS.md`.
