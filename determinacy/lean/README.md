# Undecidability of finite determinacy of conjunctive queries: the Lean proof

Files to check again the Lean proof that the problem CQfDP of Gogacz and
Marcinkowski (“Red Spider Meets a Rainworm: Conjunctive Query Finite
Determinacy Is Undecidable”, PODS 2016, Theorem 1) is undecidable. Assembled
on 2026-12-03.

## How to check

    ./verify.sh

The script needs git, sha256sum, and Lean's version manager elan
(https://lean-lang.org/install/), which installs Lean 4.36.0 on first use.
It then:

1. compares the files with `SHA256SUMS`;
2. clones the library cslib-frontier into `cslib-frontier/` at the commit
   below and applies `library-lean-4.36.patch`;
3. lets Lake download the dependencies (Mathlib, …) at the commits recorded
   in `proof/lake-manifest.json`, and compiles everything;
4. checks that `main` in `proof/Proof.lean` has type `MainStatement`
   (defined in `proof/Spec.lean`) and prints the axioms it depends on.

The last lines must be those of `expected-output.txt`: the three standard
axioms `propext`, `Classical.choice`, and `Quot.sound`, then `CHECK PASSED`.

Compiling the needed part of Mathlib takes about 35 minutes on 20 cores and about
20 GB of disk. `MATHLIB_CACHE=1 ./verify.sh` downloads compiled Mathlib
files instead, if the Mathlib project still serves them for this commit.

## What a reader has to trust

- `proof/Problem.lean`: the definition of the problem (instances,
  yes-instances, size). `proof/Spec.lean`: the encoding of instances and the
  statement `MainStatement`, i.e., that the set of yes-instances is not
  computable. These two files import Mathlib only.
  `proof/scripts/frozen.sha256` holds their hashes as they were before the
  proof was written, and the check compares them.
- Lean 4.36.0 and the libraries below.

Nothing in `proof/Proof.lean` or `proof/Proof/` has to be read: Lean checks it.

## Contents

| Path | What it is |
|---|---|
| `verify.sh`, `SHA256SUMS`, `expected-output.txt` | the check, the hashes of the files, and the output of the check when the archive was made |
| `proof/Problem.lean`, `proof/Spec.lean`, and their `NOTES.md` | definition and statement of Theorem 1 |
| `proof/Proof.lean`, `proof/Proof/` | the proof. `Proof/Rainworm/` is Lemma 20 (with its own problem and statement files); `Proof/CQ3/`, `Proof/Green/`, `Proof/L2/`, `Proof/Spider/`, and the files directly under `Proof/` other than the next three are Theorem 5 (CQfDP.3); `Proof/Trans.lean`, `Proof/TransComp.lean`, and `Proof/Main1.lean` go from Theorem 5 to Theorem 1 |
| `proof/PROGRESS.md`, `proof/PROGRESS-thm5.md` | the notes that the model kept while writing the proofs of Theorem 1 and of Theorem 5 |
| `proof/scripts/` | the check used in the experiment, unchanged |
| `proof/lakefile.toml`, `proof/lake-manifest.json`, `proof/lean-toolchain` | the build files. In the experiment the library and its dependencies were local directories; here the manifest names the same commits by URL |
| `library-lean-4.36.patch` | changes to 38 files of cslib-frontier for compatibility with Lean 4.36.0 and the Mathlib of that version; none of the three modules that the proof imports is among them |

## Versions

Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).

| Package | Commit | Source |
|---|---|---|
| cslib-frontier | `adeb5585bec2db44c157950079c7a771bfb8f1c5` (+ patch) | https://github.com/cslib-community/cslib-frontier |
| cslib | `22b39634cb3dc80d829683ad1f65c5680b722309` | https://github.com/leanprover/cslib |
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`) | https://github.com/leanprover-community/mathlib4 |
| batteries | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` | https://github.com/leanprover-community/batteries |
| aesop | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` | https://github.com/leanprover-community/aesop |
| Qq | `ff055a2fcc835935e0ae607339b455a5f5896b4b` | https://github.com/leanprover-community/quote4 |
| proofwidgets | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` | https://github.com/leanprover-community/ProofWidgets4 |
| importGraph | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` | https://github.com/leanprover-community/import-graph |
| LeanSearchClient | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` | https://github.com/leanprover-community/LeanSearchClient |
| plausible | `054b228ce0ac61d767c6e71ba73a24728f191b72` | https://github.com/leanprover-community/plausible |
| Cli | `50810f72af7618bee62fe9800dc26e806c188703` | https://github.com/leanprover/lean4-cli |

The proof imports three modules of cslib-frontier, all in the part on
Lemma 20: `…SingleTape.TM0Universal`, `…SingleTape.TM0Restrict`, and
`Foundations.Computability.ComputablePred`. Everything else is Mathlib.
