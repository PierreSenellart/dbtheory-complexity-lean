# Notes on `Spec.lean`

`Spec.lean` states Proposition 6.1 of Figueira, Morvan, Romero, *Minimizing Conjunctive Regular
Path Queries* with the `DescriptiveComplexity` library. Its concrete problem is the family of
`Problem.lean`: for each alphabet size `q = k`, the instances are an NFA for `K` and a list of
NFAs for `L_1, …, L_p`, sized by `Problem.size`, with yes-instances `Problem.IsYes k`.

| Declaration | Role |
|---|---|
| `FirstOrder.Language.crpqCont`, `Spec.L q` | The vocabulary (`L q` is the same for every `q`). |
| `Spec.problem q` | The problem on finite structures (`Spec.Holds`). |
| `Spec.wfSentence q`, `Spec.wellFormed q` | Well-formedness, a first-order sentence. |
| `Spec.encoding q`, `Spec.encoding_size q` | The encoding of instances; its size is `Problem.size`. |
| `Spec.faithful q` | Encoded instances are well formed, and they are yes-instances of `problem q` exactly when they are concrete yes-instances. |
| `Spec.decoding q` | The computable decoder (`Spec.decode`) of presented structures. |
| `MainStatement` | `∃ q, EXPSPACE.Hard (wellFormed q ⊓ problem q)`. This is stated, not proved. |

## The vocabulary

`crpqCont` has ten relation symbols:

| Symbol | Arity | Meaning on an encoding |
|---|---|---|
| `aut` | 1 | the element is an NFA of the instance |
| `isK` | 1 | the element is the NFA for `K` |
| `trans` | 2 | `trans t a`: `t` is an entry of the transition list of NFA `a` |
| `init` | 2 | `init e a`: `e` is an entry of the list of initial states of `a` |
| `final` | 2 | `final e a`: `e` is an entry of the list of final states of `a` |
| `pos` | 1 | the element is a bit position |
| `le` | 2 | the (non-strict) order of the bit positions |
| `bit` | 2 | `bit x p`: bit `p` of the number carried by `x`. For an NFA that number is its number of states, for an initial or final entry it is the state, and for a transition it is the source state. |
| `lbit` | 2 | `lbit t p`: bit `p` of the letter of transition `t` |
| `tbit` | 2 | `tbit t p`: bit `p` of the target state of transition `t` |

The vocabulary does not depend on the alphabet. Letters are numbers in `Problem.lean`, and they
are written in binary like the states (see below), so no symbol is needed per letter. The
alphabet size `k` appears only in the semantics: it gives the alphabet `Fin k` of the NFAs, and
it is the bound in the check `letter < k`.

## The encoding (`Spec.encoding`)

The universe of the encoding of `I` is the inductive type `Spec.Pt I`, which has one element:

* per NFA (`Pt.aut j`), where `j = 0` is `K` and `j = i` (for `i ≥ 1`) is `L_i`. The list of NFAs
  is `Spec.auts I = I.K :: I.Ls`.
* per entry of each transition list (`Pt.tr j m`), each list of initial states (`Pt.ini j m`),
  and each list of final states (`Pt.fin j m`). There is one element per list entry, so repeated
  entries give distinct elements.
* per bit position (`Pt.pos i`, for `i < width I`).

The relations are computed by `Spec.encRel`, a plain `def`. `Fintype (Pt I)` comes from the
explicit equivalence `Spec.ptEquiv` with a sum of `Fin` and `Σ` types.

### Choices

1. **Numbers in binary, on shared bit positions.** Every number of the instance is written in
   binary over one common set of `width I` positions. This covers the numbers of states, the
   states in transitions, initial and final lists, and the letters. Bit `i` (place value `2^i`)
   of the number `n` is set exactly when `n.testBit i`. The positions are ordered by `le`
   (`Pt.pos i ≤ Pt.pos i'` iff `i ≤ i'`). The semantics reads numbers back with the library's
   `binNum`: the sum of `2 ^ rank` over the set bits, where the rank of a position is the number
   of positions strictly below it. This is the convention of the library's binary encodings
   (`Numbers.BinRel`, `Numbers.BinEnum`).

2. **Why no number is in unary.** The task favours unary encodings of numbers, as the size of a
   marked set, where the size bounds allow it, possibly after capping. Here they never allow it:
   * Numbers of states and state numbers can be exponential in `Problem.size`, which counts
     their binary length. So a unary encoding violates `card_le`. Capping would also change the
     answer. Distinct large states would merge, and the well-formedness checks
     `state < numStates` compare arbitrary large numbers.
   * Letters can be capped at `k` without changing the answer: every letter `≥ k` makes the
     instance a no-instance. The capped letter could then be a constant-size unary value. But
     `Problem.size` still counts the binary length of the uncapped letter. Take an instance whose
     only large number is a letter `2^m`. Its size grows with `m`, and if letters were capped
     nothing in the universe would, so the no-compression bound `le_card` would fail. Writing
     letters in binary over the shared positions keeps the universe polynomially related to the
     size. It also keeps the encoding uniform.

3. **The number of positions.** `width I` is the largest binary length (`Problem.bitLength`,
   which is at least 1) of a number of the instance, computed by `Spec.lmax` over
   `Spec.nfaNums`. It is at least 1, because the number of states of `K` is always a number of
   the instance. Every number `n` satisfies `n < 2 ^ width I`. With this choice, unless there is
   a single position, the highest position is set in some number, which `wfWidth` states. So
   there are no padding positions, and the well-formed structures are exactly the encodings
   (see below).

4. **Lists keep multiplicity, not order.** `Problem.size` counts each entry of each list,
   repeated entries included, so the encoding has one element per entry. Otherwise `le_card`
   would fail on lists with many repeated entries. The order of entries within a list, and the
   order of `L_1, …, L_p`, are not encoded: the problem does not depend on them. Only the NFA for
   `K` is distinguished, by `isK`.

5. **Sharing `bit`.** The relation `bit` carries the number of states of an NFA, the state of an
   initial or final entry, and the source state of a transition. These kinds of element are
   disjoint, so one symbol is enough. Transitions carry two more numbers, through `lbit` and
   `tbit`.

6. **Size bounds.** `Nat.card (Pt I) = Σ_A (1 + #transitions + #initial + #final) + width I`
   (`Spec.card_pt`). Every NFA contributes at least that many units to `Problem.size`, and
   `width I ≤ Problem.size I`. This gives `card ≤ 2 (size + 1)` (`card_le`). In the other
   direction, every number has binary length at most `width I`, which gives
   `size ≤ 4 (card + 1)^2` (`le_card`). `encoding_size` holds by `rfl`.

## The problem on structures (`Spec.problem`, `Spec.Holds`)

`Holds A k` is defined on every structure, junk included:

* there is exactly one element `a₀` with `aut a₀ ∧ isK a₀`. Otherwise the structure is a
  no-instance.
* every NFA element `a` describes an NFA `Spec.autNFA k a` over `Fin k` with states `ℕ`. It has
  one transition `(p, c, q)` for each element `t` with `trans t a` whose `bit`, `lbit` and `tbit`
  numbers are `p`, `c` and `q`. Its initial (resp. final) states are the `bit` numbers of the
  elements `e` with `init e a` (resp. `final e a`). Numbers are read from bits at positions only.
* `Spec.AutWF k a` is the well-formedness of `Problem.NFAData.WellFormed`, read on the element:
  every state is below the number of states, and every letter is below `k`.
* `K` is the language of `a₀`, and the `L_j` are the languages of the elements `a` with
  `aut a ∧ ¬ isK a`. `Spec.SemYes` then requires, exactly as `Problem.IsYes` does:
  * the NFAs are well formed;
  * conditions (1) and (2) hold. These use `Problem.NonemptyNoEps` and `Problem.factorClosure`
    with the intersection of the `L_j`, which is `𝔸*` when there are none;
  * every finite graph database (`Problem.GraphDB k`) with a `K`-path from some `u` to some `v`
    has a pair of nodes linked by an `L_j`-path for every `j`.

Isomorphism invariance transports the numbers along the isomorphism (`binNum_equiv`), and the
right-hand atoms along the induced bijection of NFA elements.

`SemYes` is generic in the index type of the right-hand atoms. `Spec.semYes_congr` reindexes it
along any relation that is total in both directions, so the list of NFAs (with duplicates) and
the set of NFA elements of a structure give the same answer. `Spec.isYes_iff` rewrites
`Problem.IsYes` in this form, indexing by the members of `I.Ls`.

## Well-formedness (`Spec.wfSentence`)

`wfSentence q` is the conjunction of seven first-order sentences:

* `wfKinds`: every element is an NFA, a position, or an entry (transition, initial or final) of
  some element;
* `wfDisjoint`: no element has two of these kinds;
* `wfOwner`: an entry belongs to exactly one element, and that element is an NFA;
* `wfK`: exactly one element is marked `isK`, and it is an NFA;
* `wfOrder`: `le` relates positions only, and is a linear order on them (reflexive, transitive,
  antisymmetric, total);
* `wfBits`: bits are set at positions only. `bit` is carried by non-positions only, and `lbit`
  and `tbit` by transition entries only;
* `wfWidth`: there is a position, and unless it is the only one, the highest position is set in
  some number.

These conditions describe the encodings exactly. Every encoding satisfies them (this is proved,
in `faithful`). Conversely, a finite structure that satisfies them is isomorphic to the encoding
of the instance its decoding returns. This converse is a property of the definitions; it is
not proved in Lean. The decoder does not rely on it: only `wfK` is used for totality, and
soundness holds for every presentation that decodes.

## Faithfulness (`Spec.faithful`)

`faithful` combines two facts:

* every encoding satisfies `wfSentence` (`enc_wfKinds`, …, `enc_wfWidth`);
* `Spec.holds_enc`: on encodings, `Holds` is `Problem.IsYes`. The numbers decode to the numbers
  of the instance (`num_aut`, `num_tr`, `num_ini`, `num_fin`, through `BinEnum`). The NFA read
  off `Pt.aut j` is `(auts I)[j].toNFA k` (`autNFA_aut`), and its well-formedness is that of the
  NFA (`autWF_aut`). `Pt.aut 0` is the unique `isK` element, and `Pt.aut (i + 1)` corresponds to
  the `i`-th entry of `I.Ls`.

## Decoding (`Spec.decoding`)

`Spec.decode` is a plain computation on a `FinPresentation`:

* It lists the NFA elements in increasing order (`autElems`). If exactly one of them is marked
  `isK`, it returns that NFA as `K` and the others, in increasing order, as `L_1, …, L_p`.
  Otherwise it returns `none`.
* Each NFA (`decNFA`) has as numbers of states, transitions and initial/final states the binary
  numbers computed by `numB`, which is the `Finset` sum equal to `binNum` (`numB_eq`). Its
  entries come in increasing element order.

`decode_sound`: whatever it returns has the same answer as the presented structure, for every
presentation, well formed or not. `decode_total`: on well-formed presentations, `wfK` ensures
exactly one `isK` element, so the decoder returns an instance.

## Checks by evaluation

The end of `Spec.lean` encodes a small instance (`exampleInstance`) and presents its encoding
concretely (`present`, along the enumeration `ptList`). `#guard`s check the universe size, the
width, and that decoding the presentation gives back the instance. Both the encoder and the
decoder therefore run.

## Conventions inherited from `Problem.lean`

The alphabet is `Fin k`, and `k = 0` is allowed. `p = 0` is allowed: the intersection of the
`L_j` is then `𝔸*`, and `γ₂` has no atoms. Graph databases are finite. Invalid instances
(ill-formed NFAs, or conditions (1) or (2) violated) are no-instances. `Spec.SemYes` keeps all
of these conventions, because it is built from the same definitions (`Problem.NonemptyNoEps`,
`Problem.factorClosure`, `Problem.GraphDB.PathLabel`).
