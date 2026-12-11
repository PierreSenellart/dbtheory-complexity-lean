# Notes on `Spec.lean`

`Spec.lean` states Theorem 5.15(3), together with the closing sentence of the theorem, for
**⪯^edit-dist-specialization-verification**. It has two parts: `{i | Problem.IsYes i}` is in
`Σᵖ₃` (`Cslib.Complexity.SigmaP 3`), and it is `Πᵖ₂`-hard (`Cslib.Complexity.PiPHard 2`). Both are
relative to the bit-string encoding `Spec.enc` of the instances. The top-level `MainStatement` is
exactly the definition that the task prescribes. It is stated but not proved.

## The library notions used

* `SigmaP 3 enc` (`CslibFrontier/Computability/Complexity/Classes/PH.lean`) is the set of
  problems that have a polynomial-time verifier `V : α × List Bool → Bool` with three alternating
  certificate blocks, the first existential. Each block's length is a polynomial in
  `(enc a).length`. `V` is computable in polynomial time on multi-tape Turing machines, on the
  input `frame (enc a) ++ w`.
* `PiPHard 2 enc B` (`.../Classes/PH/Reduction.lean`) means that every problem in `PiP 2`, over
  any type with any encoding, reduces to `B` by a polynomial-time many-one reduction, with `B`'s
  instances encoded by `enc`.

So the only input-representation choice in the statement is the encoder `Spec.enc`.

## The encoding `Spec.enc`

The encoder uses only the library's standard machine encodings
(`Turing.MultiTapeTM`, in `.../Machines/Turing/MultiTape/Encodings/`):

* `encNat n = n.bits`: the binary digits of `n`, least significant first. `0` is the empty word.
* `encList e l`: the concatenation of `frame (e a)` over the elements `a` of `l`, where
  `frame w` replaces every bit `b` of `w` by `[true, b]` and then appends `[false]`.
* `encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b`.

The structures of `Problem.lean` are mapped to tuples of their fields, in declaration order,
and these tuples are encoded with the combinators above:

| Object | Tuple | Encoding |
|---|---|---|
| `Atom` (`Spec.encAtom`) | `(rel, args)` | `encPair encNat (encList encNat)` |
| `CQ` (`Spec.encCQ`) | `(head, body)` | `encPair (encList encNat) (encList encAtom)` |
| `DataExample` (`Spec.encDataExample`) | `(facts, tuple)` | `encPair (encList encAtom) (encList encNat)` |
| `Instance` (`Spec.enc`) | `(query, pos, neg, candidate)` | `encPair encCQ (encPair (encList encDataExample) (encPair (encList encDataExample) encCQ))` |

Each encoding is an embedding (`↪`): the map from a structure to its tuple is injective, and the
library proves that the combinators are injective. All definitions are computable, and
`Spec.enc` can be evaluated with `#eval`.

### Choices

1. **Binary numbers.** Relation names, variables and values are written in binary (`encNat`).
   This matches `Problem.size`, which counts every number by its binary length (`bitLen`).
   No number is in unary, because the problem has no numeric parameter that the paper gives in
   unary.
2. **Lists as sequences of framed items.** Lists are not deduplicated or sorted. A CQ body or a
   database instance is encoded as the list given in the `Instance`. Two instances that differ
   only in the order or multiplicity of atoms therefore get different codes. This is required:
   `enc` must be injective on `Problem.Instance`, whose fields are lists.
3. **Relation symbols.** An atom is encoded by its name and its argument list. Its arity is the
   length of that list, so arity is implicit, as in `Problem.lean` (`Atom.sig`). No separate
   schema is encoded. The schema `S` is determined by the instance (`Problem.schema`).
4. **Ill-formed inputs.** The encoder is defined on all of `Problem.Instance`, including inputs
   that are not well-formed (`Problem.WellFormed`). Those are no-instances of `Problem.IsYes`.
   Bit strings that do not encode any instance are outside the image of `enc`. The library's
   classes and reductions only consider encodings of actual instances.
5. **Order of the components.** The order (query, positive examples, negative examples,
   candidate) follows the field order of `Problem.Instance`. Pairs nest to the right.

## Size bounds

Both bounds are linear. They are proved in `Spec.lean` (`enc_length_le` with `c = 50, d = 1`;
`size_le_enc` with `c = 3, d = 1`). The proof composes these bounds, one level at a time:

* `n.bits.length ≤ bitLen n ≤ n.bits.length + 1` (via `Nat.size`);
* lists of numbers: `|encList encNat l| ≤ 2·numsSize l` and `numsSize l ≤ 2·|encList encNat l|`;
* atoms: `|encAtom f| ≤ 2·f.size` and `f.size ≤ 2·|encAtom f|`; lists of atoms: factors 5 and 2;
* CQs: `|encCQ q| ≤ 5·q.size + 1` and `q.size ≤ 2·|encCQ q|`;
* data examples: factors 10 and 2; lists of data examples: factors 21 and 2;
* instances: `|enc x| ≤ 50·(size x + 1)` and `size x ≤ 3·(|enc x| + 1)`.

So `Problem.size` and `(Spec.enc i).length` are polynomially (in fact linearly) related. The
classes `Σᵖ₃` and `Πᵖ₂`-hardness, measured in the length of the code, are therefore the same as
when they are measured in the paper's input size, formalized as `Problem.size`.

## Auxiliary declarations

`Spec.encAtom`, `Spec.encCQ` and `Spec.encDataExample` are the encodings of the components.
The lemmas `Spec.length_encList`, `Spec.length_encList_le`, `Spec.sum_le_length_encList`,
`Spec.length_bits_le_bitLen`, `Spec.bitLen_le_length_bits`, `Spec.nums_le`/`nums_ge`,
`Spec.atom_le`/`atom_ge`, `Spec.atoms_le`/`atoms_ge`, `Spec.cq_le`/`cq_ge`,
`Spec.example_le`/`example_ge`, `Spec.examples_le`/`examples_ge` and the `length_enc*` unfolding
lemmas are the level-by-level size bounds above. They use only `propext`, `Classical.choice`
and `Quot.sound`.
