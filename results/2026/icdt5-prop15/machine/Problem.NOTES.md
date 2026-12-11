# Notes on `Problem.lean`

Source: Hanisch & Krötzsch, *Rule Rewriting Revisited: A Fresh Look at Static Filtering
for Datalog and ASP* (ICDT 2026; full version arXiv:2601.05108). Formalized problem:
the entailment problem `F ⊨ G` for filter formulas in Proposition 15. The filter
predicates are fixed to exactly `x = y + z`, `x = y · z`, and `x = n` for each `n ∈ ℕ`,
as the task specifies. The relations are the ones in the proof of Proposition 15 (full
version, App. C):
`(␣ ≈ d)^D = {d}`, `(␣ ≈ ␣ + ␣)^D = {⟨a,b,c⟩ ∈ ℕ³ | a = b + c}`,
`(␣ ≈ ␣ · ␣)^D = {⟨a,b,c⟩ ∈ ℕ³ | a = b · c}`.

## Definitions and their counterparts in the paper

| Lean | Paper |
|---|---|
| `Const` | The set of constants `C` (Sec. 2, "a countably infinite set"), with `ℕ ⊆ C` ("Let N ⊆ C", proof of Prop. 15). |
| `FilterAtom` | Filter atoms `f = p(m₁,…,m_ℓ)` with `p ∈ F` and markers `mᵢ ∈ N_k` (Sec. 3, "The logic of filters"); the set `F[k]`. |
| `Formula` | Filter formulas `F_k`, grammar (7): `F[k] \| ⊤ \| ⊥ \| (F ∧ F) \| (F ∨ F)`. |
| `MarkerOk`, `FilterAtom.WellFormed`, `Formula.WellFormed` | Membership in `N_k = {1,…,k}`, `F[k]` and `F_k` respectively. |
| `markerVal` | Selection of component `c_{m}` of a tuple `c ∈ C^k` by marker `m`. |
| `FilterAtom.Holds` | `f^D = {c ∈ C^k \| ⟨c_{m₁},…,c_{m_ℓ}⟩ ∈ p^D}`. |
| `Formula.Holds` | `⊤^D = C^k`, `⊥^D = ∅`, `(F∧G)^D = F^D ∩ G^D`, `(F∨G)^D = F^D ∪ G^D`. |
| `Entails` | `F ⊨ G` iff `F^D ⊆ G^D`. |
| `Instance` | The input of Prop. 15: an arity `k` and formulas `F, G`. |
| `IsYes` | `k > 0`, `F, G ∈ F_k`, and `F ⊨ G`. |
| `bitLength`, `FilterAtom.size`, `Formula.size`, `size` | Instance size (not specified by the paper; see below). |

## Modeling choices

1. **Domain of constants.** The paper's semantics uses `C^k` (e.g. `⊤^D = C^k`), where `C`
   is the countably infinite set of all constants, and the proof of Proposition 15 only
   says `ℕ ⊆ C`; the paper's examples use non-numeric constants (`a`, `b`, Wikidata
   entities). We therefore model `C` as the natural numbers plus countably many further
   constants (`Const.num n`, `Const.other j`). The arithmetic relations only contain
   tuples of natural numbers, so an atom is false whenever one of its markers is
   assigned a non-numeric constant. This choice matters: e.g. `1 ≈ 0 ⊨ 2 ≈ 2 + 1`
   (with markers 1, 2) holds if `C = ℕ` but not here, since position 2 may hold a
   non-numeric constant. Any nonempty set of non-numeric constants gives the same
   entailment relation, because the filter predicates cannot tell them apart.
2. **Positional markers** are natural numbers, with `N_k = {1,…,k}` as in the paper.
   Markers may repeat inside an atom, since the paper only requires `mᵢ ∈ N_k`.
3. **Input conditions moved into `IsYes`.** The paper requires `k > 0` and `F, G ∈ F_k`,
   so all markers must lie in `{1,…,k}`. `Instance` carries only data (`k`, `F`, `G`),
   so an input that breaks one of these conditions is a **no-instance**. Under these
   conditions `markerVal` never returns `none`; returning `none` is only a total
   fallback for out-of-range markers.
4. **Tuples** `c ∈ C^k` are functions `Fin k → Const`. Component `c_m` for marker `m` is
   `c ⟨m-1, _⟩`. This function appears only inside the quantifier of `IsYes`, never in an
   instance.
5. **Constant predicates.** "`x = n` for all `n ∈ ℕ`" is an infinite family of unary
   predicates `(␣ ≈ n)`. Filter formulas cannot contain constants ("we assume distinct
   predicates for every pattern of constant use"). Each such predicate is represented
   as `FilterAtom.eqNat n i`, with the index `n` stored in binary.
6. **Grammar.** `⊤` and `⊥` may occur anywhere, as in grammar (7). The paper's remark
   that they can be assumed to occur only at the root is a simplification convention,
   not a restriction on the inputs.
7. **Size.** The paper gives no size measure. We count one symbol for each connective,
   `⊤`, `⊥` and atom, plus the binary length of every number: each marker, each constant
   `n` of an `(␣ ≈ n)` atom, and the arity `k`. `bitLength n = max 1 (Nat.size n)`, so
   `0` takes one bit.
8. **Kind of problem.** Proposition 15 is about deciding `F ⊨ G` itself. This is already a
   decision problem, so no decision version had to be chosen.
