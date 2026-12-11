# Notes on `Problem.lean`

The problem is the model checking problem of the paper (full version §2, end): "given a
Boolean FC-Datalog program `P` and a word `w`, decide whether `w ∈ L(P)`", in the
combined-complexity setting (both `P` and `w` are inputs), and restricted to DOLLA
FC-Datalog programs. This is Theorem 3.21 of the ICDT version and Corollary 4.12 of the full
version. Definition numbers below are those of the **full version**; the conference
numbers are in parentheses.

## Correspondence between declarations and the paper

| Lean | Paper |
|---|---|
| `Term`, `Pattern` | patterns `α ∈ (Σ ∪ Ξ)*` (§2) |
| `Atom` | FC-Datalog atoms: pattern equation `x ≐ α`, relation atom `R(y₁,…,y_ar(R))` (§2) |
| `Rule`, `Program` | Definition 2.1: program `(u, R, Φ)` and rules `R(x⃗) ← φ₁,…,φₘ` |
| `Program.WellFormedBoolean` | the conditions of Definition 2.1 (`Ans ∈ R`, `m ≥ 1`, each head variable occurs in some `Var(φᵢ)`, arities respected) plus "Boolean" (`ar(Ans) = 0`) |
| `Atom.vars` | `Var(φ)` |
| `evalPat` | `θ(α)` for a pattern substitution `θ` (letters are fixed) |
| `IsWSubst` | `w`-substitution: `θ(u) = w`, `θ(x) ⊑ w` for all `x` |
| `EqHolds`, `AtomHolds` | `(w, θ) ⊨ φ` for pattern equations and relation atoms |
| `Closed`, `Accepts` | the fixed-point semantics `⟦P⟧(w)` and `L(P)`: `w ∈ L(P)` iff `() ∈ Ans` in the least fixed point |
| `PeHolds` | `(w, θ) ⊨ pe(ρ)` |
| `Program.Dep`, `Program.MutRec` | the relation `R → R'`, its transitive closure, and mutual recursion (§3.1) |
| `Program.LinearRule`, `Program.Linear` | Definition 3.4 (linearity) |
| `Program.top`, `Program.InBottom` | Definition 3.18 (3.7): `top(ρ)`, `bottom(ρ)` |
| `optLit`, `Program.Fresh`, `Program.OllaEq`, `Program.OllaRule` | Definition 4.1 (3.14): OLLA rules, forms (1)–(4b) |
| `Program.LeftOlla`, `Program.RightOlla` | Definition 4.2 (3.14, last paragraph): left/right OLLA equations |
| `Program.NoLeftRightMix`, `Program.IsOlla` | Definition 4.3 (3.15): OLLA programs |
| `Program.LocallyDet`, `Program.GloballyDet` | Definitions 3.20 and 3.21 (3.9): `W_ρ`, local and global determinism |
| `Program.IsDolla` | Definition 4.4 (3.15): DOLLA programs |
| `Instance` | (alphabet, program `P`, word `w`) |
| `size` | textbook size of the input `(P, w)` |
| `IsYes` | `P` is a Boolean DOLLA program over `Σ`, `w ∈ Σ*`, and `w ∈ L(P)` |

## Modeling choices

1. **Promise conditions are part of `IsYes`.** The problem is only posed for Boolean DOLLA
   programs. An instance whose program is malformed, not Boolean, not linear, not OLLA,
   or not locally/globally deterministic is a **no-instance**. The same holds if the word
   or the program uses a letter outside the alphabet.

2. **Alphabet.** The paper fixes a finite alphabet `Σ`. Here letters are natural numbers
   and the instance carries `sigma`, with `Σ = {0, …, sigma − 1}`. Fixing `sigma` gives
   back the paper's problem for that alphabet. `Σ` matters only in two places: the
   letters allowed in `w` and in `P`, and the range of words over which determinism is
   quantified (item 4). `sigma = 0` is not excluded; it allows only the empty word and
   letter-free programs.

3. **Symbols.** Variables (`Ξ`) are natural numbers. The universe variable `u` is the
   field `univ`. Relation symbols are `0, …, arities.length − 1`, and symbol `i` has arity
   `arities[i]`. `ans` designates `Ans`. The rule set `Φ` is given as a list. Rules are
   compared structurally, so a repeated rule denotes the same element of the set `Φ`; in
   particular "distinct rules" in global determinism means structurally different rules.
   A pattern equation is `x ≐ α`, where `x` is a variable, as in the paper. The paper's
   w.l.o.g. assumption that `x ∉ Var(α)` is not imposed.

4. **Determinism is a property of the program: it must hold for all words over `Σ`.**
   Definition 3.20 defines `W_ρ` relative to "the input word `w`". However, the paper
   treats deterministic and DOLLA FC-Datalog as sets of programs (Definition 3.22, and
   Proposition 4.11, which decides determinism of a program without any word). So
   `LocallyDet` and `GloballyDet` quantify over every `w ∈ Σ*`, not only the input word.
   A top or bottom tuple is the list of `θ`-images of the components of `top(ρ)` /
   `bottom(ρ)`. The condition "`W_ρ` is a partial function" is therefore expressed as:
   equal top tuples imply equal bottom tuples.

5. **Top/bottom variables of rules without a recursive body atom.** Definition 3.18 only
   covers a linear rule that has a body atom whose relation symbol is mutually recursive
   with the head symbol. For a rule with no such atom (e.g. an exit rule, or a rule whose
   head is not recursive), we keep `top(ρ) = (x₁,…,xₘ, u)` and take `bottom(ρ)` to be
   the empty tuple. In both cases `InBottom ρ y` says that `y` is an argument of a body
   atom whose symbol is mutually recursive with the head symbol. By linearity there is at
   most one such atom.

6. **Linearity counts atoms with multiplicity.** "At most one atom in the body" is read
   on the body as a list. Two copies of the same recursive atom violate linearity.

7. **"`z` does not occur elsewhere in ρ"** (forms 4a/4b) is formalized in two parts:
   - `z` has exactly one occurrence in the whole rule, counting head arguments and the
     variables of all body atoms with multiplicity;
   - `z ∉ top(ρ) ∪ bottom(ρ)`.

8. **`a ∈ Σ ∪ {ε}` in the OLLA forms.** For forms (2), (3) and (4), `a` may be `ε`
   (`optLit none`). Following the conference version's explicit wording and the full
   version's informal description, an equation with `a = ε` contains no terminal symbol.
   It is therefore ε-OLLA, and neither left nor right OLLA. Left/right OLLA equations
   are exactly those of forms (2), (3), (4a), (4b) with `a ∈ Σ`, classified as in
   Definition 4.2:
   - right: `x ≐ ya`, `y ≐ xa`, `u ≐ xaz`;
   - left: `x ≐ ay`, `y ≐ ax`, `u ≐ zax`.

9. **Scope of the left/right condition of Definition 4.3.** "For every `ρ ∈ Φ_R`, every
   `v ∈ top(ρ) ∪ bottom(ρ)` does not occur in both left OLLA and right OLLA pattern
   equations" is read literally: it concerns the pattern equations of the rule `ρ`
   itself. "Occur in" means `v ∈ Var(φ)`, including the left-hand side.

10. **Guardedness and profiles.** Definition 4.5 (guarded programs) and the
    profiles/Lemma 4.10 are not used. The paper states guardedness as a consequence of
    being DOLLA and uses profiles as a characterization. The defining conditions used are
    Definitions 3.21, 4.3 and 4.4 themselves.

11. **Semantics.** The paper's stage-wise "filling up" of relations computes the least
    fixed point of the rules. `Accepts` expresses that `()` belongs to `Ans` in every
    interpretation closed under the rules (for `w`-substitutions), which is that least
    fixed point. The satisfaction conditions `θ(x) ⊑ w`, `θ(α) ⊑ w` and `θ(yᵢ) ⊑ w` of
    the paper are kept verbatim, even though they follow from `θ` being a
    `w`-substitution.

12. **Size.** `bitLen n = ⌊log₂ n⌋ + 1` is the length of the binary representation of `n`
    (`1` for `0`). The size is the sum of:
    - `bitLen sigma`;
    - for each letter of `w`, `1 + bitLen` of the letter;
    - the size of the program: `univ`, `ans`, every arity, and every symbol of every rule
      (head symbol, head arguments, and for each atom its variable/relation symbol, its
      arguments or the symbols of its pattern), each counted as `1 + bitLen` of the number.

    The program size is thus its length as written, with identifiers in binary. Arities
    are written in binary; the paper does not give any number in unary for this problem.
