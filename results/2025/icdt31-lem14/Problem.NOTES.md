# Notes on `Problem.lean`

Paper: Artale, Gnatenko, Ryzhikov, Zakharyaschev, *Deciding the Data Complexity of LTL
Monadic Datalog Queries*. Result: Lemma 14 (“If a query is vertically unbounded, then it is
L-hard”), Section 5 and Appendix D of the full version. Section numbers and line references
below are to `paper/full-version.txt`.

The family of problems: for every connected datalog^○_lm query `(π, G)` (linear, monadic, only
the operators ○ and ○⁻) that is vertically unbounded, the answering problem for `(π, G)` in
data complexity.

## Correspondence with the paper

| Lean | Paper |
|---|---|
| `TOp`, `TOp.shift` | the operators ○ / ○⁻ (“next/previous moment”), (8) |
| `TAtom`, `TAtom.offset` | a temporalised atom `O* R(U)` in rule form (11); `○○⁻φ ≡ ○⁻○φ ≡ φ`, so `O*R(Z) ≡ ○ᵏR(Z)` with `k` the offset (Sec. 2, before Lemma 3) |
| `Rule` | rule (11) `C(X) ← O*R₁(U₁) ∧ ⋯ ∧ O*Rₛ(Uₛ)` |
| `Program` | “a program is a finite set of rules” |
| `Program.IsIDB`, `Program.IsEDB` | `IDB(π)` (relations in rule heads), `EDB(π)` (the rest) |
| `Program.WellFormed` | relations over a schema (fixed arity); “all variables from the head must appear in the body” |
| `Program.IsLinear` | linear: at most one IDB atom per body |
| `Program.IsMonadic` | monadic: head arity 1 |
| `Rule.GaifmanAdj`, `Program.IsConnected` | Gaifman graph of a rule body; connected program |
| `Query` | a query `(π, G)` with goal predicate `G` |
| `InDom` | `Δ_D`, the objects occurring in `D` |
| `AtomHolds`, `IsEnrichment`, `IsModel` | (6)–(8); enrichment of `D` and model of `π` and `D` |
| `CertainAnswer` | `D, π, ℓ ⊨ G(d)` (every model satisfies `G(d)` at `ℓ`) |
| `Body`, `Program.bodies` | rule bodies, `Γʳ_π ∪ Γⁱ_π` |
| `Sym`, `Letter`, `Word`, `OverOmega` | `Ω = 2^(Γʳ_π ∪ Γⁱ_π ∪ {⊥,⊤})` and words over `Ω` |
| `IsVerticalBody`, `IsHorizontalBody` | vertical / horizontal rules, (29) |
| `VLetter`, `HLetter`, `isV` | vertical letters `{B}`; the other letters are horizontal |
| `height` | `height(α)`: number of vertical letters |
| `blocks`, `segments`, `segIsV` | the maximal vertical / horizontal segments of a word |
| `Correct` | correct words (conditions (i) and (ii), Sec. 4) |
| `Obj`, `Placement`, `vNext`, `placeV`, `botIdx`, `topIdx`, `place`, `wordDB` | `Q_χ`, `Q_υ`, `Q_α = Q_χ₁ ∘ Q_υ₁ ∘ ⋯ ∘ Q_χₙ ∘ Q_υₙ`, and `D_α = D_{Q_α}` (Sec. 4, with composition `∘` of Sec. 2.1.1) |
| `Accept` | `Accept(π, G)`: correct `α` with `D_α, π, 0 ⊨ G(X)`, `X ∈ Δ_{D_α}` |
| `VerticallyUnbounded` | vertically unbounded query (Sec. 5); `NotAccept` is the complement of `Accept` |
| `Param` | connected datalog^○_lm query `(π, G)` that is vertically unbounded |
| `Instance`, `Instance.facts` | temporal database `D = ⟨D_l, …, D_r⟩`, timestamp `ℓ`, object `d` |
| `size` | size of the input of the answering problem |
| `IsYes` | answering problem: is `⟨d, ℓ⟩` a certain answer to `(π, G)` over `D`? |

## Modeling choices

1. **Names.** Relation symbols, variables and database objects are natural numbers. A program
   is a list of rules (a finite set). Rule bodies are lists of atoms. Two bodies count as the same element of
   `Γ_π` exactly when they are syntactically equal, i.e. they have the same answer variable and the same
   list of atoms.
2. **Operators.** Each atom carries its literal sequence of operators ○ / ○⁻. Its meaning is
   the time shift (#○ − #○⁻), as given by (8) and its symmetric version for ○⁻. Because the
   operator type has only these two constructors, ♢ and ♢⁻ cannot occur.
3. **Schema.** The paper's programs are over a schema, so `WellFormed` requires every
   relation symbol to have the same arity at all its occurrences, heads included. Rules must
   be safe (every head variable occurs in the body). The goal `G` must be an IDB of `π`
   (“`G` an IDB atom”). Monadicity means every head has exactly one variable. The arity of
   the query is therefore 1, and an answer is a single object `d` together with a timestamp.
4. **Models.** An enrichment is given by its IDB atoms: a predicate on `ℤ × relation × tuple`.
   Its EDB atoms are exactly those of `D`. `IsEnrichment` requires the IDB atoms to use IDB
   relations and objects of `Δ_D`, which gives `Δ_E = Δ_D`. Rules are checked at every
   `ℓ ∈ ℤ` for every assignment of objects of `Δ_D` to the rule's variables. Following (6), an
   EDB atom holds at `ℓ` only if it is in `D_ℓ`, which forces `ℓ ∈ tem(D)`.
5. **Instance encoding.** A temporal database is given by `l` and the list of its slices
   `D_l, …, D_r`, so `tem(D) = [l, l + #slices − 1]`. Each slice is a list of ground atoms
   `(R, [d₁,…,dₘ])`. Several conditions are part of the problem statement rather than of the
   instance type, and they are placed in `IsYes`; an instance that violates one is a
   no-instance:
   - `l < r` (the paper defines temporal databases with `l < r`, taken literally: at least
     two slices);
   - `D` is over `EDB(π)`: each atom uses an EDB relation of `π` with the arity it has in `π`;
   - `ℓ ∈ tem(D)`;
   - `d ∈ Δ_D` (the answer tuple is taken from `Δ_D^k`).
6. **Size.** The paper's `|D|` is `max(|tem(D)|, max |D_i|)`. `size` instead uses the
   standard encoding length. It counts one unit per slice, so the timeline is unary, as in
   the paper's `|tem(D)|`. Each atom costs one unit plus the binary length of its relation
   symbol plus, for each argument, one unit plus the argument's binary length. The binary
   lengths of `l` and `ℓ` (with a sign bit) and of `d` are added. The query is fixed and is
   not counted.
7. **Initialisation bodies in words over Ω.** The paper defines “vertical” and “horizontal”
   only for recursive rules (29). Correctness condition (i), however, allows only vertical
   singletons and sets of horizontal bodies, and the paper also needs initialisation bodies
   to appear in words (in `[w]` for `w ∈ (Γʳ)*Γⁱ`, and in the automaton of Lemma 10).
   Initialisation bodies are therefore classed as horizontal (`IsHorizontalBody` = a body of
   `π` that is not vertical). This fits their role: they are anchored at the current object
   `X` and have no IDB atom leading to another object.
8. **`D_α` / `Q_α`.** The composition in `Q_α` follows Sec. 2.1.1. When `P` is composed into
   `Q`, `P`'s answer variable becomes the variable `Y` of `Q`'s IDB atom `○ᵏD(Y)`, `P` is
   shifted by `k` in time, and all other variables of `P` are made fresh. In the Lean code
   (`Obj`), the copy of variable `v` of body `B` in letter `j` of segment `i` is
   `some (i, j, B, v)`, and the answer variable of the whole word is `none`. Choices made
   where the text is not precise:
   - In a horizontal segment `υ = Λ₀ … Λₛ`, each body `B ∈ Λⱼ` is anchored at the current
     object, shifted by `j − j⊥`. Its non-answer variables are renamed apart, separately for
     each letter and each body. This matches `D_w` for expansions, where every composition
     step renames variables apart.
   - The IDB atoms of the horizontal bodies are left out, as is the final IDB atom of `Q_α`
     if it has one: `D_α` is over `EDB(π)`, as stated for `D_w`. The composition continues
     after `υᵢ` (`i ≠ n`) at the same object, shifted by `j⊤ − j⊥`, which is the paper's
     atom `○^{j⊤−j⊥} D(X)`.
   - Every letter counts as one time step, including the empty letter, `{⊥}` and `{⊤}`. This
     follows the formal definition of `Q_υ`. The remark in the proof of Lemma 10 that `{⊤}`
     “is ignored when counting” is not used.
   - Correctness requires a `⊥` only in horizontal segments preceded by a vertical one. For
     the other case (a word beginning with a horizontal segment), `j⊥` is the first letter
     containing `⊥`, or the first letter of the segment if there is none. The same
     first-occurrence rule is used for `j⊤`; correctness makes both unique where they matter.
   - The objects of `D_α` are the objects occurring in its atoms (the definition of `Δ_D`).
     The side condition “`X ∈ Δ_{D_α}`” in the definition of `Accept` is kept as a conjunct.
9. **Vertical unboundedness.** This follows the definition in Section 5: for every `k` there
   is `α ∈ Accept(π, G)` with `height(α) > k` such that *every* prefix of `α` of height `k`
   is in `NotAccept(π, G)`. `NotAccept(π, G)` is the complement of `Accept(π, G)` in `Ω*`,
   so it includes incorrect words (Appendix C: “α is in NotAccept(π, G) if either it is not
   correct, or …”). Words are required to use only bodies of `π` (`OverOmega`); prefixes
   then use only bodies of `π` too. The proof in Appendix D speaks of “the longest prefix of
   height `k`”; the definition from Section 5 is used instead.
10. **Param.** `Param` is a subtype of `Query`. It requires: well-formed, linear, monadic,
    connected, `G ∈ IDB(π)`, and vertically unbounded.
