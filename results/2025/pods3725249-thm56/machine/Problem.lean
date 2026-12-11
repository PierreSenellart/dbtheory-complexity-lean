import Mathlib

/-!
# The problems `SVC_q^w` for regular path queries (Theorem 5.6, #P-hard case)

Bienvenu, Figueira, Lafourcade, *Shapley Revisited: Tractable Responsibility Measures for
Query Answers* (PODS 2025; Theorem 26 of the full version).

For a weight function `w` and a Boolean regular path query `q = L(c, d)` (fixed), the problem
`SVC_q^w` takes as input a partitioned database `D = Dn ⊎ Dx` and an endogenous fact `α ∈ Dn`,
and asks for the rational number

  `φ^w_{q,D}(α) = ∑_{S ∈ MS_q(D), α ∈ S} w(|S|, |D|)`   if `Dx ⊭ q`, and `0` otherwise

(Equation (3) of the paper, Equation (5) of the full version), which is by definition the value
`Sh(Dn, ξ^w_{q,Dx}, α)` of the problem `SVC_q^w`. The function `count` returns the natural-number
code `encodeRat` of this rational number.
-/

namespace Problem

/-! ### Facts and databases -/

/-- A fact `R(a, b)` over a binary relation name, written `(R, a, b)`: relation names and
constants are natural numbers. -/
abbrev Fact := ℕ × ℕ × ℕ

/-- The relation name of a fact. -/
def Fact.rel (f : Fact) : ℕ := f.1

/-- The first argument (source constant) of a fact. -/
def Fact.src (f : Fact) : ℕ := f.2.1

/-- The second argument (target constant) of a fact. -/
def Fact.tgt (f : Fact) : ℕ := f.2.2

/-- `IsWalk a fs b`: the list of facts `fs = R₁(a₀,a₁), R₂(a₁,a₂), …, Rₘ(aₘ₋₁,aₘ)` is a directed
path from `a = a₀` to `b = aₘ` (the empty list is the empty path from `a` to `a`). -/
def IsWalk : ℕ → List Fact → ℕ → Prop
  | a, [], b => a = b
  | a, f :: fs, b => f.src = a ∧ IsWalk f.tgt fs b

/-! ### The fixed part: weight function and regular path query -/

/-- The fixed part of the input: a weight function `w` and a Boolean regular path query
`q = L(c, d)` with `L` infinite and not both `ε ∈ L` and `c = d`.

* The binary relation names (the schema, and the alphabet of `L`) are `0, …, k - 1`; a letter of
  `L` is an element of `Fin k`, standing for the relation name with that value.
* `L` is the language of the query. Its regularity is witnessed by the deterministic finite
  automaton with states `Fin n`, transition function `δ`, initial state `q₀` and set of accepting
  states `F`, whose language is `L` (`dfa_accepts`).
* `c` and `d` are the two constants of the query.
* `w : ℕ → ℕ → ℚ` is the weight function (`w (|S|) (|D|)`). -/
structure Param where
  /-- number of binary relation names; the alphabet of `L` is `Fin k` -/
  k : ℕ
  /-- the regular language of the query -/
  L : Language (Fin k)
  /-- number of states of an automaton for `L` -/
  n : ℕ
  /-- transition function of the automaton -/
  δ : Fin n → Fin k → Fin n
  /-- initial state of the automaton -/
  q₀ : Fin n
  /-- accepting states of the automaton -/
  F : Finset (Fin n)
  /-- the automaton recognizes `L` -/
  dfa_accepts : (⟨δ, q₀, (F : Set (Fin n))⟩ : DFA (Fin k) (Fin n)).accepts = L
  /-- source constant of the query -/
  c : ℕ
  /-- target constant of the query -/
  d : ℕ
  /-- the weight function -/
  w : ℕ → ℕ → ℚ
  /-- `L` is infinite -/
  infinite : Set.Infinite (L : Set (List (Fin k)))
  /-- not both `ε ∈ L` and `c = d` -/
  not_eps_and_eq : ¬ ([] ∈ L ∧ c = d)

namespace Param

variable (P : Param)

/-- The automaton of `P`, as a Mathlib `DFA`. -/
def dfa : DFA (Fin P.k) (Fin P.n) := ⟨P.δ, P.q₀, (P.F : Set (Fin P.n))⟩

/-- The label of a list of facts lies in `L`: the sequence of relation names of `fs` is a word
of `L` (in particular every relation name occurring in `fs` is one of `0, …, k - 1`). -/
def LabelIn (fs : List Fact) : Prop :=
  ∃ word : List (Fin P.k), word.map Fin.val = fs.map Fact.rel ∧ word ∈ P.L

/-- Semantics of the Boolean regular path query `L(c, d)`: the database `D` satisfies it
(`D ⊨ q`) iff there is a directed path in `D` from `c` to `d` whose label is in `L`. -/
def Satisfies (D : Finset Fact) : Prop :=
  ∃ fs : List Fact, (∀ f ∈ fs, f ∈ D) ∧ IsWalk P.c fs P.d ∧ P.LabelIn fs

/-- `S ∈ MS_q(D)`: `S` is a minimal support of `q` contained in `D`, i.e. `S ⊆ D`, `S ⊨ q`, and
no proper subset of `S` satisfies `q`. -/
def IsMinimalSupport (D S : Finset Fact) : Prop :=
  S ⊆ D ∧ P.Satisfies S ∧ ∀ S' ⊂ S, ¬ P.Satisfies S'

/-! #### Decidability of `Satisfies` (used to make the definitions below executable) -/

/-- Finite set of (constant, state) pairs containing `(c, q₀)` and every pair whose constant
is the target of a fact of `D`. -/
def pairUniverse (D : Finset Fact) : Finset (ℕ × Fin P.n) :=
  insert (P.c, P.q₀) (D.image Fact.tgt ×ˢ Finset.univ)

/-- `T` is closed under following a fact of `D` from a constant while running the automaton. -/
def Closed (D : Finset Fact) (T : Finset (ℕ × Fin P.n)) : Prop :=
  ∀ x ∈ T, ∀ f ∈ D, ∀ h : f.rel < P.k, f.src = x.1 → (f.tgt, P.δ x.2 ⟨f.rel, h⟩) ∈ T

instance (D : Finset Fact) (T : Finset (ℕ × Fin P.n)) : Decidable (P.Closed D T) := by
  unfold Closed; infer_instance

/-- Every closed set of pairs containing `(c, q₀)` contains `(d, p)` for an accepting `p`. -/
def SatisfiesAux (D : Finset Fact) : Prop :=
  ∀ T ∈ (P.pairUniverse D).powerset, (P.c, P.q₀) ∈ T → P.Closed D T →
    ∃ p ∈ P.F, (P.d, p) ∈ T

instance (D : Finset Fact) : Decidable (P.SatisfiesAux D) := by
  unfold SatisfiesAux; infer_instance

lemma isWalk_append_singleton {a b : ℕ} {fs : List Fact} {f : Fact}
    (hw : IsWalk a fs b) (hf : f.src = b) : IsWalk a (fs ++ [f]) f.tgt := by
  induction fs generalizing a with
  | nil => exact ⟨hf.trans hw.symm, rfl⟩
  | cons g gs ih => exact ⟨hw.1, ih hw.2⟩

lemma mem_of_walk (D : Finset Fact) (T : Finset (ℕ × Fin P.n)) (hT : P.Closed D T) :
    ∀ (fs : List Fact) (a b : ℕ) (p : Fin P.n) (word : List (Fin P.k)),
      (∀ f ∈ fs, f ∈ D) → IsWalk a fs b → word.map Fin.val = fs.map Fact.rel →
      (a, p) ∈ T → (b, P.dfa.evalFrom p word) ∈ T := by
  intro fs
  induction fs with
  | nil =>
    intro a b p word _ hw hword hp
    simp only [List.map_nil, List.map_eq_nil_iff] at hword
    subst hword
    simp only [IsWalk] at hw
    subst hw
    simpa using hp
  | cons f fs ih =>
    intro a b p word hD hw hword hp
    cases word with
    | nil => simp at hword
    | cons x word =>
      simp only [List.map_cons, List.cons.injEq] at hword
      obtain ⟨hx, hword⟩ := hword
      have hlt : f.rel < P.k := hx ▸ x.isLt
      have hstep := hT (a, p) hp f (hD f (by simp)) hlt hw.1
      have hxe : (⟨f.rel, hlt⟩ : Fin P.k) = x := Fin.ext hx.symm
      rw [hxe] at hstep
      rw [DFA.evalFrom_cons]
      exact ih f.tgt b _ word (fun g hg => hD g (by simp [hg])) hw.2 hword hstep

lemma satisfies_iff_aux (D : Finset Fact) : P.Satisfies D ↔ P.SatisfiesAux D := by
  constructor
  · rintro ⟨fs, hD, hw, word, hword, hL⟩ T _ h0 hT
    refine ⟨P.dfa.evalFrom P.q₀ word, ?_, P.mem_of_walk D T hT fs _ _ _ word hD hw hword h0⟩
    rw [← P.dfa_accepts, DFA.mem_accepts] at hL
    simpa [dfa, DFA.eval] using hL
  · intro h
    classical
    let T := (P.pairUniverse D).filter fun y =>
      ∃ fs : List Fact, ∃ word : List (Fin P.k), (∀ f ∈ fs, f ∈ D) ∧ IsWalk P.c fs y.1 ∧
        word.map Fin.val = fs.map Fact.rel ∧ P.dfa.evalFrom P.q₀ word = y.2
    have h0 : (P.c, P.q₀) ∈ T := by
      simp only [T, Finset.mem_filter]
      exact ⟨by simp [pairUniverse], [], [], by simp, rfl, rfl, rfl⟩
    have hT : P.Closed D T := by
      intro x hx f hf hlt hsrc
      simp only [T, Finset.mem_filter] at hx ⊢
      obtain ⟨-, fs, word, hD, hw, hword, hev⟩ := hx
      refine ⟨?_, fs ++ [f], word ++ [⟨f.rel, hlt⟩], ?_, ?_, ?_, ?_⟩
      · simp only [pairUniverse, Finset.mem_insert, Finset.mem_product, Finset.mem_image,
          Finset.mem_univ, and_true]
        exact Or.inr ⟨f, hf, rfl⟩
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact hD g hg
        · simp only [List.mem_singleton] at hg; exact hg ▸ hf
      · exact isWalk_append_singleton hw hsrc
      · simp [hword]
      · rw [DFA.evalFrom_append_singleton, hev]; rfl
    obtain ⟨p, hpF, hp⟩ := h T (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h0 hT
    simp only [T, Finset.mem_filter] at hp
    obtain ⟨-, fs, word, hD, hw, hword, hev⟩ := hp
    refine ⟨fs, hD, hw, word, hword, ?_⟩
    rw [← P.dfa_accepts, DFA.mem_accepts]
    show P.dfa.evalFrom P.q₀ word ∈ (P.F : Set (Fin P.n))
    rw [hev]; exact hpF

instance (D : Finset Fact) : Decidable (P.Satisfies D) :=
  decidable_of_iff _ (P.satisfies_iff_aux D).symm

instance (D S : Finset Fact) : Decidable (P.IsMinimalSupport D S) :=
  decidable_of_iff (S ⊆ D ∧ P.Satisfies S ∧ ∀ S' ∈ S.ssubsets, ¬ P.Satisfies S')
    (by simp [IsMinimalSupport, Finset.mem_ssubsets])

end Param

/-! ### The measured part: partitioned database and fact -/

/-- An input of `SVC_q^w`: a partitioned database given by its set `endo` of endogenous facts
(`Dn`) and its set `exo` of exogenous facts (`Dx`), together with the fact `fact` (`α`) whose
score is asked for. -/
structure Instance where
  /-- endogenous facts `Dn` -/
  endo : Finset Fact
  /-- exogenous facts `Dx` -/
  exo : Finset Fact
  /-- the fact `α ∈ Dn` -/
  fact : Fact

/-- Length of the binary representation of a natural number (`0` is written with one digit). -/
def bitLen (m : ℕ) : ℕ := max 1 (Nat.size m)

/-- Size of a fact `R(a, b)`: the binary lengths of `R`, `a` and `b`. -/
def factSize (f : Fact) : ℕ := bitLen f.rel + bitLen f.src + bitLen f.tgt

/-- Size of an instance: total size of the facts of `Dn` and `Dx`, plus the size of `α`. -/
def size (I : Instance) : ℕ :=
  (∑ f ∈ I.endo, factSize f) + (∑ f ∈ I.exo, factSize f) + factSize I.fact

/-- The database `D = Dn ∪ Dx`. -/
def Instance.db (I : Instance) : Finset Fact := I.endo ∪ I.exo

/-- Well-formedness of an input for the query of `P`: `Dn` and `Dx` are disjoint, `α ∈ Dn`, and
every fact of `D` is over the schema (its relation name is one of `0, …, k - 1`). -/
def Valid (P : Param) (I : Instance) : Prop :=
  Disjoint I.endo I.exo ∧ I.fact ∈ I.endo ∧ ∀ f ∈ I.db, f.rel < P.k

instance (P : Param) (I : Instance) : Decidable (Valid P I) := by
  unfold Valid; infer_instance

/-- The WSMS score `φ^w_{q,D}(α) = Sh(Dn, ξ^w_{q,Dx}, α)`:
`∑_{S ∈ MS_q(D), α ∈ S} w(|S|, |D|)` if `Dx ⊭ q`, and `0` otherwise. -/
def value (P : Param) (I : Instance) : ℚ :=
  if P.Satisfies I.exo then 0
  else ∑ S ∈ I.db.powerset with P.IsMinimalSupport I.db S ∧ I.fact ∈ S, P.w S.card I.db.card

/-- Injective code of an integer as a natural number (`z ≥ 0 ↦ 2z`, `z < 0 ↦ -2z - 1`). -/
def encodeInt (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Injective code of a rational number `r = num / den` (in lowest terms, `den > 0`) as the
natural number `Nat.pair (encodeInt num) den`. -/
def encodeRat (r : ℚ) : ℕ := Nat.pair (encodeInt r.num) r.den

/-- The number asked for by `SVC_q^w` on an input: the code `encodeRat` of the score
`φ^w_{q,D}(α)`, and `0` on an ill-formed input. -/
def count (P : Param) (I : Instance) : ℕ :=
  if Valid P I then encodeRat (value P I) else 0

/-! ### Counting minimal supports

Added by the experimenters on 2026-11-20, for the hypothesis that the weight function is
reversible (see Problem.NOTES.md); nothing above is changed. -/

/-- An input of the problem of counting the minimal supports of `q`: a database. -/
abbrev MSInstance : Type := Finset Fact

/-- Size of a database: total size of its facts. -/
def msSize (D : MSInstance) : ℕ := ∑ f ∈ D, factSize f

/-- `#ms_q(D)`: the number of minimal supports of the query of `P` in the database `D`, and `0`
if a fact of `D` is not over the schema (its relation name is not one of `0, …, k - 1`). -/
def msCount (P : Param) (D : MSInstance) : ℕ :=
  if ∀ f ∈ D, f.rel < P.k then (D.powerset.filter (P.IsMinimalSupport D)).card else 0

end Problem
