import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# edit-dist-bounded-fitting-existence on finite structures

The statement of Theorem 5.15(1) of "Query Repairs" (ten Cate, Kolaitis, Lutz, ICDT 2025):
edit-dist-bounded-fitting-existence, with the distance bound written in unary, is
`Σᵖ₂`-complete. The concrete problem is `Problem.IsYes` on `Problem.Instance`
(see `Problem.lean`); this file states its completeness on finite structures.

## Vocabulary

A structure of the vocabulary `Spec.L` (`Language.editDistFitting`) has four kinds of
elements, told apart by the relations they occur in.

* **Index elements** (`num`), linearly ordered by `lt`. The *rank* of an element `n`
  (`Spec.rk`) is the number of elements below it in `lt`; ranks stand for relation symbols,
  argument positions of atoms and positions of tuples.
* **Examples** (`ex`). One of them (`query`) holds the CQ `q`, read as its canonical example
  `(I_q, x̄)`; the others are the positive (`pos`) and negative examples of `E`.
* **Facts**, each attached to an example by `factOf a e`, with relation symbol
  `sym a n` (the rank of `n`) and argument `w` at position `rank n` (`arg a n w`).
* **Values**: the arguments of facts and the entries of tuples. For the query example they are
  the variables of `q`. The tuple of an example `e` has `w` at position `rank n` when
  `tup e n w`; for the query example this is the answer tuple of `q`.

The distance bound `d` is the number of elements marked `bnd`. The unary relation `bad` marks
the encodings of ill-formed inputs.

## Main declarations

* `Spec.Rep A x`: the structure `A` represents the concrete instance `x`;
* `Spec.problem`: `A` represents some yes-instance;
* `Spec.wfSentence`, `Spec.wellFormed`: the first-order well-formedness condition;
* `Spec.encoding`, `Spec.encoding_size`, `Spec.faithful`: the encoding of concrete instances;
* `Spec.decoding`: the computable decoding of well-formed structures;
* `MainStatement`: `Σᵖ₂`-completeness of `Spec.wellFormed ⊓ Spec.problem`.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of edit-dist-bounded-fitting-existence instances: index elements
with a linear order, examples (one of them holding the query), facts with their relation symbol
and arguments, the tuples of the examples, the unary distance bound, and a marker for the
encodings of ill-formed inputs. -/
fo_language editDistFitting with ef where
  /-- `num n`: `n` is an index element. -/
  num : 1
  /-- `lt n m`: the index element `n` comes before the index element `m`. -/
  lt : 2
  /-- `bnd n`: `n` is one of the `d` elements counting the distance bound. -/
  bnd : 1
  /-- `ex e`: `e` is an example (the query example, a positive or a negative example). -/
  ex : 1
  /-- `query e`: the example `e` is the canonical example of the query `q`. -/
  query : 1
  /-- `pos e`: the example `e` is a positive example. -/
  pos : 1
  /-- `factOf a e`: `a` is a fact of the example `e` (an atom of `q` for the query example). -/
  factOf : 2
  /-- `sym a n`: the relation symbol of the fact `a` is the rank of `n`. -/
  sym : 2
  /-- `arg a n w`: the argument of the fact `a` at the position given by the rank of `n`
  is `w`. -/
  arg : 3
  /-- `tup e n w`: the entry of the tuple of the example `e` at the position given by the
  rank of `n` is `w`. -/
  tup : 3
  /-- `bad a`: the structure encodes an ill-formed input. -/
  bad : 1

end FirstOrder.Language

namespace Spec
open Problem FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the structures. -/
abbrev L : Language := Language.editDistFitting

/-! ### Renaming the values of facts -/

/-- Membership in a renamed set of facts. -/
theorem mem_mapFacts {h : ℕ → ℕ} {I : Finset Atom} {f : Atom} :
    f ∈ mapFacts h I ↔ ∃ g ∈ I, (g.1, g.2.map h) = f := by
  simp [mapFacts]

/-- Renaming twice is renaming by the composite. -/
theorem mapFacts_comp (g h : ℕ → ℕ) (I : Finset Atom) :
    mapFacts g (mapFacts h I) = mapFacts (g ∘ h) I := by
  simp [mapFacts, Finset.image_image, Function.comp_def, List.map_map]

/-- Renaming by the identity changes nothing. -/
theorem mapFacts_id' (I : Finset Atom) : mapFacts (fun v => v) I = I := by
  simp [mapFacts]

/-- Renaming by a permutation and then by its inverse changes nothing. -/
theorem mapFacts_symm (π : Equiv.Perm ℕ) (I : Finset Atom) :
    mapFacts π.symm (mapFacts π I) = I := by
  rw [mapFacts_comp]
  have : (⇑π.symm ∘ ⇑π) = fun v => v := by funext v; simp
  rw [this, mapFacts_id']

/-- Renaming the arguments of atoms by a permutation is injective. -/
theorem atomMap_injective (π : Equiv.Perm ℕ) :
    Function.Injective fun f : Atom => (f.1, f.2.map π) := by
  intro f g h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 ((List.map_injective_iff.2 π.injective) h.2)

/-- The active domain of a renamed set of facts is the renamed active domain. -/
theorem adom_mapFacts (h : ℕ → ℕ) (I : Finset Atom) : adom (mapFacts h I) = (adom I).image h := by
  ext v
  simp only [adom, mapFacts, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hv⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact ⟨u, ⟨g, hg, hu⟩, rfl⟩
  · rintro ⟨u, ⟨g, hg, hu⟩, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, List.mem_map.2 ⟨u, hu, rfl⟩⟩

/-- A homomorphism, conjugated by a permutation, is a homomorphism between the renamed data examples. -/
theorem isHom_perm {I J : Finset Atom} {a b : List ℕ} {h : ℕ → ℕ} (π : Equiv.Perm ℕ)
    (hh : IsHom I a J b h) :
    IsHom (mapFacts π I) (a.map π) (mapFacts π J) (b.map π) (π ∘ h ∘ π.symm) := by
  obtain ⟨h1, h2⟩ := hh
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := mem_mapFacts.1 hf
    refine mem_mapFacts.2 ⟨(g.1, g.2.map h), h1 g hg, ?_⟩
    simp [List.map_map, Function.comp_def]
  · rw [← h2]
    simp [List.map_map, Function.comp_def]

/-- Homomorphisms between data examples survive renaming both of them by a permutation. -/
theorem homTo_perm {I J : Finset Atom} {a b : List ℕ} (π : Equiv.Perm ℕ)
    (hh : HomTo I a J b) : HomTo (mapFacts π I) (a.map π) (mapFacts π J) (b.map π) := by
  obtain ⟨h, hh⟩ := hh
  exact ⟨_, isHom_perm π hh⟩

/-- Homomorphisms into a renamed target. -/
theorem homTo_perm_target (I J : Finset Atom) (a b : List ℕ) (π : Equiv.Perm ℕ) :
    HomTo I a (mapFacts π J) (b.map π) ↔ HomTo I a J b := by
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨π.symm ∘ h, fun f hf => ?_, ?_⟩
    · obtain ⟨g, hg, hgf⟩ := mem_mapFacts.1 (h1 f hf)
      simp only [Prod.mk.injEq] at hgf
      have : (f.1, f.2.map (π.symm ∘ h)) = g := by
        refine Prod.ext hgf.1.symm ?_
        simp only
        rw [← List.map_map, ← hgf.2, List.map_map]
        simp [Function.comp_def]
      rw [this]
      exact hg
    · rw [← List.map_map, h2, List.map_map]
      simp [Function.comp_def]
  · rintro ⟨h, h1, h2⟩
    refine ⟨π ∘ h, fun f hf => ?_, ?_⟩
    · refine mem_mapFacts.2 ⟨_, h1 f hf, ?_⟩
      simp [List.map_map]
    · rw [← List.map_map, h2]

/-- A core, renamed by a permutation, is a core of the renamed data example. -/
theorem isCoreOf_perm {C I : Finset Atom} {a : List ℕ} (π : Equiv.Perm ℕ)
    (hc : IsCoreOf C I a) : IsCoreOf (mapFacts π C) (mapFacts π I) (a.map π) := by
  obtain ⟨hsub, hcore, hto, hfrom⟩ := hc
  refine ⟨Finset.image_subset_image hsub, ?_, homTo_perm π hto, homTo_perm π hfrom⟩
  intro h hh v hv
  have hh' := isHom_perm π.symm hh
  rw [mapFacts_symm, List.map_map] at hh'
  have hid : (⇑π.symm ∘ ⇑π) = id := by funext v; simp
  rw [hid, List.map_id] at hh'
  rw [adom_mapFacts] at hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨u, hu, hu'⟩ := hcore _ hh' w hw
  refine ⟨π u, ?_, ?_⟩
  · rw [adom_mapFacts]
    exact Finset.mem_image_of_mem _ hu
  · rw [← hu']
    simp

/-- The edit distance does not see a bijective renaming of the variables of its first
argument. -/
theorem editDist_perm (q₁ q₂ q' : CQ) (π : Equiv.Perm ℕ)
    (hc : q₂.canon = mapFacts π q₁.canon) (ha : q₂.answer = q₁.answer.map π) :
    editDist q₂ q' = editDist q₁ q' := by
  have key : ∀ (q₁ q₂ : CQ) (π : Equiv.Perm ℕ), q₂.canon = mapFacts π q₁.canon →
      q₂.answer = q₁.answer.map π →
      ∀ n, (∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
        IsCoreOf C₁ q₁.canon q₁.answer ∧ IsCoreOf C₂ q'.canon q'.answer ∧
        q'.answer.map ρ = q₁.answer ∧ (symmDiff C₁ (mapFacts ρ C₂)).card = n) →
        (∃ (C₁ C₂ : Finset Atom) (ρ : Equiv.Perm ℕ),
        IsCoreOf C₁ q₂.canon q₂.answer ∧ IsCoreOf C₂ q'.canon q'.answer ∧
        q'.answer.map ρ = q₂.answer ∧ (symmDiff C₁ (mapFacts ρ C₂)).card = n) := by
    intro q₁ q₂ π hc ha n ⟨C₁, C₂, ρ, h1, h2, h3, h4⟩
    refine ⟨mapFacts π C₁, C₂, π * ρ, ?_, h2, ?_, ?_⟩
    · rw [hc, ha]
      exact isCoreOf_perm π h1
    · rw [Equiv.Perm.coe_mul, ← List.map_map, h3, ha]
    · rw [Equiv.Perm.coe_mul, ← mapFacts_comp]
      unfold mapFacts
      rw [← Finset.image_symmDiff _ _ (atomMap_injective π),
        Finset.card_image_of_injective _ (atomMap_injective π)]
      exact h4
  have hc' : q₁.canon = mapFacts π.symm q₂.canon := by rw [hc, mapFacts_symm]
  have ha' : q₁.answer = q₂.answer.map π.symm := by
    rw [ha, List.map_map]
    have hid : (⇑π.symm ∘ ⇑π) = id := by funext v; simp
    rw [hid, List.map_id]
  unfold editDist
  congr 1
  ext n
  exact ⟨key q₂ q₁ π.symm hc' ha' n, key q₁ q₂ π hc ha n⟩


section Preds
variable {A : Type} [L.Structure A]
fo_predicates Language.editDistFitting ef
end Preds

/-- The examples of an instance, in order: the canonical example of the query `(I_q, x̄)`
(atoms of `q` as facts, answer variables as tuple), the positive examples, then the negative
examples. -/
def exs (x : Instance) : List DataExample := ⟨x.query.body, x.query.answer⟩ :: (x.pos ++ x.neg)

/-- The values of a data example: its active domain together with the entries of its tuple. -/
def vals (D : DataExample) : Finset ℕ := adom D.facts.toFinset ∪ D.tuple.toFinset

section Rep
variable {A : Type} [L.Structure A]

/-- The rank of an element: the number of elements below it in `lt`. -/
noncomputable def rk (n : A) : ℕ := Nat.card {b : A // EFLt b n}

/-- The element `a` represents the atom `f`, values being read through `val`: the symbol of
`a` has the rank `f.1`, and the argument of `a` at a position of rank `i` is `val v` exactly
when the `i`-th argument of `f` is `v`. -/
def RepFact (a : A) (f : Atom) (val : ℕ → A) : Prop :=
  (∃ n, rk n = f.1 ∧ EFSym a n) ∧ (∀ n, EFSym a n → rk n = f.1) ∧
  (∀ i v, f.2[i]? = some v → ∃ n, rk n = i ∧ EFArg a n (val v)) ∧
  (∀ n w, EFArg a n w → ∃ v, f.2[rk n]? = some v ∧ w = val v)

/-- The element `e` carries the tuple `t`, values being read through `val`: the entry of `e`
at a position of rank `i` is `val v` exactly when `t[i]? = some v`. -/
def RepTup (e : A) (t : List ℕ) (val : ℕ → A) : Prop :=
  (∀ i v, t[i]? = some v → ∃ n, rk n = i ∧ EFTup e n (val v)) ∧
  (∀ n w, EFTup e n w → ∃ v, t[rk n]? = some v ∧ w = val v)

/-- The element `e` represents the data example `D`, values being read through `val`: every
fact of `D` is represented by a fact of `e`, every fact of `e` represents a fact of `D`, `e`
carries the tuple of `D`, and distinct values of `D` are distinct elements. -/
def RepEx (e : A) (D : DataExample) (val : ℕ → A) : Prop :=
  (∀ f ∈ D.facts, ∃ a, EFFactOf a e ∧ RepFact a f val) ∧
  (∀ a, EFFactOf a e → ∃ f ∈ D.facts, RepFact a f val) ∧
  RepTup e D.tuple val ∧ Set.InjOn val (vals D)

variable (A) in
/-- The structure `A` represents the concrete instance `x`: `x` is well formed, no element is
marked `bad`, the number of `bnd` elements is the distance bound, and the examples of `A` are
the examples `exs x` (through `exE`, with the values of the `k`-th example read through
`valE k`), the query example being the one of index `0` and the positive examples those of
index `1` to `x.pos.length`. -/
def Rep (x : Instance) : Prop :=
  x.WellFormed ∧ (∀ a : A, ¬ EFBad a) ∧ Nat.card {a : A // EFBnd a} = x.bound ∧
  ∃ (exE : ℕ → A) (valE : ℕ → ℕ → A),
    (∀ e, EFEx e ↔ ∃ k < (exs x).length, exE k = e) ∧
    ∀ k (hk : k < (exs x).length), (EFQuery (exE k) ↔ k = 0) ∧
      (k ≠ 0 → (EFPos (exE k) ↔ k ≤ x.pos.length)) ∧ RepEx (exE k) ((exs x)[k]) (valE k)

end Rep

section Iso
variable {A B : Type} [L.Structure A] [L.Structure B] (g : A ≃[L] B)

/-- Isomorphisms preserve unary relations. -/
theorem relMap_iso₁ (r : L.Relations 1) (a : A) : RelMap r ![g a] ↔ RelMap r ![a] := by
  rw [← StrongHomClass.map_rel g r ![a] ]
  have hv : g ∘ ![a] = ![g a] := by funext j; fin_cases j; simp
  rw [hv]

/-- Isomorphisms preserve binary relations. -/
theorem relMap_iso₂ (r : L.Relations 2) (a b : A) :
    RelMap r ![g a, g b] ↔ RelMap r ![a, b] := by
  rw [← StrongHomClass.map_rel g r ![a, b] ]
  have hv : g ∘ ![a, b] = ![g a, g b] := by funext j; fin_cases j <;> simp
  rw [hv]

/-- Isomorphisms preserve ternary relations. -/
theorem relMap_iso₃ (r : L.Relations 3) (a b c : A) :
    RelMap r ![g a, g b, g c] ↔ RelMap r ![a, b, c] := by
  rw [← StrongHomClass.map_rel g r ![a, b, c] ]
  have hv : g ∘ ![a, b, c] = ![g a, g b, g c] := by funext j; fin_cases j <;> simp
  rw [hv]

/-- Isomorphisms preserve ranks. -/
theorem rk_iso (n : A) : rk (g n) = rk n := by
  unfold rk
  exact Nat.card_congr (g.toEquiv.subtypeEquiv fun b => (relMap_iso₂ g efLt b n).symm).symm

/-- Representation of an atom transports along isomorphisms. -/
theorem repFact_iso {a : A} {f : Atom} {val : ℕ → A} (h : RepFact a f val) :
    RepFact (g a) f (g ∘ val) := by
  obtain ⟨⟨n, hn, hs⟩, h2, h3, h4⟩ := h
  refine ⟨⟨g n, by rw [rk_iso, hn], (relMap_iso₂ g efSym a n).2 hs⟩, fun n hs => ?_,
    fun i v hv => ?_, fun n w hw => ?_⟩
  · obtain ⟨n, rfl⟩ := (EquivLike.surjective g) n
    rw [rk_iso]
    exact h2 n ((relMap_iso₂ g efSym a n).1 hs)
  · obtain ⟨n, hn, ha⟩ := h3 i v hv
    exact ⟨g n, by rw [rk_iso, hn], (relMap_iso₃ g efArg a n (val v)).2 ha⟩
  · obtain ⟨n, rfl⟩ := (EquivLike.surjective g) n
    obtain ⟨w, rfl⟩ := (EquivLike.surjective g) w
    obtain ⟨v, hv, rfl⟩ := h4 n w ((relMap_iso₃ g efArg a n w).1 hw)
    exact ⟨v, by rw [rk_iso g]; exact hv, rfl⟩

/-- Representation of a tuple transports along isomorphisms. -/
theorem repTup_iso {e : A} {t : List ℕ} {val : ℕ → A} (h : RepTup e t val) :
    RepTup (g e) t (g ∘ val) := by
  obtain ⟨h3, h4⟩ := h
  refine ⟨fun i v hv => ?_, fun n w hw => ?_⟩
  · obtain ⟨n, hn, ha⟩ := h3 i v hv
    exact ⟨g n, by rw [rk_iso, hn], (relMap_iso₃ g efTup e n (val v)).2 ha⟩
  · obtain ⟨n, rfl⟩ := (EquivLike.surjective g) n
    obtain ⟨w, rfl⟩ := (EquivLike.surjective g) w
    obtain ⟨v, hv, rfl⟩ := h4 n w ((relMap_iso₃ g efTup e n w).1 hw)
    exact ⟨v, by rw [rk_iso g]; exact hv, rfl⟩

/-- Representation of a data example transports along isomorphisms. -/
theorem repEx_iso {e : A} {D : DataExample} {val : ℕ → A} (h : RepEx e D val) :
    RepEx (g e) D (g ∘ val) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun f hf => ?_, fun a ha => ?_, repTup_iso g h3, ?_⟩
  · obtain ⟨a, ha, hr⟩ := h1 f hf
    exact ⟨g a, (relMap_iso₂ g efFactOf a e).2 ha, repFact_iso g hr⟩
  · obtain ⟨a, rfl⟩ := (EquivLike.surjective g) a
    obtain ⟨f, hf, hr⟩ := h2 a ((relMap_iso₂ g efFactOf a e).1 ha)
    exact ⟨f, hf, repFact_iso g hr⟩
  · exact g.injective.comp_injOn h4

include g in
/-- Representation of an instance transports along isomorphisms. -/
theorem rep_iso {x : Instance} (h : Rep A x) : Rep B x := by
  obtain ⟨hwf, hbad, hbnd, exE, valE, hex, hk⟩ := h
  refine ⟨hwf, fun b hb => ?_, ?_, g ∘ exE, fun k => g ∘ valE k, fun e => ?_, fun k hk' => ?_⟩
  · obtain ⟨b, rfl⟩ := (EquivLike.surjective g) b
    exact hbad b ((relMap_iso₁ g efBad b).1 hb)
  · rw [← hbnd]
    exact Nat.card_congr (g.toEquiv.subtypeEquiv fun b => (relMap_iso₁ g efBnd b).symm).symm
  · obtain ⟨e, rfl⟩ := (EquivLike.surjective g) e
    rw [show EFEx (g e) ↔ EFEx e from relMap_iso₁ g efEx e, hex]
    simp
  · obtain ⟨h1, h2, h3⟩ := hk k hk'
    refine ⟨?_, fun hk0 => ?_, repEx_iso g h3⟩
    · exact (relMap_iso₁ g efQuery (exE k)).trans h1
    · exact (relMap_iso₁ g efPos (exE k)).trans (h2 hk0)

end Iso


/-! ### Two representations of one structure -/

/-- An injective map on a finite set of numbers extends to a permutation of `ℕ`. -/
theorem exists_perm_extend (s : Finset ℕ) (σ : ℕ → ℕ) (hσ : Set.InjOn σ s) :
    ∃ π : Equiv.Perm ℕ, ∀ v ∈ s, π v = σ v := by
  let f : (↑(s : Set ℕ)) ↪ ℕ := ⟨fun v => σ v, fun a b h => Subtype.ext (hσ a.2 b.2 h)⟩
  have hlt : Cardinal.mk (↑(s : Set ℕ)) < Cardinal.mk ℕ := by
    rw [Cardinal.mk_nat]
    exact Cardinal.mk_lt_aleph0
  obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt f hlt ⟨Equiv.refl ℕ⟩
  exact ⟨π, fun v hv => hπ ⟨v, hv⟩⟩

/-- Arguments of facts are values. -/
theorem mem_vals_of_fact {D : DataExample} {f : Atom} {v : ℕ} (hf : f ∈ D.facts) (hv : v ∈ f.2) :
    v ∈ vals D := by
  simp only [vals, adom, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inl ⟨f, hf, hv⟩

/-- Entries of the tuple are values. -/
theorem mem_vals_of_tuple {D : DataExample} {v : ℕ} (hv : v ∈ D.tuple) : v ∈ vals D := by
  simp only [vals, Finset.mem_union, List.mem_toFinset]
  exact Or.inr hv

/-- Membership in the values of a data example. -/
theorem mem_vals {D : DataExample} {v : ℕ} :
    v ∈ vals D ↔ (∃ f ∈ D.facts, v ∈ f.2) ∨ v ∈ D.tuple := by
  simp [vals, adom]

section Match
variable {A : Type} [L.Structure A]

/-- Two atoms represented by the same element, with values matched by `π`, are equal up to
renaming by `π`. -/
theorem repFact_match {a : A} {f f' : Atom} {val val' : ℕ → A} {π : Equiv.Perm ℕ}
    {V' : Finset ℕ} (h : RepFact a f val) (h' : RepFact a f' val')
    (hπ : ∀ v ∈ f.2, π v ∈ V' ∧ val' (π v) = val v)
    (hinj : Set.InjOn val' V') (hf' : ∀ v ∈ f'.2, v ∈ V') : f' = (f.1, f.2.map π) := by
  obtain ⟨⟨n, hn, hs⟩, -, h3, h4⟩ := h
  obtain ⟨-, h2', h3', h4'⟩ := h'
  refine Prod.ext ?_ ?_
  · rw [← h2' n hs, hn]
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    cases hi : f.2[i]? with
    | some v =>
      obtain ⟨n, rfl, ha⟩ := h3 i v hi
      obtain ⟨v', hv', he⟩ := h4' n _ ha
      rw [hv']
      have hvmem : v ∈ f.2 := List.mem_of_getElem? hi
      have hv'mem : v' ∈ f'.2 := List.mem_of_getElem? hv'
      obtain ⟨hπV, hπval⟩ := hπ v hvmem
      simp only [Option.map_some, Option.some.injEq]
      exact hinj (hf' v' hv'mem) hπV (by rw [← he, hπval])
    | none =>
      simp only [Option.map_none]
      by_contra hne
      obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨n, rfl, ha⟩ := h3' i v' hv'
      obtain ⟨v, hv, -⟩ := h4 n _ ha
      rw [hi] at hv
      exact absurd hv (by simp)

/-- Two tuples carried by the same element, with values matched by `π`, are equal up to
renaming by `π`. -/
theorem repTup_match {e : A} {t t' : List ℕ} {val val' : ℕ → A} {π : Equiv.Perm ℕ}
    {V' : Finset ℕ} (h : RepTup e t val) (h' : RepTup e t' val')
    (hπ : ∀ v ∈ t, π v ∈ V' ∧ val' (π v) = val v)
    (hinj : Set.InjOn val' V') (ht' : ∀ v ∈ t', v ∈ V') : t' = t.map π := by
  obtain ⟨h3, h4⟩ := h
  obtain ⟨h3', h4'⟩ := h'
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases hi : t[i]? with
  | some v =>
    obtain ⟨n, rfl, ha⟩ := h3 i v hi
    obtain ⟨v', hv', he⟩ := h4' n _ ha
    rw [hv']
    have hvmem : v ∈ t := List.mem_of_getElem? hi
    have hv'mem : v' ∈ t' := List.mem_of_getElem? hv'
    obtain ⟨hπV, hπval⟩ := hπ v hvmem
    simp only [Option.map_some, Option.some.injEq]
    exact hinj (ht' v' hv'mem) hπV (by rw [← he, hπval])
  | none =>
    simp only [Option.map_none]
    by_contra hne
    obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨n, rfl, ha⟩ := h3' i v' hv'
    obtain ⟨v, hv, -⟩ := h4 n _ ha
    rw [hi] at hv
    exact absurd hv (by simp)

/-- If an element represents two data examples, every value of the first is read as the same
element as some value of the second. -/
theorem repEx_val {e : A} {D D' : DataExample} {val val' : ℕ → A}
    (h : RepEx e D val) (h' : RepEx e D' val') :
    ∀ v ∈ vals D, ∃ v' ∈ vals D', val' v' = val v := by
  intro v hv
  rcases mem_vals.1 hv with ⟨f, hf, hvf⟩ | hvt
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hvf
    obtain ⟨a, ha, hr⟩ := h.1 f hf
    obtain ⟨n, rfl, harg⟩ := hr.2.2.1 i v hi
    obtain ⟨f', hf', hr'⟩ := h'.2.1 a ha
    obtain ⟨v', hv', he⟩ := hr'.2.2.2 n _ harg
    exact ⟨v', mem_vals_of_fact hf' (List.mem_of_getElem? hv'), he.symm⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hvt
    obtain ⟨n, rfl, ht⟩ := h.2.2.1.1 i v hi
    obtain ⟨v', hv', he⟩ := h'.2.2.1.2 n _ ht
    exact ⟨v', mem_vals_of_tuple (List.mem_of_getElem? hv'), he.symm⟩

/-- Two data examples represented by the same element are equal up to a permutation of values
(as sets of facts, and as tuples). -/
theorem repEx_match {e : A} {D D' : DataExample} {val val' : ℕ → A}
    (h : RepEx e D val) (h' : RepEx e D' val') :
    ∃ π : Equiv.Perm ℕ, D'.facts.toFinset = mapFacts π D.facts.toFinset ∧
      D'.tuple = D.tuple.map π := by
  classical
  have hv := repEx_val h h'
  choose! σ hσ hσv using hv
  have hinj : Set.InjOn σ (vals D) := fun a ha b hb hab =>
    h.2.2.2 ha hb (by rw [← hσv a ha, ← hσv b hb, hab])
  obtain ⟨π, hπ⟩ := exists_perm_extend _ σ hinj
  have hπ' : ∀ v ∈ vals D, π v ∈ vals D' ∧ val' (π v) = val v := fun v hv => by
    rw [hπ v hv]
    exact ⟨hσ v hv, hσv v hv⟩
  refine ⟨π, ?_, ?_⟩
  · ext f'
    simp only [List.mem_toFinset, mem_mapFacts]
    constructor
    · intro hf'
      obtain ⟨a, ha, hr'⟩ := h'.1 f' hf'
      obtain ⟨f, hf, hr⟩ := h.2.1 a ha
      exact ⟨f, hf, (repFact_match hr hr'
        (fun v hv => hπ' v (mem_vals_of_fact hf hv)) h'.2.2.2
        (fun v hv => mem_vals_of_fact hf' hv)).symm⟩
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, ha, hr⟩ := h.1 f hf
      obtain ⟨f', hf', hr'⟩ := h'.2.1 a ha
      rw [← repFact_match hr hr' (fun v hv => hπ' v (mem_vals_of_fact hf hv)) h'.2.2.2
        (fun v hv => mem_vals_of_fact hf' hv)]
      exact hf'
  · exact repTup_match h.2.2.1 h'.2.2.1 (fun v hv => hπ' v (mem_vals_of_tuple hv)) h'.2.2.2
      (fun v hv => mem_vals_of_tuple hv)

end Match

/-! ### The examples of an instance, by index -/

/-- The positive examples are the examples of index `1` to `x.pos.length`. -/
theorem mem_pos_iff {x : Instance} {e : DataExample} :
    e ∈ x.pos ↔ ∃ k, ∃ hk : k < (exs x).length, k ≠ 0 ∧ k ≤ x.pos.length ∧ (exs x)[k] = e := by
  constructor
  · intro he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    refine ⟨j + 1, by simp [exs]; omega, by omega, by omega, ?_⟩
    change (x.pos ++ x.neg)[j]'(by simp; omega) = _
    rw [List.getElem_append_left]
  · rintro ⟨k, hk, hk0, hkp, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    change (x.pos ++ x.neg)[j]'(by simp [exs] at hk; simp; omega) ∈ x.pos
    rw [List.getElem_append_left (by omega)]
    exact List.getElem_mem _

/-- The negative examples are the examples of index above `x.pos.length`. -/
theorem mem_neg_iff {x : Instance} {e : DataExample} :
    e ∈ x.neg ↔ ∃ k, ∃ hk : k < (exs x).length, k ≠ 0 ∧ ¬ k ≤ x.pos.length ∧ (exs x)[k] = e := by
  constructor
  · intro he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 he
    refine ⟨x.pos.length + j + 1, by simp [exs]; omega, by omega, by omega, ?_⟩
    change (x.pos ++ x.neg)[x.pos.length + j]'(by simp; omega) = _
    rw [List.getElem_append_right (by omega)]
    simp
  · rintro ⟨k, hk, hk0, hkp, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    change (x.pos ++ x.neg)[j]'(by simp [exs] at hk; simp; omega) ∈ x.neg
    rw [List.getElem_append_right (by omega)]
    exact List.getElem_mem _

/-- The relation symbols occurring in an instance are those of the facts of its examples. -/
theorem mem_symbols_iff {x : Instance} {R : ℕ} :
    R ∈ x.symbols ↔ ∃ D ∈ exs x, ∃ f ∈ D.facts, f.1 = R := by
  simp only [Instance.symbols, Set.mem_ofPred_eq, exs, List.mem_cons, exists_eq_or_imp]

/-- An atom is over a schema when the schema lists its arity at its relation symbol. -/
theorem atomOver_iff {S : List ℕ} {f : Atom} : AtomOver S f ↔ S[f.1]? = some f.2.length := by
  rw [List.getElem?_eq_some_iff]
  exact ⟨fun ⟨h, e⟩ => ⟨h, e.symm⟩, fun ⟨h, e⟩ => ⟨h, e.symm⟩⟩

/-- In a well-formed instance, all facts of all examples are over the schema. -/
theorem wf_atomOver {x : Instance} (hx : x.WellFormed) {D : DataExample} (hD : D ∈ exs x)
    {f : Atom} (hf : f ∈ D.facts) : AtomOver x.schema f := by
  rcases List.mem_cons.1 hD with rfl | hD
  · exact hx.1.1 f hf
  · exact (hx.2 D hD).1 f hf

/-! ### Invariance -/

section Invariance
variable {A : Type} [L.Structure A]

/-- If a structure represents two instances, every example of the first corresponds to an
example of the second with the same role, equal up to a permutation of values. -/
theorem rep_corr {x y : Instance} (hx : Rep A x) (hy : Rep A y) (k : ℕ)
    (hk : k < (exs x).length) :
    ∃ k', ∃ hk' : k' < (exs y).length, (k = 0 ↔ k' = 0) ∧
      (k ≠ 0 → (k ≤ x.pos.length ↔ k' ≤ y.pos.length)) ∧
      ∃ π : Equiv.Perm ℕ, ((exs y)[k']).facts.toFinset = mapFacts π ((exs x)[k]).facts.toFinset ∧
        ((exs y)[k']).tuple = ((exs x)[k]).tuple.map π := by
  obtain ⟨-, -, -, exE, valE, hex, hrep⟩ := hx
  obtain ⟨-, -, -, exE', valE', hex', hrep'⟩ := hy
  obtain ⟨k', hk', he⟩ := (hex' (exE k)).1 ((hex _).2 ⟨k, hk, rfl⟩)
  obtain ⟨hq, hp, hr⟩ := hrep k hk
  obtain ⟨hq', hp', hr'⟩ := hrep' k' hk'
  rw [he] at hq' hp' hr'
  refine ⟨k', hk', hq.symm.trans hq', fun hk0 => ?_, repEx_match hr hr'⟩
  have hk'0 : k' ≠ 0 := fun h0 => hk0 (hq.1 (hq'.2 h0))
  exact (hp hk0).symm.trans (hp' hk'0)

/-- If a structure represents two instances and the first is a yes-instance, so is the second. -/
theorem isYes_of_rep {x y : Instance} (hx : Rep A x) (hy : Rep A y) (h : IsYes x) : IsYes y := by
  obtain ⟨-, q', hq'wf, hq'len, hq'sym, ⟨hpos, hneg⟩, hdist⟩ := h
  have hxwf := hx.1
  have hywf := hy.1
  obtain ⟨k', hk', h0, -, π, hfacts, htup⟩ := rep_corr hx hy 0 (by simp [exs])
  obtain rfl : k' = 0 := h0.1 rfl
  change y.query.body.toFinset = mapFacts π x.query.body.toFinset at hfacts
  change y.query.answer = x.query.answer.map π at htup
  have hsym : ∀ R ∈ x.symbols, R ∈ y.symbols ∧ x.schema[R]? = y.schema[R]? := by
    intro R hR
    obtain ⟨D, hD, f, hf, rfl⟩ := mem_symbols_iff.1 hR
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hD
    obtain ⟨k', hk', -, -, π, hfacts, -⟩ := rep_corr hx hy k hk
    have hf' : (f.1, f.2.map π) ∈ ((exs y)[k']).facts := by
      rw [← List.mem_toFinset, hfacts, mem_mapFacts]
      exact ⟨f, List.mem_toFinset.2 hf, rfl⟩
    refine ⟨mem_symbols_iff.2 ⟨_, List.getElem_mem hk', _, hf', rfl⟩, ?_⟩
    rw [atomOver_iff.1 (wf_atomOver hxwf (List.getElem_mem hk) hf)]
    have := atomOver_iff.1 (wf_atomOver hywf (List.getElem_mem hk') hf')
    simp only [List.length_map] at this
    exact this.symm
  refine ⟨hywf, q', ⟨fun f hf => ?_, hq'wf.2⟩, ?_, fun f hf => (hsym _ (hq'sym f hf)).1,
    ⟨fun e he => ?_, fun e he => ?_⟩, ?_⟩
  · rw [atomOver_iff, ← (hsym _ (hq'sym f hf)).2]
    exact atomOver_iff.1 (hq'wf.1 f hf)
  · rw [hq'len, htup, List.length_map]
  · obtain ⟨k', hk', hk'0, hk'p, rfl⟩ := mem_pos_iff.1 he
    obtain ⟨k, hk, h0, hp, π, hfacts, htup⟩ := rep_corr hy hx k' hk'
    have hk0 : k ≠ 0 := fun h => hk'0 (h0.2 h)
    have := hpos _ (mem_pos_iff.2 ⟨k, hk, hk0, (hp hk'0).1 hk'p, rfl⟩)
    rwa [hfacts, htup, homTo_perm_target] at this
  · obtain ⟨k', hk', hk'0, hk'p, rfl⟩ := mem_neg_iff.1 he
    obtain ⟨k, hk, h0, hp, π, hfacts, htup⟩ := rep_corr hy hx k' hk'
    have hk0 : k ≠ 0 := fun h => hk'0 (h0.2 h)
    have := hneg _ (mem_neg_iff.2 ⟨k, hk, hk0, fun h => hk'p ((hp hk'0).2 h), rfl⟩)
    rwa [hfacts, htup, homTo_perm_target] at this
  · rw [← hy.2.2.1, hx.2.2.1, editDist_perm x.query y.query q' π hfacts htup]
    exact hdist

/-- Two instances represented by the same structure are both yes-instances or both
no-instances. -/
theorem isYes_iff_of_rep {x y : Instance} (hx : Rep A x) (hy : Rep A y) : IsYes x ↔ IsYes y :=
  ⟨isYes_of_rep hx hy, isYes_of_rep hy hx⟩

end Invariance


/-! ### The problem -/

/-- **The problem on finite structures**: the structure represents (`Rep`) a yes-instance of
the concrete problem. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ x, Rep A x ∧ IsYes x
  iso_invariant g := ⟨fun ⟨x, hr, hy⟩ => ⟨x, rep_iso g hr, hy⟩,
    fun ⟨x, hr, hy⟩ => ⟨x, rep_iso g.symm hr, hy⟩⟩

/-! ### The encoding -/

/-- Well-formedness of concrete instances is decidable. -/
instance : DecidablePred Instance.WellFormed := fun x => by
  unfold Instance.WellFormed CQ.WellFormed DataExample.WellFormed AtomOver
  infer_instance

/-- The names of the elements of an encoded structure: index elements `num i`, examples `ex k`,
values `val k v` (the value `v` of the `k`-th example) and facts `fact k f` (the fact `f` of
the `k`-th example). -/
inductive Item
  | num (i : ℕ)
  | ex (k : ℕ)
  | val (k v : ℕ)
  | fact (k : ℕ) (f : Atom)
  deriving DecidableEq

/-- The `k`-th example of an instance. -/
def exAt (x : Instance) (k : ℕ) : DataExample := (exs x).getD k ⟨[], []⟩

/-- The universe of the encoding of an instance: the index elements `num i` for `i < size x`,
the examples, the values of each example, and the facts of each example. -/
def items (x : Instance) : Finset Item :=
  (Finset.range (size x)).image Item.num ∪
  (Finset.range (exs x).length).image Item.ex ∪
  (Finset.range (exs x).length).biUnion (fun k => (vals (exAt x k)).image (Item.val k)) ∪
  (Finset.range (exs x).length).biUnion (fun k => (exAt x k).facts.toFinset.image (Item.fact k))

/-- The index elements of an encoded instance. -/
theorem num_mem_items {x : Instance} {i : ℕ} : Item.num i ∈ items x ↔ i < size x := by
  simp [items]

/-- The examples of an encoded instance. -/
theorem ex_mem_items {x : Instance} {k : ℕ} : Item.ex k ∈ items x ↔ k < (exs x).length := by
  simp [items]

/-- The values of an encoded instance. -/
theorem val_mem_items {x : Instance} {k v : ℕ} :
    Item.val k v ∈ items x ↔ k < (exs x).length ∧ v ∈ vals (exAt x k) := by
  simp [items]

/-- The facts of an encoded instance. -/
theorem fact_mem_items {x : Instance} {k : ℕ} {f : Atom} :
    Item.fact k f ∈ items x ↔ k < (exs x).length ∧ f ∈ (exAt x k).facts := by
  simp [items]

/-- The relations of the encoding of an instance, on element names. -/
def relB (x : Instance) : ∀ {n}, L.Relations n → (Fin n → Item) → Bool
  | _, .num, v => match v 0 with | .num _ => true | _ => false
  | _, .lt, v => match v 0, v 1 with | .num i, .num j => decide (i < j) | _, _ => false
  | _, .bnd, v => match v 0 with | .num i => decide (i < x.bound) | _ => false
  | _, .ex, v => match v 0 with | .ex _ => true | _ => false
  | _, .query, v => match v 0 with | .ex k => k == 0 | _ => false
  | _, .pos, v => match v 0 with | .ex k => k != 0 && decide (k ≤ x.pos.length) | _ => false
  | _, .factOf, v => match v 0, v 1 with | .fact k _, .ex k' => k == k' | _, _ => false
  | _, .sym, v => match v 0, v 1 with | .fact _ f, .num i => f.1 == i | _, _ => false
  | _, .arg, v => match v 0, v 1, v 2 with
    | .fact k f, .num i, .val k' w => k == k' && f.2[i]? == some w
    | _, _, _ => false
  | _, .tup, v => match v 0, v 1, v 2 with
    | .ex k, .num i, .val k' w => k == k' && (exAt x k).tuple[i]? == some w
    | _, _, _ => false
  | _, .bad, _ => !decide x.WellFormed


/-! ### Sizes -/

/-- The size of a list bounds its length. -/
theorem listSize_ge (l : List ℕ) : l.length + 1 ≤ listSize l := by
  unfold listSize
  have : l.length ≤ (l.map fun n => bits n + 1).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  omega

/-- The size of an atom bounds the number of its arguments. -/
theorem atomSize_ge (f : Atom) : f.2.length + 2 ≤ atomSize f := by
  have h1 := listSize_ge f.2
  have h2 : 1 ≤ bits f.1 := le_max_right _ _
  unfold atomSize
  omega

/-- The size of a list of atoms bounds the number of atoms and of arguments. -/
theorem facts_bound (l : List Atom) :
    (l.flatMap (·.2)).length + l.length ≤ (l.map atomSize).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons]
    have := atomSize_ge f
    omega

/-- The size of an instance, with the query counted as its canonical example. -/
theorem size_eq (x : Instance) :
    size x = listSize x.schema + ((exs x).map exampleSize).sum + (x.bound + 1) := by
  simp only [size, exs, List.map_cons, List.map_append, List.sum_cons, List.sum_append, cqSize,
    exampleSize]
  omega

/-- Each example is no larger than the instance. -/
theorem exampleSize_le_size {x : Instance} {D : DataExample} (hD : D ∈ exs x) :
    exampleSize D ≤ size x := by
  rw [size_eq]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := exampleSize) hD)
  omega

/-- The number of arguments of a fact is less than the size of the instance. -/
theorem fact_len_lt {x : Instance} {D : DataExample} {f : Atom} (hD : D ∈ exs x)
    (hf : f ∈ D.facts) : f.2.length < size x := by
  have h1 := exampleSize_le_size hD
  have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := atomSize) hf)
  have h3 := atomSize_ge f
  unfold exampleSize at h1
  omega

/-- The length of a tuple is less than the size of the instance. -/
theorem tuple_len_lt {x : Instance} {D : DataExample} (hD : D ∈ exs x) :
    D.tuple.length < size x := by
  have h1 := exampleSize_le_size hD
  have h2 := listSize_ge D.tuple
  unfold exampleSize at h1
  omega

/-- The distance bound is less than the size of the instance. -/
theorem bound_lt (x : Instance) : x.bound < size x := by
  rw [size_eq]; omega

/-- In a well-formed instance, relation symbols are less than the size of the instance. -/
theorem sym_lt {x : Instance} (hx : x.WellFormed) {D : DataExample} {f : Atom} (hD : D ∈ exs x)
    (hf : f ∈ D.facts) : f.1 < size x := by
  obtain ⟨h, -⟩ := wf_atomOver hx hD hf
  have := listSize_ge x.schema
  rw [size_eq]
  omega

/-- The number of values of a data example. -/
theorem vals_card_le (D : DataExample) :
    (vals D).card ≤ (D.facts.flatMap (·.2)).length + D.tuple.length := by
  unfold vals
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (List.toFinset_card_le _))
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le (D.facts.flatMap (·.2)))
  intro v hv
  simp only [adom, Finset.mem_biUnion, List.mem_toFinset] at hv
  obtain ⟨f, hf, hv⟩ := hv
  exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨f, hf, hv⟩)

/-- The number of elements an example contributes to the encoding is at most its size. -/
theorem example_card_le (D : DataExample) :
    1 + (vals D).card + D.facts.toFinset.card ≤ exampleSize D := by
  have h1 := vals_card_le D
  have h2 := List.toFinset_card_le D.facts
  have h3 := facts_bound D.facts
  have h4 := listSize_ge D.tuple
  unfold exampleSize
  omega

/-- A sum over the indices of a list is the sum over its entries. -/
theorem sum_range_getD {α : Type} (g : α → ℕ) (d : α) (l : List α) :
    ∑ k ∈ Finset.range l.length, g (l.getD k d) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih]
    simp [add_comm]

/-- The encoded universe has at most twice as many elements as the size of the instance. -/
theorem card_items_le (x : Instance) : (items x).card ≤ 2 * size x := by
  have hA : ((Finset.range (size x)).image Item.num).card ≤ size x :=
    Finset.card_image_le.trans (by simp)
  have hB : ((Finset.range (exs x).length).image Item.ex).card ≤ (exs x).length :=
    Finset.card_image_le.trans (by simp)
  have hC : ((Finset.range (exs x).length).biUnion
      (fun k => (vals (exAt x k)).image (Item.val k))).card ≤
      ∑ k ∈ Finset.range (exs x).length, (vals (exAt x k)).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => Finset.card_image_le)
  have hD : ((Finset.range (exs x).length).biUnion
      (fun k => (exAt x k).facts.toFinset.image (Item.fact k))).card ≤
      ∑ k ∈ Finset.range (exs x).length, (exAt x k).facts.toFinset.card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => Finset.card_image_le)
  have hsum : (exs x).length + ∑ k ∈ Finset.range (exs x).length, (vals (exAt x k)).card +
      ∑ k ∈ Finset.range (exs x).length, (exAt x k).facts.toFinset.card ≤ size x := by
    have h := Finset.sum_le_sum (s := Finset.range (exs x).length)
      (fun k _ => example_card_le (exAt x k))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
    have h2 : ∑ k ∈ Finset.range (exs x).length, exampleSize (exAt x k) ≤ size x := by
      unfold exAt
      rw [sum_range_getD exampleSize, size_eq]
      omega
    omega
  unfold items
  have := Finset.card_union_le
    ((Finset.range (size x)).image Item.num ∪ (Finset.range (exs x).length).image Item.ex ∪
      (Finset.range (exs x).length).biUnion (fun k => (vals (exAt x k)).image (Item.val k)))
    ((Finset.range (exs x).length).biUnion (fun k => (exAt x k).facts.toFinset.image (Item.fact k)))
  have := Finset.card_union_le
    ((Finset.range (size x)).image Item.num ∪ (Finset.range (exs x).length).image Item.ex)
    ((Finset.range (exs x).length).biUnion (fun k => (vals (exAt x k)).image (Item.val k)))
  have := Finset.card_union_le
    ((Finset.range (size x)).image Item.num) ((Finset.range (exs x).length).image Item.ex)
  omega

/-- The encoded universe has at least as many elements as the size of the instance. -/
theorem size_le_card_items (x : Instance) : size x ≤ (items x).card := by
  have : (Finset.range (size x)).image Item.num ⊆ items x := fun it hit => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hit
    exact num_mem_items.2 (Finset.mem_range.1 hi)
  have h := Finset.card_le_card this
  rwa [Finset.card_image_of_injective _ (fun a b h => by injection h), Finset.card_range] at h

/-- **The encoding** of concrete instances: the universe is `items x`, with the relations
`relB x`; its size is `Problem.size`. -/
def encoding : Encoding L Instance where
  size := Problem.size
  Univ x := {it : Item // it ∈ items x}
  deceq _ := inferInstance
  fintype _ := inferInstance
  relBool x _ R v := relB x R (fun i => (v i).1)
  card_le := Encoding.linear_bound (c := 2) fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := card_items_le x
    omega
  le_card := ⟨1, 1, fun x => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := size_le_card_items x
    rw [pow_one]
    omega⟩

/-- The size of the encoding is the size of `Problem.lean`. -/
theorem encoding_size : encoding.size = Problem.size := rfl


/-! ### Encoded structures -/

section Enc
variable {x : Instance}

/-- The `num` relation of an encoded instance. -/
theorem enc_num (a : encoding.Univ x) : EFNum a ↔ ∃ i, a.1 = .num i := by
  rw [EFNum, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  cases a <;> simp [encoding, relB, efNum]

/-- The `lt` relation of an encoded instance. -/
theorem enc_lt (a b : encoding.Univ x) : EFLt a b ↔ ∃ i j, a.1 = .num i ∧ b.1 = .num j ∧ i < j := by
  rw [EFLt, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  cases a <;> cases b <;> simp [encoding, relB, efLt]

/-- The `bnd` relation of an encoded instance. -/
theorem enc_bnd (a : encoding.Univ x) : EFBnd a ↔ ∃ i, a.1 = .num i ∧ i < x.bound := by
  rw [EFBnd, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  cases a <;> simp [encoding, relB, efBnd]

/-- The `ex` relation of an encoded instance. -/
theorem enc_ex (a : encoding.Univ x) : EFEx a ↔ ∃ k, a.1 = .ex k := by
  rw [EFEx, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  cases a <;> simp [encoding, relB, efEx]

/-- The `query` relation of an encoded instance. -/
theorem enc_query (a : encoding.Univ x) : EFQuery a ↔ a.1 = .ex 0 := by
  rw [EFQuery, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  cases a <;> simp [encoding, relB, efQuery]

/-- The `pos` relation of an encoded instance. -/
theorem enc_pos (a : encoding.Univ x) :
    EFPos a ↔ ∃ k, a.1 = .ex k ∧ k ≠ 0 ∧ k ≤ x.pos.length := by
  rw [EFPos, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  cases a <;> simp [encoding, relB, efPos]

/-- The `factOf` relation of an encoded instance. -/
theorem enc_factOf (a e : encoding.Univ x) :
    EFFactOf a e ↔ ∃ k f, a.1 = .fact k f ∧ e.1 = .ex k := by
  rw [EFFactOf, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  obtain ⟨e, he⟩ := e
  cases a <;> cases e <;> simp [encoding, relB, efFactOf]
  exact eq_comm

/-- The `sym` relation of an encoded instance. -/
theorem enc_sym (a n : encoding.Univ x) :
    EFSym a n ↔ ∃ k f, a.1 = .fact k f ∧ n.1 = .num f.1 := by
  rw [EFSym, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  obtain ⟨n, hn⟩ := n
  cases a <;> cases n <;> simp [encoding, relB, efSym]
  aesop

/-- The `arg` relation of an encoded instance. -/
theorem enc_arg (a n w : encoding.Univ x) :
    EFArg a n w ↔ ∃ k f i v, a.1 = .fact k f ∧ n.1 = .num i ∧ w.1 = .val k v ∧
      f.2[i]? = some v := by
  rw [EFArg, Encoding.relMap_iff]
  obtain ⟨a, ha⟩ := a
  obtain ⟨n, hn⟩ := n
  obtain ⟨w, hw⟩ := w
  cases a <;> cases n <;> cases w <;> simp [encoding, relB, efArg]
  aesop

/-- The `tup` relation of an encoded instance. -/
theorem enc_tup (e n w : encoding.Univ x) :
    EFTup e n w ↔ ∃ k i v, e.1 = .ex k ∧ n.1 = .num i ∧ w.1 = .val k v ∧
      (exAt x k).tuple[i]? = some v := by
  rw [EFTup, Encoding.relMap_iff]
  obtain ⟨e, he⟩ := e
  obtain ⟨n, hn⟩ := n
  obtain ⟨w, hw⟩ := w
  cases e <;> cases n <;> cases w <;> simp [encoding, relB, efTup]
  aesop

/-- The `bad` relation of an encoded instance. -/
theorem enc_bad (a : encoding.Univ x) : EFBad a ↔ ¬ x.WellFormed := by
  rw [EFBad, Encoding.relMap_iff]
  simp [encoding, relB, efBad]

end Enc


section EncRep
variable {x : Instance}

variable (x) in
/-- An element of an encoded universe. -/
def mkU (it : Item) (h : it ∈ items x) : encoding.Univ x := ⟨it, h⟩

/-- A set of elements of an encoded universe that are exactly the index elements `num j`,
`j < c`, has `c` elements. -/
theorem card_nums (c : ℕ) (hc : c ≤ size x) (P : encoding.Univ x → Prop)
    (hP : ∀ a, P a ↔ ∃ j < c, a.1 = Item.num j) : Nat.card {a // P a} = c := by
  let f : Fin c → {a // P a} := fun j =>
    ⟨mkU x (.num j) (num_mem_items.2 (by omega)), (hP _).2 ⟨j, j.2, rfl⟩⟩
  have hf : Function.Bijective f := ⟨?_, ?_⟩
  · rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro i j h
    have h' := congrArg (fun a => a.1.1) h
    simp only [f, mkU, Item.num.injEq] at h'
    exact Fin.ext h'
  · rintro ⟨a, ha⟩
    obtain ⟨j, hj, he⟩ := (hP a).1 ha
    exact ⟨⟨j, hj⟩, Subtype.ext (Subtype.ext he.symm)⟩

/-- In an encoded instance, the rank of `num i` is `i`. -/
theorem rk_num (n : encoding.Univ x) (i : ℕ) (hn : n.1 = .num i) : rk n = i := by
  have hi : i < size x := num_mem_items.1 (hn ▸ n.2)
  refine card_nums i hi.le _ fun b => ?_
  rw [enc_lt]
  constructor
  · rintro ⟨j, j', hb, hn', hj⟩
    rw [hn] at hn'
    injection hn' with hn'
    subst hn'
    exact ⟨j, hj, hb⟩
  · rintro ⟨j, hj, hb⟩
    exact ⟨j, i, hb, hn, hj⟩

variable (x) in
/-- The query example of an encoded instance, used as a default element. -/
def dflt : encoding.Univ x := ⟨.ex 0, ex_mem_items.2 (by simp [exs])⟩

variable (x) in
/-- The `k`-th example of an encoded instance. -/
def encEx (k : ℕ) : encoding.Univ x :=
  if h : k < (exs x).length then ⟨.ex k, ex_mem_items.2 h⟩ else dflt x

variable (x) in
/-- The value `v` of the `k`-th example of an encoded instance. -/
def encVal (k v : ℕ) : encoding.Univ x :=
  if h : k < (exs x).length ∧ v ∈ vals (exAt x k) then ⟨.val k v, val_mem_items.2 h⟩ else dflt x

/-- `exAt` agrees with indexing in the list of examples. -/
theorem exAt_eq {k : ℕ} (hk : k < (exs x).length) : exAt x k = (exs x)[k] :=
  List.getD_eq_getElem _ _ hk

/-- The encoding of a well-formed instance represents it. -/
theorem rep_encoding (hx : x.WellFormed) : Rep (encoding.Univ x) x := by
  refine ⟨hx, fun a => fun h => (enc_bad a).1 h hx, ?_, encEx x, encVal x, fun e => ?_,
    fun k hk => ?_⟩
  · exact card_nums _ (bound_lt x).le _ (fun a => by
      rw [enc_bnd]
      exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩)
  · rw [enc_ex]
    constructor
    · rintro ⟨k, hk⟩
      have hk' := ex_mem_items.1 (hk ▸ e.2)
      exact ⟨k, hk', Subtype.ext (by simp [encEx, hk', hk])⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, by simp [encEx, hk]⟩
  have hD : (exs x)[k] = exAt x k := (exAt_eq hk).symm
  have hDm : exAt x k ∈ exs x := hD ▸ List.getElem_mem hk
  have hE : (encEx x k).1 = .ex k := by simp [encEx, hk]
  refine ⟨by rw [enc_query, hE]; simp, fun hk0 => by rw [enc_pos, hE]; simp [hk0], ?_⟩
  rw [hD]
  have hval : ∀ v ∈ vals (exAt x k), (encVal x k v).1 = .val k v := fun v hv => by
    simp [encVal, hk, hv]
  have hfact : ∀ f (hf : f ∈ (exAt x k).facts),
      RepFact (mkU x (.fact k f) (fact_mem_items.2 ⟨hk, hf⟩)) f (encVal x k) := by
    intro f hf
    have hlen := fact_len_lt hDm hf
    have hsym := sym_lt hx hDm hf
    refine ⟨⟨mkU x (.num f.1) (num_mem_items.2 hsym), rk_num _ f.1 rfl,
      (enc_sym _ _).2 ⟨k, f, rfl, rfl⟩⟩, fun n hn => ?_, fun i v hi => ?_, fun n w hw => ?_⟩
    · obtain ⟨k', f', he, hn'⟩ := (enc_sym _ _).1 hn
      simp only [mkU, Item.fact.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact rk_num n _ hn'
    · have hi' : i < f.2.length := (List.getElem?_eq_some_iff.1 hi).1
      exact ⟨mkU x (.num i) (num_mem_items.2 (by omega)), rk_num _ i rfl, (enc_arg _ _ _).2
        ⟨k, f, i, v, rfl, rfl, hval v (mem_vals_of_fact hf (List.mem_of_getElem? hi)), hi⟩⟩
    · obtain ⟨k', f', i, v, he, hn, hw, hi⟩ := (enc_arg _ _ _).1 hw
      simp only [mkU, Item.fact.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨v, by rw [rk_num n i hn]; exact hi, Subtype.ext ?_⟩
      rw [hw, hval v (mem_vals_of_fact hf (List.mem_of_getElem? hi))]
  refine ⟨fun f hf => ⟨mkU x (.fact k f) (fact_mem_items.2 ⟨hk, hf⟩), (enc_factOf _ _).2 ⟨k, f, rfl, hE⟩, hfact f hf⟩, fun a ha => ?_,
    ⟨fun i v hi => ?_, fun n w hw => ?_⟩, fun v hv w hw h => ?_⟩
  · obtain ⟨k', f, ha', he⟩ := (enc_factOf _ _).1 ha
    rw [hE] at he
    injection he with he
    subst he
    have hamem := fact_mem_items.1 (ha' ▸ a.2)
    have : a = mkU x (.fact k f) (fact_mem_items.2 hamem) := Subtype.ext ha'
    subst this
    exact ⟨f, hamem.2, hfact f hamem.2⟩
  · have hi' := (List.getElem?_eq_some_iff.1 hi).1
    have := tuple_len_lt hDm
    exact ⟨mkU x (.num i) (num_mem_items.2 (by omega)), rk_num _ i rfl, (enc_tup _ _ _).2
      ⟨k, i, v, hE, rfl, hval v (mem_vals_of_tuple (List.mem_of_getElem? hi)), hi⟩⟩
  · obtain ⟨k', i, v, he, hn, hw, hi⟩ := (enc_tup _ _ _).1 hw
    rw [hE] at he
    injection he with he
    subst he
    exact ⟨v, by rw [rk_num n i hn]; exact hi,
      Subtype.ext (by rw [hw, hval v (mem_vals_of_tuple (List.mem_of_getElem? hi))])⟩
  · have := congrArg Subtype.val h
    rw [hval v hv, hval w hw] at this
    injection this

end EncRep


/-! ### Well-formedness -/

section WF
variable (A : Type) [L.Structure A]

/-- The well-formedness conditions on a structure without `bad` elements: `lt` is a strict
linear order on the index elements; there is exactly one query example; every fact of an
example has exactly one relation symbol; at every fact, `arg` describes a list (positions are
index elements forming an initial segment of `lt`, with one argument each), and so does `tup`
at every example; two facts with the same symbol have arguments at the same positions; all
examples have tuples at the same positions; the answer tuple has no repeated variable; every
answer variable occurs in an atom of the query. -/
def WFCore : Prop :=
  (∀ a b : A, EFLt a b → EFNum a ∧ EFNum b) ∧
  (∀ a : A, ¬ EFLt a a) ∧
  (∀ a b c : A, EFLt a b → EFLt b c → EFLt a c) ∧
  (∀ a b : A, EFNum a → EFNum b → a = b ∨ EFLt a b ∨ EFLt b a) ∧
  (∃ e : A, EFEx e ∧ EFQuery e ∧ ∀ e' : A, EFEx e' → EFQuery e' → e' = e) ∧
  (∀ a n : A, EFSym a n → EFNum n) ∧
  (∀ a n n' : A, EFSym a n → EFSym a n' → n = n') ∧
  (∀ a e : A, EFFactOf a e → EFEx e → ∃ n : A, EFSym a n) ∧
  (∀ a n w : A, EFArg a n w → EFNum n) ∧
  (∀ a n w w' : A, EFArg a n w → EFArg a n w' → w = w') ∧
  (∀ a n w m : A, EFArg a n w → EFLt m n → ∃ w' : A, EFArg a m w') ∧
  (∀ e n w : A, EFTup e n w → EFNum n) ∧
  (∀ e n w w' : A, EFTup e n w → EFTup e n w' → w = w') ∧
  (∀ e n w m : A, EFTup e n w → EFLt m n → ∃ w' : A, EFTup e m w') ∧
  (∀ a a' s n w : A, EFSym a s → EFSym a' s → EFArg a n w → ∃ w' : A, EFArg a' n w') ∧
  (∀ e e' n w : A, EFEx e → EFEx e' → EFTup e n w → ∃ w' : A, EFTup e' n w') ∧
  (∀ e n n' w : A, EFEx e → EFQuery e → EFTup e n w → EFTup e n' w → n = n') ∧
  (∀ e n w : A, EFEx e → EFQuery e → EFTup e n w → ∃ a m : A, EFFactOf a e ∧ EFArg a m w)

/-- A structure is well formed when it is marked `bad` or satisfies `WFCore`. -/
def WFProp : Prop := (∃ a : A, EFBad a) ∨ WFCore A

end WF

/-- The well-formedness condition `WFProp`, as a first-order sentence. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∃ a, efBad(a)) ∨ ((∀ a b, efLt(a, b) → efNum(a) ∧ efNum(b)) ∧
    (∀ a, ¬ efLt(a, a)) ∧
    (∀ a b c, efLt(a, b) → efLt(b, c) → efLt(a, c)) ∧
    (∀ a b, efNum(a) → efNum(b) → a ≐ b ∨ efLt(a, b) ∨ efLt(b, a)) ∧
    (∃ e, efEx(e) ∧ efQuery(e) ∧ ∀ e', efEx(e') → efQuery(e') → e' ≐ e) ∧
    (∀ a n, efSym(a, n) → efNum(n)) ∧
    (∀ a n n', efSym(a, n) → efSym(a, n') → n ≐ n') ∧
    (∀ a e, efFactOf(a, e) → efEx(e) → ∃ n, efSym(a, n)) ∧
    (∀ a n w, efArg(a, n, w) → efNum(n)) ∧
    (∀ a n w w', efArg(a, n, w) → efArg(a, n, w') → w ≐ w') ∧
    (∀ a n w m, efArg(a, n, w) → efLt(m, n) → ∃ w', efArg(a, m, w')) ∧
    (∀ e n w, efTup(e, n, w) → efNum(n)) ∧
    (∀ e n w w', efTup(e, n, w) → efTup(e, n, w') → w ≐ w') ∧
    (∀ e n w m, efTup(e, n, w) → efLt(m, n) → ∃ w', efTup(e, m, w')) ∧
    (∀ a a' s n w, efSym(a, s) → efSym(a', s) → efArg(a, n, w) → ∃ w', efArg(a', n, w')) ∧
    (∀ e e' n w, efEx(e) → efEx(e') → efTup(e, n, w) → ∃ w', efTup(e', n, w')) ∧
    (∀ e n n' w, efEx(e) → efQuery(e) → efTup(e, n, w) → efTup(e, n', w) → n ≐ n') ∧
    (∀ e n w, efEx(e) → efQuery(e) → efTup(e, n, w) → ∃ a m, efFactOf(a, e) ∧ efArg(a, m, w)))

/-- The well-formed structures. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

/-- Evaluation of `Fin.cons` at `1`. -/
@[simp] theorem cons_one' {α : Type} {n : ℕ} (a : α) (v : Fin (n + 1) → α) :
    (Fin.cons a v : Fin (n + 2) → α) 1 = v 0 := rfl
/-- Evaluation of `Fin.cons` at `2`. -/
@[simp] theorem cons_two' {α : Type} {n : ℕ} (a : α) (v : Fin (n + 2) → α) :
    (Fin.cons a v : Fin (n + 3) → α) 2 = v 1 := rfl
/-- Evaluation of `Fin.cons` at `3`. -/
@[simp] theorem cons_three' {α : Type} {n : ℕ} (a : α) (v : Fin (n + 3) → α) :
    (Fin.cons a v : Fin (n + 4) → α) 3 = v 2 := rfl
/-- Evaluation of `Fin.cons` at `4`. -/
@[simp] theorem cons_four' {α : Type} {n : ℕ} (a : α) (v : Fin (n + 4) → α) :
    (Fin.cons a v : Fin (n + 5) → α) 4 = v 3 := rfl

/-- The sentence `wfSentence` expresses `WFProp`. -/
theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
    Formula.realize_equal, Formula.realize_rel₁, Formula.realize_rel₂, realize_rel₃,
    Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, Fin.forall_fin_zero_pi,
    Fin.exists_fin_zero_pi]
  simp [WFProp, WFCore, EFBad, EFLt, EFNum, EFEx, EFQuery, EFSym, EFFactOf, EFArg, EFTup]

/-- The well-formed structures are those satisfying `WFProp`. -/
theorem wellFormed_iff (A : Type) [L.Structure A] : wellFormed A ↔ WFProp A :=
  realize_wfSentence A


/-! ### Encodings of well-formed instances are well formed -/

section EncWF
variable {x : Instance}

/-- In a well-formed instance, all tuples have the length of the answer tuple. -/
theorem wf_tuple_len (hx : x.WellFormed) {D : DataExample} (hD : D ∈ exs x) :
    D.tuple.length = x.query.answer.length := by
  rcases List.mem_cons.1 hD with rfl | hD
  · rfl
  · exact (hx.2 D hD).2

/-- The `k`-th example is an example. -/
theorem exAt_mem {k : ℕ} (hk : k < (exs x).length) : exAt x k ∈ exs x := by
  rw [exAt_eq hk]
  exact List.getElem_mem hk

/-- The example of index `0` is the canonical example of the query. -/
theorem exAt_zero : exAt x 0 = ⟨x.query.body, x.query.answer⟩ := rfl

/-- The encoding of a well-formed instance satisfies `WFCore`. -/
theorem core_encoding (hx : x.WellFormed) : WFCore (encoding.Univ x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro a b h
    obtain ⟨i, j, ha, hb, -⟩ := (enc_lt a b).1 h
    exact ⟨(enc_num a).2 ⟨i, ha⟩, (enc_num b).2 ⟨j, hb⟩⟩
  · intro a h
    obtain ⟨i, j, ha, hb, hij⟩ := (enc_lt a a).1 h
    rw [ha] at hb
    injection hb with hb
    omega
  · intro a b c h1 h2
    obtain ⟨i, j, ha, hb, hij⟩ := (enc_lt a b).1 h1
    obtain ⟨j', l, hb', hc, hjl⟩ := (enc_lt b c).1 h2
    rw [hb] at hb'
    injection hb' with hb'
    exact (enc_lt a c).2 ⟨i, l, ha, hc, by omega⟩
  · intro a b ha hb
    obtain ⟨i, hi⟩ := (enc_num a).1 ha
    obtain ⟨j, hj⟩ := (enc_num b).1 hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl ((enc_lt a b).2 ⟨i, j, hi, hj, h⟩))
    · exact Or.inl (Subtype.ext (hi.trans hj.symm))
    · exact Or.inr (Or.inr ((enc_lt b a).2 ⟨j, i, hj, hi, h⟩))
  · refine ⟨dflt x, (enc_ex _).2 ⟨0, rfl⟩, (enc_query _).2 rfl, fun e _ he => ?_⟩
    exact Subtype.ext ((enc_query e).1 he)
  · intro a n h
    obtain ⟨k, f, -, hn⟩ := (enc_sym a n).1 h
    exact (enc_num n).2 ⟨_, hn⟩
  · intro a n n' h h'
    obtain ⟨k, f, ha, hn⟩ := (enc_sym a n).1 h
    obtain ⟨k', f', ha', hn'⟩ := (enc_sym a n').1 h'
    rw [ha] at ha'
    injection ha' with hk hf
    subst hf
    exact Subtype.ext (hn.trans hn'.symm)
  · intro a e h _
    obtain ⟨k, f, ha, -⟩ := (enc_factOf a e).1 h
    have hm := fact_mem_items.1 (ha ▸ a.2)
    exact ⟨mkU x (.num f.1) (num_mem_items.2 (sym_lt hx (exAt_mem hm.1) hm.2)),
      (enc_sym _ _).2 ⟨k, f, ha, rfl⟩⟩
  · intro a n w h
    obtain ⟨k, f, i, v, -, hn, -⟩ := (enc_arg a n w).1 h
    exact (enc_num n).2 ⟨i, hn⟩
  · intro a n w w' h h'
    obtain ⟨k, f, i, v, ha, hn, hw, hi⟩ := (enc_arg a n w).1 h
    obtain ⟨k', f', i', v', ha', hn', hw', hi'⟩ := (enc_arg a n w').1 h'
    rw [ha] at ha'
    rw [hn] at hn'
    injection ha' with hk hf
    injection hn' with hii
    subst hk hf hii
    rw [hi] at hi'
    injection hi' with hv
    subst hv
    exact Subtype.ext (hw.trans hw'.symm)
  · intro a n w m h hm
    obtain ⟨k, f, i, v, ha, hn, hw, hi⟩ := (enc_arg a n w).1 h
    obtain ⟨j, i', hm', hn', hji⟩ := (enc_lt m n).1 hm
    rw [hn] at hn'
    injection hn' with hn'
    subst hn'
    have hamem := fact_mem_items.1 (ha ▸ a.2)
    have hj : j < f.2.length := lt_trans hji (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨mkU x (.val k f.2[j]) (val_mem_items.2 ⟨hamem.1, mem_vals_of_fact hamem.2
      (List.getElem_mem hj)⟩), (enc_arg _ _ _).2 ⟨k, f, j, f.2[j], ha, hm', rfl, ?_⟩⟩
    exact List.getElem?_eq_getElem hj
  · intro e n w h
    obtain ⟨k, i, v, -, hn, -⟩ := (enc_tup e n w).1 h
    exact (enc_num n).2 ⟨i, hn⟩
  · intro e n w w' h h'
    obtain ⟨k, i, v, he, hn, hw, hi⟩ := (enc_tup e n w).1 h
    obtain ⟨k', i', v', he', hn', hw', hi'⟩ := (enc_tup e n w').1 h'
    rw [he] at he'
    rw [hn] at hn'
    injection he' with hk
    injection hn' with hii
    subst hk hii
    rw [hi] at hi'
    injection hi' with hv
    subst hv
    exact Subtype.ext (hw.trans hw'.symm)
  · intro e n w m h hm
    obtain ⟨k, i, v, he, hn, hw, hi⟩ := (enc_tup e n w).1 h
    obtain ⟨j, i', hm', hn', hji⟩ := (enc_lt m n).1 hm
    rw [hn] at hn'
    injection hn' with hn'
    subst hn'
    have hk := ex_mem_items.1 (he ▸ e.2)
    have hj : j < (exAt x k).tuple.length := lt_trans hji (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨mkU x (.val k (exAt x k).tuple[j]) (val_mem_items.2 ⟨hk, mem_vals_of_tuple
      (List.getElem_mem hj)⟩), (enc_tup _ _ _).2 ⟨k, j, _, he, hm', rfl, ?_⟩⟩
    exact List.getElem?_eq_getElem hj
  · intro a a' s n w hs hs' h
    obtain ⟨k, f, ha, hsn⟩ := (enc_sym a s).1 hs
    obtain ⟨k', f', ha', hsn'⟩ := (enc_sym a' s).1 hs'
    obtain ⟨k'', f'', i, v, ha'', hn, hw, hi⟩ := (enc_arg a n w).1 h
    rw [ha] at ha''
    injection ha'' with hk hf
    subst hk hf
    rw [hsn] at hsn'
    injection hsn' with hsym
    have hamem := fact_mem_items.1 (ha ▸ a.2)
    have hamem' := fact_mem_items.1 (ha' ▸ a'.2)
    have h1 := atomOver_iff.1 (wf_atomOver hx (exAt_mem hamem.1) hamem.2)
    have h2 := atomOver_iff.1 (wf_atomOver hx (exAt_mem hamem'.1) hamem'.2)
    rw [← hsym, h1] at h2
    injection h2 with hlen
    have hi' : i < f'.2.length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨mkU x (.val k' f'.2[i]) (val_mem_items.2 ⟨hamem'.1, mem_vals_of_fact hamem'.2
      (List.getElem_mem hi')⟩), (enc_arg _ _ _).2 ⟨k', f', i, _, ha', hn, rfl, ?_⟩⟩
    exact List.getElem?_eq_getElem hi'
  · intro e e' n w _ _ h
    obtain ⟨k, i, v, he, hn, hw, hi⟩ := (enc_tup e n w).1 h
    obtain ⟨k', he'⟩ := (enc_ex e').1 ‹_›
    have hk := ex_mem_items.1 (he ▸ e.2)
    have hk' := ex_mem_items.1 (he' ▸ e'.2)
    have hlen := (wf_tuple_len hx (exAt_mem hk)).trans (wf_tuple_len hx (exAt_mem hk')).symm
    have hi' : i < (exAt x k').tuple.length := hlen ▸ (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨mkU x (.val k' (exAt x k').tuple[i]) (val_mem_items.2 ⟨hk', mem_vals_of_tuple
      (List.getElem_mem hi')⟩), (enc_tup _ _ _).2 ⟨k', i, _, he', hn, rfl, ?_⟩⟩
    exact List.getElem?_eq_getElem hi'
  · intro e n n' w _ hq h h'
    obtain ⟨k, i, v, he, hn, hw, hi⟩ := (enc_tup e n w).1 h
    obtain ⟨k', i', v', he', hn', hw', hi'⟩ := (enc_tup e n' w).1 h'
    rw [(enc_query e).1 hq] at he he'
    injection he with hk
    injection he' with hk'
    subst hk hk'
    rw [hw] at hw'
    injection hw' with hk2 hv
    subst hv
    have hnd := hx.1.2.2
    rw [exAt_zero] at hi hi'
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 hi).1 hnd).1
      (hi.trans hi'.symm)
    exact Subtype.ext (hn.trans (this ▸ hn'.symm))
  · intro e n w _ hq h
    obtain ⟨k, i, v, he, hn, hw, hi⟩ := (enc_tup e n w).1 h
    rw [(enc_query e).1 hq] at he
    injection he with hk
    subst hk
    rw [exAt_zero] at hi
    obtain ⟨f, hf, hvf⟩ := hx.1.2.1 v (List.mem_of_getElem? hi)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hvf
    have hfm : f ∈ (exAt x 0).facts := hf
    have h0 : 0 < (exs x).length := by simp [exs]
    have hjl : j < f.2.length := (List.getElem?_eq_some_iff.1 hj).1
    refine ⟨mkU x (.fact 0 f) (fact_mem_items.2 ⟨h0, hfm⟩),
      mkU x (.num j) (num_mem_items.2 (lt_trans hjl (fact_len_lt (exAt_mem h0) hfm))),
      (enc_factOf _ _).2 ⟨0, f, rfl, (enc_query e).1 hq⟩, (enc_arg _ _ _).2
      ⟨0, f, j, v, rfl, rfl, hw, hj⟩⟩

variable (x) in
/-- Encoded instances are well formed. -/
theorem wf_encoding : WFProp (encoding.Univ x) := by
  by_cases hx : x.WellFormed
  · exact Or.inr (core_encoding hx)
  · exact Or.inl ⟨dflt x, (enc_bad _).2 hx⟩

end EncWF

/-- **The encoding is faithful**: a concrete instance is a yes-instance exactly when its
encoding is a well-formed yes-instance. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro x
  constructor
  · intro hy
    exact ⟨(wellFormed_iff _).2 (wf_encoding x), x, rep_encoding hy.1, hy⟩
  · rintro ⟨-, y, hr, hy⟩
    have hx : x.WellFormed := by
      by_contra h
      exact hr.2.1 (dflt x) ((enc_bad _).2 h)
    exact (isYes_iff_of_rep (rep_encoding hx) hr).2 hy


/-! ### Decoding -/

section Decoder
variable (S : FinPresentation L)

/-- The relations of a presented structure are decidable. -/
instance decRelMap {n : ℕ} (R : L.Relations n) (v : Fin n → Fin S.card) :
    Decidable (RelMap R v) :=
  decidable_of_iff _ (S.relMap_iff R v).symm

/-- The relation `EFNum` of a presented structure is decidable. -/
instance (a : Fin S.card) : Decidable (EFNum a) := decRelMap S _ _
/-- The relation `EFLt` of a presented structure is decidable. -/
instance (a b : Fin S.card) : Decidable (EFLt a b) := decRelMap S _ _
/-- The relation `EFBnd` of a presented structure is decidable. -/
instance (a : Fin S.card) : Decidable (EFBnd a) := decRelMap S _ _
/-- The relation `EFEx` of a presented structure is decidable. -/
instance (a : Fin S.card) : Decidable (EFEx a) := decRelMap S _ _
/-- The relation `EFQuery` of a presented structure is decidable. -/
instance (a : Fin S.card) : Decidable (EFQuery a) := decRelMap S _ _
/-- The relation `EFPos` of a presented structure is decidable. -/
instance (a : Fin S.card) : Decidable (EFPos a) := decRelMap S _ _
/-- The relation `EFFactOf` of a presented structure is decidable. -/
instance (a b : Fin S.card) : Decidable (EFFactOf a b) := decRelMap S _ _
/-- The relation `EFSym` of a presented structure is decidable. -/
instance (a b : Fin S.card) : Decidable (EFSym a b) := decRelMap S _ _
/-- The relation `EFArg` of a presented structure is decidable. -/
instance (a b c : Fin S.card) : Decidable (EFArg a b c) := decRelMap S _ _
/-- The relation `EFTup` of a presented structure is decidable. -/
instance (a b c : Fin S.card) : Decidable (EFTup a b c) := decRelMap S _ _
/-- The relation `EFBad` of a presented structure is decidable. -/
instance (a : Fin S.card) : Decidable (EFBad a) := decRelMap S _ _

/-- The well-formedness conditions are decidable on presented structures. -/
instance : Decidable (WFCore (Fin S.card)) := by
  unfold WFCore
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

/-- The rank of an element of a presented structure, computed. -/
def rkC (n : Fin S.card) : ℕ := (Finset.univ.filter fun b => EFLt b n).card

/-- The positions at which a relation `T n w`, read as a list, has an entry. -/
def posSet (T : Fin S.card → Fin S.card → Prop) [∀ n w, Decidable (T n w)] :
    Finset (Fin S.card) :=
  Finset.univ.filter fun n => ∃ w, T n w

/-- The entry at position `i` of a relation `T n w` read as a list: the index of the element `w`
with `T n w` for an `n` of rank `i`. -/
def seqAt (T : Fin S.card → Fin S.card → Prop) [∀ n w, Decidable (T n w)] (i : ℕ) : ℕ :=
  match (List.finRange S.card).find? (fun w => decide (∃ n, rkC S n = i ∧ T n w)) with
  | some w => w.val
  | none => 0

/-- A relation `T n w`, read as a list of element indices. -/
def seqOf (T : Fin S.card → Fin S.card → Prop) [∀ n w, Decidable (T n w)] : List ℕ :=
  List.ofFn fun i : Fin (posSet S T).card => seqAt S T i

/-- The relation symbol of a fact of a presented structure. -/
def symOf (a : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (fun n => decide (EFSym a n)) with
  | some n => rkC S n
  | none => 0

/-- The atom of a fact of a presented structure: its relation symbol and its arguments, values
being named by their indices. -/
def atomOf (a : Fin S.card) : Atom := (symOf S a, seqOf S (fun n w => EFArg a n w))

/-- The data example of an example of a presented structure: the atoms of its facts and its
tuple. -/
def dataOf (e : Fin S.card) : DataExample :=
  ⟨((List.finRange S.card).filter fun a => decide (EFFactOf a e)).map (atomOf S),
    seqOf S (fun n w => EFTup e n w)⟩

/-- The arity of the relation symbol `R` in a presented structure: the number of argument
positions of a fact with symbol `R` (`0` if there is none). -/
def arityOf (R : ℕ) : ℕ :=
  match (List.finRange S.card).find? (fun a => decide (∃ n, EFSym a n ∧ rkC S n = R)) with
  | some a => (posSet S (fun n w => EFArg a n w)).card
  | none => 0

/-- The number of index elements of a presented structure. -/
def numCount : ℕ := (Finset.univ.filter fun n : Fin S.card => EFNum n).card

/-- The schema of a presented structure: one relation symbol per index element. -/
def schemaOf : List ℕ := List.ofFn fun R : Fin (numCount S) => arityOf S R

/-- The query example of a presented structure. -/
def qElem? : Option (Fin S.card) :=
  (List.finRange S.card).find? fun e => decide (EFEx e ∧ EFQuery e)

/-- The positive examples of a presented structure. -/
def posL : List (Fin S.card) :=
  (List.finRange S.card).filter fun e => decide (EFEx e ∧ ¬ EFQuery e ∧ EFPos e)

/-- The negative examples of a presented structure. -/
def negL : List (Fin S.card) :=
  (List.finRange S.card).filter fun e => decide (EFEx e ∧ ¬ EFQuery e ∧ ¬ EFPos e)

/-- The instance read off a presented structure with query example `q`. -/
def build (q : Fin S.card) : Instance where
  schema := schemaOf S
  query := ⟨(dataOf S q).tuple, (dataOf S q).facts⟩
  pos := (posL S).map (dataOf S)
  neg := (negL S).map (dataOf S)
  bound := (Finset.univ.filter fun a : Fin S.card => EFBnd a).card

/-- An ill-formed instance (its answer variable occurs in no atom), the decoding of structures
marked `bad`. -/
def junk : Instance where
  schema := []
  query := ⟨[0], []⟩
  pos := []
  neg := []
  bound := 0

/-- The decoder: a structure marked `bad` decodes to `junk`, a structure satisfying `WFCore` to
the instance read off it, and any other structure to `none`. -/
def dec : Option Instance :=
  if ∃ a : Fin S.card, EFBad a then some junk
  else if WFCore (Fin S.card) then (qElem? S).map (build S) else none

end Decoder


section DecoderProofs
variable {S : FinPresentation L}

/-- The computed rank is the rank. -/
theorem rk_eq_rkC (n : Fin S.card) : rk n = rkC S n := by
  unfold rk rkC
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

variable (h : WFCore (Fin S.card))
include h

/-- Ranks increase along `lt`. -/
theorem rkC_lt_of_lt {n n' : Fin S.card} (hlt : EFLt n n') : rkC S n < rkC S n' := by
  obtain ⟨-, hirr, htr, -⟩ := h
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨n, ?_, ?_⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact htr _ _ _ hb hlt
  · simpa using hlt
  · simpa using hirr n

/-- Distinct index elements have distinct ranks. -/
theorem rkC_inj {n n' : Fin S.card} (hn : EFNum n) (hn' : EFNum n')
    (he : rkC S n = rkC S n') : n = n' := by
  rcases h.2.2.2.1 n n' hn hn' with heq | hlt | hlt
  · exact heq
  · exact absurd he (rkC_lt_of_lt h hlt).ne
  · exact absurd he (rkC_lt_of_lt h hlt).ne'

/-- In an initial segment of the index elements, ranks are less than its size. -/
theorem rkC_lt_card {P : Finset (Fin S.card)} (hP : ∀ n ∈ P, ∀ m, EFLt m n → m ∈ P)
    {n : Fin S.card} (hn : n ∈ P) : rkC S n < P.card := by
  have hsub : Finset.univ.filter (fun b => EFLt b n) ⊆ P.erase n := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine Finset.mem_erase.2 ⟨fun hbn => h.2.1 n (hbn ▸ hb), hP n hn b hb⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hn] at this
  have : 0 < P.card := Finset.card_pos.2 ⟨n, hn⟩
  unfold rkC
  omega

/-- An initial segment of the index elements has an element of each rank below its size. -/
theorem exists_rkC {P : Finset (Fin S.card)} (hP : ∀ n ∈ P, ∀ m, EFLt m n → m ∈ P)
    (hnum : ∀ n ∈ P, EFNum n) {i : ℕ} (hi : i < P.card) : ∃ n ∈ P, rkC S n = i := by
  have hsub : P.image (rkC S) ⊆ Finset.range P.card := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (rkC_lt_card h hP hn)
  have hcard : (Finset.range P.card).card ≤ (P.image (rkC S)).card := by
    rw [Finset.card_range, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact rkC_inj h (hnum a ha) (hnum b hb) hab
  have := Finset.eq_of_subset_of_card_le hsub hcard
  have hi' : i ∈ P.image (rkC S) := by rw [this]; exact Finset.mem_range.2 hi
  obtain ⟨n, hn, hni⟩ := Finset.mem_image.1 hi'
  exact ⟨n, hn, hni⟩

/-- The conditions under which a ternary relation, read at a fixed first argument, describes
a list. -/
def SeqOK (T : Fin S.card → Fin S.card → Prop) : Prop :=
  (∀ n w, T n w → EFNum n) ∧ (∀ n w w', T n w → T n w' → w = w') ∧
    (∀ n w m, T n w → EFLt m n → ∃ w', T m w')

omit h in
/-- At every fact, `arg` describes a list. -/
theorem seqOK_arg (h : WFCore (Fin S.card)) (a : Fin S.card) :
    SeqOK (fun n w => EFArg (A := Fin S.card) a n w) :=
  ⟨h.2.2.2.2.2.2.2.2.1 a, h.2.2.2.2.2.2.2.2.2.1 a, h.2.2.2.2.2.2.2.2.2.2.1 a⟩

omit h in
/-- At every example, `tup` describes a list. -/
theorem seqOK_tup (h : WFCore (Fin S.card)) (e : Fin S.card) :
    SeqOK (fun n w => EFTup (A := Fin S.card) e n w) :=
  ⟨h.2.2.2.2.2.2.2.2.2.2.2.1 e, h.2.2.2.2.2.2.2.2.2.2.2.2.1 e,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 e⟩

section Seq
variable {T : Fin S.card → Fin S.card → Prop} [∀ n w, Decidable (T n w)] (hT : SeqOK T)
include hT

omit h in
/-- The positions of a list form an initial segment. -/
theorem posSet_closed : ∀ n ∈ posSet S T, ∀ m, EFLt m n → m ∈ posSet S T := by
  intro n hn m hm
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
  obtain ⟨w, hw⟩ := hn
  exact hT.2.2 n w m hw hm

omit h in
/-- The positions of a list are index elements. -/
theorem posSet_num : ∀ n ∈ posSet S T, EFNum n := by
  intro n hn
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  obtain ⟨w, hw⟩ := hn
  exact hT.1 n w hw

/-- The entry of a list at the rank of a position is the index of its element there. -/
theorem seqAt_spec {n w : Fin S.card} (hnw : T n w) : seqAt S T (rkC S n) = w.val := by
  unfold seqAt
  cases hf : (List.finRange S.card).find? (fun w => decide (∃ n', rkC S n' = rkC S n ∧ T n' w))
    with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    exact hf w (List.mem_finRange w) (by simpa using ⟨n, rfl, hnw⟩)
  | some w' =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    obtain ⟨n', hn', hT'⟩ := this
    obtain rfl := rkC_inj h (hT.1 _ _ hT') (hT.1 _ _ hnw) hn'
    simp only
    rw [hT.2.1 _ _ _ hT' hnw]

/-- The entry of a list at the rank of a position. -/
theorem seq_get {n w : Fin S.card} (hnw : T n w) : (seqOf S T)[rkC S n]? = some w.val := by
  have hn : n ∈ posSet S T := by simpa [posSet] using ⟨w, hnw⟩
  have hlt := rkC_lt_card h (posSet_closed hT) hn
  unfold seqOf
  rw [List.getElem?_ofFn]
  simp only [hlt, dite_true, Option.some.injEq]
  exact seqAt_spec h hT hnw

/-- Every entry of a list comes from an element at a position of that rank. -/
theorem seq_some {i v : ℕ} (hv : (seqOf S T)[i]? = some v) :
    ∃ n w, rkC S n = i ∧ T n w ∧ w.val = v := by
  unfold seqOf at hv
  rw [List.getElem?_ofFn] at hv
  split_ifs at hv with hi
  obtain ⟨n, hn, rfl⟩ := exists_rkC h (posSet_closed hT) (posSet_num hT) hi
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hn
  obtain ⟨w, hw⟩ := hn
  simp only [Option.some.injEq] at hv
  exact ⟨n, w, rfl, hw, by rw [← hv, seqAt_spec h hT hw]⟩

/-- The entries of a list are element indices. -/
theorem seq_lt {v : ℕ} (hv : v ∈ seqOf S T) : v < S.card := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
  obtain ⟨n, w, -, -, rfl⟩ := seq_some h hT hi
  exact w.2

end Seq

/-- The decoded relation symbol of a fact is the rank of its symbol element. -/
theorem symOf_spec {a n : Fin S.card} (hs : EFSym a n) : symOf S a = rkC S n := by
  unfold symOf
  cases hf : (List.finRange S.card).find? (fun n => decide (EFSym a n)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    exact hf n (List.mem_finRange n) (by simpa using hs)
  | some n' =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp only
    rw [h.2.2.2.2.2.2.1 a n' n this hs]

/-- The value assignment of a decoded instance: a value is the index of an element. -/
def valD (q : Fin S.card) (v : ℕ) : Fin S.card := if hv : v < S.card then ⟨v, hv⟩ else q

omit h in
/-- Reading the index of an element gives back the element. -/
theorem valD_val (q w : Fin S.card) : valD q w.val = w := by
  simp [valD, w.2]

/-- A fact of an example represents its decoded atom. -/
theorem repFact_atomOf (q : Fin S.card) {a e : Fin S.card} (ha : EFFactOf a e) (he : EFEx e) :
    RepFact a (atomOf S a) (valD q) := by
  obtain ⟨n, hn⟩ := h.2.2.2.2.2.2.2.1 a e ha he
  refine ⟨⟨n, by rw [rk_eq_rkC, atomOf, symOf_spec h hn], hn⟩, fun n' hn' => ?_,
    fun i v hv => ?_, fun n' w hw => ?_⟩
  · rw [rk_eq_rkC, atomOf, symOf_spec h hn']
  · obtain ⟨n', w, rfl, hw, rfl⟩ := seq_some h (seqOK_arg h a) hv
    exact ⟨n', rk_eq_rkC n', by rw [valD_val]; exact hw⟩
  · refine ⟨w.val, ?_, (valD_val q w).symm⟩
    rw [rk_eq_rkC]
    exact seq_get h (seqOK_arg h a) hw

omit h in
/-- The decoded facts of an example. -/
theorem mem_dataOf_facts {e : Fin S.card} {f : Atom} :
    f ∈ (dataOf S e).facts ↔ ∃ a, EFFactOf a e ∧ atomOf S a = f := by
  simp [dataOf]

/-- The values of a decoded data example are element indices. -/
theorem vals_dataOf_lt {e : Fin S.card} {u : ℕ} (hu : u ∈ vals (dataOf S e)) : u < S.card := by
  rcases mem_vals.1 hu with ⟨f, hf, hv⟩ | hv
  · obtain ⟨a, -, rfl⟩ := mem_dataOf_facts.1 hf
    exact seq_lt h (seqOK_arg h a) hv
  · exact seq_lt h (seqOK_tup h e) hv

/-- An example represents its decoded data example. -/
theorem repEx_dataOf (q : Fin S.card) {e : Fin S.card} (he : EFEx e) :
    RepEx e (dataOf S e) (valD q) := by
  refine ⟨fun f hf => ?_, fun a ha => ⟨atomOf S a, mem_dataOf_facts.2 ⟨a, ha, rfl⟩,
    repFact_atomOf h q ha he⟩, ⟨fun i v hv => ?_, fun n w hw => ?_⟩, fun u hu u' hu' huu => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_dataOf_facts.1 hf
    exact ⟨a, ha, repFact_atomOf h q ha he⟩
  · obtain ⟨n, w, rfl, hw, rfl⟩ := seq_some h (seqOK_tup h e) hv
    exact ⟨n, rk_eq_rkC n, by rw [valD_val]; exact hw⟩
  · refine ⟨w.val, ?_, (valD_val q w).symm⟩
    rw [rk_eq_rkC]
    exact seq_get h (seqOK_tup h e) hw
  · have h1 := vals_dataOf_lt h (e := e) hu
    have h2 := vals_dataOf_lt h (e := e) hu'
    simp only [valD, h1, h2, dite_true, Fin.mk.injEq] at huu
    exact huu

end DecoderProofs


section Build
variable {S : FinPresentation L} (h : WFCore (Fin S.card))
include h

/-- The decoded atoms of facts of examples are over the decoded schema. -/
theorem atomOver_dec {a e : Fin S.card} (ha : EFFactOf a e) (he : EFEx e) :
    AtomOver (schemaOf S) (atomOf S a) := by
  obtain ⟨hltn, -, -, -, -, h7, -, h9, -, -, -, -, -, -, h16, -⟩ := id h
  obtain ⟨n, hn⟩ := h9 a e ha he
  have hnum : EFNum n := h7 a n hn
  rw [atomOver_iff]
  have hnumset : ∀ m ∈ Finset.univ.filter (fun m : Fin S.card => EFNum m), ∀ m', EFLt m' m →
      m' ∈ Finset.univ.filter (fun m : Fin S.card => EFNum m) := fun m _ m' hm' => by
    simpa using (hltn m' m hm').1
  have hlt : rkC S n < numCount S := rkC_lt_card h hnumset (by simpa using hnum)
  simp only [atomOf, symOf_spec h hn, schemaOf]
  rw [List.getElem?_ofFn]
  simp only [hlt, dite_true, Option.some.injEq]
  rw [seqOf, List.length_ofFn]
  unfold arityOf
  cases hf : (List.finRange S.card).find?
      (fun a => decide (∃ n', EFSym a n' ∧ rkC S n' = rkC S n)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    exact hf a (List.mem_finRange a) (by simpa using ⟨n, hn, rfl⟩)
  | some a' =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    obtain ⟨n', hn', hr⟩ := this
    obtain rfl := rkC_inj h (h7 a' n' hn') hnum hr
    simp only
    congr 1
    ext m
    simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw⟩ => h16 a' a n' m w hn' hn hw, fun ⟨w, hw⟩ => h16 a a' n' m w hn hn' hw⟩

/-- All examples have tuples at the same positions. -/
theorem posSet_tup_eq {e e' : Fin S.card} (he : EFEx e) (he' : EFEx e') :
    posSet S (fun n w => EFTup e n w) = posSet S (fun n w => EFTup e' n w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, -⟩ := id h
  ext m
  simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨w, hw⟩ => h17 e e' m w he he' hw, fun ⟨w, hw⟩ => h17 e' e m w he' he hw⟩

omit h in
/-- Membership in the decoded positive examples. -/
theorem mem_posL {e : Fin S.card} : e ∈ posL S ↔ EFEx e ∧ ¬ EFQuery e ∧ EFPos e := by
  simp [posL]

omit h in
/-- Membership in the decoded negative examples. -/
theorem mem_negL {e : Fin S.card} : e ∈ negL S ↔ EFEx e ∧ ¬ EFQuery e ∧ ¬ EFPos e := by
  simp [negL]

variable {q : Fin S.card} (hq : EFEx q ∧ EFQuery q)
include hq

/-- The decoded instance is well formed. -/
theorem wf_build : (build S q).WellFormed := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h18, h19⟩ := id h
  refine ⟨⟨fun f hf => ?_, fun v hv => ?_, ?_⟩, fun e he => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_dataOf_facts.1 hf
    exact atomOver_dec h ha hq.1
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
    obtain ⟨n, w, -, hw, rfl⟩ := seq_some h (seqOK_tup h q) hi
    obtain ⟨a, m, ha, harg⟩ := h19 q n w hq.1 hq.2 hw
    exact ⟨atomOf S a, mem_dataOf_facts.2 ⟨a, ha, rfl⟩,
      List.mem_of_getElem? (seq_get h (seqOK_arg h a) harg)⟩
  · refine List.nodup_iff_getElem?_ne_getElem?.2 fun i j hij hj heq => ?_
    change (seqOf S fun n w => EFTup q n w)[i]? = (seqOf S fun n w => EFTup q n w)[j]? at heq
    have hj' : (seqOf S fun n w => EFTup q n w)[j]? = some
        (seqOf S fun n w => EFTup q n w)[j] := List.getElem?_eq_getElem hj
    rw [hj'] at heq
    obtain ⟨n', w', rfl, hw', hv'⟩ := seq_some h (seqOK_tup h q) hj'
    obtain ⟨n, w, rfl, hw, hv⟩ := seq_some h (seqOK_tup h q) heq
    have hww : w = w' := Fin.ext (hv.trans hv'.symm)
    subst hww
    rw [h18 q n n' w hq.1 hq.2 hw hw'] at hij
    exact lt_irrefl _ hij
  · have hex : ∃ e', EFEx e' ∧ dataOf S e' = e := by
      rcases List.mem_append.1 he with he | he <;>
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        first
        | exact ⟨e', (mem_posL.1 he').1, rfl⟩
        | exact ⟨e', (mem_negL.1 he').1, rfl⟩
    obtain ⟨e', he', rfl⟩ := hex
    refine ⟨fun f hf => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := mem_dataOf_facts.1 hf
      exact atomOver_dec h ha he'
    · change (seqOf S fun n w => EFTup e' n w).length = (seqOf S fun n w => EFTup q n w).length
      rw [seqOf, seqOf, List.length_ofFn, List.length_ofFn, posSet_tup_eq h he' hq.1]

/-- A structure satisfying `WFCore`, with no `bad` element, represents the instance read off it. -/
theorem rep_build (hnb : ∀ a : Fin S.card, ¬ EFBad a) : Rep (Fin S.card) (build S q) := by
  have hex : exs (build S q) = (q :: (posL S ++ negL S)).map (dataOf S) := by
    simp [exs, build]
  have helEx : ∀ e ∈ q :: (posL S ++ negL S), EFEx e := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hq.1
    rcases List.mem_append.1 he with he | he
    · exact (mem_posL.1 he).1
    · exact (mem_negL.1 he).1
  refine ⟨wf_build h hq, hnb, ?_, fun k => (q :: (posL S ++ negL S)).getD k q,
    fun _ => valD q, fun e => ?_, fun k hk => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  · constructor
    · intro he
      have hmem : e ∈ q :: (posL S ++ negL S) := by
        by_cases hqe : EFQuery e
        · obtain ⟨e₀, -, -, huniq⟩ := h.2.2.2.2.1
          rw [huniq e he hqe, ← huniq q hq.1 hq.2]
          exact List.mem_cons_self
        · by_cases hpe : EFPos e
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_posL.2 ⟨he, hqe, hpe⟩))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_negL.2 ⟨he, hqe, hpe⟩))
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨k, by rw [hex, List.length_map]; exact hk, ?_⟩
      exact List.getD_eq_getElem _ _ hk
    · rintro ⟨k, hk, rfl⟩
      rw [hex, List.length_map] at hk
      dsimp only
      rw [List.getD_eq_getElem _ _ hk]
      exact helEx _ (List.getElem_mem hk)
  · have hk' : k < (q :: (posL S ++ negL S)).length := by rwa [hex, List.length_map] at hk
    dsimp only
    rw [List.getD_eq_getElem _ _ hk']
    have hD : (exs (build S q))[k] = dataOf S (q :: (posL S ++ negL S))[k] := by
      simp only [hex, List.getElem_map]
    rw [hD]
    refine ⟨?_, fun hk0 => ?_, repEx_dataOf h q (helEx _ (List.getElem_mem hk'))⟩
    · cases k with
      | zero => exact iff_of_true hq.2 rfl
      | succ j =>
        simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, iff_false]
        have hm := List.getElem_mem (l := posL S ++ negL S) (n := j) (by simp at hk'; simp; omega)
        rcases List.mem_append.1 hm with hm | hm
        · exact (mem_posL.1 hm).2.1
        · exact (mem_negL.1 hm).2.1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simp only [List.getElem_cons_succ]
      have hpl : (build S q).pos.length = (posL S).length := by simp [build]
      rw [hpl]
      by_cases hj : j < (posL S).length
      · rw [List.getElem_append_left hj]
        exact iff_of_true (mem_posL.1 (List.getElem_mem hj)).2.2 (by omega)
      · have hj' : j - (posL S).length < (negL S).length := by simp at hk'; omega
        rw [List.getElem_append_right (by omega)]
        exact iff_of_false (mem_negL.1 (List.getElem_mem hj')).2.2 (by omega)

end Build

/-- `junk` is a no-instance. -/
theorem junk_not_isYes : ¬ IsYes junk := by
  rintro ⟨⟨⟨-, hsafe, -⟩, -⟩, -⟩
  obtain ⟨f, hf, -⟩ := hsafe 0 List.mem_cons_self
  simp [junk] at hf

/-- Decoded instances are decided as the structure they come from. -/
theorem dec_sound (S : FinPresentation L) (y : Instance) (hy : y ∈ dec S) :
    IsYes y ↔ problem (Fin S.card) := by
  unfold dec at hy
  split_ifs at hy with hbad hwf
  · obtain rfl := Option.mem_some_iff.1 hy
    obtain ⟨a, ha⟩ := hbad
    exact iff_of_false junk_not_isYes fun ⟨_, hx, _⟩ => hx.2.1 a ha
  · obtain ⟨q, hq, rfl⟩ := Option.mem_map.1 hy
    have hq' : EFEx q ∧ EFQuery q := by simpa using List.find?_some hq
    have hr := rep_build hwf hq' (fun a ha => hbad ⟨a, ha⟩)
    exact ⟨fun hy => ⟨_, hr, hy⟩, fun ⟨x, hx, hyx⟩ => (isYes_iff_of_rep hx hr).1 hyx⟩
  · simp at hy

/-- Well-formed structures decode. -/
theorem dec_total (S : FinPresentation L) (_hpos : 0 < S.card)
    (hW : wellFormed (Fin S.card)) : (dec S).isSome := by
  unfold dec
  split_ifs with hbad hwf
  · rfl
  swap
  · rcases (wellFormed_iff _).1 hW with hb | hwf'
    · exact absurd hb hbad
    · exact absurd hwf' hwf
  rw [Option.isSome_map]
  obtain ⟨e, he, hq, -⟩ := hwf.2.2.2.2.1
  unfold qElem?
  cases hf : (List.finRange S.card).find? (fun e => decide (EFEx e ∧ EFQuery e)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using ⟨he, hq⟩) (hf e (List.mem_finRange e))
  | some _ => rfl

/-- **The decoding** of well-formed structures into concrete instances. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := dec
  sound := dec_sound
  total := dec_total

end Spec

/-- **Theorem 5.15(1)**: edit-dist-bounded-fitting-existence, with the distance bound in unary,
is `Σᵖ₂`-complete. -/
def MainStatement : Prop := DescriptiveComplexity.ComplexityClass.Complete (DescriptiveComplexity.SigmaP 2) (Spec.wellFormed ⊓ Spec.problem)
