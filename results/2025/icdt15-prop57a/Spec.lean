import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Vocabulary
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Hierarchy
import DescriptiveComplexity.Difference

/-!
# The edit-distance bound problem on finite structures

Statement of Proposition 5.7 (first sentence) of ten Cate, Kolaitis and Lutz, *Query
Repairs*: testing `edit-dist(q₁, q₂) ≤ n` is DP-hard and in `Σ₂ᵖ`.

An instance `(q₁, q₂, n)` of `Problem` is encoded as a finite structure of the vocabulary
`Language.editDist`:

* *positions* (`pos`), linearly ordered by `lt`, index the answer variables of the two
  queries and the arguments of the atoms;
* the variables of `q₁` and those of `q₂` are elements of their own, as are the relation
  symbols; only their identity is recorded, not their names;
* `ans1 p x` (`ans2 p x`): the answer variable of `q₁` (`q₂`) at position `p` is `x`;
* `atom1 a` (`atom2 a`): `a` is an atom of the body of `q₁` (`q₂`);
* `sym a r`: the relation symbol of the atom `a` is `r`;
* `arg a p x`: the argument of the atom `a` at position `p` is `x`;
* `bnd`: a marked set whose size is the bound, capped at the number of atoms.

See `Spec.NOTES.md` for the choices made in the encoding.
-/

namespace FirstOrder.Language

/-- The relational vocabulary of edit-distance instances `(q₁, q₂, n)`. -/
fo_language editDist with ed where
  /-- `pos p`: `p` is a position. -/
  pos : 1
  /-- `lt p p'`: position `p` comes strictly before position `p'`. -/
  lt : 2
  /-- `ans1 p x`: the answer variable of `q₁` at position `p` is `x`. -/
  ans1 : 2
  /-- `ans2 p x`: the answer variable of `q₂` at position `p` is `x`. -/
  ans2 : 2
  /-- `atom1 a`: `a` is an atom of the body of `q₁`. -/
  atom1 : 1
  /-- `atom2 a`: `a` is an atom of the body of `q₂`. -/
  atom2 : 1
  /-- `sym a r`: the relation symbol of the atom `a` is `r`. -/
  sym : 2
  /-- `arg a p x`: the argument of the atom `a` at position `p` is the variable `x`. -/
  arg : 3
  /-- `bnd b`: `b` is one of the units of the (capped) bound `n`. -/
  bnd : 1

end FirstOrder.Language

open Problem FirstOrder Language Structure DescriptiveComplexity

namespace Spec

/-- The vocabulary of the encoded instances. -/
abbrev L : FirstOrder.Language.{0, 0} := FirstOrder.Language.editDist

/-! ## Concrete instances: renaming and capping -/

section Concrete

/-- Renaming of a fact: its relation symbol by `σ`, its arguments by `π`. -/
def renameFact (π σ : Equiv.Perm ℕ) (f : Fact) : Fact := (σ f.1, f.2.map π)

/-- Renaming of a CQ: variables by `π`, relation symbols by `σ`. -/
def renameCQ (π σ : Equiv.Perm ℕ) (q : CQ) : CQ :=
  ⟨q.answerVars.map π, q.body.map (renameFact π σ)⟩

/-- Renaming of an instance: the variables of `q₁` by `π₁`, those of `q₂` by `π₂`, the
relation symbols of both by `σ`. -/
def renameInst (π₁ π₂ σ : Equiv.Perm ℕ) (x : Instance) : Instance :=
  ⟨renameCQ π₁ σ x.q1, renameCQ π₂ σ x.q2, x.bound⟩

theorem renameFact_injective (π σ : Equiv.Perm ℕ) : Function.Injective (renameFact π σ) := by
  rintro ⟨r, l⟩ ⟨r', l'⟩ h
  simp only [renameFact, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (σ.injective h1) ((List.map_injective_iff.mpr π.injective) h2)

theorem renameFact_symm (π σ : Equiv.Perm ℕ) (f : Fact) :
    renameFact π.symm σ.symm (renameFact π σ f) = f := by
  obtain ⟨r, l⟩ := f
  simp [renameFact, List.map_map, Function.comp_def]

theorem renameInst_symm (π₁ π₂ σ : Equiv.Perm ℕ) (x : Instance) :
    renameInst π₁.symm π₂.symm σ.symm (renameInst π₁ π₂ σ x) = x := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, n⟩ := x
  simp [renameInst, renameCQ, List.map_map, Function.comp_def, renameFact_symm]

theorem image_renameFact_symm (π σ : Equiv.Perm ℕ) (I : DBInstance) :
    (I.image (renameFact π σ)).image (renameFact π.symm σ.symm) = I := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := I)]
  exact Finset.image_congr fun f _ => renameFact_symm π σ f

theorem canonInst_renameCQ (π σ : Equiv.Perm ℕ) (q : CQ) :
    canonInst (renameCQ π σ q) = (canonInst q).image (renameFact π σ) := by
  ext f
  simp [canonInst, renameCQ]

theorem adom_image (π σ : Equiv.Perm ℕ) (I : DBInstance) :
    adom (I.image (renameFact π σ)) = (adom I).image π := by
  ext v
  simp only [adom, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, renameFact]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hv⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
  · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, List.mem_map_of_mem hu⟩

theorem isHom_rename {π σ : Equiv.Perm ℕ} {h : ℕ → ℕ} {I J : DBInstance} {a b : List ℕ}
    (H : IsHom h I a J b) :
    IsHom (π ∘ h ∘ π.symm) (I.image (renameFact π σ)) (a.map π)
      (J.image (renameFact π σ)) (b.map π) := by
  obtain ⟨H1, H2⟩ := H
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    refine Finset.mem_image.mpr ⟨(g.1, g.2.map h), H1 g hg, ?_⟩
    simp [renameFact, List.map_map, Function.comp_def]
  · rw [← H2]
    simp [List.map_map, Function.comp_def]

theorem isHom_rename_symm {π σ : Equiv.Perm ℕ} {h : ℕ → ℕ} {I J : DBInstance}
    {a b : List ℕ}
    (H : IsHom h (I.image (renameFact π σ)) (a.map π) (J.image (renameFact π σ)) (b.map π)) :
    IsHom (π.symm ∘ h ∘ π) I a J b := by
  have := isHom_rename (π := π.symm) (σ := σ.symm) H
  simpa [image_renameFact_symm, List.map_map, Function.comp_def] using this

theorem homTo_rename {π σ : Equiv.Perm ℕ} {I J : DBInstance} {a b : List ℕ}
    (H : HomTo I a J b) :
    HomTo (I.image (renameFact π σ)) (a.map π) (J.image (renameFact π σ)) (b.map π) :=
  let ⟨_, hh⟩ := H
  ⟨_, isHom_rename hh⟩

theorem isCoreOf_rename {π σ : Equiv.Perm ℕ} {C I : DBInstance} {a : List ℕ}
    (H : IsCoreOf C I a) :
    IsCoreOf (C.image (renameFact π σ)) (I.image (renameFact π σ)) (a.map π) := by
  obtain ⟨hsub, hcore, h1, h2⟩ := H
  refine ⟨Finset.image_subset_image hsub, ?_, homTo_rename h1, homTo_rename h2⟩
  intro h hh v hv
  have hh' := isHom_rename_symm hh
  rw [adom_image] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨u, hu, huw⟩ := hcore _ hh' w hw
  refine ⟨π u, Finset.mem_image_of_mem _ hu, ?_⟩
  simp only [Function.comp_apply] at huw
  rw [← huw, Equiv.apply_symm_apply]

theorem editDistLe_rename {π₁ π₂ σ : Equiv.Perm ℕ} {q₁ q₂ : CQ} {n : ℕ}
    (H : EditDistLe q₁ q₂ n) :
    EditDistLe (renameCQ π₁ σ q₁) (renameCQ π₂ σ q₂) n := by
  obtain ⟨C₁, C₂, ρ, hc1, hc2, hρ, hcard⟩ := H
  refine ⟨C₁.image (renameFact π₁ σ), C₂.image (renameFact π₂ σ),
    π₂.symm.trans (ρ.trans π₁), ?_, ?_, ?_, ?_⟩
  · rw [canonInst_renameCQ]; exact isCoreOf_rename hc1
  · rw [canonInst_renameCQ]; exact isCoreOf_rename hc2
  · simp only [renameCQ, List.map_map]
    rw [← hρ]
    simp [List.map_map, Function.comp_def]
  · have hmap : mapInst (π₂.symm.trans (ρ.trans π₁)) (C₂.image (renameFact π₂ σ)) =
        (mapInst ρ C₂).image (renameFact π₁ σ) := by
      simp only [mapInst, Finset.image_image]
      refine Finset.image_congr fun f _ => ?_
      simp [renameFact, List.map_map, Function.comp_def]
    rw [hmap, ← Finset.image_symmDiff _ _ (renameFact_injective π₁ σ),
      Finset.card_image_of_injective _ (renameFact_injective π₁ σ)]
    exact hcard

theorem wellFormedCQ_rename {π σ : Equiv.Perm ℕ} {q : CQ} (H : WellFormedCQ q) :
    WellFormedCQ (renameCQ π σ q) := by
  obtain ⟨hsafe, hnd⟩ := H
  refine ⟨?_, hnd.map π.injective⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨f, hf, hyf⟩ := hsafe y hy
  exact ⟨renameFact π σ f, List.mem_map_of_mem hf, List.mem_map_of_mem hyf⟩

theorem mem_body_rename {π₁ π₂ σ : Equiv.Perm ℕ} {q₁ q₂ : CQ} {f : Fact}
    (hf : f ∈ (renameCQ π₁ σ q₁).body ++ (renameCQ π₂ σ q₂).body) :
    ∃ g ∈ q₁.body ++ q₂.body, f.1 = σ g.1 ∧ f.2.length = g.2.length := by
  simp only [renameCQ, List.mem_append, List.mem_map] at hf
  rcases hf with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · exact ⟨g, List.mem_append_left _ hg, rfl, by simp [renameFact]⟩
  · exact ⟨g, List.mem_append_right _ hg, rfl, by simp [renameFact]⟩

theorem isYes_rename_of {π₁ π₂ σ : Equiv.Perm ℕ} {x : Instance} (H : IsYes x) :
    IsYes (renameInst π₁ π₂ σ x) := by
  obtain ⟨⟨hw1, hw2, hsch, hlen⟩, hed⟩ := H
  refine ⟨⟨wellFormedCQ_rename hw1, wellFormedCQ_rename hw2, ?_, ?_⟩, editDistLe_rename hed⟩
  · intro f hf g hg hfg
    obtain ⟨f', hf', hf1, hf2⟩ := mem_body_rename hf
    obtain ⟨g', hg', hg1, hg2⟩ := mem_body_rename hg
    rw [hf2, hg2]
    exact hsch f' hf' g' hg' (σ.injective (hf1.symm.trans (hfg.trans hg1)))
  · simpa [renameInst, renameCQ] using hlen

/-- `IsYes` is invariant under renaming the variables of each query and the relation
symbols. -/
theorem isYes_rename (π₁ π₂ σ : Equiv.Perm ℕ) (x : Instance) :
    IsYes (renameInst π₁ π₂ σ x) ↔ IsYes x := by
  refine ⟨fun h => ?_, isYes_rename_of⟩
  have := isYes_rename_of (π₁ := π₁.symm) (π₂ := π₂.symm) (σ := σ.symm) h
  rwa [renameInst_symm] at this

/-- `IsYes` depends on the bodies of the queries only through their sets of atoms. -/
theorem isYes_congr {x y : Instance} (ha1 : x.q1.answerVars = y.q1.answerVars)
    (ha2 : x.q2.answerVars = y.q2.answerVars) (hb1 : ∀ f, f ∈ x.q1.body ↔ f ∈ y.q1.body)
    (hb2 : ∀ f, f ∈ x.q2.body ↔ f ∈ y.q2.body) (hn : x.bound = y.bound) :
    IsYes x ↔ IsYes y := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, n⟩ := x
  obtain ⟨⟨a1', b1'⟩, ⟨a2', b2'⟩, n'⟩ := y
  simp only at ha1 ha2 hb1 hb2 hn
  subst ha1 ha2 hn
  have hc1 : b1.toFinset = b1'.toFinset := Finset.ext fun f => by simp [hb1]
  have hc2 : b2.toFinset = b2'.toFinset := Finset.ext fun f => by simp [hb2]
  simp only [IsYes, WellFormed, WellFormedCQ, Safe, CommonSchema, EditDistLe, canonInst,
    List.mem_append, hb1, hb2, hc1, hc2]

/-- The bound `B = |body(q₁)| + |body(q₂)|` above which the answer does not change. -/
def boundCap (x : Instance) : ℕ := x.q1.body.length + x.q2.body.length

/-- The instance with its bound capped at `boundCap`. -/
def capInst (x : Instance) : Instance := ⟨x.q1, x.q2, min x.bound (boundCap x)⟩

theorem card_symmDiff_le_boundCap {q₁ q₂ : CQ} {C₁ C₂ : DBInstance} {ρ : Equiv.Perm ℕ}
    (h1 : C₁ ⊆ canonInst q₁) (h2 : C₂ ⊆ canonInst q₂) :
    (symmDiff C₁ (mapInst ρ C₂)).card ≤ q₁.body.length + q₂.body.length := by
  calc (symmDiff C₁ (mapInst ρ C₂)).card ≤ (C₁ ∪ mapInst ρ C₂).card :=
        Finset.card_le_card (by
          rw [symmDiff_def]
          exact Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset)
    _ ≤ C₁.card + (mapInst ρ C₂).card := Finset.card_union_le _ _
    _ ≤ C₁.card + C₂.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ q₁.body.length + q₂.body.length :=
        Nat.add_le_add ((Finset.card_le_card h1).trans (List.toFinset_card_le _))
          ((Finset.card_le_card h2).trans (List.toFinset_card_le _))

theorem isYes_capInst (x : Instance) : IsYes (capInst x) ↔ IsYes x := by
  refine and_congr Iff.rfl ⟨fun ⟨C₁, C₂, ρ, h1, h2, h3, h4⟩ =>
    ⟨C₁, C₂, ρ, h1, h2, h3, h4.trans (min_le_left _ _)⟩, fun ⟨C₁, C₂, ρ, h1, h2, h3, h4⟩ =>
    ⟨C₁, C₂, ρ, h1, h2, h3, le_min h4 (card_symmDiff_le_boundCap h1.1 h2.1)⟩⟩

end Concrete

/-! ## Reading a concrete instance off a structure -/

fo_predicates Language.editDist ed

section Reading

variable {A : Type} [L.Structure A]

/-- The index of a position `p`: the number of positions strictly before it. -/
noncomputable def posIdx (p : A) : ℕ := Nat.card {q : A // EDPos q ∧ EDLt q p}

/-- The list `l` is read off the relation `R` (from positions to elements) through the
naming `ν`: the `k`-th entry of `l` is `m` iff `R` relates the position of index `k` to
an element named `m`. -/
def ListRead (R : A → A → Prop) (ν : A → ℕ) (l : List ℕ) : Prop :=
  ∀ k m, l[k]? = some m ↔ ∃ p x, EDPos p ∧ posIdx p = k ∧ R p x ∧ ν x = m

/-- The fact `f` is read off the atom `a`, through the naming `ν` of variables and the
naming `τ` of relation symbols. -/
def FactRead (ν τ : A → ℕ) (a : A) (f : Fact) : Prop :=
  (∃ s, EDSym a s ∧ τ s = f.1) ∧ ListRead (EDArg a) ν f.2

/-- The CQ `q` is read off the answer relation `Ans` and the atoms marked by `Atom`: its
answer variables are read off `Ans`, and its atoms are the facts read off the atoms. -/
def CQRead (Ans : A → A → Prop) (Atom : A → Prop) (ν τ : A → ℕ) (q : CQ) : Prop :=
  ListRead Ans ν q.answerVars ∧ ∀ f, f ∈ q.body ↔ ∃ a, Atom a ∧ FactRead ν τ a f

/-- The instance `x` is read off the structure `A`: for some injective namings of the
elements (`ν₁` for the variables of `q₁`, `ν₂` for those of `q₂`, `τ` for the relation
symbols), both queries are read off the structure, and the bound is the number of marked
`bnd` elements. -/
def Reads (A : Type) [L.Structure A] (x : Instance) : Prop :=
  ∃ ν₁ ν₂ τ : A → ℕ, Function.Injective ν₁ ∧ Function.Injective ν₂ ∧ Function.Injective τ ∧
    CQRead EDAns1 EDAtom1 ν₁ τ x.q1 ∧ CQRead EDAns2 EDAtom2 ν₂ τ x.q2 ∧
    x.bound = Nat.card {b : A // EDBnd b}

theorem listRead_map {R : A → A → Prop} {ν ν' : A → ℕ} {l : List ℕ} (π : Equiv.Perm ℕ)
    (h : ListRead R ν l) (hν : ∀ x, π (ν x) = ν' x) : ListRead R ν' (l.map π) := by
  intro k m
  rw [List.getElem?_map]
  constructor
  · intro hm
    obtain ⟨m0, hm0, rfl⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨p, x, hp, hk, hR, rfl⟩ := (h k m0).mp hm0
    exact ⟨p, x, hp, hk, hR, (hν x).symm⟩
  · rintro ⟨p, x, hp, hk, hR, rfl⟩
    rw [(h k (ν x)).mpr ⟨p, x, hp, hk, hR, rfl⟩]
    simp [hν]

theorem listRead_unique {R : A → A → Prop} {ν : A → ℕ} {l l' : List ℕ}
    (h : ListRead R ν l) (h' : ListRead R ν l') : l = l' :=
  List.ext_getElem? fun k => Option.ext fun m => (h k m).trans (h' k m).symm

theorem factRead_map {ν ν' τ τ' : A → ℕ} {a : A} {f : Fact} (π σ : Equiv.Perm ℕ)
    (h : FactRead ν τ a f) (hν : ∀ x, π (ν x) = ν' x) (hτ : ∀ s, σ (τ s) = τ' s) :
    FactRead ν' τ' a (renameFact π σ f) := by
  obtain ⟨⟨s, hs, hsf⟩, hl⟩ := h
  exact ⟨⟨s, hs, by rw [← hτ, hsf]; rfl⟩, listRead_map π hl hν⟩

theorem body_map {Ans : A → A → Prop} {Atom : A → Prop} {ν ν' τ τ' : A → ℕ} {q q' : CQ}
    (π σ : Equiv.Perm ℕ) (h : CQRead Ans Atom ν τ q) (h' : CQRead Ans Atom ν' τ' q')
    (hν : ∀ x, π (ν x) = ν' x) (hτ : ∀ s, σ (τ s) = τ' s) :
    ∀ f, f ∈ q'.body ↔ f ∈ q.body.map (renameFact π σ) := by
  intro f
  rw [List.mem_map]
  constructor
  · intro hf
    obtain ⟨a, ha, hfa⟩ := (h'.2 f).mp hf
    have hν' : ∀ x, π.symm (ν' x) = ν x := fun x => by rw [← hν, Equiv.symm_apply_apply]
    have hτ' : ∀ s, σ.symm (τ' s) = τ s := fun s => by rw [← hτ, Equiv.symm_apply_apply]
    refine ⟨renameFact π.symm σ.symm f, (h.2 _).mpr ⟨a, ha, factRead_map _ _ hfa hν' hτ'⟩, ?_⟩
    simpa using renameFact_symm π.symm σ.symm f
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, ha, hga⟩ := (h.2 g).mp hg
    exact (h'.2 _).mpr ⟨a, ha, factRead_map π σ hga hν hτ⟩

/-- Two injective namings of a finite type differ by a permutation of `ℕ`. -/
theorem exists_perm_comp {B : Type} [Finite B] {f g : B → ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ π : Equiv.Perm ℕ, ∀ x, π (f x) = g x := by
  let e : Set.range f ↪ ℕ := ⟨fun y => g ((Equiv.ofInjective f hf).symm y), fun y y' hy =>
    (Equiv.ofInjective f hf).symm.injective (hg hy)⟩
  have hs : Cardinal.mk (Set.range f) < Cardinal.mk ℕ := by
    rw [Cardinal.mk_nat, Cardinal.lt_aleph0_iff_finite]
    exact Set.finite_range f
  obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt e hs ⟨Equiv.refl ℕ⟩
  refine ⟨π, fun x => ?_⟩
  rw [hπ ⟨f x, x, rfl⟩]
  exact congrArg g ((Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext rfl))

/-- Any two instances read off the same finite structure are equivalent. -/
theorem reads_isYes [Finite A] {x y : Instance} (hx : Reads A x) (hy : Reads A y) :
    IsYes x ↔ IsYes y := by
  obtain ⟨ν₁, ν₂, τ, h1, h2, h3, hq1, hq2, hn⟩ := hx
  obtain ⟨ν₁', ν₂', τ', h1', h2', h3', hq1', hq2', hn'⟩ := hy
  obtain ⟨π₁, hπ₁⟩ := exists_perm_comp h1 h1'
  obtain ⟨π₂, hπ₂⟩ := exists_perm_comp h2 h2'
  obtain ⟨σ, hσ⟩ := exists_perm_comp h3 h3'
  rw [← isYes_rename π₁ π₂ σ x]
  refine isYes_congr ?_ ?_ ?_ ?_ ?_
  · exact listRead_unique (listRead_map π₁ hq1.1 hπ₁) hq1'.1
  · exact listRead_unique (listRead_map π₂ hq2.1 hπ₂) hq2'.1
  · exact fun f => (body_map π₁ σ hq1 hq1' hπ₁ hσ f).symm
  · exact fun f => (body_map π₂ σ hq2 hq2' hπ₂ hσ f).symm
  · exact hn.trans hn'.symm

end Reading

section Transport

variable {A B : Type} [L.Structure A] [L.Structure B]

theorem relMap_equiv₃' (e : A ≃[L] B) (r : L.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

theorem posIdx_equiv (e : A ≃[L] B) (p : A) : posIdx (e p) = posIdx p := by
  unfold posIdx
  refine (Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun q => ?_)).symm
  exact and_congr (relMap_equiv₁ e edPos q) (relMap_equiv₂ e edLt q p)

theorem edPos_equiv (e : A ≃[L] B) (p : A) : EDPos (e p) ↔ EDPos p :=
  (relMap_equiv₁ e edPos p).symm

theorem exists_read_equiv (e : A ≃[L] B) {R : A → A → Prop} {R' : B → B → Prop}
    (hR : ∀ p x, R p x ↔ R' (e p) (e x)) (ν : B → ℕ) (k m : ℕ) :
    (∃ p x, EDPos p ∧ posIdx p = k ∧ R p x ∧ ν (e x) = m) ↔
      ∃ p x, EDPos p ∧ posIdx p = k ∧ R' p x ∧ ν x = m := by
  constructor
  · rintro ⟨p, x, hp, hk, hr, hm⟩
    exact ⟨e p, e x, (edPos_equiv e p).mpr hp, (posIdx_equiv e p).trans hk, (hR p x).mp hr, hm⟩
  · rintro ⟨p, x, hp, hk, hr, hm⟩
    obtain ⟨p, rfl⟩ := e.toEquiv.surjective p
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
    exact ⟨p, x, (edPos_equiv e p).mp hp, (posIdx_equiv e p).symm.trans hk, (hR p x).mpr hr, hm⟩

theorem listRead_equiv (e : A ≃[L] B) {R : A → A → Prop} {R' : B → B → Prop}
    (hR : ∀ p x, R p x ↔ R' (e p) (e x)) (ν : B → ℕ) {l : List ℕ} :
    ListRead R (ν ∘ e) l ↔ ListRead R' ν l :=
  forall_congr' fun k => forall_congr' fun m => iff_congr Iff.rfl (exists_read_equiv e hR ν k m)

theorem factRead_equiv (e : A ≃[L] B) (ν τ : B → ℕ) (a : A) (f : Fact) :
    FactRead (ν ∘ e) (τ ∘ e) a f ↔ FactRead ν τ (e a) f := by
  refine and_congr ⟨?_, ?_⟩ (listRead_equiv e (fun p x => relMap_equiv₃' e edArg a p x) ν)
  · rintro ⟨s, hs, hsf⟩
    exact ⟨e s, (relMap_equiv₂ e edSym a s).mp hs, hsf⟩
  · rintro ⟨s, hs, hsf⟩
    obtain ⟨s, rfl⟩ := e.toEquiv.surjective s
    exact ⟨s, (relMap_equiv₂ e edSym a s).mpr hs, hsf⟩

theorem cqRead_equiv (e : A ≃[L] B) {Ans : A → A → Prop} {Ans' : B → B → Prop}
    {Atom : A → Prop} {Atom' : B → Prop} (hAns : ∀ p x, Ans p x ↔ Ans' (e p) (e x))
    (hAtom : ∀ a, Atom a ↔ Atom' (e a)) (ν τ : B → ℕ) (q : CQ) :
    CQRead Ans Atom (ν ∘ e) (τ ∘ e) q ↔ CQRead Ans' Atom' ν τ q := by
  refine and_congr (listRead_equiv e hAns ν) (forall_congr' fun f => iff_congr Iff.rfl ?_)
  constructor
  · rintro ⟨a, ha, hf⟩
    exact ⟨e a, (hAtom a).mp ha, (factRead_equiv e ν τ a f).mp hf⟩
  · rintro ⟨a, ha, hf⟩
    obtain ⟨a, rfl⟩ := e.toEquiv.surjective a
    exact ⟨a, (hAtom a).mpr ha, (factRead_equiv e ν τ a f).mpr hf⟩

theorem reads_equiv (e : A ≃[L] B) {x : Instance} (h : Reads A x) : Reads B x := by
  obtain ⟨ν₁, ν₂, τ, h1, h2, h3, hq1, hq2, hn⟩ := h
  have hc : ∀ ν : A → ℕ, ν = (ν ∘ e.symm) ∘ e := fun ν => by
    funext a
    simp
  refine ⟨ν₁ ∘ e.symm, ν₂ ∘ e.symm, τ ∘ e.symm, h1.comp e.symm.injective,
    h2.comp e.symm.injective, h3.comp e.symm.injective, ?_, ?_, ?_⟩
  · rw [hc ν₁, hc τ] at hq1
    exact (cqRead_equiv e (relMap_equiv₂ e edAns1) (relMap_equiv₁ e edAtom1) _ _ _).mp hq1
  · rw [hc ν₂, hc τ] at hq2
    exact (cqRead_equiv e (relMap_equiv₂ e edAns2) (relMap_equiv₁ e edAtom2) _ _ _).mp hq2
  · rw [hn]
    exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun b => relMap_equiv₁ e edBnd b)

end Transport

/-- The edit-distance bound problem on finite structures: some instance `(q₁, q₂, n)` read
off the structure (`Reads`) is a yes-instance of `Problem.IsYes`. -/
def problem : DecisionProblem L where
  Holds A _ := ∃ x, Reads A x ∧ IsYes x
  iso_invariant e := ⟨fun ⟨x, h, hy⟩ => ⟨x, reads_equiv e h, hy⟩,
    fun ⟨x, h, hy⟩ => ⟨x, reads_equiv e.symm h, hy⟩⟩

/-! ## Well-formedness -/

/-- The well-formedness condition, as a Lean predicate (`wfSentence` is its first-order
counterpart, `realize_wfSentence`):
* `lt` is a strict linear order on the positions;
* `ans1`, `ans2` and every `arg a` are partial functions, defined on an initial segment of
  the positions;
* every atom has exactly one relation symbol. -/
def WFProp (A : Type) [L.Structure A] : Prop :=
  (∀ p : A, EDPos p → ¬EDLt p p) ∧
  (∀ p q r : A, EDPos p → EDPos q → EDPos r → EDLt p q → EDLt q r → EDLt p r) ∧
  (∀ p q : A, EDPos p → EDPos q → EDLt p q ∨ p = q ∨ EDLt q p) ∧
  (∀ p x y : A, EDAns1 p x → EDAns1 p y → x = y) ∧
  (∀ p x y : A, EDAns2 p x → EDAns2 p y → x = y) ∧
  (∀ a p x y : A, EDArg a p x → EDArg a p y → x = y) ∧
  (∀ p q x : A, EDPos p → EDPos q → EDLt q p → EDAns1 p x → ∃ y, EDAns1 q y) ∧
  (∀ p q x : A, EDPos p → EDPos q → EDLt q p → EDAns2 p x → ∃ y, EDAns2 q y) ∧
  (∀ a p q x : A, EDPos p → EDPos q → EDLt q p → EDArg a p x → ∃ y, EDArg a q y) ∧
  (∀ a : A, EDAtom1 a ∨ EDAtom2 a → ∃ s, EDSym a s) ∧
  (∀ a s t : A, EDSym a s → EDSym a t → s = t)

/-- The well-formedness sentence: `lt` is a strict linear order on the positions; `ans1`,
`ans2` and every `arg a` are partial functions from positions, defined on an initial
segment of the positions; every atom (of `q₁` or of `q₂`) has exactly one relation
symbol. -/
noncomputable def wfSentence : L.Sentence :=
  fo% (∀ p, edPos(p) → ¬ edLt(p, p)) ∧
    (∀ p, ∀ q, ∀ r, edPos(p) → edPos(q) → edPos(r) → edLt(p, q) → edLt(q, r) → edLt(p, r)) ∧
    (∀ p, ∀ q, edPos(p) → edPos(q) → edLt(p, q) ∨ p ≐ q ∨ edLt(q, p)) ∧
    (∀ p, ∀ x, ∀ y, edAns1(p, x) → edAns1(p, y) → x ≐ y) ∧
    (∀ p, ∀ x, ∀ y, edAns2(p, x) → edAns2(p, y) → x ≐ y) ∧
    (∀ a, ∀ p, ∀ x, ∀ y, edArg(a, p, x) → edArg(a, p, y) → x ≐ y) ∧
    (∀ p, ∀ q, ∀ x, edPos(p) → edPos(q) → edLt(q, p) → edAns1(p, x) → ∃ y, edAns1(q, y)) ∧
    (∀ p, ∀ q, ∀ x, edPos(p) → edPos(q) → edLt(q, p) → edAns2(p, x) → ∃ y, edAns2(q, y)) ∧
    (∀ a, ∀ p, ∀ q, ∀ x, edPos(p) → edPos(q) → edLt(q, p) → edArg(a, p, x) →
      ∃ y, edArg(a, q, y)) ∧
    (∀ a, edAtom1(a) ∨ edAtom2(a) → ∃ s, edSym(a, s)) ∧
    (∀ a, ∀ s, ∀ t, edSym(a, s) → edSym(a, t) → s ≐ t)

/-- The well-formed structures: those satisfying `wfSentence`. -/
noncomputable def wellFormed : DecisionProblem L := DecisionProblem.ofSentence wfSentence

theorem realize_rel₃ {A α : Type} [L.Structure A] (R : L.Relations 3) (x y z : α)
    (v : α → A) :
    (R.formula ![Term.var x, Term.var y, Term.var z]).Realize v ↔ RelMap R ![v x, v y, v z] := by
  simp only [Formula.realize_rel]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i <;> rfl

theorem realize_wfSentence (A : Type) [L.Structure A] : A ⊨ wfSentence ↔ WFProp A := by
  simp only [wfSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_not, Formula.realize_iAlls, Formula.realize_iExs, Formula.realize_imp,
    Formula.realize_equal, realize_rel₃, Formula.realize_rel₁, Formula.realize_rel₂]
  simp [WFProp, Fin.forall_fin_succ_pi, Fin.exists_fin_succ_pi, EDPos, EDLt, EDAns1, EDAns2,
    EDArg, EDAtom1, EDAtom2, EDSym]

theorem wellFormed_iff (A : Type) [L.Structure A] : wellFormed A ↔ WFProp A :=
  realize_wfSentence A

/-! ## The encoding -/

section Encoder

/-- The variables of a CQ: its answer variables and the arguments of its atoms. -/
def cqVars (q : CQ) : Finset ℕ := (q.answerVars ++ q.body.flatMap Prod.snd).toFinset

/-- The relation symbols of an instance: those of the atoms of `q₁` and of `q₂`. -/
def instSyms (x : Instance) : Finset ℕ := ((x.q1.body ++ x.q2.body).map Prod.fst).toFinset

/-- The universe of the encoding of `x`, a sum of seven sorts: the positions
`0, …, size x - 1`; the variables of `q₁`; the variables of `q₂`; the relation symbols; the
atoms of `q₁` and those of `q₂`, one per entry of the body list; the units of the bound
capped at `boundCap x`. -/
abbrev Univ (x : Instance) : Type :=
  Fin (size x) ⊕ cqVars x.q1 ⊕ cqVars x.q2 ⊕ instSyms x ⊕ Fin x.q1.body.length ⊕
    Fin x.q2.body.length ⊕ Fin (capInst x).bound

set_option synthInstance.maxSize 2000 in
/-- Equality of elements of the encoded universe is decidable. -/
instance (x : Instance) : DecidableEq (Univ x) := inferInstance

variable {x : Instance}

/-- The index of a position element. -/
def ePos : Univ x → Option ℕ
  | .inl k => some k.1
  | _ => none

/-- The name of a variable element of `q₁`. -/
def eVar1 : Univ x → Option ℕ
  | .inr (.inl v) => some v.1
  | _ => none

/-- The name of a variable element of `q₂`. -/
def eVar2 : Univ x → Option ℕ
  | .inr (.inr (.inl v)) => some v.1
  | _ => none

/-- The name of a relation-symbol element. -/
def eSym : Univ x → Option ℕ
  | .inr (.inr (.inr (.inl r))) => some r.1
  | _ => none

/-- The index, in the body list of `q₁`, of an atom element of `q₁`. -/
def eAtom1 : Univ x → Option ℕ
  | .inr (.inr (.inr (.inr (.inl j)))) => some j.1
  | _ => none

/-- The index, in the body list of `q₂`, of an atom element of `q₂`. -/
def eAtom2 : Univ x → Option ℕ
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) => some j.1
  | _ => none

/-- Whether an element is a unit of the bound. -/
def eBnd : Univ x → Bool
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => true
  | _ => false

/-- `ltB p q`: both are position indices, the first smaller. -/
def ltB : Option ℕ → Option ℕ → Bool
  | some a, some b => decide (a < b)
  | _, _ => false

/-- `ansB l k v`: the entry of index `k` of the list `l` is `v`. -/
def ansB (l : List ℕ) : Option ℕ → Option ℕ → Bool
  | some k, some v => decide (l[k]? = some v)
  | _, _ => false

/-- `symB body j r`: the atom of index `j` of `body` has relation symbol `r`. -/
def symB (body : List Fact) : Option ℕ → Option ℕ → Bool
  | some j, some r => decide ((body[j]?).map Prod.fst = some r)
  | _, _ => false

/-- `argB body j k v`: the argument of index `k` of the atom of index `j` of `body`
is `v`. -/
def argB (body : List Fact) : Option ℕ → Option ℕ → Option ℕ → Bool
  | some j, some k, some v => decide ((body[j]?).bind (fun f => f.2[k]?) = some v)
  | _, _, _ => false

/-- The encoder: the relations of the encoded structure of `x`, as computations. -/
def encRel (x : Instance) {n : ℕ} (R : L.Relations n) (t : Fin n → Univ x) : Bool :=
  match n, R with
  | _, .pos => (ePos (t 0)).isSome
  | _, .lt => ltB (ePos (t 0)) (ePos (t 1))
  | _, .ans1 => ansB x.q1.answerVars (ePos (t 0)) (eVar1 (t 1))
  | _, .ans2 => ansB x.q2.answerVars (ePos (t 0)) (eVar2 (t 1))
  | _, .atom1 => (eAtom1 (t 0)).isSome
  | _, .atom2 => (eAtom2 (t 0)).isSome
  | _, .sym => symB x.q1.body (eAtom1 (t 0)) (eSym (t 1)) ||
      symB x.q2.body (eAtom2 (t 0)) (eSym (t 1))
  | _, .arg => argB x.q1.body (eAtom1 (t 0)) (ePos (t 1)) (eVar1 (t 2)) ||
      argB x.q2.body (eAtom2 (t 0)) (ePos (t 1)) (eVar2 (t 2))
  | _, .bnd => eBnd (t 0)

/-- The encoded structure of `x`, on `Univ x`: its relations are those computed by
`encRel` (it is the structure `encoding.str x` of the encoding below). -/
instance encStr (x : Instance) : L.Structure (Univ x) where
  funMap f := isEmptyElim f
  RelMap R t := encRel x R t = true

/-! ### Size bounds -/

theorem length_le_sum_numSize (l : List ℕ) : l.length ≤ (l.map numSize).sum := by
  have h := List.length_le_sum_of_one_le (l.map numSize) (by
    intro i hi
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hi
    simp [numSize])
  simpa using h

theorem args_length_le_factSize (f : Fact) : f.2.length ≤ factSize f := by
  have := length_le_sum_numSize f.2
  unfold factSize
  omega

theorem flatMap_length_le (body : List Fact) :
    (body.flatMap Prod.snd).length ≤ (body.map factSize).sum := by
  induction body with
  | nil => simp
  | cons f body ih =>
    have := args_length_le_factSize f
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

theorem body_length_le (body : List Fact) : body.length ≤ (body.map factSize).sum := by
  induction body with
  | nil => simp
  | cons f body ih =>
    have : 1 ≤ factSize f := by unfold factSize; omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem card_cqVars_le (q : CQ) : (cqVars q).card ≤ cqSize q := by
  have h1 := List.toFinset_card_le (q.answerVars ++ q.body.flatMap Prod.snd)
  have h2 := length_le_sum_numSize q.answerVars
  have h3 := flatMap_length_le q.body
  simp only [List.length_append] at h1
  unfold cqVars cqSize
  omega

theorem body_length_le_cqSize (q : CQ) : q.body.length ≤ cqSize q := by
  have := body_length_le q.body
  unfold cqSize
  omega

theorem ans_length_le_cqSize (q : CQ) : q.answerVars.length ≤ cqSize q := by
  have := length_le_sum_numSize q.answerVars
  unfold cqSize
  omega

theorem args_length_le_cqSize (q : CQ) {f : Fact} (hf : f ∈ q.body) :
    f.2.length ≤ cqSize q := by
  have h1 := args_length_le_factSize f
  have h2 : factSize f ≤ (q.body.map factSize).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hf)
  unfold cqSize
  omega

theorem card_univ (x : Instance) :
    Nat.card (Univ x) = size x + (cqVars x.q1).card + (cqVars x.q2).card + (instSyms x).card +
      x.q1.body.length + x.q2.body.length + (capInst x).bound := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  omega

theorem card_univ_le (x : Instance) : Nat.card (Univ x) ≤ 7 * (size x + 1) := by
  rw [card_univ]
  have h1 := card_cqVars_le x.q1
  have h2 := card_cqVars_le x.q2
  have h3 : (instSyms x).card ≤ x.q1.body.length + x.q2.body.length := by
    have := List.toFinset_card_le ((x.q1.body ++ x.q2.body).map Prod.fst)
    simpa [instSyms] using this
  have h4 := body_length_le_cqSize x.q1
  have h5 := body_length_le_cqSize x.q2
  have h6 : (capInst x).bound ≤ x.q1.body.length + x.q2.body.length :=
    min_le_right _ _
  have h7 : cqSize x.q1 + cqSize x.q2 ≤ size x := by unfold size; omega
  omega

end Encoder

/-- The encoding of instances: universe `Univ x`, relations computed by `encRel`. -/
def encoding : Encoding L Instance where
  size := size
  Univ := Univ
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun x {_} R => encRel x R
  card_le := Encoding.linear_bound (c := 7) card_univ_le
  le_card := Encoding.linear_bound (c := 1) fun x => by
    rw [card_univ]
    omega

theorem encoding_size : encoding.size = Problem.size := rfl

/-! ### The encoded structures -/

section EncodedStructure

variable {x : Instance}

theorem ltB_eq_true {a b : Option ℕ} :
    ltB a b = true ↔ ∃ i j, a = some i ∧ b = some j ∧ i < j := by
  cases a <;> cases b <;> simp [ltB]

theorem ansB_eq_true {l : List ℕ} {a b : Option ℕ} :
    ansB l a b = true ↔ ∃ k v, a = some k ∧ b = some v ∧ l[k]? = some v := by
  cases a <;> cases b <;> simp [ansB]

theorem symB_eq_true {body : List Fact} {a b : Option ℕ} :
    symB body a b = true ↔ ∃ j r, a = some j ∧ b = some r ∧ (body[j]?).map Prod.fst = some r := by
  cases a <;> cases b <;> simp [symB]

theorem argB_eq_true {body : List Fact} {a b c : Option ℕ} :
    argB body a b c = true ↔ ∃ j k v, a = some j ∧ b = some k ∧ c = some v ∧
      (body[j]?).bind (fun f => f.2[k]?) = some v := by
  cases a <;> cases b <;> cases c <;> simp [argB]

theorem ePos_eq_some {p : Univ x} {k : ℕ} :
    ePos p = some k ↔ ∃ hk : k < size x, p = .inl ⟨k, hk⟩ := by
  rcases p with p | p | p | p | p | p | p <;> simp [ePos]
  constructor
  · rintro rfl; exact ⟨p.2, rfl⟩
  · rintro ⟨_, rfl⟩; rfl

theorem eVar1_eq_some {p : Univ x} {w : ℕ} :
    eVar1 p = some w ↔ ∃ hw : w ∈ cqVars x.q1, p = .inr (.inl ⟨w, hw⟩) := by
  rcases p with p | p | p | p | p | p | p <;> simp [eVar1]

theorem eVar2_eq_some {p : Univ x} {w : ℕ} :
    eVar2 p = some w ↔ ∃ hw : w ∈ cqVars x.q2, p = .inr (.inr (.inl ⟨w, hw⟩)) := by
  rcases p with p | p | p | p | p | p | p <;> simp [eVar2]

theorem eSym_eq_some {p : Univ x} {w : ℕ} :
    eSym p = some w ↔ ∃ hw : w ∈ instSyms x, p = .inr (.inr (.inr (.inl ⟨w, hw⟩))) := by
  rcases p with p | p | p | p | p | p | p <;> simp [eSym]

theorem eAtom1_eq_some {p : Univ x} {j : ℕ} :
    eAtom1 p = some j ↔ ∃ hj : j < x.q1.body.length, p = .inr (.inr (.inr (.inr (.inl ⟨j, hj⟩)))) := by
  rcases p with p | p | p | p | p | p | p <;> simp [eAtom1]
  constructor
  · rintro rfl; exact ⟨p.2, rfl⟩
  · rintro ⟨_, rfl⟩; rfl

theorem eAtom2_eq_some {p : Univ x} {j : ℕ} :
    eAtom2 p = some j ↔
      ∃ hj : j < x.q2.body.length, p = .inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj⟩))))) := by
  rcases p with p | p | p | p | p | p | p <;> simp [eAtom2]
  constructor
  · rintro rfl; exact ⟨p.2, rfl⟩
  · rintro ⟨_, rfl⟩; rfl

theorem eBnd_eq_true {p : Univ x} :
    eBnd p = true ↔ ∃ j, p = .inr (.inr (.inr (.inr (.inr (.inr j))))) := by
  rcases p with p | p | p | p | p | p | p <;> simp [eBnd]

theorem eAtom2_of_eAtom1 {p : Univ x} {j : ℕ} (h : eAtom1 p = some j) : eAtom2 p = none := by
  obtain ⟨_, rfl⟩ := eAtom1_eq_some.mp h
  rfl

theorem eAtom1_of_eAtom2 {p : Univ x} {j : ℕ} (h : eAtom2 p = some j) : eAtom1 p = none := by
  obtain ⟨_, rfl⟩ := eAtom2_eq_some.mp h
  rfl

theorem ePos_inj {p q : Univ x} {k : ℕ} (hp : ePos p = some k) (hq : ePos q = some k) :
    p = q := by
  obtain ⟨_, rfl⟩ := ePos_eq_some.mp hp
  obtain ⟨_, rfl⟩ := ePos_eq_some.mp hq
  rfl

theorem eVar1_inj {p q : Univ x} {k : ℕ} (hp : eVar1 p = some k) (hq : eVar1 q = some k) :
    p = q := by
  obtain ⟨_, rfl⟩ := eVar1_eq_some.mp hp
  obtain ⟨_, rfl⟩ := eVar1_eq_some.mp hq
  rfl

theorem eVar2_inj {p q : Univ x} {k : ℕ} (hp : eVar2 p = some k) (hq : eVar2 q = some k) :
    p = q := by
  obtain ⟨_, rfl⟩ := eVar2_eq_some.mp hp
  obtain ⟨_, rfl⟩ := eVar2_eq_some.mp hq
  rfl

theorem eSym_inj {p q : Univ x} {k : ℕ} (hp : eSym p = some k) (hq : eSym q = some k) :
    p = q := by
  obtain ⟨_, rfl⟩ := eSym_eq_some.mp hp
  obtain ⟨_, rfl⟩ := eSym_eq_some.mp hq
  rfl

/-! Reading the relations of the encoded structure. -/

theorem enc_pos (p : Univ x) : EDPos p ↔ ∃ k, ePos (x := x) p = some k := by
  show encRel x edPos ![p] = true ↔ _
  simp [encRel, Option.isSome_iff_exists]

theorem enc_lt (p q : Univ x) :
    EDLt p q ↔ ∃ a b, ePos (x := x) p = some a ∧ ePos (x := x) q = some b ∧ a < b := by
  show encRel x edLt ![p, q] = true ↔ _
  exact ltB_eq_true

theorem enc_ans1 (p v : Univ x) :
    EDAns1 p v ↔ ∃ k w, ePos (x := x) p = some k ∧ eVar1 (x := x) v = some w ∧
      x.q1.answerVars[k]? = some w := by
  show encRel x edAns1 ![p, v] = true ↔ _
  exact ansB_eq_true

theorem enc_ans2 (p v : Univ x) :
    EDAns2 p v ↔ ∃ k w, ePos (x := x) p = some k ∧ eVar2 (x := x) v = some w ∧
      x.q2.answerVars[k]? = some w := by
  show encRel x edAns2 ![p, v] = true ↔ _
  exact ansB_eq_true

theorem enc_atom1 (a : Univ x) : EDAtom1 a ↔ ∃ j, eAtom1 (x := x) a = some j := by
  show encRel x edAtom1 ![a] = true ↔ _
  simp [encRel, Option.isSome_iff_exists]

theorem enc_atom2 (a : Univ x) : EDAtom2 a ↔ ∃ j, eAtom2 (x := x) a = some j := by
  show encRel x edAtom2 ![a] = true ↔ _
  simp [encRel, Option.isSome_iff_exists]

theorem enc_sym (a s : Univ x) :
    EDSym a s ↔ symB x.q1.body (eAtom1 (x := x) a) (eSym (x := x) s) = true ∨
      symB x.q2.body (eAtom2 (x := x) a) (eSym (x := x) s) = true := by
  show encRel x edSym ![a, s] = true ↔ _
  simp [encRel]

theorem enc_arg (a p v : Univ x) :
    EDArg a p v ↔
      argB x.q1.body (eAtom1 (x := x) a) (ePos (x := x) p) (eVar1 (x := x) v) = true ∨
      argB x.q2.body (eAtom2 (x := x) a) (ePos (x := x) p) (eVar2 (x := x) v) = true := by
  show encRel x edArg ![a, p, v] = true ↔ _
  simp [encRel]

theorem enc_bnd (b : Univ x) : EDBnd b ↔ eBnd (x := x) b = true := by
  show encRel x edBnd ![b] = true ↔ _
  simp [encRel]

theorem symB_none (body : List Fact) (b : Option ℕ) : symB body none b = false := by
  cases b <;> rfl

theorem argB_none (body : List Fact) (b c : Option ℕ) : argB body none b c = false := by
  cases b <;> cases c <;> rfl

theorem symB_some {body : List Fact} {j : ℕ} {b : Option ℕ} :
    symB body (some j) b = true ↔ ∃ r, b = some r ∧ (body[j]?).map Prod.fst = some r := by
  rw [symB_eq_true]
  constructor
  · rintro ⟨_, r, ⟨⟩, hr, h⟩; exact ⟨r, hr, h⟩
  · rintro ⟨r, hr, h⟩; exact ⟨j, r, rfl, hr, h⟩

theorem argB_some {body : List Fact} {j : ℕ} {b c : Option ℕ} :
    argB body (some j) b c = true ↔
      ∃ k v, b = some k ∧ c = some v ∧ (body[j]?).bind (fun f => f.2[k]?) = some v := by
  rw [argB_eq_true]
  constructor
  · rintro ⟨_, k, v, ⟨⟩, hk, hv, h⟩; exact ⟨k, v, hk, hv, h⟩
  · rintro ⟨k, v, hk, hv, h⟩; exact ⟨j, k, v, rfl, hk, hv, h⟩

theorem enc_sym_of_atom1 {a : Univ x} {j : ℕ} (ha : eAtom1 (x := x) a = some j)
    (s : Univ x) :
    EDSym a s ↔ ∃ r, eSym (x := x) s = some r ∧ (x.q1.body[j]?).map Prod.fst = some r := by
  rw [enc_sym, eAtom2_of_eAtom1 ha, ha, symB_none, symB_some]
  simp

theorem enc_sym_of_atom2 {a : Univ x} {j : ℕ} (ha : eAtom2 (x := x) a = some j)
    (s : Univ x) :
    EDSym a s ↔ ∃ r, eSym (x := x) s = some r ∧ (x.q2.body[j]?).map Prod.fst = some r := by
  rw [enc_sym, eAtom1_of_eAtom2 ha, ha, symB_none, symB_some]
  simp

theorem enc_arg_of_atom1 {a : Univ x} {j : ℕ} (ha : eAtom1 (x := x) a = some j)
    (p v : Univ x) :
    EDArg a p v ↔ ∃ k w, ePos (x := x) p = some k ∧ eVar1 (x := x) v = some w ∧
      (x.q1.body[j]?).bind (fun f => f.2[k]?) = some w := by
  rw [enc_arg, eAtom2_of_eAtom1 ha, ha, argB_none, argB_some]
  simp

theorem enc_arg_of_atom2 {a : Univ x} {j : ℕ} (ha : eAtom2 (x := x) a = some j)
    (p v : Univ x) :
    EDArg a p v ↔ ∃ k w, ePos (x := x) p = some k ∧ eVar2 (x := x) v = some w ∧
      (x.q2.body[j]?).bind (fun f => f.2[k]?) = some w := by
  rw [enc_arg, eAtom1_of_eAtom2 ha, ha, argB_none, argB_some]
  simp

end EncodedStructure

/-! ### The encoded structure reads back the (capped) instance -/

/-- A naming of the elements of a finite type `U` extending the partial naming `view`
(whose names lie in `S`): elements without a name in `view` get fresh names, above `S`. -/
noncomputable def naming {U : Type} [Fintype U] (view : U → Option ℕ) (S : Finset ℕ) (u : U) :
    ℕ :=
  (view u).getD (S.sup id + 1 + (Fintype.equivFin U u : ℕ))

theorem naming_of_some {U : Type} [Fintype U] {view : U → Option ℕ} {S : Finset ℕ} {u : U}
    {w : ℕ} (h : view u = some w) : naming view S u = w := by
  simp [naming, h]

theorem naming_injective {U : Type} [Fintype U] (view : U → Option ℕ) (S : Finset ℕ)
    (hmem : ∀ u w, view u = some w → w ∈ S)
    (hinj : ∀ u v w, view u = some w → view v = some w → u = v) :
    Function.Injective (naming view S) := by
  intro u v h
  simp only [naming] at h
  cases hu : view u with
  | none =>
    cases hv : view v with
    | none =>
      rw [hu, hv] at h
      simp only [Option.getD_none] at h
      exact (Fintype.equivFin U).injective (Fin.ext (by omega))
    | some w =>
      rw [hu, hv] at h
      simp only [Option.getD_none, Option.getD_some] at h
      have := Finset.le_sup (f := id) (hmem v w hv)
      simp only [id] at this
      omega
  | some w =>
    cases hv : view v with
    | none =>
      rw [hu, hv] at h
      simp only [Option.getD_none, Option.getD_some] at h
      have := Finset.le_sup (f := id) (hmem u w hu)
      simp only [id] at this
      omega
    | some w' =>
      rw [hu, hv] at h
      simp only [Option.getD_some] at h
      subst h
      exact hinj u v w hu hv

theorem card_eq_of_range {U : Type} {k : ℕ} (f : Fin k → U) (hf : Function.Injective f)
    (P : U → Prop) (hP : ∀ u, P u ↔ ∃ a, f a = u) : Nat.card {u // P u} = k := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun u => u ∈ Set.range f)
    (fun u => (hP u).trans Set.mem_range.symm)), Nat.card_range_of_injective hf, Nat.card_fin]

section EncodedReads

variable {x : Instance}

theorem posIdx_enc {p : Univ x} {k : ℕ} (h : ePos (x := x) p = some k) :
    posIdx p = k := by
  obtain ⟨hk, rfl⟩ := ePos_eq_some.mp h
  unfold posIdx
  refine card_eq_of_range (U := Univ x) (fun a : Fin k => Sum.inl ⟨a, a.2.trans hk⟩) ?_ _ ?_
  · intro a b hab
    simp only [Sum.inl.injEq, Fin.mk.injEq] at hab
    exact Fin.ext hab
  · intro u
    rw [enc_pos, enc_lt]
    constructor
    · rintro ⟨-, a, b, ha, hb, hab⟩
      simp only [ePos, Option.some.injEq] at hb
      subst hb
      obtain ⟨_, rfl⟩ := ePos_eq_some.mp ha
      exact ⟨⟨a, hab⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨a, rfl⟩, a, k, rfl, rfl, a.2⟩

theorem card_bnd_enc : Nat.card {b : Univ x // EDBnd b} = (capInst x).bound := by
  refine card_eq_of_range (U := Univ x) (fun j : Fin (capInst x).bound =>
    Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))) ?_ _ ?_
  · intro a b hab
    simpa using hab
  · intro u
    rw [enc_bnd, eBnd_eq_true]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, hj.symm⟩, fun ⟨j, hj⟩ => ⟨j, hj.symm⟩⟩

theorem listRead_enc {R : Univ x → Univ x → Prop} {l : List ℕ}
    {eV : Univ x → Option ℕ} {ν : Univ x → ℕ}
    (hR : ∀ p v, R p v ↔ ∃ k w, ePos (x := x) p = some k ∧ eV v = some w ∧ l[k]? = some w)
    (hν : ∀ v w, eV v = some w → ν v = w) (hsurj : ∀ w ∈ l, ∃ v, eV v = some w)
    (hlen : l.length ≤ size x) : ListRead R ν l := by
  intro k m
  constructor
  · intro h
    have hk : k < l.length := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨v, hv⟩ := hsurj m (List.mem_of_getElem? h)
    let p : Univ x := Sum.inl ⟨k, hk.trans_le hlen⟩
    exact ⟨p, v, (enc_pos p).mpr ⟨k, rfl⟩, posIdx_enc (p := p) rfl, (hR p v).mpr ⟨k, m, rfl, hv, h⟩,
      hν v m hv⟩
  · rintro ⟨p, v, -, hk, hr, rfl⟩
    obtain ⟨k', w, hp, hv, hl⟩ := (hR p v).mp hr
    rw [posIdx_enc hp] at hk
    subst hk
    rw [hν v w hv]
    exact hl

theorem mem_cqVars_of_ans {q : CQ} {w : ℕ} (h : w ∈ q.answerVars) : w ∈ cqVars q := by
  simp [cqVars, h]

theorem mem_cqVars_of_arg {q : CQ} {f : Fact} {w : ℕ} (hf : f ∈ q.body) (h : w ∈ f.2) :
    w ∈ cqVars q := by
  simp only [cqVars, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨f, hf, h⟩

theorem cqRead_enc {q : CQ} {Ans : Univ x → Univ x → Prop}
    {Atom : Univ x → Prop} {eAt eV : Univ x → Option ℕ}
    {ν τ : Univ x → ℕ}
    (hAns : ∀ p v, Ans p v ↔ ∃ k w, ePos (x := x) p = some k ∧ eV v = some w ∧
      q.answerVars[k]? = some w)
    (hAtom : ∀ a, Atom a ↔ ∃ j, eAt a = some j)
    (hSym : ∀ a j, eAt a = some j → ∀ s,
      (EDSym a s ↔ ∃ r, eSym (x := x) s = some r ∧ (q.body[j]?).map Prod.fst = some r))
    (hArg : ∀ a j, eAt a = some j → ∀ p v, (EDArg a p v ↔ ∃ k w, ePos (x := x) p = some k ∧
      eV v = some w ∧ (q.body[j]?).bind (fun f => f.2[k]?) = some w))
    (hAtLt : ∀ a j, eAt a = some j → j < q.body.length)
    (hAtSurj : ∀ j, j < q.body.length → ∃ a, eAt a = some j)
    (hV : ∀ w ∈ cqVars q, ∃ v, eV v = some w) (hν : ∀ v w, eV v = some w → ν v = w)
    (hS : ∀ f ∈ q.body, ∃ s, eSym (x := x) s = some f.1)
    (hτ : ∀ s r, eSym (x := x) s = some r → τ s = r)
    (hlen : q.answerVars.length ≤ size x) (hlen' : ∀ f ∈ q.body, f.2.length ≤ size x) :
    CQRead Ans Atom ν τ q := by
  refine ⟨listRead_enc hAns hν (fun w hw => hV w (mem_cqVars_of_ans hw)) hlen, fun f => ?_⟩
  -- the list of arguments of the atom of index `j`
  have hargs : ∀ a j (hj : j < q.body.length), eAt a = some j →
      ListRead (EDArg a) ν (q.body[j]).2 := by
    intro a j hj ha
    refine listRead_enc (fun p v => ?_) hν
      (fun w hw => hV w (mem_cqVars_of_arg (List.getElem_mem hj) hw))
      (hlen' _ (List.getElem_mem hj))
    rw [hArg a j ha p v]
    simp [List.getElem?_eq_getElem hj]
  constructor
  · intro hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨a, ha⟩ := hAtSurj j hj
    obtain ⟨s, hs⟩ := hS _ hf
    refine ⟨a, (hAtom a).mpr ⟨j, ha⟩, ⟨s, ?_, hτ s _ hs⟩, hargs a j hj ha⟩
    rw [hSym a j ha s]
    exact ⟨_, hs, by simp [List.getElem?_eq_getElem hj]⟩
  · rintro ⟨a, haA, ⟨s, hs, hsf⟩, hl⟩
    obtain ⟨j, ha⟩ := (hAtom a).mp haA
    have hj := hAtLt a j ha
    obtain ⟨r, hr, hjr⟩ := (hSym a j ha s).mp hs
    rw [hτ s r hr] at hsf
    have h2 := listRead_unique hl (hargs a j hj ha)
    have h1 : (q.body[j]).1 = r := by simpa [List.getElem?_eq_getElem hj] using hjr
    have : f = q.body[j] := Prod.ext (hsf.symm.trans h1.symm) h2
    rw [this]
    exact List.getElem_mem hj

theorem eVar1_surj {w : ℕ} (hw : w ∈ cqVars x.q1) : ∃ v : Univ x, eVar1 v = some w :=
  ⟨.inr (.inl ⟨w, hw⟩), rfl⟩

theorem eVar2_surj {w : ℕ} (hw : w ∈ cqVars x.q2) : ∃ v : Univ x, eVar2 v = some w :=
  ⟨.inr (.inr (.inl ⟨w, hw⟩)), rfl⟩

theorem eSym_surj {r : ℕ} (hr : r ∈ instSyms x) : ∃ s : Univ x, eSym s = some r :=
  ⟨.inr (.inr (.inr (.inl ⟨r, hr⟩))), rfl⟩

theorem eAtom1_surj {j : ℕ} (hj : j < x.q1.body.length) : ∃ a : Univ x, eAtom1 a = some j :=
  ⟨.inr (.inr (.inr (.inr (.inl ⟨j, hj⟩)))), rfl⟩

theorem eAtom2_surj {j : ℕ} (hj : j < x.q2.body.length) : ∃ a : Univ x, eAtom2 a = some j :=
  ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj⟩))))), rfl⟩

theorem mem_instSyms {f : Fact} (hf : f ∈ x.q1.body ∨ f ∈ x.q2.body) : f.1 ∈ instSyms x := by
  simp only [instSyms, List.mem_toFinset, List.map_append, List.mem_append, List.mem_map]
  rcases hf with hf | hf
  · exact Or.inl ⟨f, hf, rfl⟩
  · exact Or.inr ⟨f, hf, rfl⟩

theorem size_ge_q1 : cqSize x.q1 ≤ size x := by unfold size; omega

theorem size_ge_q2 : cqSize x.q2 ≤ size x := by unfold size; omega

/-- The encoded structure of `x` reads back `x` with its bound capped. -/
theorem enc_reads (x : Instance) : Reads (Univ x) (capInst x) := by
  refine ⟨naming (eVar1 (x := x)) (cqVars x.q1), naming (eVar2 (x := x)) (cqVars x.q2),
    naming (eSym (x := x)) (instSyms x), ?_, ?_, ?_, ?_, ?_, card_bnd_enc.symm⟩
  · refine naming_injective _ _ (fun u w h => ?_) (fun u v w hu hv => eVar1_inj hu hv)
    obtain ⟨hw, -⟩ := eVar1_eq_some.mp h
    exact hw
  · refine naming_injective _ _ (fun u w h => ?_) (fun u v w hu hv => eVar2_inj hu hv)
    obtain ⟨hw, -⟩ := eVar2_eq_some.mp h
    exact hw
  · refine naming_injective _ _ (fun u w h => ?_) (fun u v w hu hv => eSym_inj hu hv)
    obtain ⟨hw, -⟩ := eSym_eq_some.mp h
    exact hw
  · exact cqRead_enc (eAt := eAtom1) (eV := eVar1) enc_ans1 enc_atom1
      (fun a j ha => enc_sym_of_atom1 ha) (fun a j ha => enc_arg_of_atom1 ha)
      (fun a j ha => (eAtom1_eq_some.mp ha).1) (fun j hj => eAtom1_surj hj)
      (fun w hw => eVar1_surj hw) (fun v w h => naming_of_some h)
      (fun f hf => eSym_surj (mem_instSyms (Or.inl hf))) (fun s r h => naming_of_some h)
      ((ans_length_le_cqSize _).trans (size_ge_q1 (x := x)))
      (fun f hf => (args_length_le_cqSize _ hf).trans (size_ge_q1 (x := x)))
  · exact cqRead_enc (eAt := eAtom2) (eV := eVar2) enc_ans2 enc_atom2
      (fun a j ha => enc_sym_of_atom2 ha) (fun a j ha => enc_arg_of_atom2 ha)
      (fun a j ha => (eAtom2_eq_some.mp ha).1) (fun j hj => eAtom2_surj hj)
      (fun w hw => eVar2_surj hw) (fun v w h => naming_of_some h)
      (fun f hf => eSym_surj (mem_instSyms (Or.inr hf))) (fun s r h => naming_of_some h)
      ((ans_length_le_cqSize _).trans (size_ge_q2 (x := x)))
      (fun f hf => (args_length_le_cqSize _ hf).trans (size_ge_q2 (x := x)))

end EncodedReads

/-! ### Encoded structures are well formed; faithfulness -/

theorem getElem?_bind_args {body : List Fact} {j k w : ℕ} (hj : j < body.length) :
    (body[j]?).bind (fun f => f.2[k]?) = some w ↔ (body[j]).2[k]? = some w := by
  simp [List.getElem?_eq_getElem hj]

/-- Every encoded structure is well formed. -/
theorem wf_enc (x : Instance) : WFProp (Univ x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ h
    obtain ⟨a, b, ha, hb, hab⟩ := (enc_lt p p).mp h
    rw [ha] at hb
    cases hb
    exact lt_irrefl _ hab
  · intro p q r _ _ _ hpq hqr
    obtain ⟨a, b, ha, hb, hab⟩ := (enc_lt p q).mp hpq
    obtain ⟨b', c, hb', hc, hbc⟩ := (enc_lt q r).mp hqr
    rw [hb] at hb'
    cases hb'
    exact (enc_lt p r).mpr ⟨a, c, ha, hc, hab.trans hbc⟩
  · intro p q hp hq
    obtain ⟨a, ha⟩ := (enc_pos p).mp hp
    obtain ⟨b, hb⟩ := (enc_pos q).mp hq
    rcases lt_trichotomy a b with h | rfl | h
    · exact Or.inl ((enc_lt p q).mpr ⟨a, b, ha, hb, h⟩)
    · exact Or.inr (Or.inl (ePos_inj ha hb))
    · exact Or.inr (Or.inr ((enc_lt q p).mpr ⟨b, a, hb, ha, h⟩))
  · intro p u v hu hv
    obtain ⟨k, w, hp, hu', hl⟩ := (enc_ans1 p u).mp hu
    obtain ⟨k', w', hp', hv', hl'⟩ := (enc_ans1 p v).mp hv
    rw [hp] at hp'
    cases hp'
    rw [hl] at hl'
    cases hl'
    exact eVar1_inj hu' hv'
  · intro p u v hu hv
    obtain ⟨k, w, hp, hu', hl⟩ := (enc_ans2 p u).mp hu
    obtain ⟨k', w', hp', hv', hl'⟩ := (enc_ans2 p v).mp hv
    rw [hp] at hp'
    cases hp'
    rw [hl] at hl'
    cases hl'
    exact eVar2_inj hu' hv'
  · intro a p u v hu hv
    rcases (enc_arg a p u).mp hu with h1 | h1 <;> rcases (enc_arg a p v).mp hv with h2 | h2
    · obtain ⟨j, k, w, ha, hp, hu', hl⟩ := argB_eq_true.mp h1
      obtain ⟨j', k', w', ha', hp', hv', hl'⟩ := argB_eq_true.mp h2
      rw [ha] at ha'
      cases ha'
      rw [hp] at hp'
      cases hp'
      rw [hl] at hl'
      cases hl'
      exact eVar1_inj hu' hv'
    · obtain ⟨j, -, -, ha, -⟩ := argB_eq_true.mp h1
      obtain ⟨j', -, -, ha', -⟩ := argB_eq_true.mp h2
      rw [eAtom2_of_eAtom1 ha] at ha'
      cases ha'
    · obtain ⟨j, -, -, ha, -⟩ := argB_eq_true.mp h1
      obtain ⟨j', -, -, ha', -⟩ := argB_eq_true.mp h2
      rw [eAtom2_of_eAtom1 ha'] at ha
      cases ha
    · obtain ⟨j, k, w, ha, hp, hu', hl⟩ := argB_eq_true.mp h1
      obtain ⟨j', k', w', ha', hp', hv', hl'⟩ := argB_eq_true.mp h2
      rw [ha] at ha'
      cases ha'
      rw [hp] at hp'
      cases hp'
      rw [hl] at hl'
      cases hl'
      exact eVar2_inj hu' hv'
  · intro p q u _ _ hqp hu
    obtain ⟨b, a, hbq, hap, hba⟩ := (enc_lt q p).mp hqp
    obtain ⟨k, w, hp', -, hl⟩ := (enc_ans1 p u).mp hu
    rw [hap] at hp'
    cases hp'
    have hb : b < x.q1.answerVars.length := hba.trans (List.getElem?_eq_some_iff.mp hl).1
    obtain ⟨y, hy⟩ := eVar1_surj (mem_cqVars_of_ans (List.getElem_mem hb))
    exact ⟨y, (enc_ans1 q y).mpr ⟨b, _, hbq, hy, List.getElem?_eq_getElem hb⟩⟩
  · intro p q u _ _ hqp hu
    obtain ⟨b, a, hbq, hap, hba⟩ := (enc_lt q p).mp hqp
    obtain ⟨k, w, hp', -, hl⟩ := (enc_ans2 p u).mp hu
    rw [hap] at hp'
    cases hp'
    have hb : b < x.q2.answerVars.length := hba.trans (List.getElem?_eq_some_iff.mp hl).1
    obtain ⟨y, hy⟩ := eVar2_surj (mem_cqVars_of_ans (List.getElem_mem hb))
    exact ⟨y, (enc_ans2 q y).mpr ⟨b, _, hbq, hy, List.getElem?_eq_getElem hb⟩⟩
  · intro a p q u _ _ hqp hu
    obtain ⟨b, c, hbq, hcp, hbc⟩ := (enc_lt q p).mp hqp
    rcases (enc_arg a p u).mp hu with h | h
    · obtain ⟨j, k, w, ha, hp', -, hl⟩ := argB_eq_true.mp h
      rw [hcp] at hp'
      cases hp'
      have hj : j < x.q1.body.length := (eAtom1_eq_some.mp ha).1
      rw [getElem?_bind_args hj] at hl
      have hb := hbc.trans (List.getElem?_eq_some_iff.mp hl).1
      obtain ⟨y, hy⟩ :=
        eVar1_surj (mem_cqVars_of_arg (List.getElem_mem hj) (List.getElem_mem hb))
      exact ⟨y, (enc_arg_of_atom1 ha q y).mpr ⟨b, _, hbq, hy,
        (getElem?_bind_args hj).mpr (List.getElem?_eq_getElem hb)⟩⟩
    · obtain ⟨j, k, w, ha, hp', -, hl⟩ := argB_eq_true.mp h
      rw [hcp] at hp'
      cases hp'
      have hj : j < x.q2.body.length := (eAtom2_eq_some.mp ha).1
      rw [getElem?_bind_args hj] at hl
      have hb := hbc.trans (List.getElem?_eq_some_iff.mp hl).1
      obtain ⟨y, hy⟩ :=
        eVar2_surj (mem_cqVars_of_arg (List.getElem_mem hj) (List.getElem_mem hb))
      exact ⟨y, (enc_arg_of_atom2 ha q y).mpr ⟨b, _, hbq, hy,
        (getElem?_bind_args hj).mpr (List.getElem?_eq_getElem hb)⟩⟩
  · rintro a (ha | ha)
    · obtain ⟨j, hj⟩ := (enc_atom1 a).mp ha
      have hjl := (eAtom1_eq_some.mp hj).1
      obtain ⟨s, hs⟩ := eSym_surj (mem_instSyms (Or.inl (List.getElem_mem hjl)))
      exact ⟨s, (enc_sym_of_atom1 hj s).mpr ⟨_, hs, by simp [List.getElem?_eq_getElem hjl]⟩⟩
    · obtain ⟨j, hj⟩ := (enc_atom2 a).mp ha
      have hjl := (eAtom2_eq_some.mp hj).1
      obtain ⟨s, hs⟩ := eSym_surj (mem_instSyms (Or.inr (List.getElem_mem hjl)))
      exact ⟨s, (enc_sym_of_atom2 hj s).mpr ⟨_, hs, by simp [List.getElem?_eq_getElem hjl]⟩⟩
  · intro a s t hs ht
    rcases (enc_sym a s).mp hs with h1 | h1 <;> rcases (enc_sym a t).mp ht with h2 | h2
    · obtain ⟨j, r, ha, hs', hl⟩ := symB_eq_true.mp h1
      obtain ⟨j', r', ha', ht', hl'⟩ := symB_eq_true.mp h2
      rw [ha] at ha'
      cases ha'
      rw [hl] at hl'
      cases hl'
      exact eSym_inj hs' ht'
    · obtain ⟨j, -, ha, -⟩ := symB_eq_true.mp h1
      obtain ⟨j', -, ha', -⟩ := symB_eq_true.mp h2
      rw [eAtom2_of_eAtom1 ha] at ha'
      cases ha'
    · obtain ⟨j, -, ha, -⟩ := symB_eq_true.mp h1
      obtain ⟨j', -, ha', -⟩ := symB_eq_true.mp h2
      rw [eAtom2_of_eAtom1 ha'] at ha
      cases ha
    · obtain ⟨j, r, ha, hs', hl⟩ := symB_eq_true.mp h1
      obtain ⟨j', r', ha', ht', hl'⟩ := symB_eq_true.mp h2
      rw [ha] at ha'
      cases ha'
      rw [hl] at hl'
      cases hl'
      exact eSym_inj hs' ht'

/-- **Faithfulness**: an instance is a yes-instance exactly when its encoding is a
well-formed yes-instance of `problem`. -/
theorem faithful : encoding.Faithful IsYes (wellFormed ⊓ problem) := by
  intro x
  rw [DecisionProblem.min_holds]
  constructor
  · intro h
    exact ⟨(wellFormed_iff (Univ x)).mpr (wf_enc x), capInst x, enc_reads x,
      (isYes_capInst x).mpr h⟩
  · rintro ⟨-, y, hy, hyes⟩
    exact (isYes_capInst x).mp ((reads_isYes (enc_reads x) hy).mpr hyes)

/-! ## The decoding -/

/-! ### Positions in a well-formed structure -/

section Positions

variable {A : Type} [L.Structure A] [Fintype A]

open Classical in
theorem posIdx_eq_card (p : A) :
    posIdx p = (Finset.univ.filter fun r : A => EDPos r ∧ EDLt r p).card := by
  rw [posIdx, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem posIdx_lt_posIdx (hW : WFProp A) {p q : A} (hp : EDPos p) (hq : EDPos q)
    (hpq : EDLt p q) : posIdx p < posIdx q := by
  classical
  rw [posIdx_eq_card, posIdx_eq_card]
  refine Finset.card_lt_card ⟨fun r hr => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, hW.2.1 r p q hr.1 hp hq hr.2 hpq⟩
  · have : p ∈ Finset.univ.filter fun r => EDPos r ∧ EDLt r p :=
      hsub (by simp [hp, hpq])
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hW.1 p hp this.2

theorem posIdx_inj (hW : WFProp A) {p q : A} (hp : EDPos p) (hq : EDPos q)
    (h : posIdx p = posIdx q) : p = q := by
  rcases hW.2.2.1 p q hp hq with hpq | hpq | hpq
  · exact absurd h (posIdx_lt_posIdx hW hp hq hpq).ne
  · exact hpq
  · exact absurd h (posIdx_lt_posIdx hW hq hp hpq).ne'

/-- The positions used by `R`, in a well-formed structure where `R` is defined on an
initial segment of the positions, have the indices `0, …, |U| - 1`. -/
theorem posIdx_lt_card (hW : WFProp A) {R : A → A → Prop}
    (hdown : ∀ p q v, EDPos p → EDPos q → EDLt q p → R p v → ∃ w, R q w)
    {U : Finset A} (hU : ∀ p, p ∈ U ↔ EDPos p ∧ ∃ v, R p v) {p : A} (hp : p ∈ U) :
    posIdx p < U.card := by
  classical
  obtain ⟨hpos, v, hv⟩ := (hU p).mp hp
  rw [posIdx_eq_card]
  have hsub : (Finset.univ.filter fun r : A => EDPos r ∧ EDLt r p) ⊆ U.erase p := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine Finset.mem_erase.mpr ⟨fun h => ?_, (hU r).mpr ⟨hr.1, hdown p r v hpos hr.1 hr.2 hv⟩⟩
    subst h
    exact hW.1 r hr.1 hr.2
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hp] at this
  have : 0 < U.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

theorem exists_posIdx_eq (hW : WFProp A) {R : A → A → Prop}
    (hdown : ∀ p q v, EDPos p → EDPos q → EDLt q p → R p v → ∃ w, R q w)
    {U : Finset A} (hU : ∀ p, p ∈ U ↔ EDPos p ∧ ∃ v, R p v) {k : ℕ} (hk : k < U.card) :
    ∃ p ∈ U, posIdx p = k := by
  classical
  have hinj : Set.InjOn posIdx (U : Set A) := fun p hp q hq h =>
    posIdx_inj hW ((hU p).mp hp).1 ((hU q).mp hq).1 h
  have himg : U.image posIdx = Finset.range U.card := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (posIdx_lt_card hW hdown hU hp)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have : k ∈ U.image posIdx := by
    rw [himg]
    exact Finset.mem_range.mpr hk
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp this
  exact ⟨p, hp, hpk⟩

end Positions

/-! ### The decoder -/

section Decoder

variable (S : FinPresentation L)

/-- The relations of a presented structure are decidable. -/
instance decRelMapPres {n : ℕ} (R : L.Relations n) (t : Fin n → Fin S.card) :
    Decidable (RelMap R t) :=
  inferInstanceAs (Decidable (S.relBool R t = true))

instance (p : Fin S.card) : Decidable (EDPos p) := decRelMapPres S _ _
instance (p q : Fin S.card) : Decidable (EDLt p q) := decRelMapPres S _ _
instance (p q : Fin S.card) : Decidable (EDAns1 p q) := decRelMapPres S _ _
instance (p q : Fin S.card) : Decidable (EDAns2 p q) := decRelMapPres S _ _
instance (p : Fin S.card) : Decidable (EDAtom1 p) := decRelMapPres S _ _
instance (p : Fin S.card) : Decidable (EDAtom2 p) := decRelMapPres S _ _
instance (p q : Fin S.card) : Decidable (EDSym p q) := decRelMapPres S _ _
instance (a p q : Fin S.card) : Decidable (EDArg a p q) := decRelMapPres S _ _
instance (p : Fin S.card) : Decidable (EDBnd p) := decRelMapPres S _ _

set_option synthInstance.maxSize 4000 in
/-- Well-formedness of a presented structure is decidable. -/
instance : Decidable (WFProp (Fin S.card)) := by
  unfold WFProp
  infer_instance

/-- The index of a position of a presented structure: the number of positions before it. -/
def dIdx (p : Fin S.card) : ℕ := (Finset.univ.filter fun q => EDPos q ∧ EDLt q p).card

/-- The entry of index `k` of the list read off `R`: the (number of the) element that `R`
relates to the position of index `k` (`0` if there is none). -/
def dEntry (R : Fin S.card → Fin S.card → Prop) [DecidableRel R] (k : ℕ) : ℕ :=
  match (List.finRange S.card).find? (fun v => decide (∃ p, EDPos p ∧ dIdx S p = k ∧ R p v))
  with
  | some v => v.val
  | none => 0

/-- The list read off `R`: one entry per position used by `R`, in the order of the
positions. -/
def dList (R : Fin S.card → Fin S.card → Prop) [DecidableRel R] : List ℕ :=
  (List.range (Finset.univ.filter fun p => EDPos p ∧ ∃ v, R p v).card).map (dEntry S R)

/-- The relation symbol of an atom (the number of the element; `0` if there is none). -/
def dSym (a : Fin S.card) : ℕ :=
  match (List.finRange S.card).find? (fun s => decide (EDSym a s)) with
  | some s => s.val
  | none => 0

/-- The body read off the atoms marked by `Atom`: one fact per atom, its relation symbol
and the list of its arguments. -/
def dBody (Atom : Fin S.card → Prop) [DecidablePred Atom] : List Fact :=
  ((List.finRange S.card).filter fun a => decide (Atom a)).map
    fun a => (dSym S a, dList S (EDArg a))

/-- The decoder: on a well-formed presented structure, the instance read off it, every
element being named by its number; `none` on the structures that are not well formed. -/
def decode (S : FinPresentation L) : Option Instance :=
  if WFProp (Fin S.card) then
    some ⟨⟨dList S EDAns1, dBody S EDAtom1⟩, ⟨dList S EDAns2, dBody S EDAtom2⟩,
      (Finset.univ.filter fun b : Fin S.card => EDBnd b).card⟩
  else none

theorem dIdx_eq (p : Fin S.card) : dIdx S p = posIdx p := by
  rw [dIdx, posIdx, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {S}

theorem dEntry_eq (hW : WFProp (Fin S.card)) {R : Fin S.card → Fin S.card → Prop}
    [DecidableRel R] (hfun : ∀ p u v, R p u → R p v → u = v) {p v : Fin S.card}
    (hp : EDPos p) (hR : R p v) : dEntry S R (posIdx p) = v.val := by
  unfold dEntry
  split
  · next v' h =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    obtain ⟨p', hp', hk, hR'⟩ := this
    rw [dIdx_eq] at hk
    have := posIdx_inj hW hp' hp hk
    subst this
    rw [hfun p' v' v hR' hR]
  · next h =>
    have := List.find?_eq_none.mp h v (List.mem_finRange v)
    simp only [decide_eq_true_eq, not_exists, not_and] at this
    exact absurd hR (this p hp (dIdx_eq S p))

theorem listRead_dList (hW : WFProp (Fin S.card)) (R : Fin S.card → Fin S.card → Prop)
    [DecidableRel R] (hfun : ∀ p u v, R p u → R p v → u = v)
    (hdown : ∀ p q v, EDPos p → EDPos q → EDLt q p → R p v → ∃ w, R q w) :
    ListRead R Fin.val (dList S R) := by
  have hU : ∀ p, p ∈ (Finset.univ.filter fun p => EDPos p ∧ ∃ v, R p v) ↔
      EDPos p ∧ ∃ v, R p v := fun p => by simp
  intro k m
  simp only [dList, List.getElem?_map]
  constructor
  · intro h
    by_cases hk : k < (Finset.univ.filter fun p => EDPos p ∧ ∃ v, R p v).card
    · rw [List.getElem?_range hk, Option.map_some, Option.some.injEq] at h
      obtain ⟨p, hpU, rfl⟩ := exists_posIdx_eq hW hdown hU hk
      obtain ⟨hp, v, hv⟩ := (hU p).mp hpU
      rw [dEntry_eq hW hfun hp hv] at h
      exact ⟨p, v, hp, rfl, hv, h⟩
    · rw [List.getElem?_eq_none (by simpa using hk)] at h
      simp at h
  · rintro ⟨p, v, hp, rfl, hv, rfl⟩
    have hpU : p ∈ (Finset.univ.filter fun p => EDPos p ∧ ∃ v, R p v) := (hU p).mpr ⟨hp, v, hv⟩
    rw [List.getElem?_range (posIdx_lt_card hW hdown hU hpU), Option.map_some,
      dEntry_eq hW hfun hp hv]

theorem dSym_eq (hW : WFProp (Fin S.card)) {a s : Fin S.card} (hs : EDSym a s) :
    dSym S a = s.val := by
  unfold dSym
  split
  · next s' h =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [hW.2.2.2.2.2.2.2.2.2.2 a s' s this hs]
  · next h =>
    have := List.find?_eq_none.mp h s (List.mem_finRange s)
    simp only [decide_eq_true_eq] at this
    exact absurd hs this

theorem cqRead_decode (hW : WFProp (Fin S.card)) {Ans : Fin S.card → Fin S.card → Prop}
    [DecidableRel Ans] {Atom : Fin S.card → Prop} [DecidablePred Atom]
    (hfun : ∀ p u v, Ans p u → Ans p v → u = v)
    (hdown : ∀ p q v, EDPos p → EDPos q → EDLt q p → Ans p v → ∃ w, Ans q w)
    (hsym : ∀ a, Atom a → ∃ s, EDSym a s) :
    CQRead Ans Atom Fin.val Fin.val ⟨dList S Ans, dBody S Atom⟩ := by
  have hargs : ∀ a : Fin S.card, ListRead (EDArg a) Fin.val (dList S (EDArg a)) := fun a =>
    listRead_dList hW _ (hW.2.2.2.2.2.1 a) (hW.2.2.2.2.2.2.2.2.1 a)
  refine ⟨listRead_dList hW Ans hfun hdown, fun f => ?_⟩
  simp only [dBody, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨s, hs⟩ := hsym a ha
    exact ⟨a, ha, ⟨s, hs, (dSym_eq hW hs).symm⟩, hargs a⟩
  · rintro ⟨a, ha, ⟨s, hs, hsf⟩, hl⟩
    refine ⟨a, ha, Prod.ext ?_ (listRead_unique (hargs a) hl)⟩
    rw [dSym_eq hW hs]
    exact hsf

/-- A well-formed presented structure reads the decoded instance. -/
theorem reads_decode {x : Instance} (hx : x ∈ decode S) :
    WFProp (Fin S.card) ∧ Reads (Fin S.card) x := by
  unfold decode at hx
  split at hx
  · next hW =>
    rw [Option.mem_def, Option.some.injEq] at hx
    subst hx
    refine ⟨hW, Fin.val, Fin.val, Fin.val, Fin.val_injective, Fin.val_injective,
      Fin.val_injective, ?_, ?_, ?_⟩
    · exact cqRead_decode hW hW.2.2.2.1 hW.2.2.2.2.2.2.1
        fun a ha => hW.2.2.2.2.2.2.2.2.2.1 a (Or.inl ha)
    · exact cqRead_decode hW hW.2.2.2.2.1 hW.2.2.2.2.2.2.2.1
        fun a ha => hW.2.2.2.2.2.2.2.2.2.1 a (Or.inr ha)
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · simp at hx

end Decoder

/-- **The decoding**: every well-formed (nonempty, finite) structure decodes to a
concrete instance, which is a yes-instance exactly when the structure is a yes-instance of
`problem`. -/
def decoding : Decoding L wellFormed IsYes problem where
  dec := decode
  sound S x hx := by
    obtain ⟨-, hr⟩ := reads_decode hx
    exact ⟨fun h => ⟨x, hr, h⟩, fun ⟨y, hy, hyes⟩ => (reads_isYes hr hy).mpr hyes⟩
  total S _ hW := by
    have hW' : WFProp (Fin S.card) := (wellFormed_iff _).mp hW
    simp [decode, hW']

end Spec

/-- **Proposition 5.7** (first sentence) of ten Cate, Kolaitis and Lutz, *Query Repairs*:
testing `edit-dist(q₁, q₂) ≤ n` on well-formed encoded instances is in `Σ₂ᵖ` and
DP-hard. -/
def MainStatement : Prop :=
  ((Spec.wellFormed ⊓ Spec.problem) ∈ DescriptiveComplexity.SigmaP 2) ∧
  DescriptiveComplexity.DP.Hard (Spec.wellFormed ⊓ Spec.problem)
