import Problem
import DescriptiveComplexity.LogSpace
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Syntax
import DescriptiveComplexity.Vocabulary

/-!
# Lemma 7.2, as a statement about finite structures

Paper: A. Amezian El Khalfioui and J. Wijsen, *Computing Range Consistent Answers to
Aggregation Queries via Rewriting* (PODS 2024), Lemma 7.2.

The decision problem of `Problem.lean` (given a database instance `db` over `R, S₁, S₂` and a
finite multiset `X`, does `GLB-CQA(g())` return `F_AGG(X)` on `db`?) is restated on finite
structures of the vocabulary `Language.glbCqa`:

* constants are universe elements;
* every `R`-tuple of the instance is a universe element `t`, with `rfact t a b` for its two
  constants and the numerator and denominator of its numerical value written in binary by
  `num t p` and `den t p` over a block of bit positions `p`, ordered by `le`;
* `s1` and `s2` hold the `S₁`- and `S₂`-facts;
* every entry of the target list is a universe element marked `tgt`, its number written in
  binary as for `R`-tuples.

The main declarations are `Spec.L`, `Spec.problem`, `Spec.wfSentence`, `Spec.wellFormed`,
`Spec.encoding` (encoder `Spec.Enc.relBool`), `Spec.faithful`, `Spec.decoding` (decoder
`Spec.Dec.decode`), and `MainStatement`. `Spec.NOTES.md` describes the choices made.
-/

namespace Spec

/-! ## Database instances over an arbitrary type of constants -/

/-- A database instance over the schema `R(x̲, y, r)`, `S₁(y̲, x)`, `S₂(y̲, x)`, with
constants of type `α` in the non-numerical positions: the same data as `Problem.DB`,
which is the case `α = ℕ`. -/
@[ext]
structure GDB (α : Type) where
  /-- The `R`-facts `R(a, b, q)`. -/
  R : Finset (α × α × ℚ≥0)
  /-- The `S₁`-facts `S₁(b, a)`. -/
  S1 : Finset (α × α)
  /-- The `S₂`-facts `S₂(b, a)`. -/
  S2 : Finset (α × α)

/-- Membership in a filtered `Finset`, for any decidability instance. -/
theorem mem_filter_any {γ : Type} {s : Finset γ} {p : γ → Prop} (inst : DecidablePred p) {x : γ} :
    x ∈ @Finset.filter γ p inst s ↔ x ∈ s ∧ p x :=
  Finset.mem_filter

namespace GDB

variable {α β : Type}

/-- Inclusion of database instances, as `Problem.DB.Sub`. -/
def Sub (d e : GDB α) : Prop :=
  d.R ⊆ e.R ∧ d.S1 ⊆ e.S1 ∧ d.S2 ⊆ e.S2

/-- Consistency (primary key: first position), as `Problem.DB.Consistent`. -/
def Consistent (d : GDB α) : Prop :=
  (∀ f ∈ d.R, ∀ f' ∈ d.R, f.1 = f'.1 → f = f') ∧
  (∀ f ∈ d.S1, ∀ f' ∈ d.S1, f.1 = f'.1 → f = f') ∧
  (∀ f ∈ d.S2, ∀ f' ∈ d.S2, f.1 = f'.1 → f = f')

/-- Repairs, as `Problem.IsRepair`. -/
def IsRepair (r db : GDB α) : Prop :=
  r.Sub db ∧ r.Consistent ∧
  ∀ r' : GDB α, r.Sub r' → r'.Sub db → r'.Consistent → r' = r

open Classical in
/-- The embeddings of the body of `g()`, as `Problem.embeddings`. -/
noncomputable def embeddings (d : GDB α) : Finset (α × α × ℚ≥0) :=
  d.R.filter fun e => (e.2.1, e.1) ∈ d.S1 ∧ (e.2.1, e.1) ∈ d.S2

/-- The multiset `{{θ₁(r), …, θₙ(r)}}` aggregated by `g()`. -/
noncomputable def values (d : GDB α) : Multiset ℚ≥0 :=
  (embeddings d).val.map fun e => e.2.2

/-- `GLB-CQA(g())` returns `v` on `db`, as `Problem.GlbCqaEq`. -/
def GlbCqaEq (p : Problem.Param) (db : GDB α) (v : ℚ) : Prop :=
  (∀ r : GDB α, IsRepair r db → (embeddings r).Nonempty) ∧
  IsLeast {w : ℚ | ∃ r : GDB α, IsRepair r db ∧ p.F (values r) = w} v

/-- The embedding of `R`-facts induced by a renaming of the constants. -/
def embR (f : α ↪ β) : α × α × ℚ≥0 ↪ β × β × ℚ≥0 :=
  f.prodMap (f.prodMap (Function.Embedding.refl _))

/-- The embedding of `S`-facts induced by a renaming of the constants. -/
def embS (f : α ↪ β) : α × α ↪ β × β := f.prodMap f

/-- Renaming the constants of a database instance along an injection. -/
def map (f : α ↪ β) (d : GDB α) : GDB β :=
  ⟨d.R.map (embR f), d.S1.map (embS f), d.S2.map (embS f)⟩

@[simp] theorem embR_apply (f : α ↪ β) (x : α × α × ℚ≥0) :
    embR f x = (f x.1, f x.2.1, x.2.2) := rfl

@[simp] theorem embS_apply (f : α ↪ β) (x : α × α) : embS f x = (f x.1, f x.2) := rfl

theorem map_injective (f : α ↪ β) : Function.Injective (map f) := by
  rintro ⟨R, S1, S2⟩ ⟨R', S1', S2'⟩ h
  simp only [map, mk.injEq, Finset.map_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3
  rfl

theorem sub_map_iff (f : α ↪ β) (r d : GDB α) : (r.map f).Sub (d.map f) ↔ r.Sub d := by
  simp only [Sub, map, Finset.map_subset_map]

theorem consistent_map_iff (f : α ↪ β) (r : GDB α) : (r.map f).Consistent ↔ r.Consistent := by
  simp only [Consistent, map, Finset.forall_mem_map, embR_apply, embS_apply,
    f.injective.eq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · have := h1 x hx y hy hxy
      simp only [Prod.mk.injEq, f.injective.eq_iff] at this
      exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)
    · have := h2 x hx y hy hxy
      simp only [Prod.mk.injEq, f.injective.eq_iff] at this
      exact Prod.ext this.1 this.2
    · have := h3 x hx y hy hxy
      simp only [Prod.mk.injEq, f.injective.eq_iff] at this
      exact Prod.ext this.1 this.2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
    · rw [h1 x hx y hy hxy]
    · rw [h2 x hx y hy hxy]
    · rw [h3 x hx y hy hxy]

open Classical in
/-- The pullback of a sub-instance of a renamed instance. -/
noncomputable def pull (f : α ↪ β) (d : GDB α) (r : GDB β) : GDB α :=
  ⟨d.R.filter fun x : α × α × ℚ≥0 => embR f x ∈ r.R,
    d.S1.filter fun x : α × α => embS f x ∈ r.S1,
    d.S2.filter fun x : α × α => embS f x ∈ r.S2⟩

theorem pull_sub (f : α ↪ β) (d : GDB α) (r : GDB β) : (pull f d r).Sub d :=
  ⟨fun _ hx => ((mem_filter_any _).mp hx).1, fun _ hx => ((mem_filter_any _).mp hx).1,
    fun _ hx => ((mem_filter_any _).mp hx).1⟩

theorem map_pull (f : α ↪ β) (d : GDB α) (r : GDB β) (h : r.Sub (d.map f)) :
    (pull f d r).map f = r := by
  obtain ⟨R, S1, S2⟩ := r
  obtain ⟨h1, h2, h3⟩ := h
  simp only [map, pull, mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (h1 hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · ext y
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (h2 hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · ext y
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (h3 hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩

theorem exists_of_sub_map (f : α ↪ β) (d : GDB α) (r : GDB β) (h : r.Sub (d.map f)) :
    ∃ r₀ : GDB α, r₀.Sub d ∧ r₀.map f = r :=
  ⟨pull f d r, pull_sub f d r, map_pull f d r h⟩

theorem isRepair_map_iff (f : α ↪ β) (r d : GDB α) :
    IsRepair (r.map f) (d.map f) ↔ IsRepair r d := by
  constructor
  · rintro ⟨hs, hc, hm⟩
    refine ⟨(sub_map_iff f r d).mp hs, (consistent_map_iff f r).mp hc, fun r' h1 h2 h3 => ?_⟩
    exact map_injective f (hm (r'.map f) ((sub_map_iff f r r').mpr h1)
      ((sub_map_iff f r' d).mpr h2) ((consistent_map_iff f r').mpr h3))
  · rintro ⟨hs, hc, hm⟩
    refine ⟨(sub_map_iff f r d).mpr hs, (consistent_map_iff f r).mpr hc, fun r' h1 h2 h3 => ?_⟩
    obtain ⟨r₀, hr₀, rfl⟩ := exists_of_sub_map f d r' h2
    rw [hm r₀ ((sub_map_iff f r r₀).mp h1) hr₀ ((consistent_map_iff f r₀).mp h3)]

theorem isRepair_map_iff_exists (f : α ↪ β) (r : GDB β) (d : GDB α) :
    IsRepair r (d.map f) ↔ ∃ r₀, IsRepair r₀ d ∧ r₀.map f = r := by
  constructor
  · intro h
    obtain ⟨r₀, hr₀, rfl⟩ := exists_of_sub_map f d r h.1
    exact ⟨r₀, (isRepair_map_iff f r₀ d).mp h, rfl⟩
  · rintro ⟨r₀, h, rfl⟩
    exact (isRepair_map_iff f r₀ d).mpr h

theorem embeddings_map (f : α ↪ β) (d : GDB α) :
    embeddings (d.map f) = (embeddings d).map (embR f) := by
  classical
  ext y
  simp only [embeddings, map, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h1, h2⟩
    refine ⟨x, ⟨hx, ?_, ?_⟩, rfl⟩
    · obtain ⟨z, hz, hze⟩ := h1
      simp only [embS_apply, embR_apply, Prod.mk.injEq, f.injective.eq_iff] at hze
      rw [← hze.1, ← hze.2]
      exact hz
    · obtain ⟨z, hz, hze⟩ := h2
      simp only [embS_apply, embR_apply, Prod.mk.injEq, f.injective.eq_iff] at hze
      rw [← hze.1, ← hze.2]
      exact hz
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩

theorem values_map (f : α ↪ β) (d : GDB α) : values (d.map f) = values d := by
  rw [values, values, embeddings_map, Finset.map_val, Multiset.map_map]
  rfl

theorem embeddings_map_nonempty (f : α ↪ β) (d : GDB α) :
    (embeddings (d.map f)).Nonempty ↔ (embeddings d).Nonempty := by
  rw [embeddings_map, Finset.map_nonempty]

/-- `GLB-CQA(g())` does not depend on the names of the constants. -/
theorem glbCqaEq_map (p : Problem.Param) (f : α ↪ β) (d : GDB α) (v : ℚ) :
    GlbCqaEq p (d.map f) v ↔ GlbCqaEq p d v := by
  have hset : {w : ℚ | ∃ r : GDB β, IsRepair r (d.map f) ∧ p.F (values r) = w} =
      {w : ℚ | ∃ r : GDB α, IsRepair r d ∧ p.F (values r) = w} := by
    ext w
    simp only [Set.mem_ofPred_eq, isRepair_map_iff_exists]
    constructor
    · rintro ⟨r, ⟨r₀, h, rfl⟩, hw⟩
      exact ⟨r₀, h, by rwa [values_map] at hw⟩
    · rintro ⟨r₀, h, hw⟩
      exact ⟨r₀.map f, ⟨r₀, h, rfl⟩, by rwa [values_map]⟩
  rw [GlbCqaEq, GlbCqaEq, hset]
  refine and_congr_left' ⟨fun h r hr => ?_, fun h r hr => ?_⟩
  · exact (embeddings_map_nonempty f r).mp (h _ ((isRepair_map_iff f r d).mpr hr))
  · obtain ⟨r₀, h₀, rfl⟩ := (isRepair_map_iff_exists f r d).mp hr
    exact (embeddings_map_nonempty f r₀).mpr (h r₀ h₀)

/-- A `Problem.DB` as a database instance with constants in `ℕ`. -/
def ofDB (d : Problem.DB) : GDB ℕ := ⟨d.R, d.S1, d.S2⟩

/-- A database instance with constants in `ℕ` as a `Problem.DB`. -/
def toDB (d : GDB ℕ) : Problem.DB := ⟨d.R, d.S1, d.S2⟩

@[simp] theorem toDB_ofDB (d : Problem.DB) : toDB (ofDB d) = d := rfl
@[simp] theorem ofDB_toDB (d : GDB ℕ) : ofDB (toDB d) = d := rfl

theorem isRepair_ofDB (r d : Problem.DB) : IsRepair (ofDB r) (ofDB d) ↔ Problem.IsRepair r d := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r' a b c => congrArg toDB (h3 (ofDB r') a b c)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun r' a b c => congrArg ofDB (h3 (toDB r') a b c)⟩

theorem embeddings_ofDB (d : Problem.DB) : embeddings (ofDB d) = Problem.embeddings d := by
  ext x
  unfold embeddings Problem.embeddings
  rw [mem_filter_any, mem_filter_any]
  rfl

theorem glbCqaEq_ofDB (p : Problem.Param) (d : Problem.DB) (v : ℚ) :
    GlbCqaEq p (ofDB d) v ↔ Problem.GlbCqaEq p d v := by
  have hset : {w : ℚ | ∃ r : GDB ℕ, IsRepair r (ofDB d) ∧ p.F (values r) = w} =
      {w : ℚ | ∃ r : Problem.DB, Problem.IsRepair r d ∧ Problem.queryValue p r = w} := by
    ext w
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, h, hw⟩
      refine ⟨toDB r, (isRepair_ofDB _ _).mp h, ?_⟩
      rw [Problem.queryValue, ← embeddings_ofDB]
      exact hw
    · rintro ⟨r, h, hw⟩
      refine ⟨ofDB r, (isRepair_ofDB _ _).mpr h, ?_⟩
      rw [values, embeddings_ofDB]
      exact hw
  rw [GlbCqaEq, Problem.GlbCqaEq, hset]
  refine and_congr_left' ⟨fun h r hr => ?_, fun h r hr => ?_⟩
  · rw [← embeddings_ofDB]
    exact h _ ((isRepair_ofDB _ _).mpr hr)
  · have := h (toDB r) ((isRepair_ofDB _ _).mp hr)
    rwa [← embeddings_ofDB] at this

end GDB

end Spec

/-! ## The vocabulary -/

namespace FirstOrder

namespace Language

/-- The relational vocabulary of `GLB-CQA(g())` instances. The universe holds four kinds of
elements: constants, `R`-tuples, entries of the target multiset, and bit positions. -/
fo_language glbCqa with gq where
  /-- `rfact t a b`: the `R`-tuple `t` is the fact `R(a, b, q)`, where `q` is the number
  carried by `t` (its numerator and denominator are given by `num` and `den`). -/
  rfact : 3
  /-- `s1 b a`: the fact `S₁(b, a)`. -/
  s1 : 2
  /-- `s2 b a`: the fact `S₂(b, a)`. -/
  s2 : 2
  /-- `rtup t`: `t` is an `R`-tuple. -/
  rtup : 1
  /-- `tgt t`: `t` is an entry of the target multiset `X`. -/
  tgt : 1
  /-- `posn p`: `p` is a bit position. -/
  posn : 1
  /-- `le p p'`: the order of the bit positions (place values increase along it). -/
  le : 2
  /-- `num t p`: the bit at position `p` of the numerator of the number carried by `t`
  is one. -/
  num : 2
  /-- `den t p`: the bit at position `p` of the denominator of the number carried by `t`
  is one. -/
  den : 2

end Language

end FirstOrder

namespace Spec

open FirstOrder Language Structure DescriptiveComplexity

/-- The vocabulary of the problem (it does not depend on the aggregate operator). -/
abbrev L (_q : Problem.Param) : FirstOrder.Language := Language.glbCqa

instance (q : Problem.Param) : (L q).IsRelational :=
  inferInstanceAs (Language.glbCqa.IsRelational)

/-! ## The problem on structures -/

section Sem

variable {A : Type} [Language.glbCqa.Structure A]

fo_predicates Language.glbCqa gq

/-- The numerator carried by an element: the binary number whose one bits are the
positions `p` with `num t p`, place values following the order `le` on positions. -/
noncomputable def numV (t : A) : ℕ := binNum GQLe GQPosn (GQNum t)

/-- The denominator carried by an element, read as `numV` from `den`. -/
noncomputable def denV (t : A) : ℕ := binNum GQLe GQPosn (GQDen t)

/-- The non-negative rational number carried by an element (`n / 0 = 0`, as in
`Problem.Instance.db`). -/
noncomputable def valQ (t : A) : ℚ≥0 := (numV t : ℚ≥0) / (denV t : ℚ≥0)

variable (A)

open Classical in
/-- The database instance of a finite structure, with the elements as constants: the
`R`-facts `R(a, b, valQ t)` for `rfact t a b`, and the `S₁`- and `S₂`-facts. -/
noncomputable def sdb [Fintype A] : GDB A :=
  ⟨(Finset.univ.filter fun x : A × A × A => GQRfact x.1 x.2.1 x.2.2).image
      fun x => (x.2.1, x.2.2, valQ x.1),
    Finset.univ.filter fun x : A × A => GQS1 x.1 x.2,
    Finset.univ.filter fun x : A × A => GQS2 x.1 x.2⟩

open Classical in
/-- The target multiset of a finite structure: the numbers carried by its target entries,
one occurrence per entry. -/
noncomputable def stgt [Fintype A] : Multiset ℚ≥0 :=
  (Finset.univ.filter fun t : A => GQTgt t).val.map valQ

/-- Every `R`-tuple and every target entry has a non-zero denominator (the structure
counterpart of `Problem.Instance.WellFormed`). -/
def DenOK : Prop :=
  (∀ t a b : A, GQRfact t a b → denV t ≠ 0) ∧ ∀ t : A, GQTgt t → denV t ≠ 0

/-- Yes-instances: finite structures whose denominators are non-zero and on whose database
instance `GLB-CQA(g())` returns `F(X)`, `X` being the target multiset. -/
def Holds (p : Problem.Param) : Prop :=
  ∃ _ : Fintype A, DenOK A ∧ GDB.GlbCqaEq p (sdb A) (p.F (stgt A))

variable {A}

theorem mem_sdb_R [Fintype A] (y : A × A × ℚ≥0) :
    y ∈ (sdb A).R ↔ ∃ t a b : A, GQRfact t a b ∧ (a, b, valQ t) = y := by
  classical
  simp only [sdb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

theorem mem_sdb_S1 [Fintype A] (y : A × A) : y ∈ (sdb A).S1 ↔ GQS1 y.1 y.2 := by
  classical
  simp only [sdb, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_sdb_S2 [Fintype A] (y : A × A) : y ∈ (sdb A).S2 ↔ GQS2 y.1 y.2 := by
  classical
  simp only [sdb, Finset.mem_filter, Finset.mem_univ, true_and]

end Sem

section Iso

variable {A B : Type} [Language.glbCqa.Structure A] [Language.glbCqa.Structure B]

theorem relMap_iso₃ (e : A ≃[Language.glbCqa] B) (r : Language.glbCqa.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![e a, e b, e c] := by
  have h := StrongHomClass.map_rel e r ![a, b, c]
  have hv : e ∘ ![a, b, c] = ![e a, e b, e c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

theorem numV_iso (e : A ≃[Language.glbCqa] B) (t : A) : numV (e t) = numV t :=
  (binNum_equiv e.toEquiv (fun a a' => relMap_equiv₂ e gqLe a a')
    (fun a => relMap_equiv₁ e gqPosn a) (fun a => relMap_equiv₂ e gqNum t a)).symm

theorem denV_iso (e : A ≃[Language.glbCqa] B) (t : A) : denV (e t) = denV t :=
  (binNum_equiv e.toEquiv (fun a a' => relMap_equiv₂ e gqLe a a')
    (fun a => relMap_equiv₁ e gqPosn a) (fun a => relMap_equiv₂ e gqDen t a)).symm

theorem valQ_iso (e : A ≃[Language.glbCqa] B) (t : A) : valQ (e t) = valQ t := by
  rw [valQ, valQ, numV_iso e, denV_iso e]

/-- The renaming of constants along an isomorphism. -/
def isoEmb (e : A ≃[Language.glbCqa] B) : A ↪ B := e.toEquiv.toEmbedding

@[simp] theorem isoEmb_apply (e : A ≃[Language.glbCqa] B) (a : A) : isoEmb e a = e a := rfl

theorem sdb_iso (e : A ≃[Language.glbCqa] B) [Fintype A] [Fintype B] :
    sdb B = (sdb A).map (isoEmb e) := by
  have hs : ∀ b : B, e (e.symm b) = b := e.apply_symm_apply
  refine GDB.ext ?_ ?_ ?_
  · ext y
    rw [mem_sdb_R]
    simp only [GDB.map, Finset.mem_map]
    constructor
    · rintro ⟨t, a, b, h, rfl⟩
      refine ⟨(e.symm a, e.symm b, valQ (e.symm t)), (mem_sdb_R _).mpr
        ⟨e.symm t, e.symm a, e.symm b, ?_, rfl⟩, ?_⟩
      · rw [GQRfact, relMap_iso₃ e, hs, hs, hs]
        exact h
      · simp only [GDB.embR_apply, isoEmb_apply]
        rw [hs, hs, ← valQ_iso e, hs]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, a, b, h, rfl⟩ := (mem_sdb_R _).mp hx
      refine ⟨e t, e a, e b, (relMap_iso₃ e gqRfact t a b).mp h, ?_⟩
      simp only [GDB.embR_apply, isoEmb_apply, valQ_iso e]
  · ext y
    rw [mem_sdb_S1]
    simp only [GDB.map, Finset.mem_map]
    constructor
    · intro h
      refine ⟨(e.symm y.1, e.symm y.2), (mem_sdb_S1 _).mpr ?_, ?_⟩
      · rw [GQS1, relMap_equiv₂ e, hs, hs]
        exact h
      · simp only [GDB.embS_apply, isoEmb_apply, hs]
    · rintro ⟨x, hx, rfl⟩
      exact (relMap_equiv₂ e gqS1 x.1 x.2).mp ((mem_sdb_S1 _).mp hx)
  · ext y
    rw [mem_sdb_S2]
    simp only [GDB.map, Finset.mem_map]
    constructor
    · intro h
      refine ⟨(e.symm y.1, e.symm y.2), (mem_sdb_S2 _).mpr ?_, ?_⟩
      · rw [GQS2, relMap_equiv₂ e, hs, hs]
        exact h
      · simp only [GDB.embS_apply, isoEmb_apply, hs]
    · rintro ⟨x, hx, rfl⟩
      exact (relMap_equiv₂ e gqS2 x.1 x.2).mp ((mem_sdb_S2 _).mp hx)

theorem stgt_iso (e : A ≃[Language.glbCqa] B) [Fintype A] [Fintype B] : stgt B = stgt A := by
  classical
  have hf : (Finset.univ.filter fun t : B => GQTgt t) =
      (Finset.univ.filter fun t : A => GQTgt t).map (isoEmb e) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, isoEmb_apply]
    constructor
    · intro h
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      rw [GQTgt, relMap_equiv₁ e, e.apply_symm_apply]
      exact h
    · rintro ⟨a, ha, rfl⟩
      exact (relMap_equiv₁ e gqTgt a).mp ha
  unfold stgt
  convert congrArg (fun s : Finset B => s.val.map valQ) hf using 1
  · simp only [Finset.map_val, Multiset.map_map]
    congr 1
    · funext a
      exact (valQ_iso e a).symm

theorem denOK_iso (e : A ≃[Language.glbCqa] B) (h : DenOK A) : DenOK B := by
  refine ⟨fun t a b hr => ?_, fun t ht => ?_⟩
  · have hr' : GQRfact (e.symm t) (e.symm a) (e.symm b) :=
      (relMap_iso₃ e.symm gqRfact t a b).mp hr
    have := h.1 _ _ _ hr'
    rwa [denV_iso e.symm] at this
  · have ht' : GQTgt (e.symm t) := (relMap_equiv₁ e.symm gqTgt t).mp ht
    have := h.2 _ ht'
    rwa [denV_iso e.symm] at this

theorem holds_iso (e : A ≃[Language.glbCqa] B) (p : Problem.Param) (h : Holds A p) :
    Holds B p := by
  obtain ⟨_, hden, hglb⟩ := h
  let _ : Fintype B := Fintype.ofEquiv A e.toEquiv
  refine ⟨inferInstance, denOK_iso e hden, ?_⟩
  rw [sdb_iso e, GDB.glbCqaEq_map, stgt_iso e]
  exact hglb

end Iso

/-- The problem on finite structures: `GLB-CQA(g())` returns `F(X)` on the encoded
database instance, `X` being the encoded target multiset. -/
def problem (q : Problem.Param) : DecisionProblem (L q) where
  Holds := fun A _ => Holds A q
  iso_invariant := fun e => ⟨holds_iso e q, holds_iso e.symm q⟩

/-! ## The encoding -/

namespace Enc

open Problem

/-- The constants of an instance: the natural numbers in the non-numerical positions of
its facts. -/
def consts (I : Instance) : Finset ℕ :=
  ((I.R.image fun f => f.1) ∪ I.R.image fun f => f.2.1) ∪
  (((I.S1.image fun f => f.1) ∪ I.S1.image fun f => f.2) ∪
  ((I.S2.image fun f => f.1) ∪ I.S2.image fun f => f.2))

/-- The universe of an encoded instance: its constants, its `R`-tuples, one element per
entry of the target list, and `size I + 1` bit positions. -/
abbrev Univ (I : Instance) : Type :=
  {c // c ∈ consts I} ⊕ ({f // f ∈ I.R} ⊕ (Fin I.target.length ⊕ Fin (Problem.size I + 1)))

set_option synthInstance.maxSize 512 in
instance (I : Instance) : DecidableEq (Univ I) := inferInstance

set_option synthInstance.maxSize 512 in
instance (I : Instance) : Fintype (Univ I) := inferInstance

/-- The encoder. Constants, `R`-tuples, target entries and positions are told apart by the
summand they come from; `rfact` links an `R`-tuple to its two constants; `num` and `den`
write the binary digits (`Nat.testBit`) of the numerator and the denominator of an `R`-tuple
or of a target entry, the position of index `p` carrying the digit of place value `2 ^ p`;
`le` is the order of the positions by index. -/
def relBool (I : Instance) : ∀ {n}, Language.glbCqa.Relations n → (Fin n → Univ I) → Bool
  | _, .rfact => fun x =>
    match x 0, x 1, x 2 with
    | Sum.inr (Sum.inl f), Sum.inl a, Sum.inl b => decide (a.1 = f.1.1 ∧ b.1 = f.1.2.1)
    | _, _, _ => false
  | _, .s1 => fun x =>
    match x 0, x 1 with
    | Sum.inl b, Sum.inl a => decide ((b.1, a.1) ∈ I.S1)
    | _, _ => false
  | _, .s2 => fun x =>
    match x 0, x 1 with
    | Sum.inl b, Sum.inl a => decide ((b.1, a.1) ∈ I.S2)
    | _, _ => false
  | _, .rtup => fun x =>
    match x 0 with
    | Sum.inr (Sum.inl _) => true
    | _ => false
  | _, .tgt => fun x =>
    match x 0 with
    | Sum.inr (Sum.inr (Sum.inl _)) => true
    | _ => false
  | _, .posn => fun x =>
    match x 0 with
    | Sum.inr (Sum.inr (Sum.inr _)) => true
    | _ => false
  | _, .le => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inr (Sum.inr p)), Sum.inr (Sum.inr (Sum.inr p')) => decide (p ≤ p')
    | _, _ => false
  | _, .num => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl f), Sum.inr (Sum.inr (Sum.inr p)) => f.1.2.2.1.testBit p
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr (Sum.inr (Sum.inr p)) =>
      (I.target.get j).1.testBit p
    | _, _ => false
  | _, .den => fun x =>
    match x 0, x 1 with
    | Sum.inr (Sum.inl f), Sum.inr (Sum.inr (Sum.inr p)) => f.1.2.2.2.testBit p
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr (Sum.inr (Sum.inr p)) =>
      (I.target.get j).2.testBit p
    | _, _ => false

theorem card_consts_le (I : Instance) :
    (consts I).card ≤ 2 * I.R.card + 2 * I.S1.card + 2 * I.S2.card := by
  unfold consts
  have h1 := Finset.card_image_le (s := I.R) (f := fun f => f.1)
  have h2 := Finset.card_image_le (s := I.R) (f := fun f => f.2.1)
  have h3 := Finset.card_image_le (s := I.S1) (f := fun f => f.1)
  have h4 := Finset.card_image_le (s := I.S1) (f := fun f => f.2)
  have h5 := Finset.card_image_le (s := I.S2) (f := fun f => f.1)
  have h6 := Finset.card_image_le (s := I.S2) (f := fun f => f.2)
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (I.R.image fun f => f.1) (I.R.image fun f => f.2.1)
  have := Finset.card_union_le ((I.S1.image fun f => f.1) ∪ I.S1.image fun f => f.2)
    ((I.S2.image fun f => f.1) ∪ I.S2.image fun f => f.2)
  have := Finset.card_union_le (I.S1.image fun f => f.1) (I.S1.image fun f => f.2)
  have := Finset.card_union_le (I.S2.image fun f => f.1) (I.S2.image fun f => f.2)
  omega

theorem card_le_sum {γ : Type} (s : Finset γ) (g : γ → ℕ) : s.card ≤ s.sum fun x => 1 + g x := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _

theorem length_le_sum {γ : Type} (l : List γ) (g : γ → ℕ) :
    l.length ≤ (l.map fun x => 1 + g x).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem card_univ_le (I : Instance) :
    (consts I).card + I.R.card + I.target.length ≤ 3 * Problem.size I := by
  have hc := card_consts_le I
  have h1 := card_le_sum I.R fun f => bits f.1 + bits f.2.1 + bits f.2.2.1 + bits f.2.2.2
  have h2 := card_le_sum I.S1 fun f => bits f.1 + bits f.2
  have h3 := card_le_sum I.S2 fun f => bits f.1 + bits f.2
  have h4 := length_le_sum I.target fun f => bits f.1 + bits f.2
  simp only [← add_assoc] at h1 h2 h3 h4
  unfold Problem.size
  omega

end Enc

/-- The encoding of instances by `Language.glbCqa`-structures (see `Enc.relBool`). -/
def enc : Encoding Language.glbCqa Problem.Instance where
  size := Problem.size
  Univ := fun I => Enc.Univ I
  deceq := fun I => (inferInstance : DecidableEq (Enc.Univ I))
  fintype := fun I => (inferInstance : Fintype (Enc.Univ I))
  relBool := fun I {_} R => Enc.relBool I R
  card_le := Encoding.linear_bound (c := 4) fun I => by
    have := Enc.card_univ_le I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega

namespace Enc

open Problem

variable {I : Instance}

theorem mem_R1 {f : ℕ × ℕ × ℕ × ℕ} (h : f ∈ I.R) : f.1 ∈ consts I :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun f => f.1) h))

theorem mem_R2 {f : ℕ × ℕ × ℕ × ℕ} (h : f ∈ I.R) : f.2.1 ∈ consts I :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun f => f.2.1) h))

theorem mem_S11 {f : ℕ × ℕ} (h : f ∈ I.S1) : f.1 ∈ consts I :=
  Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun f => f.1) h)))

theorem mem_S12 {f : ℕ × ℕ} (h : f ∈ I.S1) : f.2 ∈ consts I :=
  Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun f => f.2) h)))

theorem mem_S21 {f : ℕ × ℕ} (h : f ∈ I.S2) : f.1 ∈ consts I :=
  Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun f => f.1) h)))

theorem mem_S22 {f : ℕ × ℕ} (h : f ∈ I.S2) : f.2 ∈ consts I :=
  Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun f => f.2) h)))

variable (I) in
/-- The universe element of a constant. -/
def constPt (c : {c // c ∈ consts I}) : enc.Univ I := Sum.inl c

variable (I) in
/-- The universe element of an `R`-tuple. -/
def tupPt (f : {f // f ∈ I.R}) : enc.Univ I := Sum.inr (Sum.inl f)

variable (I) in
/-- The universe element of the entry of index `j` of the target list. -/
def tgtPt (j : Fin I.target.length) : enc.Univ I := Sum.inr (Sum.inr (Sum.inl j))

variable (I) in
/-- The bit position of index `p` (place value `2 ^ p`). -/
def posPt (p : Fin (Problem.size I + 1)) : enc.Univ I := Sum.inr (Sum.inr (Sum.inr p))

theorem rfact_iff (t a b : enc.Univ I) :
    GQRfact t a b ↔ ∃ f : {f // f ∈ I.R}, t = tupPt I f ∧
      a = constPt I ⟨f.1.1, mem_R1 f.2⟩ ∧ b = constPt I ⟨f.1.2.1, mem_R2 f.2⟩ := by
  change relBool I gqRfact ![t, a, b] = true ↔ ∃ f : {f // f ∈ I.R},
    @Eq (Univ I) t (Sum.inr (Sum.inl f)) ∧ @Eq (Univ I) a (Sum.inl ⟨f.1.1, mem_R1 f.2⟩) ∧
      @Eq (Univ I) b (Sum.inl ⟨f.1.2.1, mem_R2 f.2⟩)
  constructor
  · intro h
    rcases t with c | f | j | p <;> rcases a with a | a <;> rcases b with b | b <;>
      simp [relBool] at h
    exact ⟨f, rfl, congrArg Sum.inl (Subtype.ext h.1), congrArg Sum.inl (Subtype.ext h.2)⟩
  · rintro ⟨f, h1, h2, h3⟩
    rw [h1, h2, h3]
    simp [relBool]

theorem s1_iff (b a : enc.Univ I) :
    GQS1 b a ↔ ∃ c c' : {c // c ∈ consts I}, b = constPt I c ∧ a = constPt I c' ∧
      (c.1, c'.1) ∈ I.S1 := by
  change relBool I gqS1 ![b, a] = true ↔ ∃ c c' : {c // c ∈ consts I},
    @Eq (Univ I) b (Sum.inl c) ∧ @Eq (Univ I) a (Sum.inl c') ∧ (c.1, c'.1) ∈ I.S1
  rcases b with b | b <;> rcases a with a | a <;> simp [relBool]

theorem s2_iff (b a : enc.Univ I) :
    GQS2 b a ↔ ∃ c c' : {c // c ∈ consts I}, b = constPt I c ∧ a = constPt I c' ∧
      (c.1, c'.1) ∈ I.S2 := by
  change relBool I gqS2 ![b, a] = true ↔ ∃ c c' : {c // c ∈ consts I},
    @Eq (Univ I) b (Sum.inl c) ∧ @Eq (Univ I) a (Sum.inl c') ∧ (c.1, c'.1) ∈ I.S2
  rcases b with b | b <;> rcases a with a | a <;> simp [relBool]

theorem rtup_iff (t : enc.Univ I) : GQRtup t ↔ ∃ f, t = tupPt I f := by
  change relBool I gqRtup ![t] = true ↔ ∃ f, @Eq (Univ I) t (Sum.inr (Sum.inl f))
  rcases t with c | f | j | p <;> simp [relBool]

theorem tgt_iff (t : enc.Univ I) : GQTgt t ↔ ∃ j, t = tgtPt I j := by
  change relBool I gqTgt ![t] = true ↔ ∃ j, @Eq (Univ I) t (Sum.inr (Sum.inr (Sum.inl j)))
  rcases t with c | f | j | p <;> simp [relBool]

theorem posn_iff (t : enc.Univ I) : GQPosn t ↔ ∃ p, t = posPt I p := by
  change relBool I gqPosn ![t] = true ↔ ∃ p, @Eq (Univ I) t (Sum.inr (Sum.inr (Sum.inr p)))
  rcases t with c | f | j | p <;> simp [relBool]

theorem le_iff (x y : enc.Univ I) :
    GQLe x y ↔ ∃ p p', x = posPt I p ∧ y = posPt I p' ∧ p ≤ p' := by
  change relBool I gqLe ![x, y] = true ↔ ∃ p p', @Eq (Univ I) x (Sum.inr (Sum.inr (Sum.inr p))) ∧
    @Eq (Univ I) y (Sum.inr (Sum.inr (Sum.inr p'))) ∧ p ≤ p'
  rcases x with c | f | j | p <;> rcases y with c' | f' | j' | p' <;> simp [relBool]

theorem le_posPt (p p' : Fin (Problem.size I + 1)) : GQLe (posPt I p) (posPt I p') ↔ p ≤ p' :=
  decide_eq_true_iff

theorem num_typed (x y : enc.Univ I) (h : GQNum x y) :
    ((∃ f, x = tupPt I f) ∨ ∃ j, x = tgtPt I j) ∧ ∃ p, y = posPt I p := by
  change relBool I gqNum ![x, y] = true at h
  change ((∃ f, @Eq (Univ I) x (Sum.inr (Sum.inl f))) ∨
    ∃ j, @Eq (Univ I) x (Sum.inr (Sum.inr (Sum.inl j)))) ∧
      ∃ p, @Eq (Univ I) y (Sum.inr (Sum.inr (Sum.inr p)))
  rcases x with c | f | j | p <;> rcases y with c' | f' | j' | p' <;> simp [relBool] at h ⊢

theorem den_typed (x y : enc.Univ I) (h : GQDen x y) :
    ((∃ f, x = tupPt I f) ∨ ∃ j, x = tgtPt I j) ∧ ∃ p, y = posPt I p := by
  change relBool I gqDen ![x, y] = true at h
  change ((∃ f, @Eq (Univ I) x (Sum.inr (Sum.inl f))) ∨
    ∃ j, @Eq (Univ I) x (Sum.inr (Sum.inr (Sum.inl j)))) ∧
      ∃ p, @Eq (Univ I) y (Sum.inr (Sum.inr (Sum.inr p)))
  rcases x with c | f | j | p <;> rcases y with c' | f' | j' | p' <;> simp [relBool] at h ⊢

/-- The positions of an encoded instance, enumerated in increasing order. -/
theorem binEnum : BinEnum (GQLe (A := enc.Univ I)) GQPosn (posPt I) where
  injective := fun p p' h => by
    exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))
  posn_iff := posn_iff
  le_iff := le_posPt

theorem lt_of_bits_le {n : ℕ} (h : bits n ≤ Problem.size I) : n < 2 ^ (Problem.size I + 1) := by
  have h1 : Nat.size n ≤ Problem.size I + 1 := by
    have : Nat.size n ≤ bits n := le_max_right _ _
    omega
  exact Nat.size_le.mp h1

theorem bits_R (f : {f // f ∈ I.R}) :
    bits f.1.2.2.1 ≤ Problem.size I ∧ bits f.1.2.2.2 ≤ Problem.size I := by
  have h := Finset.single_le_sum (f := fun f : ℕ × ℕ × ℕ × ℕ =>
    1 + bits f.1 + bits f.2.1 + bits f.2.2.1 + bits f.2.2.2) (fun _ _ => Nat.zero_le _) f.2
  unfold Problem.size
  omega

theorem bits_target (j : Fin I.target.length) :
    bits (I.target.get j).1 ≤ Problem.size I ∧ bits (I.target.get j).2 ≤ Problem.size I := by
  have hmem : (fun f : ℕ × ℕ => 1 + bits f.1 + bits f.2) (I.target.get j) ∈
      I.target.map fun f => 1 + bits f.1 + bits f.2 :=
    List.mem_map_of_mem (List.get_mem _ _)
  have h := List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
  unfold Problem.size
  simp only at h
  omega

@[simp] theorem numV_tupPt (f : {f // f ∈ I.R}) : numV (tupPt I f) = f.1.2.2.1 :=
  binEnum.binNum_eq_of_testBit _ (lt_of_bits_le (bits_R f).1) _ fun _ => Iff.rfl

@[simp] theorem denV_tupPt (f : {f // f ∈ I.R}) : denV (tupPt I f) = f.1.2.2.2 :=
  binEnum.binNum_eq_of_testBit _ (lt_of_bits_le (bits_R f).2) _ fun _ => Iff.rfl

@[simp] theorem numV_tgtPt (j : Fin I.target.length) : numV (tgtPt I j) = (I.target.get j).1 :=
  binEnum.binNum_eq_of_testBit _ (lt_of_bits_le (bits_target j).1) _ fun _ => Iff.rfl

@[simp] theorem denV_tgtPt (j : Fin I.target.length) : denV (tgtPt I j) = (I.target.get j).2 :=
  binEnum.binNum_eq_of_testBit _ (lt_of_bits_le (bits_target j).2) _ fun _ => Iff.rfl

/-- An injection of an encoded universe into `ℕ` that sends each constant to itself (the
other elements are sent above every constant). -/
noncomputable def jfun (I : Instance) (x : Univ I) : ℕ :=
  match x with
  | Sum.inl c => c.1
  | Sum.inr y => (consts I).sup id + 1 + (Fintype.equivFin _ y).1

theorem jfun_injective (I : Instance) : Function.Injective (jfun I) := by
  have hle : ∀ c : {c // c ∈ consts I}, c.1 ≤ (consts I).sup id := fun c =>
    Finset.le_sup (f := id) c.2
  rintro (c | y) (c' | y') h <;> simp only [jfun] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have := hle c
    omega
  · have := hle c'
    omega
  · have h' : (Fintype.equivFin ({f // f ∈ I.R} ⊕ (Fin I.target.length ⊕
        Fin (Problem.size I + 1))) y).1 = (Fintype.equivFin _ y').1 := by omega
    exact congrArg Sum.inr ((Fintype.equivFin _).injective (Fin.ext h'))

/-- `jfun` as an embedding of the encoded universe. -/
noncomputable def jemb (I : Instance) : enc.Univ I ↪ ℕ := ⟨jfun I, jfun_injective I⟩

@[simp] theorem jemb_constPt (c : {c // c ∈ consts I}) : jemb I (constPt I c) = c.1 := rfl

theorem valQ_tupPt (f : {f // f ∈ I.R}) :
    valQ (tupPt I f) = (f.1.2.2.1 : ℚ≥0) / (f.1.2.2.2 : ℚ≥0) := by
  rw [valQ, numV_tupPt, denV_tupPt]

theorem valQ_tgtPt (j : Fin I.target.length) :
    valQ (tgtPt I j) = ((I.target.get j).1 : ℚ≥0) / ((I.target.get j).2 : ℚ≥0) := by
  rw [valQ, numV_tgtPt, denV_tgtPt]

/-- The database instance of an encoded instance, with its constants renamed back to
natural numbers, is the database instance of the instance. -/
theorem sdb_map (I : Instance) : (sdb (enc.Univ I)).map (jemb I) = GDB.ofDB I.db := by
  refine GDB.ext ?_ ?_ ?_
  · ext y
    simp only [GDB.map, GDB.ofDB, Instance.db, Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, a, b, h, rfl⟩ := (mem_sdb_R x).mp hx
      obtain ⟨f, rfl, rfl, rfl⟩ := (rfact_iff t a b).mp h
      exact ⟨f.1, f.2, by simp [valQ_tupPt]⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨_, (mem_sdb_R _).mpr ⟨tupPt I ⟨f, hf⟩, constPt I ⟨f.1, mem_R1 hf⟩,
        constPt I ⟨f.2.1, mem_R2 hf⟩, (rfact_iff _ _ _).mpr ⟨⟨f, hf⟩, rfl, rfl, rfl⟩, rfl⟩, ?_⟩
      simp [valQ_tupPt]
  · ext y
    simp only [GDB.map, GDB.ofDB, Instance.db, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, c', h1, h2, h⟩ := (s1_iff x.1 x.2).mp ((mem_sdb_S1 x).mp hx)
      simpa [h1, h2] using h
    · intro hy
      refine ⟨(constPt I ⟨y.1, mem_S11 hy⟩, constPt I ⟨y.2, mem_S12 hy⟩),
        (mem_sdb_S1 _).mpr ((s1_iff _ _).mpr ⟨_, _, rfl, rfl, hy⟩), ?_⟩
      simp
  · ext y
    simp only [GDB.map, GDB.ofDB, Instance.db, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, c', h1, h2, h⟩ := (s2_iff x.1 x.2).mp ((mem_sdb_S2 x).mp hx)
      simpa [h1, h2] using h
    · intro hy
      refine ⟨(constPt I ⟨y.1, mem_S21 hy⟩, constPt I ⟨y.2, mem_S22 hy⟩),
        (mem_sdb_S2 _).mpr ((s2_iff _ _).mpr ⟨_, _, rfl, rfl, hy⟩), ?_⟩
      simp

end Enc

theorem stgt_eq_of {A : Type} [Language.glbCqa.Structure A] [Fintype A] (s : Finset A)
    (hs : ∀ t, t ∈ s ↔ GQTgt t) : stgt A = s.val.map valQ := by
  unfold stgt
  congr 2
  ext t
  rw [mem_filter_any, hs]
  simp

theorem list_ofFn_get_map {γ δ : Type} (l : List γ) (g : γ → δ) :
    List.ofFn (fun j => g (l.get j)) = l.map g := by
  change List.ofFn (g ∘ l.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

namespace Enc

open Problem

variable {I : Instance}

theorem tgtPt_injective : Function.Injective (tgtPt I) := fun _ _ h =>
  Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))

/-- The target multiset of an encoded instance is the target multiset of the instance. -/
theorem stgt_enc (I : Instance) : stgt (enc.Univ I) = I.targetMultiset := by
  rw [stgt_eq_of (Finset.univ.map ⟨tgtPt I, tgtPt_injective⟩) fun t => by
    simp [tgt_iff, eq_comm] ]
  rw [Finset.map_val, Multiset.map_map, Instance.targetMultiset]
  simp only [Function.comp_def, Function.Embedding.coeFn_mk, valQ_tgtPt]
  rw [Fin.univ_val_map]
  exact congrArg _ (list_ofFn_get_map I.target fun f => (f.1 : ℚ≥0) / (f.2 : ℚ≥0))

theorem denOK_enc (I : Instance) : DenOK (enc.Univ I) ↔ I.WellFormed := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · have := h1 _ _ _ ((rfact_iff (tupPt I ⟨f, hf⟩) (constPt I ⟨f.1, mem_R1 hf⟩)
        (constPt I ⟨f.2.1, mem_R2 hf⟩)).mpr ⟨⟨f, hf⟩, rfl, rfl, rfl⟩)
      rwa [denV_tupPt] at this
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
      have := h2 (tgtPt I j) ((tgt_iff _).mpr ⟨j, rfl⟩)
      rwa [denV_tgtPt] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun t a b h => ?_, fun t h => ?_⟩
    · obtain ⟨f, rfl, -, -⟩ := (rfact_iff t a b).mp h
      rw [denV_tupPt]
      exact h1 f.1 f.2
    · obtain ⟨j, rfl⟩ := (tgt_iff t).mp h
      rw [denV_tgtPt]
      exact h2 _ (List.get_mem _ _)

/-- On encoded instances, the problem on structures is `Problem.IsYes`. -/
theorem holds_enc (p : Problem.Param) (I : Instance) :
    Holds (enc.Univ I) p ↔ Problem.IsYes p I := by
  constructor
  · rintro ⟨inst, hden, hglb⟩
    have hinst : inst = enc.fintype I := Subsingleton.elim _ _
    subst hinst
    refine ⟨(denOK_enc I).mp hden, ?_⟩
    rw [← GDB.glbCqaEq_ofDB, ← sdb_map, GDB.glbCqaEq_map, ← stgt_enc]
    exact hglb
  · rintro ⟨hwf, hglb⟩
    refine ⟨inferInstance, (denOK_enc I).mpr hwf, ?_⟩
    rw [← GDB.glbCqaEq_map p (jemb I), sdb_map, GDB.glbCqaEq_ofDB, stgt_enc]
    exact hglb

end Enc

/-! ## Well-formedness -/

section WF

variable {A : Type} [Language.glbCqa.Structure A]

/-- An element is a constant when it is neither an `R`-tuple, nor a target entry, nor a
position. -/
def IsConst (x : A) : Prop := ¬GQRtup x ∧ ¬GQTgt x ∧ ¬GQPosn x

variable (A) in
/-- Well-formed structures: the three marked kinds of elements (`R`-tuples, target entries,
positions) are disjoint, the other elements being the constants; every `R`-tuple is linked by
`rfact` to exactly one pair of constants, and `rfact` relates nothing else; `s1` and `s2`
relate constants; `num` and `den` relate an `R`-tuple or a target entry to a position; `le` is
a linear order on the positions and relates nothing else. -/
structure WF : Prop where
  sorts : ∀ x : A, ¬(GQRtup x ∧ GQTgt x) ∧ ¬(GQRtup x ∧ GQPosn x) ∧ ¬(GQTgt x ∧ GQPosn x)
  rfact_typed : ∀ t a b : A, GQRfact t a b → GQRtup t ∧ IsConst a ∧ IsConst b
  rtup_total : ∀ t : A, GQRtup t → ∃ a b : A, GQRfact t a b
  rfact_fun : ∀ t a b a₂ b₂ : A, GQRfact t a b ∧ GQRfact t a₂ b₂ → a = a₂ ∧ b = b₂
  s1_typed : ∀ b a : A, GQS1 b a → IsConst b ∧ IsConst a
  s2_typed : ∀ b a : A, GQS2 b a → IsConst b ∧ IsConst a
  num_typed : ∀ t p : A, GQNum t p → (GQRtup t ∨ GQTgt t) ∧ GQPosn p
  den_typed : ∀ t p : A, GQDen t p → (GQRtup t ∨ GQTgt t) ∧ GQPosn p
  le_typed : ∀ p p₂ : A, GQLe p p₂ → GQPosn p ∧ GQPosn p₂
  le_refl : ∀ p : A, GQPosn p → GQLe p p
  le_trans : ∀ p p₂ p₃ : A, GQLe p p₂ ∧ GQLe p₂ p₃ → GQLe p p₃
  le_antisymm : ∀ p p₂ : A, GQLe p p₂ ∧ GQLe p₂ p → p = p₂
  le_total : ∀ p p₂ : A, GQPosn p ∧ GQPosn p₂ → GQLe p p₂ ∨ GQLe p₂ p

end WF

/-- The kinds are disjoint. -/
noncomputable def wfSorts : Language.glbCqa.Sentence :=
  fo% ∀ x, ¬ (gqRtup(x) ∧ gqTgt(x)) ∧ ¬ (gqRtup(x) ∧ gqPosn(x)) ∧ ¬ (gqTgt(x) ∧ gqPosn(x))

/-- `rfact` links an `R`-tuple to two constants. -/
noncomputable def wfRfactTyped : Language.glbCqa.Sentence :=
  fo% ∀ t a b, gqRfact(t, a, b) → gqRtup(t) ∧
    (¬ gqRtup(a) ∧ ¬ gqTgt(a) ∧ ¬ gqPosn(a)) ∧ (¬ gqRtup(b) ∧ ¬ gqTgt(b) ∧ ¬ gqPosn(b))

/-- Every `R`-tuple is linked to some pair of constants. -/
noncomputable def wfRtupTotal : Language.glbCqa.Sentence :=
  fo% ∀ t, gqRtup(t) → ∃ a b, gqRfact(t, a, b)

/-- Every `R`-tuple is linked to at most one pair of constants. -/
noncomputable def wfRfactFun : Language.glbCqa.Sentence :=
  fo% ∀ t a b a₂ b₂, gqRfact(t, a, b) ∧ gqRfact(t, a₂, b₂) → a ≐ a₂ ∧ b ≐ b₂

/-- `s1` relates constants. -/
noncomputable def wfS1Typed : Language.glbCqa.Sentence :=
  fo% ∀ b a, gqS1(b, a) →
    (¬ gqRtup(b) ∧ ¬ gqTgt(b) ∧ ¬ gqPosn(b)) ∧ (¬ gqRtup(a) ∧ ¬ gqTgt(a) ∧ ¬ gqPosn(a))

/-- `s2` relates constants. -/
noncomputable def wfS2Typed : Language.glbCqa.Sentence :=
  fo% ∀ b a, gqS2(b, a) →
    (¬ gqRtup(b) ∧ ¬ gqTgt(b) ∧ ¬ gqPosn(b)) ∧ (¬ gqRtup(a) ∧ ¬ gqTgt(a) ∧ ¬ gqPosn(a))

/-- `num` relates an `R`-tuple or a target entry to a position. -/
noncomputable def wfNumTyped : Language.glbCqa.Sentence :=
  fo% ∀ t p, gqNum(t, p) → (gqRtup(t) ∨ gqTgt(t)) ∧ gqPosn(p)

/-- `den` relates an `R`-tuple or a target entry to a position. -/
noncomputable def wfDenTyped : Language.glbCqa.Sentence :=
  fo% ∀ t p, gqDen(t, p) → (gqRtup(t) ∨ gqTgt(t)) ∧ gqPosn(p)

/-- `le` relates positions. -/
noncomputable def wfLeTyped : Language.glbCqa.Sentence :=
  fo% ∀ p p₂, gqLe(p, p₂) → gqPosn(p) ∧ gqPosn(p₂)

/-- `le` is reflexive on positions. -/
noncomputable def wfLeRefl : Language.glbCqa.Sentence :=
  fo% ∀ p, gqPosn(p) → gqLe(p, p)

/-- `le` is transitive. -/
noncomputable def wfLeTrans : Language.glbCqa.Sentence :=
  fo% ∀ p p₂ p₃, gqLe(p, p₂) ∧ gqLe(p₂, p₃) → gqLe(p, p₃)

/-- `le` is antisymmetric. -/
noncomputable def wfLeAntisymm : Language.glbCqa.Sentence :=
  fo% ∀ p p₂, gqLe(p, p₂) ∧ gqLe(p₂, p) → p ≐ p₂

/-- `le` is total on positions. -/
noncomputable def wfLeTotal : Language.glbCqa.Sentence :=
  fo% ∀ p p₂, gqPosn(p) ∧ gqPosn(p₂) → gqLe(p, p₂) ∨ gqLe(p₂, p)

/-- The well-formedness sentence: the conjunction of the clauses above (see `WF`). -/
noncomputable def wfSentence (_q : Problem.Param) : (L _q).Sentence :=
  wfSorts ⊓ wfRfactTyped ⊓ wfRtupTotal ⊓ wfRfactFun ⊓ wfS1Typed ⊓ wfS2Typed ⊓ wfNumTyped ⊓
    wfDenTyped ⊓ wfLeTyped ⊓ wfLeRefl ⊓ wfLeTrans ⊓ wfLeAntisymm ⊓ wfLeTotal

/-- The well-formed structures. -/
noncomputable def wellFormed (q : Problem.Param) : DecisionProblem (L q) :=
  DecisionProblem.ofSentence (wfSentence q)

section RealizeWF

variable {A : Type} [Language.glbCqa.Structure A]

theorem realize_wfSentence (q : Problem.Param) : A ⊨ wfSentence q ↔ WF A := by
  simp only [wfSentence, wfSorts, wfRfactTyped, wfRtupTotal, wfRfactFun, wfS1Typed, wfS2Typed,
    wfNumTyped, wfDenTyped, wfLeTyped, wfLeRefl, wfLeTrans, wfLeAntisymm, wfLeTotal,
    Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_sup, Formula.realize_not, Formula.realize_rel₁,
    Formula.realize_rel₂, realize_rel₃, Formula.realize_equal, Term.realize_var, Sum.elim_inr,
    Sum.elim_inl]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    exact ⟨fun x => h1 ![x], fun t a b => h2 ![t, a, b],
      fun t ht => (h3 ![t] ht).elim fun i hi => ⟨i 0, i 1, hi⟩,
      fun t a b a₂ b₂ => h4 ![t, a, b, a₂, b₂], fun b a => h5 ![b, a], fun b a => h6 ![b, a],
      fun t p => h7 ![t, p], fun t p => h8 ![t, p], fun p p₂ => h9 ![p, p₂],
      fun p => h10 ![p], fun p p₂ p₃ => h11 ![p, p₂, p₃], fun p p₂ => h12 ![p, p₂],
      fun p p₂ => h13 ![p, p₂]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fun i => h1 (i 0), fun i => h2 (i 0) (i 1) (i 2)⟩,
      fun i h => (h3 (i 0) h).elim fun a ⟨b, hb⟩ => ⟨![a, b], hb⟩⟩,
      fun i => h4 (i 0) (i 1) (i 2) (i 3) (i 4)⟩, fun i => h5 (i 0) (i 1)⟩,
      fun i => h6 (i 0) (i 1)⟩, fun i => h7 (i 0) (i 1)⟩, fun i => h8 (i 0) (i 1)⟩,
      fun i => h9 (i 0) (i 1)⟩, fun i => h10 (i 0)⟩, fun i => h11 (i 0) (i 1) (i 2)⟩,
      fun i => h12 (i 0) (i 1)⟩, fun i => h13 (i 0) (i 1)⟩

end RealizeWF

namespace Enc

open Problem

variable {I : Instance}

theorem isConst_constPt (c : {c // c ∈ consts I}) : IsConst (constPt I c) :=
  ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem tupPt_injective : Function.Injective (tupPt I) := fun _ _ h =>
  Sum.inl_injective (Sum.inr_injective h)

/-- Encoded instances are well formed. -/
theorem wf_enc (I : Instance) : WF (enc.Univ I) where
  sorts x := by
    change ¬(relBool I gqRtup ![x] = true ∧ relBool I gqTgt ![x] = true) ∧
      ¬(relBool I gqRtup ![x] = true ∧ relBool I gqPosn ![x] = true) ∧
      ¬(relBool I gqTgt ![x] = true ∧ relBool I gqPosn ![x] = true)
    rcases x with c | f | j | p <;> simp [relBool]
  rfact_typed t a b h := by
    obtain ⟨f, rfl, rfl, rfl⟩ := (rfact_iff t a b).mp h
    exact ⟨(rtup_iff _).mpr ⟨f, rfl⟩, isConst_constPt _, isConst_constPt _⟩
  rtup_total t h := by
    obtain ⟨f, rfl⟩ := (rtup_iff t).mp h
    exact ⟨_, _, (rfact_iff _ _ _).mpr ⟨f, rfl, rfl, rfl⟩⟩
  rfact_fun t a b a₂ b₂ h := by
    obtain ⟨f, rfl, rfl, rfl⟩ := (rfact_iff _ a b).mp h.1
    obtain ⟨f', hf, rfl, rfl⟩ := (rfact_iff _ a₂ b₂).mp h.2
    obtain rfl := tupPt_injective hf
    exact ⟨rfl, rfl⟩
  s1_typed b a h := by
    obtain ⟨c, c', rfl, rfl, -⟩ := (s1_iff b a).mp h
    exact ⟨isConst_constPt _, isConst_constPt _⟩
  s2_typed b a h := by
    obtain ⟨c, c', rfl, rfl, -⟩ := (s2_iff b a).mp h
    exact ⟨isConst_constPt _, isConst_constPt _⟩
  num_typed t p h := by
    obtain ⟨h1, ⟨q, rfl⟩⟩ := num_typed t p h
    refine ⟨?_, (posn_iff _).mpr ⟨q, rfl⟩⟩
    rcases h1 with ⟨f, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ((rtup_iff _).mpr ⟨f, rfl⟩)
    · exact Or.inr ((tgt_iff _).mpr ⟨j, rfl⟩)
  den_typed t p h := by
    obtain ⟨h1, ⟨q, rfl⟩⟩ := den_typed t p h
    refine ⟨?_, (posn_iff _).mpr ⟨q, rfl⟩⟩
    rcases h1 with ⟨f, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ((rtup_iff _).mpr ⟨f, rfl⟩)
    · exact Or.inr ((tgt_iff _).mpr ⟨j, rfl⟩)
  le_typed p p₂ h := by
    obtain ⟨a, b, rfl, rfl, -⟩ := (le_iff p p₂).mp h
    exact ⟨(posn_iff _).mpr ⟨a, rfl⟩, (posn_iff _).mpr ⟨b, rfl⟩⟩
  le_refl p h := by
    obtain ⟨a, rfl⟩ := (posn_iff p).mp h
    exact (le_posPt a a).mpr le_rfl
  le_trans p p₂ p₃ h := by
    obtain ⟨a, b, rfl, rfl, hab⟩ := (le_iff _ _).mp h.1
    obtain ⟨b', c, hb, rfl, hbc⟩ := (le_iff _ _).mp h.2
    obtain rfl := binEnum.injective hb
    exact (le_posPt a c).mpr (hab.trans hbc)
  le_antisymm p p₂ h := by
    obtain ⟨a, b, rfl, rfl, hab⟩ := (le_iff _ _).mp h.1
    rw [le_antisymm hab ((le_posPt b a).mp h.2)]
  le_total p p₂ h := by
    obtain ⟨a, rfl⟩ := (posn_iff _).mp h.1
    obtain ⟨b, rfl⟩ := (posn_iff _).mp h.2
    rcases le_total a b with hab | hba
    · exact Or.inl ((le_posPt a b).mpr hab)
    · exact Or.inr ((le_posPt b a).mpr hba)

end Enc

/-- The encoding of instances (it does not depend on the aggregate operator); see
`Enc.relBool` for the encoder. -/
def encoding (_q : Problem.Param) : Encoding (L _q) Problem.Instance := enc

theorem encoding_size (q : Problem.Param) : (encoding q).size = Problem.size := rfl

/-- The encoding is faithful: an instance is a yes-instance exactly when its encoding is
well formed and a yes-instance of `problem q`. -/
theorem faithful (q : Problem.Param) :
    (encoding q).Faithful (Problem.IsYes q) (wellFormed q ⊓ problem q) := fun I =>
  ⟨fun h => ⟨(realize_wfSentence q).mpr (Enc.wf_enc I), (Enc.holds_enc q I).mpr h⟩,
    fun h => (Enc.holds_enc q I).mp h.2⟩

/-! ## The decoding -/

section BinSum

variable {A : Type} {Le : A → A → Prop} {Posn : A → Prop}

theorem bitRank_eq_card' (p : A) (s : Finset A) (hs : ∀ q, q ∈ s ↔ Posn q ∧ Le q p ∧ q ≠ p) :
    bitRank Le Posn p = s.card := by
  rw [bitRank, show {q | Posn q ∧ Le q p ∧ q ≠ p} = (s : Set A) by ext q; simp [hs],
    Set.ncard_coe_finset]

theorem binNum_eq_sum' (b : A → Prop) (s : Finset A) (hs : ∀ p, p ∈ s ↔ Posn p ∧ b p)
    (rk : A → ℕ) (hrk : ∀ p, rk p = bitRank Le Posn p) :
    binNum Le Posn b = ∑ p ∈ s, 2 ^ rk p := by
  rw [binNum, show {p | Posn p ∧ b p} = (s : Set A) by ext p; simp [hs], finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun p _ => by rw [hrk]

end BinSum

namespace Dec

variable (S : FinPresentation Language.glbCqa)

/-- The rank of a position of a presented structure: the number of positions strictly below
it. -/
def rankB (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun q =>
    S.relBool gqPosn ![q] = true ∧ S.relBool gqLe ![q, p] = true ∧ q ≠ p).card

/-- The number written by the binary relation `r` (`num` or `den`) at an element of a
presented structure: `∑ 2 ^ rank` over the positions `p` with `r t p`. -/
def numB (r : Language.glbCqa.Relations 2) (t : Fin S.card) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => S.relBool gqPosn ![p] = true ∧ S.relBool r ![t, p] = true),
    2 ^ rankB S p

/-- The decoder: the constants are the elements of the presented structure, numbered by their
index; every `rfact t a b` gives the `R`-tuple `(a, b, n, d)` with `n` and `d` the numbers
written by `num` and `den` at `t`; `s1` and `s2` give the `S₁`- and `S₂`-facts; the target
list has one entry `(n, d)` per element marked `tgt`, in index order. -/
def decode : Problem.Instance where
  R := (Finset.univ.filter fun x : Fin S.card × Fin S.card × Fin S.card =>
      S.relBool gqRfact ![x.1, x.2.1, x.2.2] = true).image
    fun x => ((x.2.1 : ℕ), (x.2.2 : ℕ), numB S gqNum x.1, numB S gqDen x.1)
  S1 := (Finset.univ.filter fun x : Fin S.card × Fin S.card =>
      S.relBool gqS1 ![x.1, x.2] = true).image fun x => ((x.1 : ℕ), (x.2 : ℕ))
  S2 := (Finset.univ.filter fun x : Fin S.card × Fin S.card =>
      S.relBool gqS2 ![x.1, x.2] = true).image fun x => ((x.1 : ℕ), (x.2 : ℕ))
  target := ((List.finRange S.card).filter fun t => S.relBool gqTgt ![t]).map
    fun t => (numB S gqNum t, numB S gqDen t)

theorem rankB_eq (p : Fin S.card) : rankB S p = bitRank (GQLe (A := Fin S.card)) GQPosn p :=
  (bitRank_eq_card' p _ fun q => by rw [mem_filter_any]; simp [GQPosn, GQLe]).symm

theorem numB_num (t : Fin S.card) : numB S gqNum t = numV t :=
  (binNum_eq_sum' _ _ (fun p => by rw [mem_filter_any]; simp [GQPosn, GQNum]) _
    (rankB_eq S)).symm

theorem numB_den (t : Fin S.card) : numB S gqDen t = denV t :=
  (binNum_eq_sum' _ _ (fun p => by rw [mem_filter_any]; simp [GQPosn, GQDen]) _
    (rankB_eq S)).symm

theorem sdb_map :
    (sdb (Fin S.card)).map Fin.valEmbedding = GDB.ofDB (decode S).db := by
  refine GDB.ext ?_ ?_ ?_
  · ext y
    simp only [GDB.map, GDB.ofDB, Problem.Instance.db, decode, Finset.mem_map, Finset.mem_image,
      mem_sdb_R]
    constructor
    · rintro ⟨x, ⟨t, a, b, h, rfl⟩, rfl⟩
      refine ⟨_, ⟨(t, a, b), ?_, rfl⟩, ?_⟩
      · rw [mem_filter_any]
        exact ⟨Finset.mem_univ _, h⟩
      · simp [valQ, numB_num, numB_den]
    · rintro ⟨f, ⟨x, hx, rfl⟩, rfl⟩
      rw [mem_filter_any] at hx
      exact ⟨_, ⟨x.1, x.2.1, x.2.2, hx.2, rfl⟩, by simp [valQ, numB_num, numB_den]⟩
  · ext y
    simp only [GDB.map, GDB.ofDB, Problem.Instance.db, decode, Finset.mem_map, Finset.mem_image,
      mem_sdb_S1]
    constructor
    · rintro ⟨x, h, rfl⟩
      exact ⟨x, by rw [mem_filter_any]; exact ⟨Finset.mem_univ _, h⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_filter_any] at hx
      exact ⟨x, hx.2, rfl⟩
  · ext y
    simp only [GDB.map, GDB.ofDB, Problem.Instance.db, decode, Finset.mem_map, Finset.mem_image,
      mem_sdb_S2]
    constructor
    · rintro ⟨x, h, rfl⟩
      exact ⟨x, by rw [mem_filter_any]; exact ⟨Finset.mem_univ _, h⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_filter_any] at hx
      exact ⟨x, hx.2, rfl⟩

theorem stgt_dec : stgt (Fin S.card) = (decode S).targetMultiset := by
  rw [stgt_eq_of (Finset.univ.filter fun t => S.relBool gqTgt ![t] = true) fun t => by
    rw [mem_filter_any]; simp [GQTgt] ]
  rw [Problem.Instance.targetMultiset, decode, List.map_map, Finset.filter_val, Fin.univ_def]
  simp only [Multiset.filter_coe, Multiset.map_coe, Bool.decide_eq_true]
  congr 1
  simp [Function.comp_def, valQ, numB_num, numB_den]

theorem denOK_dec : DenOK (Fin S.card) ↔ (decode S).WellFormed := by
  simp only [DenOK, Problem.Instance.WellFormed, decode, Finset.mem_image, List.mem_map,
    List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro f ⟨x, hx, rfl⟩
      rw [mem_filter_any] at hx
      rw [numB_den]
      exact h1 _ _ _ hx.2
    · rintro f ⟨t, ht, rfl⟩
      rw [numB_den]
      exact h2 t ht
  · rintro ⟨h1, h2⟩
    refine ⟨fun t a b h => ?_, fun t h => ?_⟩
    · have := h1 _ ⟨(t, a, b), by rw [mem_filter_any]; exact ⟨Finset.mem_univ _, h⟩, rfl⟩
      rwa [numB_den] at this
    · have := h2 _ ⟨t, h, rfl⟩
      rwa [numB_den] at this

theorem decode_sound (p : Problem.Param) :
    Problem.IsYes p (decode S) ↔ Holds (Fin S.card) p := by
  constructor
  · rintro ⟨hwf, hglb⟩
    refine ⟨inferInstance, (denOK_dec S).mpr hwf, ?_⟩
    rw [← GDB.glbCqaEq_map p Fin.valEmbedding, sdb_map, GDB.glbCqaEq_ofDB, stgt_dec]
    exact hglb
  · rintro ⟨inst, hden, hglb⟩
    have hinst : inst = Fin.fintype S.card := Subsingleton.elim _ _
    subst hinst
    refine ⟨(denOK_dec S).mp hden, ?_⟩
    rw [← GDB.glbCqaEq_ofDB, ← sdb_map, GDB.glbCqaEq_map, ← stgt_dec]
    exact hglb

end Dec

/-- The decoding of structures into instances: every presented structure decodes (`Dec.decode`),
to an instance that is a yes-instance exactly when the structure is one. -/
def decoding (q : Problem.Param) : Decoding (L q) (wellFormed q) (Problem.IsYes q) (problem q) where
  dec := fun S => some (Dec.decode S)
  sound := fun S I hI => by
    rw [Option.mem_def, Option.some.injEq] at hI
    subst hI
    exact Dec.decode_sound S q
  total := fun _ _ _ => rfl

end Spec

/-- **Lemma 7.2**: for every aggregate operator with a descending chain, `GLB-CQA(g())` for
`g() := AGG(r) ← R(x̲, y, r), S₁(y̲, x), S₂(y̲, x)` is NL-hard (on well-formed structures). -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NL.Hard (Spec.wellFormed q ⊓ Spec.problem q)
