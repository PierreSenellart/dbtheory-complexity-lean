import Problem
import DescriptiveComplexity.Decoding
import DescriptiveComplexity.Numbers.BinEnum
import DescriptiveComplexity.Hierarchy

/-!
# Theorem 7.9 on finite structures

The decision problem of `Problem.lean` (given a database `db` over `S₁/2`, `S₂/2`, `T/3` and an
integer bound `k`, is GLB-CQA(g()) on `db` a number at most `k`, with the numeric column of `T`
in `ℕ ∪ {−1}`), for the query `g() := SUM(r) ← S₁(x, c₁), S₂(y, c₂), T(x, y, r)`, stated on
finite structures of the vocabulary `Spec.L q`:

* the constants of the database are elements, the elements standing for `c₁` and `c₂` being
  marked (`mark1`, `mark2`);
* `S₁` and `S₂` are binary relations on them;
* every `T`-fact is an element `e`, with its key `(a, b)` given by `tkey e a b` and its value
  written in binary (`tneg`, `tbit`) on ordered bit positions (`posn`, `le`);
* the bound is written in binary in the same way (`kneg`, `kbit`).

An integer `z` is written as a sign and a magnitude code (`intCode`): `n ≥ 0` as `(false, n)`
and `-(n + 1)` as `(true, n)`. The value of a set of bit positions is `∑ 2 ^ r` over its
positions, `r` being the number of positions strictly below (the library's `binNum`).

`Spec.problem q` holds of a structure that represents (`Spec.Rep`) a yes-instance;
`Spec.wellFormed q` asks that the marks `c₁`, `c₂` be consistent with the parameter.
-/

open Problem

namespace Spec

/-! ### Renaming the constants of a database -/

section Rename

variable (σ : ℕ → ℕ)

/-- Rename both positions of an `S₁`/`S₂` fact. -/
def renS (f : ℕ × ℕ) : ℕ × ℕ := (σ f.1, σ f.2)

/-- Rename the two non-numeric positions of a `T` fact. -/
def renT (f : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ := (σ f.1, σ f.2.1, f.2.2)

/-- The database obtained by renaming every constant along `σ`. -/
def renDB (d : DB) : DB := ⟨d.s₁.image (renS σ), d.s₂.image (renS σ), d.t.image (renT σ)⟩

/-- The facts of `d` whose renaming lies in `r`. -/
def preDB (d r : DB) : DB :=
  ⟨d.s₁.filter (fun f => renS σ f ∈ r.s₁), d.s₂.filter (fun f => renS σ f ∈ r.s₂),
    d.t.filter (fun f => renT σ f ∈ r.t)⟩

/-- All constants of `d` lie in `X`. -/
def Inside (X : Set ℕ) (d : DB) : Prop :=
  (∀ f ∈ d.s₁, f.1 ∈ X ∧ f.2 ∈ X) ∧ (∀ f ∈ d.s₂, f.1 ∈ X ∧ f.2 ∈ X) ∧
    (∀ f ∈ d.t, f.1 ∈ X ∧ f.2.1 ∈ X)

theorem DB.ext' {d d' : DB} (h1 : d.s₁ = d'.s₁) (h2 : d.s₂ = d'.s₂) (h3 : d.t = d'.t) :
    d = d' := by
  cases d; cases d'; simp_all

variable {σ}

theorem inside_mono {X : Set ℕ} {d r : DB} (h : Inside X d) (hr : r.Sub d) : Inside X r :=
  ⟨fun f hf => h.1 f (hr.1 hf), fun f hf => h.2.1 f (hr.2.1 hf),
    fun f hf => h.2.2 f (hr.2.2 hf)⟩

theorem renDB_sub {d r : DB} (h : r.Sub d) : (renDB σ r).Sub (renDB σ d) :=
  ⟨Finset.image_subset_image h.1, Finset.image_subset_image h.2.1,
    Finset.image_subset_image h.2.2⟩

theorem preDB_sub (d r : DB) : (preDB σ d r).Sub d :=
  ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _⟩

theorem preDB_mono (d : DB) {r r' : DB} (h : r.Sub r') : (preDB σ d r).Sub (preDB σ d r') :=
  ⟨fun f hf => by simp only [preDB, Finset.mem_filter] at hf ⊢; exact ⟨hf.1, h.1 hf.2⟩,
    fun f hf => by simp only [preDB, Finset.mem_filter] at hf ⊢; exact ⟨hf.1, h.2.1 hf.2⟩,
    fun f hf => by simp only [preDB, Finset.mem_filter] at hf ⊢; exact ⟨hf.1, h.2.2 hf.2⟩⟩

theorem renDB_preDB {d r : DB} (h : r.Sub (renDB σ d)) : renDB σ (preDB σ d r) = r := by
  refine DB.ext' ?_ ?_ ?_
  · ext x
    simp only [renDB, preDB, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨f, ⟨-, hf⟩, rfl⟩; exact hf
    · intro hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (h.1 hx)
      exact ⟨f, ⟨hf, hx⟩, rfl⟩
  · ext x
    simp only [renDB, preDB, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨f, ⟨-, hf⟩, rfl⟩; exact hf
    · intro hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (h.2.1 hx)
      exact ⟨f, ⟨hf, hx⟩, rfl⟩
  · ext x
    simp only [renDB, preDB, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨f, ⟨-, hf⟩, rfl⟩; exact hf
    · intro hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (h.2.2 hx)
      exact ⟨f, ⟨hf, hx⟩, rfl⟩

variable {X : Set ℕ}

theorem renS_inj {f g : ℕ × ℕ} (hX : Set.InjOn σ X) (hf : f.1 ∈ X ∧ f.2 ∈ X)
    (hg : g.1 ∈ X ∧ g.2 ∈ X) (h : renS σ f = renS σ g) : f = g := by
  simp only [renS, Prod.mk.injEq] at h
  exact Prod.ext (hX hf.1 hg.1 h.1) (hX hf.2 hg.2 h.2)

theorem renT_inj {f g : ℕ × ℕ × ℤ} (hX : Set.InjOn σ X) (hf : f.1 ∈ X ∧ f.2.1 ∈ X)
    (hg : g.1 ∈ X ∧ g.2.1 ∈ X) (h : renT σ f = renT σ g) : f = g := by
  simp only [renT, Prod.mk.injEq] at h
  exact Prod.ext (hX hf.1 hg.1 h.1) (Prod.ext (hX hf.2 hg.2 h.2.1) h.2.2)

theorem preDB_renDB {d r : DB} (hX : Set.InjOn σ X) (hd : Inside X d) (h : r.Sub d) :
    preDB σ d (renDB σ r) = r := by
  refine DB.ext' ?_ ?_ ?_
  · ext f
    simp only [renDB, preDB, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hf, g, hg, he⟩
      rwa [renS_inj hX (hd.1 f hf) (hd.1 g (h.1 hg)) he.symm]
    · intro hf
      exact ⟨h.1 hf, f, hf, rfl⟩
  · ext f
    simp only [renDB, preDB, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hf, g, hg, he⟩
      rwa [renS_inj hX (hd.2.1 f hf) (hd.2.1 g (h.2.1 hg)) he.symm]
    · intro hf
      exact ⟨h.2.1 hf, f, hf, rfl⟩
  · ext f
    simp only [renDB, preDB, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hf, g, hg, he⟩
      rwa [renT_inj hX (hd.2.2 f hf) (hd.2.2 g (h.2.2 hg)) he.symm]
    · intro hf
      exact ⟨h.2.2 hf, f, hf, rfl⟩

theorem consistent_renDB {r : DB} (hX : Set.InjOn σ X) (hr : Inside X r) :
    (renDB σ r).Consistent ↔ r.Consistent := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun f hf g hg he => ?_, fun f hf g hg he => ?_, fun f hf g hg he he' => ?_⟩
    · refine renS_inj hX (hr.1 f hf) (hr.1 g hg) (h1 _ (Finset.mem_image_of_mem _ hf) _
        (Finset.mem_image_of_mem _ hg) (by simp [renS, he]))
    · refine renS_inj hX (hr.2.1 f hf) (hr.2.1 g hg) (h2 _ (Finset.mem_image_of_mem _ hf) _
        (Finset.mem_image_of_mem _ hg) (by simp [renS, he]))
    · refine renT_inj hX (hr.2.2 f hf) (hr.2.2 g hg) (h3 _ (Finset.mem_image_of_mem _ hf) _
        (Finset.mem_image_of_mem _ hg) (by simp [renT, he]) (by simp [renT, he']))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [renDB, Finset.mem_image]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ he
      rw [h1 f hf g hg (hX (hr.1 f hf).1 (hr.1 g hg).1 he)]
    · simp only [renDB, Finset.mem_image]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ he
      rw [h2 f hf g hg (hX (hr.2.1 f hf).1 (hr.2.1 g hg).1 he)]
    · simp only [renDB, Finset.mem_image]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ he he'
      rw [h3 f hf g hg (hX (hr.2.2 f hf).1 (hr.2.2 g hg).1 he)
        (hX (hr.2.2 f hf).2 (hr.2.2 g hg).2 he')]

theorem isRepair_renDB {d r : DB} (hX : Set.InjOn σ X) (hd : Inside X d) (h : IsRepair d r) :
    IsRepair (renDB σ d) (renDB σ r) := by
  obtain ⟨hsub, hcons, hmax⟩ := h
  refine ⟨renDB_sub hsub, (consistent_renDB hX (inside_mono hd hsub)).mpr hcons,
    fun r' h1 h2 h3 => ?_⟩
  have hs : (preDB σ d r').Sub d := preDB_sub d r'
  have hren := renDB_preDB (σ := σ) h2
  have hc : (preDB σ d r').Consistent :=
    (consistent_renDB hX (inside_mono hd hs)).mp (by rw [hren]; exact h3)
  have hrs : r.Sub (preDB σ d r') := by
    have := preDB_mono (σ := σ) d h1
    rwa [preDB_renDB hX hd hsub] at this
  rw [← hren, hmax _ hrs hs hc]

theorem isRepair_preDB {d r' : DB} (hX : Set.InjOn σ X) (hd : Inside X d)
    (h : IsRepair (renDB σ d) r') : IsRepair d (preDB σ d r') := by
  obtain ⟨hsub, hcons, hmax⟩ := h
  have hren := renDB_preDB (σ := σ) hsub
  have hs : (preDB σ d r').Sub d := preDB_sub d r'
  refine ⟨hs, (consistent_renDB hX (inside_mono hd hs)).mp (by rw [hren]; exact hcons),
    fun s h1 h2 h3 => ?_⟩
  have e1 : renDB σ s = r' := by
    refine hmax _ ?_ (renDB_sub h2) ((consistent_renDB hX (inside_mono hd h2)).mpr h3)
    rw [← hren]; exact renDB_sub h1
  rw [← e1, preDB_renDB hX hd h2]

theorem isRepair_renDB_iff {d r' : DB} (hX : Set.InjOn σ X) (hd : Inside X d) :
    IsRepair (renDB σ d) r' ↔ ∃ r, IsRepair d r ∧ r' = renDB σ r := by
  constructor
  · intro h
    exact ⟨_, isRepair_preDB hX hd h, (renDB_preDB h.1).symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact isRepair_renDB hX hd hr

variable {p : Param}

theorem embeddingFacts_renDB {r : DB} (hX : Set.InjOn σ X) (hr : Inside X r)
    (hc₁ : ∀ x ∈ X, σ x = p.c₁ ↔ x = p.c₁) (hc₂ : ∀ x ∈ X, σ x = p.c₂ ↔ x = p.c₂) :
    embeddingFacts p (renDB σ r) = (embeddingFacts p r).image (renT σ) := by
  have k1 : ∀ x ∈ X, ((σ x, p.c₁) ∈ (renDB σ r).s₁ ↔ (x, p.c₁) ∈ r.s₁) := by
    intro x hx
    simp only [renDB, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, he⟩
      simp only [renS, Prod.mk.injEq] at he
      have e1 := hX (hr.1 g hg).1 hx he.1
      have e2 := (hc₁ _ (hr.1 g hg).2).mp he.2
      rw [← e1, ← e2]; exact hg
    · intro h
      refine ⟨_, h, ?_⟩
      simp only [renS, Prod.mk.injEq, true_and]
      exact (hc₁ _ (hr.1 _ h).2).mpr rfl
  have k2 : ∀ x ∈ X, ((σ x, p.c₂) ∈ (renDB σ r).s₂ ↔ (x, p.c₂) ∈ r.s₂) := by
    intro x hx
    simp only [renDB, Finset.mem_image]
    constructor
    · rintro ⟨g, hg, he⟩
      simp only [renS, Prod.mk.injEq] at he
      have e1 := hX (hr.2.1 g hg).1 hx he.1
      have e2 := (hc₂ _ (hr.2.1 g hg).2).mp he.2
      rw [← e1, ← e2]; exact hg
    · intro h
      refine ⟨_, h, ?_⟩
      simp only [renS, Prod.mk.injEq, true_and]
      exact (hc₂ _ (hr.2.1 _ h).2).mpr rfl
  ext y
  simp only [embeddingFacts, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hy, h1, h2⟩
    have hy' : y ∈ r.t.image (renT σ) := hy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy'
    exact ⟨f, ⟨hf, (k1 _ (hr.2.2 f hf).1).mp h1, (k2 _ (hr.2.2 f hf).2).mp h2⟩, rfl⟩
  · rintro ⟨f, ⟨hf, h1, h2⟩, rfl⟩
    exact ⟨Finset.mem_image_of_mem _ hf, (k1 _ (hr.2.2 f hf).1).mpr h1,
      (k2 _ (hr.2.2 f hf).2).mpr h2⟩

theorem sumValue_renDB {r : DB} (hX : Set.InjOn σ X) (hr : Inside X r)
    (hc₁ : ∀ x ∈ X, σ x = p.c₁ ↔ x = p.c₁) (hc₂ : ∀ x ∈ X, σ x = p.c₂ ↔ x = p.c₂) :
    sumValue p (renDB σ r) = sumValue p r := by
  unfold sumValue
  rw [embeddingFacts_renDB hX hr hc₁ hc₂, Finset.sum_image]
  · rfl
  · intro f hf g hg he
    have hf' := (Finset.mem_filter.mp hf).1
    have hg' := (Finset.mem_filter.mp hg).1
    exact renT_inj hX (hr.2.2 f hf') (hr.2.2 g hg') he

theorem hasEmbedding_renDB {r : DB} (hX : Set.InjOn σ X) (hr : Inside X r)
    (hc₁ : ∀ x ∈ X, σ x = p.c₁ ↔ x = p.c₁) (hc₂ : ∀ x ∈ X, σ x = p.c₂ ↔ x = p.c₂) :
    HasEmbedding p (renDB σ r) ↔ HasEmbedding p r := by
  unfold HasEmbedding
  rw [embeddingFacts_renDB hX hr hc₁ hc₂, Finset.image_nonempty]

theorem glbCQA_renDB {d : DB} (hX : Set.InjOn σ X) (hd : Inside X d)
    (hc₁ : ∀ x ∈ X, σ x = p.c₁ ↔ x = p.c₁) (hc₂ : ∀ x ∈ X, σ x = p.c₂ ↔ x = p.c₂) :
    glbCQA p (renDB σ d) = glbCQA p d := by
  have hcond : (∀ r, IsRepair (renDB σ d) r → HasEmbedding p r) ↔
      (∀ r, IsRepair d r → HasEmbedding p r) := by
    constructor
    · intro h r hr
      exact (hasEmbedding_renDB hX (inside_mono hd hr.1) hc₁ hc₂).mp
        (h _ (isRepair_renDB hX hd hr))
    · intro h r' hr'
      obtain ⟨r, hr, rfl⟩ := (isRepair_renDB_iff hX hd).mp hr'
      exact (hasEmbedding_renDB hX (inside_mono hd hr.1) hc₁ hc₂).mpr (h r hr)
  have hset : {v : ℤ | ∃ r, IsRepair (renDB σ d) r ∧ sumValue p r = v} =
      {v : ℤ | ∃ r, IsRepair d r ∧ sumValue p r = v} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r', hr', rfl⟩
      obtain ⟨r, hr, rfl⟩ := (isRepair_renDB_iff hX hd).mp hr'
      exact ⟨r, hr, (sumValue_renDB hX (inside_mono hd hr.1) hc₁ hc₂).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, isRepair_renDB hX hd hr, sumValue_renDB hX (inside_mono hd hr.1) hc₁ hc₂⟩
  unfold glbCQA
  split_ifs with h1 h2 h2
  · rw [hset]
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · rfl

theorem numericOK_renDB {d : DB} : NumericOK (renDB σ d) ↔ NumericOK d := by
  constructor
  · intro h f hf
    exact h (renT σ f) (Finset.mem_image_of_mem (renT σ) hf)
  · intro h y hy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
    exact h f hf

theorem isYes_renDB {I : Instance} (hX : Set.InjOn σ X) (hd : Inside X I.db)
    (hc₁ : ∀ x ∈ X, σ x = p.c₁ ↔ x = p.c₁) (hc₂ : ∀ x ∈ X, σ x = p.c₂ ↔ x = p.c₂) :
    IsYes p ⟨renDB σ I.db, I.bound⟩ ↔ IsYes p I := by
  simp only [IsYes, numericOK_renDB, glbCQA_renDB hX hd hc₁ hc₂]

end Rename

/-! ### The vocabulary -/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity

/-- The relation symbols, indexed by arity. -/
inductive Rel : ℕ → Type
  /-- `s1 a b`: the fact `S₁(a, b)`. -/
  | s1 : Rel 2
  /-- `s2 a b`: the fact `S₂(a, b)`. -/
  | s2 : Rel 2
  /-- `tkey e a b`: the element `e` is a `T`-fact whose key is `(a, b)`. -/
  | tkey : Rel 3
  /-- `tneg e`: the value of the `T`-fact `e` is negative. -/
  | tneg : Rel 1
  /-- `tbit e p`: the bit at position `p` of the magnitude code of the value of `e` is `1`. -/
  | tbit : Rel 2
  /-- `kneg`: the bound is negative. -/
  | kneg : Rel 0
  /-- `kbit p`: the bit at position `p` of the magnitude code of the bound is `1`. -/
  | kbit : Rel 1
  /-- `posn p`: `p` is a bit position. -/
  | posn : Rel 1
  /-- `le p p'`: the order of bit positions (`p` is at most `p'`). -/
  | le : Rel 2
  /-- `mark1 a`: the element `a` is the constant `c₁`. -/
  | mark1 : Rel 1
  /-- `mark2 a`: the element `a` is the constant `c₂`. -/
  | mark2 : Rel 1
  deriving DecidableEq

/-- The relational vocabulary of the instances (the same for every value of the parameter). -/
def Lang : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

instance : Lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

/-- The vocabulary, for the parameter `q`. -/
abbrev L (_q : Param) : FirstOrder.Language.{0, 0} := Lang

instance (q : Param) : (L q).IsRelational := inferInstanceAs Lang.IsRelational

/-- The symbol `s1`. -/
abbrev rS1 : Lang.Relations 2 := Rel.s1
/-- The symbol `s2`. -/
abbrev rS2 : Lang.Relations 2 := Rel.s2
/-- The symbol `tkey`. -/
abbrev rTKey : Lang.Relations 3 := Rel.tkey
/-- The symbol `tneg`. -/
abbrev rTNeg : Lang.Relations 1 := Rel.tneg
/-- The symbol `tbit`. -/
abbrev rTBit : Lang.Relations 2 := Rel.tbit
/-- The symbol `kneg`. -/
abbrev rKNeg : Lang.Relations 0 := Rel.kneg
/-- The symbol `kbit`. -/
abbrev rKBit : Lang.Relations 1 := Rel.kbit
/-- The symbol `posn`. -/
abbrev rPosn : Lang.Relations 1 := Rel.posn
/-- The symbol `le`. -/
abbrev rLe : Lang.Relations 2 := Rel.le
/-- The symbol `mark1`. -/
abbrev rMark1 : Lang.Relations 1 := Rel.mark1
/-- The symbol `mark2`. -/
abbrev rMark2 : Lang.Relations 1 := Rel.mark2

/-! ### Reading a structure -/

section Read

variable {A : Type} [Lang.Structure A]

/-- `S₁(a, b)`. -/
def S1 (a b : A) : Prop := RelMap rS1 ![a, b]
/-- `S₂(a, b)`. -/
def S2 (a b : A) : Prop := RelMap rS2 ![a, b]
/-- The `T`-fact `e` has key `(a, b)`. -/
def TKey (e a b : A) : Prop := RelMap rTKey ![e, a, b]
/-- The value of the `T`-fact `e` is negative. -/
def TNeg (e : A) : Prop := RelMap rTNeg ![e]
/-- Bit `p` of the magnitude code of the value of `e`. -/
def TBit (e p : A) : Prop := RelMap rTBit ![e, p]
/-- The bound is negative. -/
def KNeg (A : Type) [Lang.Structure A] : Prop := RelMap rKNeg (![] : Fin 0 → A)
/-- Bit `p` of the magnitude code of the bound. -/
def KBit (p : A) : Prop := RelMap rKBit ![p]
/-- `p` is a bit position. -/
def Posn (p : A) : Prop := RelMap rPosn ![p]
/-- The order of the bit positions. -/
def PLe (p p' : A) : Prop := RelMap rLe ![p, p']
/-- `a` is the constant `c₁`. -/
def Mark1 (a : A) : Prop := RelMap rMark1 ![a]
/-- `a` is the constant `c₂`. -/
def Mark2 (a : A) : Prop := RelMap rMark2 ![a]

end Read

/-- An integer written as a sign and a magnitude code: `(false, n)` stands for `n` and
`(true, n)` for `-(n + 1)`, so that every pair stands for exactly one integer. -/
def intCode : ℤ → Bool × ℕ
  | .ofNat n => (false, n)
  | .negSucc n => (true, n)

/-- The integer that a sign and a magnitude code stand for (inverse of `intCode`). -/
def intOfCode (neg : Bool) (m : ℕ) : ℤ := if neg then Int.negSucc m else (m : ℤ)

theorem intOfCode_intCode (z : ℤ) : intOfCode (intCode z).1 (intCode z).2 = z := by
  cases z <;> rfl

open Classical in
/-- The integer that a sign (as a proposition) and a magnitude code stand for. -/
noncomputable def numVal (neg : Prop) (m : ℕ) : ℤ := if neg then Int.negSucc m else (m : ℤ)

theorem numVal_bool (b : Bool) (m : ℕ) : numVal (b = true) m = intOfCode b m := by
  cases b <;> simp [numVal, intOfCode]

section Read

variable {A : Type} [Lang.Structure A]

/-- The value carried by the `T`-fact `e`: its sign, and its magnitude code written in binary
on the bit positions (the place value of a position is `2 ^ r`, with `r` the number of
positions strictly below it). -/
noncomputable def factVal (e : A) : ℤ := numVal (TNeg e) (binNum PLe Posn (TBit e))

/-- The bound, written as the values of the `T`-facts are. -/
noncomputable def boundVal (A : Type) [Lang.Structure A] : ℤ := numVal (KNeg A) (binNum (PLe (A := A)) Posn KBit)

/-- An element occurs as a constant of some fact: a position of an `S₁` or `S₂` fact, or a key
position of a `T`-fact. -/
def Active (a : A) : Prop :=
  ∃ b, S1 a b ∨ S1 b a ∨ S2 a b ∨ S2 b a ∨ ∃ e, TKey e a b ∨ TKey e b a

end Read

/-- The structure `A` represents the instance `I` when its elements are named by natural
numbers through `φ`, injectively on the elements that occur as constants of facts, the elements
marked `c₁`/`c₂` among them being exactly those named `q.c₁`/`q.c₂`, and the facts of `I`
are the named facts of `A`, the values and the bound read in binary. -/
structure Rep (q : Param) (A : Type) [Lang.Structure A] (φ : A → ℕ) (I : Instance) : Prop where
  /-- The `S₁`-facts of `I` are the named `S₁`-pairs of `A`. -/
  s₁ : ∀ x y, (x, y) ∈ I.db.s₁ ↔ ∃ a b, S1 a b ∧ φ a = x ∧ φ b = y
  /-- The `S₂`-facts of `I` are the named `S₂`-pairs of `A`. -/
  s₂ : ∀ x y, (x, y) ∈ I.db.s₂ ↔ ∃ a b, S2 a b ∧ φ a = x ∧ φ b = y
  /-- The `T`-facts of `I` are the named keys of the `T`-fact elements of `A`, with their
  values. -/
  t : ∀ x y v, (x, y, v) ∈ I.db.t ↔ ∃ e a b, TKey e a b ∧ φ a = x ∧ φ b = y ∧ factVal e = v
  /-- The bound of `I` is the bound written in `A`. -/
  bound : I.bound = boundVal A
  /-- Distinct constants of facts have distinct names. -/
  inj : ∀ a b, Active a → Active b → φ a = φ b → a = b
  /-- A constant of a fact is named `q.c₁` exactly when it is marked `c₁`. -/
  c₁ : ∀ a, Active a → (φ a = q.c₁ ↔ Mark1 a)
  /-- A constant of a fact is named `q.c₂` exactly when it is marked `c₂`. -/
  c₂ : ∀ a, Active a → (φ a = q.c₂ ↔ Mark2 a)

/-! ### Isomorphism invariance -/

section Iso

variable {A B : Type} [Lang.Structure A] [Lang.Structure B] (u : A ≃[Lang] B)
include u

theorem relMap_equiv₀ (r : Lang.Relations 0) :
    RelMap r (![] : Fin 0 → A) ↔ RelMap r (![] : Fin 0 → B) := by
  have h := StrongHomClass.map_rel u r ![]
  have hv : u ∘ (![] : Fin 0 → A) = ![] := funext fun j => j.elim0
  rw [hv] at h
  exact h.symm

theorem relMap_equiv₃' (r : Lang.Relations 3) (a b c : A) :
    RelMap r ![a, b, c] ↔ RelMap r ![u a, u b, u c] := by
  have h := StrongHomClass.map_rel u r ![a, b, c]
  have hv : u ∘ ![a, b, c] = ![u a, u b, u c] := by
    funext j
    fin_cases j <;> simp
  rw [hv] at h
  exact h.symm

theorem S1_map (a b : A) : S1 (u a) (u b) ↔ S1 a b := (relMap_equiv₂ u _ a b).symm
theorem S2_map (a b : A) : S2 (u a) (u b) ↔ S2 a b := (relMap_equiv₂ u _ a b).symm
theorem TKey_map (e a b : A) : TKey (u e) (u a) (u b) ↔ TKey e a b :=
  (relMap_equiv₃' u _ e a b).symm
theorem Mark1_map (a : A) : Mark1 (u a) ↔ Mark1 a := (relMap_equiv₁ u _ a).symm
theorem Mark2_map (a : A) : Mark2 (u a) ↔ Mark2 a := (relMap_equiv₁ u _ a).symm

theorem factVal_map (e : A) : factVal (u e) = factVal e := by
  unfold factVal
  have hneg : TNeg (u e) ↔ TNeg e := (relMap_equiv₁ u _ e).symm
  have hnum : binNum PLe Posn (TBit e) = binNum PLe Posn (TBit (u e)) :=
    binNum_equiv u.toEquiv (fun p p' => relMap_equiv₂ u _ p p')
      (fun p => relMap_equiv₁ u _ p) (fun p => relMap_equiv₂ u _ e p)
  rw [← hnum, propext hneg]

theorem boundVal_map : boundVal B = boundVal A := by
  unfold boundVal
  have hneg : KNeg B ↔ KNeg A := (relMap_equiv₀ u _).symm
  have hnum : binNum (PLe (A := A)) Posn KBit = binNum (PLe (A := B)) Posn KBit :=
    binNum_equiv u.toEquiv (fun p p' => relMap_equiv₂ u _ p p')
      (fun p => relMap_equiv₁ u _ p) (fun p => relMap_equiv₁ u _ p)
  rw [← hnum, propext hneg]

theorem active_map {a : A} (h : Active a) : Active (u a) := by
  obtain ⟨b, h⟩ := h
  refine ⟨u b, ?_⟩
  rcases h with h | h | h | h | ⟨e, h | h⟩
  · exact Or.inl ((S1_map u _ _).mpr h)
  · exact Or.inr (Or.inl ((S1_map u _ _).mpr h))
  · exact Or.inr (Or.inr (Or.inl ((S2_map u _ _).mpr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((S2_map u _ _).mpr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u e, Or.inl ((TKey_map u _ _ _).mpr h)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u e, Or.inr ((TKey_map u _ _ _).mpr h)⟩)))

theorem active_map_iff (a : A) : Active (u a) ↔ Active a := by
  refine ⟨fun h => ?_, active_map u⟩
  have := active_map u.symm h
  simpa using this

variable {q : Param} {φ : A → ℕ} {I : Instance}

theorem Rep.map (h : Rep q A φ I) : Rep q B (φ ∘ u.symm) I := by
  have pull : ∀ b : B, ∃ a, b = u a := fun b => ⟨u.symm b, by simp⟩
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y v => ?_, ?_, fun a b ha hb he => ?_,
    fun a ha => ?_, fun a ha => ?_⟩
  · rw [h.s₁]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨u a, u b, (S1_map u a b).mpr hab, by simp, by simp⟩
    · rintro ⟨a', b', hab, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := pull a'
      obtain ⟨b, rfl⟩ := pull b'
      exact ⟨a, b, (S1_map u a b).mp hab, by simp, by simp⟩
  · rw [h.s₂]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨u a, u b, (S2_map u a b).mpr hab, by simp, by simp⟩
    · rintro ⟨a', b', hab, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := pull a'
      obtain ⟨b, rfl⟩ := pull b'
      exact ⟨a, b, (S2_map u a b).mp hab, by simp, by simp⟩
  · rw [h.t]
    constructor
    · rintro ⟨e, a, b, hab, rfl, rfl, rfl⟩
      exact ⟨u e, u a, u b, (TKey_map u e a b).mpr hab, by simp, by simp, factVal_map u e⟩
    · rintro ⟨e', a', b', hab, rfl, rfl, rfl⟩
      obtain ⟨a, rfl⟩ := pull a'
      obtain ⟨b, rfl⟩ := pull b'
      obtain ⟨e, rfl⟩ := pull e'
      exact ⟨e, a, b, (TKey_map u e a b).mp hab, by simp, by simp, (factVal_map u e).symm⟩
  · rw [h.bound, boundVal_map u]
  · obtain ⟨a, rfl⟩ := pull a
    obtain ⟨b, rfl⟩ := pull b
    simp only [Function.comp_apply, Language.Equiv.symm_apply_apply] at he
    rw [h.inj a b ((active_map_iff u a).mp ha) ((active_map_iff u b).mp hb) he]
  · obtain ⟨a, rfl⟩ := pull a
    simp only [Function.comp_apply, Language.Equiv.symm_apply_apply]
    rw [Mark1_map u a]
    exact h.c₁ a ((active_map_iff u a).mp ha)
  · obtain ⟨a, rfl⟩ := pull a
    simp only [Function.comp_apply, Language.Equiv.symm_apply_apply]
    rw [Mark2_map u a]
    exact h.c₂ a ((active_map_iff u a).mp ha)

end Iso

/-! ### All representations of a structure agree on the answer -/

section Unique

variable {q : Param} {A : Type} [Lang.Structure A]

theorem active_of_S1 {a b : A} (h : S1 a b) : Active a ∧ Active b :=
  ⟨⟨b, Or.inl h⟩, ⟨a, Or.inr (Or.inl h)⟩⟩

theorem active_of_S2 {a b : A} (h : S2 a b) : Active a ∧ Active b :=
  ⟨⟨b, Or.inr (Or.inr (Or.inl h))⟩, ⟨a, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩

theorem active_of_TKey {e a b : A} (h : TKey e a b) : Active a ∧ Active b :=
  ⟨⟨b, Or.inr (Or.inr (Or.inr (Or.inr ⟨e, Or.inl h⟩)))⟩,
    ⟨a, Or.inr (Or.inr (Or.inr (Or.inr ⟨e, Or.inr h⟩)))⟩⟩

theorem Rep.isYes_iff {φ ψ : A → ℕ} {I J : Instance} (hI : Rep q A φ I) (hJ : Rep q A ψ J) :
    IsYes q I ↔ IsYes q J := by
  classical
  let X : Set ℕ := {x | ∃ a, Active a ∧ φ a = x}
  let σ : ℕ → ℕ := fun x => if h : ∃ a, Active a ∧ φ a = x then ψ h.choose else x
  have hσ : ∀ a, Active a → σ (φ a) = ψ a := by
    intro a ha
    have h : ∃ a', Active a' ∧ φ a' = φ a := ⟨a, ha, rfl⟩
    simp only [σ, h, ↓reduceDIte]
    have := h.choose_spec
    rw [hI.inj _ _ this.1 ha this.2]
  have hX : Set.InjOn σ X := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ he
    rw [hσ a ha, hσ b hb] at he
    rw [hJ.inj a b ha hb he]
  have hd : Inside X I.db := by
    refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨a, b, hab, h1, h2⟩ := (hI.s₁ f.1 f.2).mp hf
      exact ⟨⟨a, (active_of_S1 hab).1, h1⟩, ⟨b, (active_of_S1 hab).2, h2⟩⟩
    · obtain ⟨a, b, hab, h1, h2⟩ := (hI.s₂ f.1 f.2).mp hf
      exact ⟨⟨a, (active_of_S2 hab).1, h1⟩, ⟨b, (active_of_S2 hab).2, h2⟩⟩
    · obtain ⟨e, a, b, hab, h1, h2, -⟩ := (hI.t f.1 f.2.1 f.2.2).mp hf
      exact ⟨⟨a, (active_of_TKey hab).1, h1⟩, ⟨b, (active_of_TKey hab).2, h2⟩⟩
  have hc₁ : ∀ x ∈ X, σ x = q.c₁ ↔ x = q.c₁ := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hσ a ha, hJ.c₁ a ha, hI.c₁ a ha]
  have hc₂ : ∀ x ∈ X, σ x = q.c₂ ↔ x = q.c₂ := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hσ a ha, hJ.c₂ a ha, hI.c₂ a ha]
  have hdb : J.db = renDB σ I.db := by
    refine DB.ext' ?_ ?_ ?_
    · ext ⟨x, y⟩
      rw [hJ.s₁]
      simp only [renDB, Finset.mem_image, renS, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨(φ a, φ b), (hI.s₁ _ _).mpr ⟨a, b, hab, rfl, rfl⟩,
          hσ a (active_of_S1 hab).1, hσ b (active_of_S1 hab).2⟩
      · rintro ⟨f, hf, rfl, rfl⟩
        obtain ⟨a, b, hab, h1, h2⟩ := (hI.s₁ f.1 f.2).mp hf
        exact ⟨a, b, hab, by rw [← h1, hσ a (active_of_S1 hab).1],
          by rw [← h2, hσ b (active_of_S1 hab).2]⟩
    · ext ⟨x, y⟩
      rw [hJ.s₂]
      simp only [renDB, Finset.mem_image, renS, Prod.mk.injEq]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨(φ a, φ b), (hI.s₂ _ _).mpr ⟨a, b, hab, rfl, rfl⟩,
          hσ a (active_of_S2 hab).1, hσ b (active_of_S2 hab).2⟩
      · rintro ⟨f, hf, rfl, rfl⟩
        obtain ⟨a, b, hab, h1, h2⟩ := (hI.s₂ f.1 f.2).mp hf
        exact ⟨a, b, hab, by rw [← h1, hσ a (active_of_S2 hab).1],
          by rw [← h2, hσ b (active_of_S2 hab).2]⟩
    · ext ⟨x, y, v⟩
      rw [hJ.t]
      simp only [renDB, Finset.mem_image, renT, Prod.mk.injEq]
      constructor
      · rintro ⟨e, a, b, hab, rfl, rfl, rfl⟩
        exact ⟨(φ a, φ b, factVal e), (hI.t _ _ _).mpr ⟨e, a, b, hab, rfl, rfl, rfl⟩,
          hσ a (active_of_TKey hab).1, hσ b (active_of_TKey hab).2, rfl⟩
      · rintro ⟨f, hf, rfl, rfl, rfl⟩
        obtain ⟨e, a, b, hab, h1, h2, h3⟩ := (hI.t f.1 f.2.1 f.2.2).mp hf
        exact ⟨e, a, b, hab, by rw [← h1, hσ a (active_of_TKey hab).1],
          by rw [← h2, hσ b (active_of_TKey hab).2], h3⟩
  have hJeq : J = ⟨renDB σ I.db, I.bound⟩ := by
    have hb : J.bound = I.bound := by rw [hJ.bound, hI.bound]
    cases J
    simp only at hdb hb
    rw [hdb, hb]
  rw [hJeq, isYes_renDB hX hd hc₁ hc₂]

end Unique

/-! ### The problem -/

/-- The problem on finite structures: the structure represents (`Rep`) an instance, under some
naming of its elements by natural numbers, that is a yes-instance. All such instances agree on
the answer (`Rep.isYes_iff`). -/
def problem (q : Param) : DecisionProblem (L q) where
  Holds A _ := ∃ φ I, Rep q A φ I ∧ IsYes q I
  iso_invariant u := by
    constructor
    · rintro ⟨φ, I, h, hy⟩
      exact ⟨_, I, h.map u, hy⟩
    · rintro ⟨φ, I, h, hy⟩
      exact ⟨_, I, h.map u.symm, hy⟩

theorem problem_iff_of_rep {q : Param} {A : Type} [Lang.Structure A] {φ : A → ℕ} {I : Instance}
    (h : Rep q A φ I) : problem q A ↔ IsYes q I := by
  constructor
  · rintro ⟨ψ, J, hJ, hy⟩
    exact (h.isYes_iff hJ).mpr hy
  · intro hy
    exact ⟨φ, I, h, hy⟩

/-! ### Well-formedness -/

/-- Well-formedness, as a proposition: at most one element is marked `c₁`, at most one is
marked `c₂`, and the two marks agree when `c₁ = c₂` and are disjoint otherwise. -/
def WF (q : Param) (A : Type) [Lang.Structure A] : Prop :=
  (∀ a b : A, Mark1 a → Mark1 b → a = b) ∧ (∀ a b : A, Mark2 a → Mark2 b → a = b) ∧
    (q.c₁ = q.c₂ → ∀ a : A, Mark1 a ↔ Mark2 a) ∧ (q.c₁ ≠ q.c₂ → ∀ a : A, ¬(Mark1 a ∧ Mark2 a))

/-- The atom `mark1(x)`. -/
abbrev fMark1 {n : ℕ} (i : Fin n) : Lang.BoundedFormula Empty n :=
  rMark1.boundedFormula₁ (&i)

/-- The atom `mark2(x)`. -/
abbrev fMark2 {n : ℕ} (i : Fin n) : Lang.BoundedFormula Empty n :=
  rMark2.boundedFormula₁ (&i)

/-- The well-formedness sentence: `WF`, in first-order logic. -/
def wfSentence (q : Param) : (L q).Sentence :=
  (∀' ∀' ((fMark1 0 ⊓ fMark1 1) ⟹ ((&0 : Lang.Term (Empty ⊕ Fin 2)) =' &1))) ⊓
  ((∀' ∀' ((fMark2 0 ⊓ fMark2 1) ⟹ ((&0 : Lang.Term (Empty ⊕ Fin 2)) =' &1))) ⊓
  (if q.c₁ = q.c₂ then ∀' (fMark1 0 ⇔ fMark2 0) else ∀' ∼(fMark1 0 ⊓ fMark2 0)))

/-- The structures satisfying `wfSentence`. -/
def wellFormed (q : Param) : DecisionProblem (L q) := DecisionProblem.ofSentence (wfSentence q)

@[simp] theorem snoc_zero' {A : Type} (a : A) : Fin.snoc (α := fun _ => A) (default : Fin 0 → A) a 0 = a :=
  rfl

@[simp] theorem snoc_one' {A : Type} (a b : A) :
    Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) (default : Fin 0 → A) a) b 1 = b :=
  rfl

theorem realize_wfSentence (q : Param) (A : Type) [Lang.Structure A] :
    A ⊨ wfSentence q ↔ WF q A := by
  unfold wfSentence WF
  split_ifs with h
  · simp [Sentence.Realize, Formula.Realize, Mark1, Mark2, h]
  · simp [Sentence.Realize, Formula.Realize, Mark1, Mark2, h]

/-! ### The encoding -/

/-- The constants of a database: those occurring in some fact (the active domain). -/
def adom (d : DB) : Finset ℕ :=
  d.s₁.image Prod.fst ∪ d.s₁.image Prod.snd ∪ d.s₂.image Prod.fst ∪ d.s₂.image Prod.snd ∪
    d.t.image Prod.fst ∪ d.t.image (fun f => f.2.1)

/-- The universe of the encoding of `I`: one element per constant of the database, one element
per `T`-fact, and `Problem.size I` bit positions. -/
abbrev EU (I : Instance) : Type :=
  {x // x ∈ adom I.db} ⊕ ({f // f ∈ I.db.t} ⊕ Fin (Problem.size I))

section EncRel

variable (q : Param) (I : Instance)

/-- `S₁(a, b)` on constants. -/
def s1B : EU I → EU I → Bool
  | .inl a, .inl b => decide ((a.1, b.1) ∈ I.db.s₁)
  | _, _ => false

/-- `S₂(a, b)` on constants. -/
def s2B : EU I → EU I → Bool
  | .inl a, .inl b => decide ((a.1, b.1) ∈ I.db.s₂)
  | _, _ => false

/-- The `T`-fact `e` has key `(a, b)`. -/
def tkeyB : EU I → EU I → EU I → Bool
  | .inr (.inl f), .inl a, .inl b => decide (f.1.1 = a.1 ∧ f.1.2.1 = b.1)
  | _, _, _ => false

/-- The value of the `T`-fact is negative. -/
def tnegB : EU I → Bool
  | .inr (.inl f) => (intCode f.1.2.2).1
  | _ => false

/-- Bit `p` of the magnitude code of the value of a `T`-fact. -/
def tbitB : EU I → EU I → Bool
  | .inr (.inl f), .inr (.inr p) => (intCode f.1.2.2).2.testBit p.1
  | _, _ => false

/-- Bit `p` of the magnitude code of the bound. -/
def kbitB : EU I → Bool
  | .inr (.inr p) => (intCode I.bound).2.testBit p.1
  | _ => false

/-- The bit positions. -/
def posnB : EU I → Bool
  | .inr (.inr _) => true
  | _ => false

/-- The order of the bit positions. -/
def leB : EU I → EU I → Bool
  | .inr (.inr p), .inr (.inr p') => decide (p ≤ p')
  | _, _ => false

/-- The constant `c₁`. -/
def mark1B : EU I → Bool
  | .inl a => decide (a.1 = q.c₁)
  | _ => false

/-- The constant `c₂`. -/
def mark2B : EU I → Bool
  | .inl a => decide (a.1 = q.c₂)
  | _ => false

/-- The encoder: the relations of the encoding of `I`, as computations. -/
def encRel {n : ℕ} (R : Lang.Relations n) (x : Fin n → EU I) : Bool :=
  match n, R with
  | _, .s1 => s1B I (x 0) (x 1)
  | _, .s2 => s2B I (x 0) (x 1)
  | _, .tkey => tkeyB I (x 0) (x 1) (x 2)
  | _, .tneg => tnegB I (x 0)
  | _, .tbit => tbitB I (x 0) (x 1)
  | _, .kneg => (intCode I.bound).1
  | _, .kbit => kbitB I (x 0)
  | _, .posn => posnB I (x 0)
  | _, .le => leB I (x 0) (x 1)
  | _, .mark1 => mark1B q I (x 0)
  | _, .mark2 => mark2B q I (x 0)

end EncRel

theorem card_le_sum_bits {α : Type} (s : Finset α) (g : α → ℕ) (hg : ∀ x, 1 ≤ g x) :
    s.card ≤ ∑ x ∈ s, g x := by
  have := Finset.card_nsmul_le_sum s g 1 (fun x _ => hg x)
  simpa using this

theorem one_le_natBits (n : ℕ) : 1 ≤ natBits n := le_max_left _ _

theorem card_adom_le (I : Instance) : (adom I.db).card + I.db.t.card ≤ 3 * Problem.size I := by
  have h1 : I.db.s₁.card ≤ ∑ f ∈ I.db.s₁, (natBits f.1 + natBits f.2) :=
    card_le_sum_bits _ _ fun f => le_add_right (one_le_natBits _)
  have h2 : I.db.s₂.card ≤ ∑ f ∈ I.db.s₂, (natBits f.1 + natBits f.2) :=
    card_le_sum_bits _ _ fun f => le_add_right (one_le_natBits _)
  have h3 : I.db.t.card ≤ ∑ f ∈ I.db.t, (natBits f.1 + natBits f.2.1 + intBits f.2.2) :=
    card_le_sum_bits _ _ fun f => le_add_right (le_add_right (one_le_natBits _))
  have ha : (adom I.db).card ≤ 2 * I.db.s₁.card + 2 * I.db.s₂.card + 2 * I.db.t.card := by
    unfold adom
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Finset.card_union_le _ _) _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) _).trans ?_
    have := Finset.card_image_le (s := I.db.s₁) (f := Prod.fst)
    have := Finset.card_image_le (s := I.db.s₁) (f := Prod.snd)
    have := Finset.card_image_le (s := I.db.s₂) (f := Prod.fst)
    have := Finset.card_image_le (s := I.db.s₂) (f := Prod.snd)
    have := Finset.card_image_le (s := I.db.t) (f := Prod.fst)
    have := Finset.card_image_le (s := I.db.t) (f := fun f => f.2.1)
    omega
  unfold Problem.size
  omega

/-- The encoding of instances: constants as elements, every `T`-fact as an element carrying its
value, and the values and the bound written in binary on `Problem.size I` ordered bit positions,
as a sign and a magnitude code (`intCode`). -/
def encoding (q : Param) : Encoding (L q) Instance where
  size := Problem.size
  Univ := EU
  deceq := fun _ => inferInstance
  fintype := fun _ => inferInstance
  relBool := fun I {_} R x => encRel q I R x
  card_le := Encoding.linear_bound (c := 4) fun I => by
    have := card_adom_le I
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  le_card := Encoding.linear_bound (c := 1) fun I => by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega

theorem encoding_size (q : Param) : (encoding q).size = Problem.size := rfl

/-! ### The encoding represents the instance -/

theorem intCode_lt (z : ℤ) : (intCode z).2 < 2 ^ intBits z := by
  have h1 : (intCode z).2 ≤ z.natAbs := by
    cases z with
    | ofNat n => exact le_refl n
    | negSucc n => exact Nat.le_succ n
  have h2 : z.natAbs < 2 ^ Nat.size z.natAbs := Nat.lt_size_self _
  have h3 : Nat.size z.natAbs ≤ intBits z := by
    unfold intBits natBits
    omega
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h3))

theorem intBits_bound_le (I : Instance) : intBits I.bound ≤ Problem.size I := by
  unfold Problem.size
  omega

theorem intBits_t_le (I : Instance) {f : ℕ × ℕ × ℤ} (hf : f ∈ I.db.t) :
    intBits f.2.2 ≤ Problem.size I := by
  have := Finset.single_le_sum (f := fun f : ℕ × ℕ × ℤ => natBits f.1 + natBits f.2.1 +
    intBits f.2.2) (fun _ _ => Nat.zero_le _) hf
  unfold Problem.size
  omega

theorem lt_two_pow_size (I : Instance) {z : ℤ} (hz : intBits z ≤ Problem.size I) :
    (intCode z).2 < 2 ^ Problem.size I :=
  lt_of_lt_of_le (intCode_lt z) (Nat.pow_le_pow_right (by norm_num) hz)

section EncFacts

variable {q : Param} {I : Instance}

/-- The element of an encoded instance standing for a constant. -/
def cst (q : Param) (I : Instance) (x : {x // x ∈ adom I.db}) : (encoding q).Univ I := Sum.inl x

/-- The element of an encoded instance standing for a `T`-fact. -/
def fct (q : Param) (I : Instance) (f : {f // f ∈ I.db.t}) : (encoding q).Univ I :=
  Sum.inr (Sum.inl f)

/-- The bit position of index `p` of an encoded instance. -/
def encPos (q : Param) (I : Instance) (p : Fin (Problem.size I)) : (encoding q).Univ I :=
  Sum.inr (Sum.inr p)

theorem pt_cases (u : (encoding q).Univ I) :
    (∃ x, u = cst q I x) ∨ (∃ f, u = fct q I f) ∨ ∃ p, u = encPos q I p := by
  rcases u with x | f | p
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr (Or.inl ⟨f, rfl⟩)
  · exact Or.inr (Or.inr ⟨p, rfl⟩)

theorem enc_S1 (a b : (encoding q).Univ I) : S1 a b ↔ s1B I a b = true := Iff.rfl
theorem enc_S2 (a b : (encoding q).Univ I) : S2 a b ↔ s2B I a b = true := Iff.rfl
theorem enc_TKey (e a b : (encoding q).Univ I) : TKey e a b ↔ tkeyB I e a b = true := Iff.rfl
theorem enc_Mark1 (a : (encoding q).Univ I) : Mark1 a ↔ mark1B q I a = true := Iff.rfl
theorem enc_Mark2 (a : (encoding q).Univ I) : Mark2 a ↔ mark2B q I a = true := Iff.rfl

theorem binEnum_enc : BinEnum (PLe (A := (encoding q).Univ I)) Posn (encPos q I) where
  injective p p' h := by
    simp only [encPos] at h
    exact Sum.inr_injective (Sum.inr_injective h)
  posn_iff u := by
    change posnB I u = true ↔ _
    rcases pt_cases u with ⟨x, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩
    · simp [posnB, cst, encPos]
    · simp only [posnB, fct, encPos, Bool.false_eq_true, false_iff, not_exists]
      intro p h
      exact Sum.inl_ne_inr (Sum.inr_injective h)
    · exact ⟨fun _ => ⟨p, rfl⟩, fun _ => rfl⟩
  le_iff p p' := by
    change leB I (encPos q I p) (encPos q I p') = true ↔ _
    simp [leB, encPos]

theorem factVal_enc (f : {f // f ∈ I.db.t}) : factVal (fct q I f) = f.1.2.2 := by
  unfold factVal
  have hnum : binNum (PLe (A := (encoding q).Univ I)) Posn (TBit (fct q I f)) =
      (intCode f.1.2.2).2 :=
    binEnum_enc.binNum_eq_of_testBit _ (lt_two_pow_size I (intBits_t_le I f.2)) _
      fun p => by change tbitB I (fct q I f) (encPos q I p) = true ↔ _; simp [tbitB, fct, encPos]
  rw [hnum]
  change numVal ((intCode f.1.2.2).1 = true) _ = _
  rw [numVal_bool, intOfCode_intCode]

theorem boundVal_enc : boundVal ((encoding q).Univ I) = I.bound := by
  unfold boundVal
  have hnum : binNum (PLe (A := (encoding q).Univ I)) Posn KBit = (intCode I.bound).2 :=
    binEnum_enc.binNum_eq_of_testBit _ (lt_two_pow_size I (intBits_bound_le I)) _
      fun p => by change kbitB I (encPos q I p) = true ↔ _; simp [kbitB, encPos]
  rw [hnum]
  change numVal ((intCode I.bound).1 = true) _ = _
  rw [numVal_bool, intOfCode_intCode]

theorem enc_S1_inv {a b : (encoding q).Univ I} (h : S1 a b) :
    ∃ x y, a = cst q I x ∧ b = cst q I y ∧ (x.1, y.1) ∈ I.db.s₁ := by
  rw [enc_S1] at h
  rcases pt_cases a with ⟨x, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases pt_cases b with ⟨y, rfl⟩ | ⟨g, rfl⟩ | ⟨p', rfl⟩ <;>
    simp [s1B, cst, fct, encPos] at h
  exact ⟨x, y, rfl, rfl, h⟩

theorem enc_S2_inv {a b : (encoding q).Univ I} (h : S2 a b) :
    ∃ x y, a = cst q I x ∧ b = cst q I y ∧ (x.1, y.1) ∈ I.db.s₂ := by
  rw [enc_S2] at h
  rcases pt_cases a with ⟨x, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases pt_cases b with ⟨y, rfl⟩ | ⟨g, rfl⟩ | ⟨p', rfl⟩ <;>
    simp [s2B, cst, fct, encPos] at h
  exact ⟨x, y, rfl, rfl, h⟩

theorem enc_TKey_inv {e a b : (encoding q).Univ I} (h : TKey e a b) :
    ∃ f x y, e = fct q I f ∧ a = cst q I x ∧ b = cst q I y ∧
      f.1.1 = x.1 ∧ f.1.2.1 = y.1 := by
  rw [enc_TKey] at h
  rcases pt_cases e with ⟨z, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases pt_cases a with ⟨x, rfl⟩ | ⟨g, rfl⟩ | ⟨p', rfl⟩ <;>
    rcases pt_cases b with ⟨y, rfl⟩ | ⟨g', rfl⟩ | ⟨p'', rfl⟩ <;>
    simp [tkeyB, cst, fct, encPos] at h
  exact ⟨f, x, y, rfl, rfl, rfl, h⟩

theorem enc_active {a : (encoding q).Univ I} (h : Active a) : ∃ x, a = cst q I x := by
  obtain ⟨b, h | h | h | h | ⟨e, h | h⟩⟩ := h
  · obtain ⟨x, y, rfl, rfl, -⟩ := enc_S1_inv h; exact ⟨x, rfl⟩
  · obtain ⟨x, y, rfl, rfl, -⟩ := enc_S1_inv h; exact ⟨y, rfl⟩
  · obtain ⟨x, y, rfl, rfl, -⟩ := enc_S2_inv h; exact ⟨x, rfl⟩
  · obtain ⟨x, y, rfl, rfl, -⟩ := enc_S2_inv h; exact ⟨y, rfl⟩
  · obtain ⟨f, x, y, rfl, rfl, rfl, -⟩ := enc_TKey_inv h; exact ⟨x, rfl⟩
  · obtain ⟨f, x, y, rfl, rfl, rfl, -⟩ := enc_TKey_inv h; exact ⟨y, rfl⟩

theorem cst_inj {x y : {x // x ∈ adom I.db}} (h : cst q I x = cst q I y) : x = y :=
  Sum.inl_injective h

theorem mem_adom_s₁ {x y : ℕ} (h : (x, y) ∈ I.db.s₁) : x ∈ adom I.db ∧ y ∈ adom I.db := by
  constructor <;> simp only [adom, Finset.mem_union, Finset.mem_image] <;> aesop

theorem mem_adom_s₂ {x y : ℕ} (h : (x, y) ∈ I.db.s₂) : x ∈ adom I.db ∧ y ∈ adom I.db := by
  constructor <;> simp only [adom, Finset.mem_union, Finset.mem_image] <;> aesop

theorem mem_adom_t {x y : ℕ} {v : ℤ} (h : (x, y, v) ∈ I.db.t) :
    x ∈ adom I.db ∧ y ∈ adom I.db := by
  constructor <;> simp only [adom, Finset.mem_union, Finset.mem_image] <;> aesop

end EncFacts

/-- The naming of the elements of an encoded instance: a constant is named by itself (the
other elements, which are not constants of facts, are all named `0`). -/
def encName (q : Param) (I : Instance) : (encoding q).Univ I → ℕ :=
  Sum.elim Subtype.val (fun _ => 0)

theorem encName_cst (q : Param) (I : Instance) (x : {x // x ∈ adom I.db}) :
    encName q I (cst q I x) = x.1 := rfl

theorem rep_enc (q : Param) (I : Instance) : Rep q ((encoding q).Univ I) (encName q I) I := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y v => ?_, boundVal_enc.symm,
    fun a b ha hb he => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · constructor
    · intro h
      refine ⟨cst q I ⟨x, (mem_adom_s₁ h).1⟩, cst q I ⟨y, (mem_adom_s₁ h).2⟩, ?_, rfl, rfl⟩
      rw [enc_S1]; simpa [s1B, cst] using h
    · rintro ⟨a, b, hab, rfl, rfl⟩
      obtain ⟨x, y, rfl, rfl, h⟩ := enc_S1_inv hab
      exact h
  · constructor
    · intro h
      refine ⟨cst q I ⟨x, (mem_adom_s₂ h).1⟩, cst q I ⟨y, (mem_adom_s₂ h).2⟩, ?_, rfl, rfl⟩
      rw [enc_S2]; simpa [s2B, cst] using h
    · rintro ⟨a, b, hab, rfl, rfl⟩
      obtain ⟨x, y, rfl, rfl, h⟩ := enc_S2_inv hab
      exact h
  · constructor
    · intro h
      refine ⟨fct q I ⟨(x, y, v), h⟩, cst q I ⟨x, (mem_adom_t h).1⟩,
        cst q I ⟨y, (mem_adom_t h).2⟩, ?_, rfl, rfl, factVal_enc _⟩
      rw [enc_TKey]; simp [tkeyB, cst, fct]
    · rintro ⟨e, a, b, hab, rfl, rfl, rfl⟩
      obtain ⟨f, x, y, rfl, rfl, rfl, h1, h2⟩ := enc_TKey_inv hab
      rw [factVal_enc, encName_cst, encName_cst]
      have : ((x.1, y.1, f.1.2.2) : ℕ × ℕ × ℤ) = f.1 := by rw [← h1, ← h2]
      rw [this]; exact f.2
  · obtain ⟨x, rfl⟩ := enc_active ha
    obtain ⟨y, rfl⟩ := enc_active hb
    rw [encName_cst, encName_cst] at he
    rw [Subtype.ext he]
  · obtain ⟨x, rfl⟩ := enc_active ha
    rw [enc_Mark1, encName_cst]; simp [mark1B, cst]
  · obtain ⟨x, rfl⟩ := enc_active ha
    rw [enc_Mark2, encName_cst]; simp [mark2B, cst]

theorem wf_enc (q : Param) (I : Instance) : WF q ((encoding q).Univ I) := by
  have m1 : ∀ a : (encoding q).Univ I, Mark1 a → ∃ x, a = cst q I x ∧ x.1 = q.c₁ := by
    intro a h
    rw [enc_Mark1] at h
    rcases pt_cases a with ⟨x, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ <;> simp [mark1B, cst, fct, encPos] at h
    exact ⟨x, rfl, h⟩
  have m2 : ∀ a : (encoding q).Univ I, Mark2 a → ∃ x, a = cst q I x ∧ x.1 = q.c₂ := by
    intro a h
    rw [enc_Mark2] at h
    rcases pt_cases a with ⟨x, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ <;> simp [mark2B, cst, fct, encPos] at h
    exact ⟨x, rfl, h⟩
  refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_, fun hc a => ?_, fun hc a ⟨ha, hb⟩ => ?_⟩
  · obtain ⟨x, rfl, hx⟩ := m1 a ha
    obtain ⟨y, rfl, hy⟩ := m1 b hb
    rw [Subtype.ext (hx.trans hy.symm)]
  · obtain ⟨x, rfl, hx⟩ := m2 a ha
    obtain ⟨y, rfl, hy⟩ := m2 b hb
    rw [Subtype.ext (hx.trans hy.symm)]
  · rw [enc_Mark1, enc_Mark2]
    rcases pt_cases a with ⟨x, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ <;> simp [mark1B, mark2B, cst, fct, encPos, hc]
  · obtain ⟨x, rfl, hx⟩ := m1 a ha
    obtain ⟨y, hy, hy'⟩ := m2 _ hb
    rw [cst_inj hy] at hx
    exact hc (hx.symm.trans hy')

theorem faithful (q : Param) :
    (encoding q).Faithful (IsYes q) (wellFormed q ⊓ problem q) := fun I => by
  have hW : wellFormed q ((encoding q).Univ I) := (realize_wfSentence q _).mpr (wf_enc q I)
  rw [DecisionProblem.min_holds, problem_iff_of_rep (rep_enc q I)]
  exact ⟨fun h => ⟨hW, h⟩, And.right⟩

/-! ### The decoding -/

section Decoder

variable (q : Param) (S : FinPresentation Lang)

/-- The rank of a bit position of a presented structure: the number of positions strictly
below it. -/
def dRank (p : Fin S.card) : ℕ :=
  (Finset.univ.filter fun p' =>
    S.relBool rPosn ![p'] = true ∧ S.relBool rLe ![p', p] = true ∧ p' ≠ p).card

/-- The number written in binary by the set of bit positions `bit`. -/
def dMag (bit : Fin S.card → Bool) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p => S.relBool rPosn ![p] = true ∧ bit p = true), 2 ^ dRank S p

/-- The name of an element: `c₁` or `c₂` if it is so marked, otherwise a number above both. -/
def dName (a : Fin S.card) : ℕ :=
  if S.relBool rMark1 ![a] then q.c₁ else if S.relBool rMark2 ![a] then q.c₂
  else q.c₁ + q.c₂ + 1 + a.1

/-- The value carried by an element read as a `T`-fact. -/
def dVal (e : Fin S.card) : ℤ :=
  intOfCode (S.relBool rTNeg ![e]) (dMag S fun p => S.relBool rTBit ![e, p])

/-- The database of a presented structure, its elements named by `dName`. -/
def dDB : DB where
  s₁ := (Finset.univ.filter fun x : Fin S.card × Fin S.card =>
    S.relBool rS1 ![x.1, x.2] = true).image fun x => (dName q S x.1, dName q S x.2)
  s₂ := (Finset.univ.filter fun x : Fin S.card × Fin S.card =>
    S.relBool rS2 ![x.1, x.2] = true).image fun x => (dName q S x.1, dName q S x.2)
  t := (Finset.univ.filter fun x : Fin S.card × Fin S.card × Fin S.card =>
    S.relBool rTKey ![x.1, x.2.1, x.2.2] = true).image
      fun x => (dName q S x.2.1, dName q S x.2.2, dVal S x.1)

/-- The bound of a presented structure. -/
def dBound : ℤ := intOfCode (S.relBool rKNeg ![]) (dMag S fun p => S.relBool rKBit ![p])

/-- Well-formedness of a presented structure, as a computation. -/
def wfB : Bool :=
  decide ((∀ a b : Fin S.card, S.relBool rMark1 ![a] = true → S.relBool rMark1 ![b] = true →
      a = b) ∧
    (∀ a b : Fin S.card, S.relBool rMark2 ![a] = true → S.relBool rMark2 ![b] = true → a = b) ∧
    (q.c₁ = q.c₂ → ∀ a : Fin S.card, S.relBool rMark1 ![a] = true ↔ S.relBool rMark2 ![a] = true) ∧
    (q.c₁ ≠ q.c₂ → ∀ a : Fin S.card,
      ¬(S.relBool rMark1 ![a] = true ∧ S.relBool rMark2 ![a] = true)))

/-- The decoder: a well-formed presented structure is read as the instance it represents. -/
def dec : Option Instance := if wfB q S then some ⟨dDB q S, dBound S⟩ else none

end Decoder

section DecoderFacts

variable {q : Param} {S : FinPresentation Lang}

theorem wfB_iff : wfB q S = true ↔ WF q (Fin S.card) := by
  unfold wfB
  rw [decide_eq_true_iff]
  rfl

theorem binNum_dMag (bit : Fin S.card → Bool) :
    binNum (PLe (A := Fin S.card)) Posn (fun p => bit p = true) = dMag S bit := by
  classical
  unfold binNum dMag
  have hset : {p : Fin S.card | Posn p ∧ bit p = true} =
      ↑(Finset.univ.filter fun p => S.relBool rPosn ![p] = true ∧ bit p = true) := by
    ext p
    simp [Posn]
  rw [hset, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  unfold bitRank dRank
  have hset' : {p' : Fin S.card | Posn p' ∧ PLe p' p ∧ p' ≠ p} =
      ↑(Finset.univ.filter fun p' =>
        S.relBool rPosn ![p'] = true ∧ S.relBool rLe ![p', p] = true ∧ p' ≠ p) := by
    ext p'
    simp [Posn, PLe]
  rw [hset', Set.ncard_coe_finset]

theorem factVal_dec (e : Fin S.card) : factVal e = dVal S e := by
  unfold factVal dVal
  rw [← binNum_dMag]
  exact numVal_bool _ _

theorem boundVal_dec : boundVal (Fin S.card) = dBound S := by
  unfold boundVal dBound
  rw [← binNum_dMag]
  exact numVal_bool _ _

theorem rep_dec (h : WF q (Fin S.card)) : Rep q (Fin S.card) (dName q S) ⟨dDB q S, dBound S⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hm1 : ∀ a : Fin S.card, Mark1 a ↔ S.relBool rMark1 ![a] = true := fun _ => Iff.rfl
  have hm2 : ∀ a : Fin S.card, Mark2 a ↔ S.relBool rMark2 ![a] = true := fun _ => Iff.rfl
  have n1 : ∀ a : Fin S.card, dName q S a = q.c₁ ↔ Mark1 a := by
    intro a
    rw [hm1]
    unfold dName
    by_cases ha : S.relBool rMark1 ![a] = true
    · simp [ha]
    · by_cases hb : S.relBool rMark2 ![a] = true
      · have hc : q.c₁ ≠ q.c₂ := fun hc => ha (((h3 hc) a).mpr hb)
        simp only [ha, hb, ite_true, Bool.false_eq_true, ite_false, iff_false]
        exact fun e => hc e.symm
      · simp only [ha, hb, Bool.false_eq_true, ite_false, iff_false]
        omega
  have n2 : ∀ a : Fin S.card, dName q S a = q.c₂ ↔ Mark2 a := by
    intro a
    rw [hm2]
    unfold dName
    by_cases ha : S.relBool rMark1 ![a] = true
    · simp only [ha, ite_true]
      by_cases hc : q.c₁ = q.c₂
      · simp only [hc, true_iff]
        exact ((h3 hc) a).mp ha
      · simp only [hc, false_iff]
        exact fun hb => h4 hc a ⟨ha, hb⟩
    · by_cases hb : S.relBool rMark2 ![a] = true
      · simp [ha, hb]
      · simp only [ha, hb, Bool.false_eq_true, ite_false, iff_false]
        omega
  have inj : ∀ a b : Fin S.card, dName q S a = dName q S b → a = b := by
    intro a b he
    by_cases ha : Mark1 a
    · have hb : Mark1 b := (n1 b).mp (he ▸ (n1 a).mpr ha)
      exact h1 a b ha hb
    by_cases hb : Mark1 b
    · exact absurd ((n1 a).mp (he.symm ▸ (n1 b).mpr hb)) ha
    by_cases ha' : Mark2 a
    · exact h2 a b ha' ((n2 b).mp (he ▸ (n2 a).mpr ha'))
    by_cases hb' : Mark2 b
    · exact absurd ((n2 a).mp (he.symm ▸ (n2 b).mpr hb')) ha'
    rw [hm1] at ha hb
    rw [hm2] at ha' hb'
    unfold dName at he
    simp only [ha, hb, ha', hb', Bool.false_eq_true, ite_false] at he
    exact Fin.ext (by omega)
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y v => ?_, boundVal_dec.symm,
    fun a b _ _ he => inj a b he, fun a _ => n1 a, fun a _ => n2 a⟩
  · simp only [dDB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, Prod.exists]
    rfl
  · simp only [dDB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, Prod.exists]
    rfl
  · simp only [dDB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq, Prod.exists, factVal_dec]
    rfl

end DecoderFacts

/-- The decoding of well-formed structures into instances. -/
def decoding (q : Param) : Decoding (L q) (wellFormed q) (IsYes q) (problem q) where
  dec := dec q
  sound S i hi := by
    unfold dec at hi
    split at hi
    · next hw =>
      rw [Option.mem_def, Option.some.injEq] at hi
      subst hi
      exact (problem_iff_of_rep (rep_dec (wfB_iff.mp hw))).symm
    · exact absurd hi (by simp)
  total S _ hW := by
    have hw : wfB q S = true := wfB_iff.mpr ((realize_wfSentence q _).mp hW)
    unfold dec
    simp [hw]

end Spec

/-- Theorem 7.9: for all constants `c₁`, `c₂`, the decision version of GLB-CQA(g()) is NP-hard,
on well-formed structures. -/
def MainStatement : Prop :=
  ∀ q, DescriptiveComplexity.NP.Hard (Spec.wellFormed q ⊓ Spec.problem q)
