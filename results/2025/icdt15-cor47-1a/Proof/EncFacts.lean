import Proof.EncProof

/-!
# The hardness interpretation: names and values
-/

set_option linter.unusedSectionVars false

namespace Proof

open DescriptiveComplexity FirstOrder Language Structure Spec

/-! ### Values as sums of powers of two, in any well-formed structure -/

section Generic

variable {M : Type} [L.Structure M] [Fintype M]

open Classical

/-- The number whose bits are at the ranks of a set of points. -/
noncomputable def bv (S : Finset M) : ℕ := ∑ p ∈ S, 2 ^ rank p

theorem bv_eq_image (hw : WF M) {S : Finset M} (hS : ∀ p ∈ S, Pt p) :
    bv S = ∑ i ∈ S.image rank, 2 ^ i := by
  rw [bv, Finset.sum_image]
  intro p hp q hq h
  exact rank_inj hw (hS p hp) (hS q hq) h

theorem valOf_eq_bv (hw : WF M) (o : M) {S : Finset M} (hS : ∀ p, p ∈ S ↔ Pt p ∧ Bit o p) :
    valOf o = bv S := by
  have hS' : (Finset.univ.filter fun p => Pt p ∧ Bit o p) = S := by
    ext p; simp [hS]
  rw [valOf, hS', bv_eq_image hw (fun p hp => ((hS p).mp hp).1)]

theorem bv_inj (hw : WF M) {S S' : Finset M} (hS : ∀ p ∈ S, Pt p) (hS' : ∀ p ∈ S', Pt p)
    (h : bv S = bv S') : S = S' := by
  rw [bv_eq_image hw hS, bv_eq_image hw hS'] at h
  have himg : S.image rank = S'.image rank := by
    have := congrArg (fun n => n.bitIndices.toFinset) h
    simpa only [Finset.toFinset_bitIndices_sum_two_pow] using this
  ext p
  constructor
  · intro hp
    have : rank p ∈ S'.image rank := himg ▸ Finset.mem_image_of_mem rank hp
    obtain ⟨q, hq, hr⟩ := Finset.mem_image.mp this
    rwa [← rank_inj hw (hS' q hq) (hS p hp) hr]
  · intro hp
    have : rank p ∈ S.image rank := himg.symm ▸ Finset.mem_image_of_mem rank hp
    obtain ⟨q, hq, hr⟩ := Finset.mem_image.mp this
    rwa [← rank_inj hw (hS q hq) (hS' p hp) hr]

end Generic

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

instance : Finite (MM A) := interp.mapRel_finite A

noncomputable instance : Fintype (MM A) := Fintype.ofFinite _

open Classical

/-! ### Ranks of the two positions -/

theorem rank_p0E : rank (p0E (A := A)) = 0 := by
  rw [rank_eq_ncard, Set.ncard_eq_zero]
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ h
  rw [lt_iff] at h
  rcases h with ⟨-, -, h | ⟨-, h2, h3, -⟩⟩
  · simp [Tg.ord] at h
  · rw [h2] at h3; simp [Tg.multi] at h3

theorem rank_p1E : rank (p1E (A := A)) = 1 := by
  rw [rank_eq_ncard, Set.ncard_eq_one]
  refine ⟨p0E, ?_⟩
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, h⟩
    rw [lt_iff] at h
    rcases h with ⟨hq', -, h | ⟨-, h2, h3, -⟩⟩
    · have h0 : (tg q).ord = 0 := by
        have : (tg (p1E (A := A))).ord = 1 := rfl
        omega
      exact eq_p0E (ord_inj hq' rfl (by rw [h0]; rfl))
    · rw [h2] at h3; simp [Tg.multi] at h3
  · rintro rfl
    exact ⟨(pt_iff _).mpr rfl, (lt_iff _ _).mpr ⟨rfl, rfl, Or.inl (by simp [Tg.ord])⟩⟩

/-! ### Names of symbols -/

/-- The family of a symbol. -/
def Sym.fam : Sym A → Fm
  | .cell => .cell | .st => .st | .tr => .tr | .el => .el | .er => .er
  | .h _ => .h | .v _ => .v | .w _ => .w | .s _ => .s | .nz _ => .nz | .nyy _ _ => .nyy

/-- The first index of a symbol. -/
def Sym.i1 : Sym A → Option A
  | .h i | .v i | .w i | .s i | .nz i | .nyy i _ => some i
  | _ => none

/-- The second index of a symbol. -/
def Sym.i2 : Sym A → Option A
  | .nyy _ y => some y
  | _ => none

theorem Sym.ext' {σ σ' : Sym A} (h1 : σ.fam = σ'.fam) (h2 : σ.i1 = σ'.i1) (h3 : σ.i2 = σ'.i2) :
    σ = σ' := by
  cases σ <;> cases σ' <;> simp_all [Sym.fam, Sym.i1, Sym.i2]

theorem symOf_fam (F : Fm) (x y : A) : (symOf F x y).fam = F := by cases F <;> rfl

theorem symOf_i1 (F : Fm) (x y : A) :
    (symOf F x y).i1 = if 1 ≤ F.nIdx then some x else none := by
  cases F <;> rfl

theorem symOf_i2 (F : Fm) (x y : A) :
    (symOf F x y).i2 = if F.nIdx = 2 then some y else none := by
  cases F <;> rfl

theorem symOf_arity (F : Fm) (x y : A) :
    (symOf F x y).arity = if F.bin then 2 else 1 := by
  cases F <;> rfl

/-- The bits naming a symbol. -/
noncomputable def nmBits (σ : Sym A) : Finset (MM A) :=
  {pmE σ.fam} ∪ (σ.i1.map pi1E).toFinset ∪ (σ.i2.map pi2E).toFinset

theorem mem_nmBits (σ : Sym A) (p : MM A) :
    p ∈ nmBits σ ↔ p = pmE σ.fam ∨ (∃ a, σ.i1 = some a ∧ p = pi1E a) ∨
      (∃ a, σ.i2 = some a ∧ p = pi2E a) := by
  simp only [nmBits, Finset.mem_union, Finset.mem_singleton, Option.mem_toFinset,
    Option.mem_def, Option.map_eq_some_iff]
  constructor
  · rintro ((h | ⟨a, h1, h2⟩) | ⟨a, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, h1, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨a, h1, h2.symm⟩)
  · rintro (h | ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, h1, h2.symm⟩)
    · exact Or.inr ⟨a, h1, h2.symm⟩

theorem nmBits_pt (σ : Sym A) : ∀ p ∈ nmBits σ, Pt p := by
  intro p hp
  rw [pt_iff]
  rcases (mem_nmBits σ p).mp hp with rfl | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> rfl

theorem nmBits_inj {σ σ' : Sym A} (h : nmBits σ = nmBits σ') : σ = σ' := by
  have hm : ∀ p, p ∈ nmBits σ ↔ p ∈ nmBits σ' := fun p => by rw [h]
  refine Sym.ext' ?_ ?_ ?_
  · have := (hm (pmE σ.fam)).mp ((mem_nmBits σ _).mpr (Or.inl rfl))
    rcases (mem_nmBits σ' _).mp this with h1 | ⟨a, -, h1⟩ | ⟨a, -, h1⟩
    · have := congrArg tg h1; simpa using this
    · have := congrArg tg h1; simp at this
    · have := congrArg tg h1; simp at this
  · have key : ∀ (τ τ' : Sym A), (∀ p, p ∈ nmBits τ → p ∈ nmBits τ') → ∀ a, τ.i1 = some a →
        τ'.i1 = some a := by
      intro τ τ' hτ a ha
      rcases (mem_nmBits τ' _).mp (hτ _ ((mem_nmBits τ _).mpr (Or.inr (Or.inl ⟨a, ha, rfl⟩))))
        with h1 | ⟨b, hb, h1⟩ | ⟨b, -, h1⟩
      · have := congrArg tg h1; simp at this
      · rw [pi1E_inj h1]; exact hb
      · have := congrArg tg h1; simp at this
    cases h1 : σ.i1 with
    | none =>
      cases h2 : σ'.i1 with
      | none => rfl
      | some a => exact absurd (key σ' σ (fun p => (hm p).mpr) a h2) (by rw [h1]; simp)
    | some a => exact (key σ σ' (fun p => (hm p).mp) a h1).symm
  · have key : ∀ (τ τ' : Sym A), (∀ p, p ∈ nmBits τ → p ∈ nmBits τ') → ∀ a, τ.i2 = some a →
        τ'.i2 = some a := by
      intro τ τ' hτ a ha
      rcases (mem_nmBits τ' _).mp (hτ _ ((mem_nmBits τ _).mpr (Or.inr (Or.inr ⟨a, ha, rfl⟩))))
        with h1 | ⟨b, -, h1⟩ | ⟨b, hb, h1⟩
      · have := congrArg tg h1; simp at this
      · have := congrArg tg h1; simp at this
      · rw [pi2E_inj h1]; exact hb
    cases h1 : σ.i2 with
    | none =>
      cases h2 : σ'.i2 with
      | none => rfl
      | some a => exact absurd (key σ' σ (fun p => (hm p).mpr) a h2) (by rw [h1]; simp)
    | some a => exact (key σ σ' (fun p => (hm p).mp) a h1).symm

/-! ### Values of elements -/

/-- The bits of an element of `A_j`. -/
noncomputable def vBits (b : Bool × Bool) : Finset (MM A) :=
  (if b.1 then {p0E} else ∅) ∪ (if b.2 then {p1E} else ∅)

theorem bv_vBits (b : Bool × Bool) :
    bv (vBits (A := A) b) = (if b.1 then 1 else 0) + (if b.2 then 2 else 0) := by
  obtain ⟨b1, b2⟩ := b
  have hne : (p0E (A := A)) ≠ p1E := fun h => by have := congrArg tg h; simp at this
  cases b1 <;> cases b2 <;> simp [vBits, bv, rank_p0E, rank_p1E, hne]

/-- The bits of an element of `B`. -/
noncomputable def wBits (x : A × Bool) : Finset (MM A) :=
  {ptE x.1} ∪ (if x.2 then {pfE} else ∅)

theorem wBits_pt (x : A × Bool) : ∀ p ∈ wBits (A := A) x, Pt p := by
  intro p hp
  rw [pt_iff]
  simp only [wBits, Finset.mem_union, Finset.mem_singleton] at hp
  rcases hp with rfl | hp
  · rfl
  · split_ifs at hp with h
    · rw [Finset.mem_singleton] at hp; rw [hp]; rfl
    · simp at hp

theorem wBits_inj : Function.Injective (wBits (A := A)) := by
  intro x y h
  have hm : ∀ p, p ∈ wBits x ↔ p ∈ wBits y := fun p => by rw [h]
  have hpf : ∀ (z : A × Bool), pfE ∈ wBits z ↔ z.2 = true := fun z => by
    simp only [wBits, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · have := congrArg tg h; simp at this
      · split_ifs at h with h'
        · exact h'
        · simp at h
    · intro h'; right; simp [h']
  have hpt : ∀ (z : A × Bool) (a : A), ptE a ∈ wBits z ↔ a = z.1 := fun z a => by
    simp only [wBits, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ptE_inj h
      · split_ifs at h
        · rw [Finset.mem_singleton] at h; have := congrArg tg h; simp at this
        · simp at h
    · intro h'; left; rw [h']
  refine Prod.ext ((hpt y x.1).mp ((hm _).mp ((hpt x x.1).mpr rfl))) ?_
  cases hx : x.2 <;> cases hy : y.2
  · rfl
  · exact absurd ((hm pfE).mpr ((hpf y).mpr hy)) (by rw [hpf, hx]; simp)
  · exact absurd ((hm pfE).mp ((hpf x).mpr hx)) (by rw [hpf, hy]; simp)
  · rfl

/-- **The naming of the reduction.** -/
noncomputable def encE : Enc A where
  nm σ := bv (nmBits σ)
  nm_inj σ σ' h := nmBits_inj (bv_inj wf (nmBits_pt σ) (nmBits_pt σ') h)
  V b := bv (vBits (A := A) b)
  V_inj b b' h := by
    simp only [bv_vBits] at h
    obtain ⟨b1, b2⟩ := b
    obtain ⟨b1', b2'⟩ := b'
    cases b1 <;> cases b2 <;> cases b1' <;> cases b2' <;> simp_all
  W x := bv (wBits x)
  W_inj x y h := wBits_inj (bv_inj wf (wBits_pt x) (wBits_pt y) h)

end Proof
