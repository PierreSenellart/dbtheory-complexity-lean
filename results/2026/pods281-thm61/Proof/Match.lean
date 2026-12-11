import Proof.Combin
import DescriptiveComplexity.Problems.ThreeDimMatching

/-!
# The augmented matching instance

From a triple system `A`, the abstract instance over `Option A` of `Proof.Combin`: the three
classes and the triples of `A` (inside the classes), each class augmented with a new element
`none`, and the triples with the new triple `(none, none, none)`. The new triple makes `X`
nonempty (so that `k = |X| ≥ 1`) without changing the answer.
-/

namespace Proof

open FirstOrder Language DescriptiveComplexity

variable {A : Type} [Language.tripleSys.Structure A] [Fintype A]

open Classical in
/-- The augmented first class. -/
noncomputable def Xs (A : Type) [Language.tripleSys.Structure A] [Fintype A] :
    Finset (Option A) :=
  insert none ((Finset.univ.filter fun a : A => TSXEl a).map Function.Embedding.some)

open Classical in
/-- The augmented second class. -/
noncomputable def Ys (A : Type) [Language.tripleSys.Structure A] [Fintype A] :
    Finset (Option A) :=
  insert none ((Finset.univ.filter fun a : A => TSYEl a).map Function.Embedding.some)

open Classical in
/-- The augmented third class. -/
noncomputable def Zs (A : Type) [Language.tripleSys.Structure A] [Fintype A] :
    Finset (Option A) :=
  insert none ((Finset.univ.filter fun a : A => TSZEl a).map Function.Embedding.some)

/-- A triple of `A`, as a triple of `Option A`. -/
def some3 (t : A × A × A) : Option A × Option A × Option A := (some t.1, some t.2.1, some t.2.2)

theorem some3_injective : Function.Injective (some3 (A := A)) := by
  intro t t' h
  simp only [some3, Prod.mk.injEq, Option.some.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- A triple of `A` in the classes. -/
def GoodTrip (t : A × A × A) : Prop :=
  TSTrip t.1 t.2.1 t.2.2 ∧ TSXEl t.1 ∧ TSYEl t.2.1 ∧ TSZEl t.2.2

open Classical in
/-- The augmented triples. -/
noncomputable def Ts (A : Type) [Language.tripleSys.Structure A] [Fintype A] :
    Finset (Option A × Option A × Option A) :=
  insert (none, none, none) ((Finset.univ.filter fun t : A × A × A => GoodTrip t).image some3)

theorem mem_Xs {a : Option A} : a ∈ Xs A ↔ a = none ∨ ∃ x, TSXEl x ∧ a = some x := by
  simp [Xs, eq_comm]

theorem mem_Ys {a : Option A} : a ∈ Ys A ↔ a = none ∨ ∃ x, TSYEl x ∧ a = some x := by
  simp [Ys, eq_comm]

theorem mem_Zs {a : Option A} : a ∈ Zs A ↔ a = none ∨ ∃ x, TSZEl x ∧ a = some x := by
  simp [Zs, eq_comm]

theorem mem_Ts {t : Option A × Option A × Option A} :
    t ∈ Ts A ↔ t = (none, none, none) ∨ ∃ t', GoodTrip t' ∧ t = some3 t' := by
  simp [Ts, eq_comm]

theorem Xs_nonempty : (Xs A).Nonempty := ⟨none, by simp [Xs]⟩

theorem Ts_hT : ∀ t ∈ Ts A, t.1 ∈ Xs A ∧ t.2.1 ∈ Ys A ∧ t.2.2 ∈ Zs A := by
  intro t ht
  rcases mem_Ts.mp ht with rfl | ⟨t', ⟨-, hx, hy, hz⟩, rfl⟩
  · simp [Xs, Ys, Zs]
  · exact ⟨mem_Xs.mpr (Or.inr ⟨_, hx, rfl⟩), mem_Ys.mpr (Or.inr ⟨_, hy, rfl⟩),
      mem_Zs.mpr (Or.inr ⟨_, hz, rfl⟩)⟩

/-- Injectivity of a projection on a set whose image has the same cardinality. -/
theorem injOn_of_card {α β : Type} [DecidableEq β] {s : Finset α} {f : α → β}
    (h : (s.image f).card = s.card) : Set.InjOn f s :=
  Finset.card_image_iff.mp h

theorem pm_iff [DecidableEq A] : PM (Xs A) (Ys A) (Zs A) (Ts A) ↔ HasThreeDimMatching A := by
  classical
  constructor
  · rintro ⟨M, hMT, hx, hy, hz, cx, cy, cz⟩
    have ix : Set.InjOn (coord .x) (M : Set (Option A × Option A × Option A)) := injOn_of_card (by rw [hx, cx])
    have iy : Set.InjOn (coord .y1) (M : Set (Option A × Option A × Option A)) := injOn_of_card (by rw [hy, cy])
    have iz : Set.InjOn (coord .z1) (M : Set (Option A × Option A × Option A)) := injOn_of_card (by rw [hz, cz])
    have hgood : ∀ x y z, some3 (x, y, z) ∈ M → GoodTrip (x, y, z) := by
      intro x y z hm
      rcases mem_Ts.mp (hMT hm) with h | ⟨t', ht', he⟩
      · simp [some3] at h
      · rw [some3_injective he]
        exact ht'
    refine ⟨Finite.of_fintype A, fun x y z => some3 (x, y, z) ∈ M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z hm
      exact hgood x y z hm
    · intro x hxX
      have : some x ∈ M.image (coord .x) := hx ▸ mem_Xs.mpr (Or.inr ⟨x, hxX, rfl⟩)
      obtain ⟨t, htM, hte⟩ := Finset.mem_image.mp this
      rcases mem_Ts.mp (hMT htM) with rfl | ⟨⟨x', y', z'⟩, -, rfl⟩
      · simp [coord] at hte
      · simp only [coord, some3, Option.some.injEq] at hte
        subst hte
        exact ⟨y', z', htM⟩
    · intro y hyY
      have : some y ∈ M.image (coord .y1) := hy ▸ mem_Ys.mpr (Or.inr ⟨y, hyY, rfl⟩)
      obtain ⟨t, htM, hte⟩ := Finset.mem_image.mp this
      rcases mem_Ts.mp (hMT htM) with rfl | ⟨⟨x', y', z'⟩, -, rfl⟩
      · simp [coord] at hte
      · simp only [coord, some3, Option.some.injEq] at hte
        subst hte
        exact ⟨x', z', htM⟩
    · intro z hzZ
      have : some z ∈ M.image (coord .z1) := hz ▸ mem_Zs.mpr (Or.inr ⟨z, hzZ, rfl⟩)
      obtain ⟨t, htM, hte⟩ := Finset.mem_image.mp this
      rcases mem_Ts.mp (hMT htM) with rfl | ⟨⟨x', y', z'⟩, -, rfl⟩
      · simp [coord] at hte
      · simp only [coord, some3, Option.some.injEq] at hte
        subst hte
        exact ⟨x', y', htM⟩
    · intro x y z y' z' h1 h2
      have := ix h1 h2 rfl
      simp only [some3, Prod.mk.injEq, Option.some.injEq, true_and] at this
      exact this
    · intro x y z x' z' h1 h2
      have := iy h1 h2 rfl
      simp only [some3, Prod.mk.injEq, Option.some.injEq] at this
      exact ⟨this.1, this.2.2⟩
    · intro x y z x' y' h1 h2
      have := iz h1 h2 rfl
      simp only [some3, Prod.mk.injEq, Option.some.injEq, and_true] at this
      exact this
  · rintro ⟨-, R, hsub, hx, hy, hz, ux, uy, uz⟩
    let M : Finset (Option A × Option A × Option A) :=
      insert (none, none, none)
        ((Finset.univ.filter fun t : A × A × A => R t.1 t.2.1 t.2.2).image some3)
    have mem_M : ∀ t, t ∈ M ↔ t = (none, none, none) ∨ ∃ t' : A × A × A,
        R t'.1 t'.2.1 t'.2.2 ∧ t = some3 t' := by
      intro t
      simp [M, eq_comm]
    have hMT : M ⊆ Ts A := by
      intro t ht
      rcases (mem_M t).mp ht with rfl | ⟨t', hR, rfl⟩
      · exact mem_Ts.mpr (Or.inl rfl)
      · exact mem_Ts.mpr (Or.inr ⟨t', ⟨(hsub _ _ _ hR).1, (hsub _ _ _ hR).2⟩, rfl⟩)
    have injx : Set.InjOn (coord .x) (M : Set (Option A × Option A × Option A)) := by
      intro t ht t' ht' he
      rcases (mem_M t).mp ht with rfl | ⟨⟨a, b, c⟩, hR, rfl⟩ <;>
        rcases (mem_M t').mp ht' with rfl | ⟨⟨a', b', c'⟩, hR', rfl⟩
      · rfl
      · simp [coord, some3] at he
      · simp [coord, some3] at he
      · simp only [coord, some3, Option.some.injEq] at he
        subst he
        obtain ⟨rfl, rfl⟩ := ux _ _ _ _ _ hR hR'
        rfl
    have injy : Set.InjOn (coord .y1) (M : Set (Option A × Option A × Option A)) := by
      intro t ht t' ht' he
      rcases (mem_M t).mp ht with rfl | ⟨⟨a, b, c⟩, hR, rfl⟩ <;>
        rcases (mem_M t').mp ht' with rfl | ⟨⟨a', b', c'⟩, hR', rfl⟩
      · rfl
      · simp [coord, some3] at he
      · simp [coord, some3] at he
      · simp only [coord, some3, Option.some.injEq] at he
        subst he
        obtain ⟨rfl, rfl⟩ := uy _ _ _ _ _ hR hR'
        rfl
    have injz : Set.InjOn (coord .z1) (M : Set (Option A × Option A × Option A)) := by
      intro t ht t' ht' he
      rcases (mem_M t).mp ht with rfl | ⟨⟨a, b, c⟩, hR, rfl⟩ <;>
        rcases (mem_M t').mp ht' with rfl | ⟨⟨a', b', c'⟩, hR', rfl⟩
      · rfl
      · simp [coord, some3] at he
      · simp [coord, some3] at he
      · simp only [coord, some3, Option.some.injEq] at he
        subst he
        obtain ⟨rfl, rfl⟩ := uz _ _ _ _ _ hR hR'
        rfl
    have ex : M.image (coord .x) = Xs A := by
      ext a
      rw [Finset.mem_image, mem_Xs]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases (mem_M t).mp ht with rfl | ⟨t', hR, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t'.1, (hsub _ _ _ hR).2.1, rfl⟩
      · rintro (rfl | ⟨x, hxX, rfl⟩)
        · exact ⟨_, (mem_M _).mpr (Or.inl rfl), rfl⟩
        · obtain ⟨y, z, hR⟩ := hx x hxX
          exact ⟨_, (mem_M _).mpr (Or.inr ⟨(x, y, z), hR, rfl⟩), rfl⟩
    have ey : M.image (coord .y1) = Ys A := by
      ext a
      rw [Finset.mem_image, mem_Ys]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases (mem_M t).mp ht with rfl | ⟨t', hR, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t'.2.1, (hsub _ _ _ hR).2.2.1, rfl⟩
      · rintro (rfl | ⟨y, hyY, rfl⟩)
        · exact ⟨_, (mem_M _).mpr (Or.inl rfl), rfl⟩
        · obtain ⟨x, z, hR⟩ := hy y hyY
          exact ⟨_, (mem_M _).mpr (Or.inr ⟨(x, y, z), hR, rfl⟩), rfl⟩
    have ez : M.image (coord .z1) = Zs A := by
      ext a
      rw [Finset.mem_image, mem_Zs]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rcases (mem_M t).mp ht with rfl | ⟨t', hR, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t'.2.2, (hsub _ _ _ hR).2.2.2, rfl⟩
      · rintro (rfl | ⟨z, hzZ, rfl⟩)
        · exact ⟨_, (mem_M _).mpr (Or.inl rfl), rfl⟩
        · obtain ⟨x, y, hR⟩ := hz z hzZ
          exact ⟨_, (mem_M _).mpr (Or.inr ⟨(x, y, z), hR, rfl⟩), rfl⟩
    refine ⟨M, hMT, ex, ey, ez, ?_, ?_, ?_⟩
    · rw [← ex, Finset.card_image_of_injOn injx]
    · rw [← ey, Finset.card_image_of_injOn injy]
    · rw [← ez, Finset.card_image_of_injOn injz]

end Proof
