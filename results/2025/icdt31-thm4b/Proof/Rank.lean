import Mathlib

/-!
# Ranks in a strict linear order on a subset of a finite type
-/

namespace Proof

set_option autoImplicit false

open Classical

variable {A : Type} [Finite A]

/-- `lt` is a strict linear order on the elements satisfying `S`, relating only them. -/
structure SOrd (S : A → Prop) (lt : A → A → Prop) : Prop where
  dom : ∀ x y, lt x y → S x ∧ S y
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z
  total : ∀ x y, S x → S y → lt x y ∨ x = y ∨ lt y x

variable {S : A → Prop} {lt : A → A → Prop}

/-- The rank: the number of elements below. -/
noncomputable def rk (S : A → Prop) (lt : A → A → Prop) (x : A) : ℕ :=
  Nat.card {y : A // S y ∧ lt y x}

/-- The number of elements of the sort. -/
noncomputable def cnt (S : A → Prop) : ℕ := Nat.card {y : A // S y}

attribute [local instance] Fintype.ofFinite

theorem rk_eq (x : A) : rk S lt x = (Finset.univ.filter fun y => S y ∧ lt y x).card := by
  rw [rk, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem cnt_eq : cnt S = (Finset.univ.filter S).card := by
  rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype]

namespace SOrd

variable (h : SOrd S lt)
include h

theorem rk_lt {x y : A} (hxy : lt x y) : rk S lt x < rk S lt y := by
  rw [rk_eq, rk_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(h.dom x y hxy).1, hxy⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ => h.irrefl x
  · intro z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun ⟨hz, hzx⟩ => ⟨hz, h.trans z x y hzx hxy⟩

theorem rk_lt_iff {x y : A} (hx : S x) (hy : S y) : rk S lt x < rk S lt y ↔ lt x y := by
  refine ⟨fun hr => ?_, h.rk_lt⟩
  rcases h.total x y hx hy with h1 | rfl | h1
  · exact h1
  · exact absurd hr (lt_irrefl _)
  · exact absurd (h.rk_lt h1) (by omega)

theorem rk_inj {x y : A} (hx : S x) (hy : S y) (he : rk S lt x = rk S lt y) : x = y := by
  rcases h.total x y hx hy with h1 | h1 | h1
  · exact absurd (h.rk_lt h1) (by omega)
  · exact h1
  · exact absurd (h.rk_lt h1) (by omega)

theorem rk_lt_cnt {x : A} (hx : S x) : rk S lt x < cnt S := by
  rw [rk_eq, cnt_eq]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, ?_, ?_⟩
    · simpa using hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ => h.irrefl x
  · intro z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hz => hz.1

theorem exists_rk {i : ℕ} (hi : i < cnt S) : ∃ x, S x ∧ rk S lt x = i := by
  let f : {x // S x} → Fin (cnt S) := fun x => ⟨rk S lt x.1, h.rk_lt_cnt x.2⟩
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (h.rk_inj x.2 y.2 (congrArg Fin.val hxy))
  have hcard : Fintype.card {x // S x} = Fintype.card (Fin (cnt S)) := by
    rw [Fintype.card_fin, cnt, Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩).2 ⟨i, hi⟩
  exact ⟨x.1, x.2, congrArg Fin.val hx⟩

theorem rk_zero_iff {x : A} (hx : S x) : rk S lt x = 0 ↔ ∀ z, ¬ lt z x := by
  rw [rk_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h0 z hz
    exact h0 (Finset.mem_univ z) ⟨(h.dom z x hz).1, hz⟩
  · intro h0 z _ hz
    exact h0 z hz.2

theorem rk_last_iff {x : A} (hx : S x) : rk S lt x + 1 = cnt S ↔ ∀ z, ¬ lt x z := by
  constructor
  · intro he z hz
    have := h.rk_lt hz
    have := h.rk_lt_cnt (h.dom x z hz).2
    omega
  · intro hmax
    have h1 := h.rk_lt_cnt hx
    by_contra hne
    obtain ⟨z, hz, hzr⟩ := h.exists_rk (i := rk S lt x + 1) (by omega)
    exact hmax z ((h.rk_lt_iff hx hz).mp (by omega))

theorem rk_succ_iff {x y : A} (hx : S x) (hy : S y) :
    rk S lt y = rk S lt x + 1 ↔ lt x y ∧ ∀ z, ¬ (lt x z ∧ lt z y) := by
  constructor
  · intro he
    refine ⟨(h.rk_lt_iff hx hy).mp (by omega), fun z ⟨h1, h2⟩ => ?_⟩
    have := h.rk_lt h1
    have := h.rk_lt h2
    omega
  · rintro ⟨hxy, hno⟩
    have h1 := h.rk_lt hxy
    by_contra hne
    obtain ⟨z, hz, hzr⟩ := h.exists_rk (i := rk S lt x + 1) (by
      have := h.rk_lt_cnt hy; omega)
    exact hno z ⟨(h.rk_lt_iff hx hz).mp (by omega), (h.rk_lt_iff hz hy).mp (by omega)⟩

end SOrd

end Proof
