import Spec

/-!
# Generic lemmas on reading a `Spec.L`-structure: ranks, binary values, decoded atoms
-/

namespace Proof

open Problem FirstOrder Language

section Gen

variable {B : Type} [Spec.L.Structure B] [Finite B]

theorem rank_lt (htrans : ∀ x y z : B, Spec.Lt x y → Spec.Lt y z → Spec.Lt x z)
    (hirr : ∀ x : B, ¬ Spec.Lt x x) {p q : B} (hp : Spec.Pos p) (h : Spec.Lt p q) :
    Spec.rank p < Spec.rank q := by
  classical
  unfold Spec.rank
  have : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  refine Finset.card_lt_card ?_
  refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.mpr ⟨p, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, htrans _ _ _ hx.2 h⟩
  · simp [hp, h]
  · simp [hirr]

theorem rank_inj (htrans : ∀ x y z : B, Spec.Lt x y → Spec.Lt y z → Spec.Lt x z)
    (hirr : ∀ x : B, ¬ Spec.Lt x x)
    (htot : ∀ x y : B, Spec.Pos x → Spec.Pos y → x = y ∨ Spec.Lt x y ∨ Spec.Lt y x)
    {p q : B} (hp : Spec.Pos p) (hq : Spec.Pos q) (h : Spec.rank p = Spec.rank q) : p = q := by
  rcases htot p q hp hq with e | l | l
  · exact e
  · exact absurd h (rank_lt htrans hirr hp l).ne
  · exact absurd h.symm (rank_lt htrans hirr hq l).ne

theorem binVal_single {Bp : B → Prop} {ρ : B} (hρ : Spec.Pos ρ)
    (h : ∀ p, Spec.Pos p → (Bp p ↔ p = ρ)) : Spec.binVal Bp = 2 ^ Spec.rank ρ := by
  classical
  unfold Spec.binVal
  rw [finsum_eq_single _ ρ]
  · rw [if_pos ⟨hρ, (h ρ hρ).mpr rfl⟩]
  · intro p hp
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hp ((h p h1).mp h2)

end Gen

end Proof
