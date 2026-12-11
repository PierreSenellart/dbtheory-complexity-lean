import Proof.Red2

/-!
# The arithmetic model of the interpreted structure
-/

namespace Proof

theorem mr_lt {u u' b b' n : ℕ} (hb : b < n) (hb' : b' < n) :
    u * n + b < u' * n + b' ↔ u < u' ∨ (u = u' ∧ b < b') := by
  constructor
  · intro h
    rcases lt_trichotomy u u' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1; right; exact ⟨rfl, by omega⟩
    · exfalso; have : u' * n + n ≤ u * n := by nlinarith
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : u * n + n ≤ u' * n := by nlinarith
      omega
    · omega

theorem mr_eq {u u' b b' n : ℕ} (hb : b < n) (hb' : b' < n) :
    u * n + b = u' * n + b' ↔ u = u' ∧ b = b' := by
  constructor
  · intro h
    rcases lt_trichotomy u u' with h1 | h1 | h1
    · exfalso; have := (mr_lt hb hb').mpr (Or.inl h1); omega
    · subst h1; exact ⟨rfl, by omega⟩
    · exfalso; have := (mr_lt hb' hb).mpr (Or.inl h1); omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem pos_le_iff {n g a b r g' a' b' r' : ℕ} (ha : a < n) (hb : b < n) (hr : r < 4) (ha' : a' < n)
    (hb' : b' < n) (hr' : r' < 4) :
    pos n g a b r ≤ pos n g' a' b' r' ↔
      g < g' ∨ (g = g' ∧ (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ r ≤ r'))))) := by
  unfold pos
  have e1 : 4 * ((g * n + a) * n + b) + r ≤ 4 * ((g' * n + a') * n + b') + r' ↔
      ((g * n + a) * n + b) * 4 + r < ((g' * n + a') * n + b') * 4 + r' ∨
        ((g * n + a) * n + b) * 4 + r = ((g' * n + a') * n + b') * 4 + r' := by
    constructor
    · intro h; rcases Nat.lt_or_ge (((g * n + a) * n + b) * 4 + r) (((g' * n + a') * n + b') * 4 + r') with h' | h'
      · exact Or.inl h'
      · right; omega
    · rintro (h | h) <;> omega
  rw [e1, mr_lt hr hr', mr_eq hr hr', mr_lt hb hb', mr_eq hb hb', mr_lt ha ha', mr_eq ha ha']
  constructor
  · rintro ((((h | ⟨rfl, h⟩) | ⟨⟨rfl, rfl⟩, h⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h.le⟩⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩
  · rintro (h | ⟨rfl, (h | ⟨rfl, (h | ⟨rfl, h⟩)⟩)⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨rfl, rfl⟩, h⟩))
    · rcases Nat.lt_or_ge r r' with h' | h'
      · exact Or.inl (Or.inr ⟨⟨⟨rfl, rfl⟩, rfl⟩, h'⟩)
      · exact Or.inr ⟨⟨⟨rfl, rfl⟩, rfl⟩, by omega⟩

end Proof

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Model

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A]

/-- The order isomorphism with `Fin n`. -/
noncomputable def ιo (A : Type) [LinearOrder A] [Fintype A] : A ≃o Fin (Fintype.card A) :=
  (Fintype.orderIsoFinOfCardEq A rfl).symm

/-- The index of an element. -/
noncomputable def ix (a : A) : ℕ := (ιo A a : ℕ)

theorem ix_lt (a : A) : ix a < Fintype.card A := (ιo A a).2

theorem ix_inj {a b : A} : ix a = ix b ↔ a = b := by
  unfold ix; rw [← Fin.ext_iff, (ιo A).injective.eq_iff]

theorem ix_lt_iff {a b : A} : ix a < ix b ↔ a < b := by
  unfold ix; rw [← Fin.lt_iff_val_lt_val, OrderIso.lt_iff_lt]

theorem ix_le_iff {a b : A} : ix a ≤ ix b ↔ a ≤ b := by
  unfold ix; rw [← Fin.le_iff_val_le_val, OrderIso.le_iff_le]

theorem min_iff (a : A) : (∀ x : A, a ≤ x) ↔ ix a = 0 := by
  constructor
  · intro h
    have hn : 0 < Fintype.card A := Fin.pos (ιo A a)
    have := h ((ιo A).symm ⟨0, hn⟩)
    rw [← ix_le_iff] at this
    unfold ix at this; simp at this; unfold ix; omega
  · intro h x; rw [← ix_le_iff, h]; exact Nat.zero_le _

/-- The element of index `i`. -/
noncomputable def ofIx (i : ℕ) (h : i < Fintype.card A) : A := (ιo A).symm ⟨i, h⟩

theorem ix_ofIx (i : ℕ) (h : i < Fintype.card A) : ix (ofIx (A := A) i h) = i := by
  unfold ix ofIx; simp

theorem ofIx_ix (a : A) : ofIx (ix a) (ix_lt a) = a := by
  unfold ofIx
  have : (⟨ix a, ix_lt a⟩ : Fin (Fintype.card A)) = ιo A a := Fin.ext rfl
  rw [this]; simp

/-- Ground elements, as indices. -/
noncomputable def EE (A : Type) [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] : Finset ℕ := by
  classical exact (Finset.univ.filter (fun a : A => SSElem a)).image ix
/-- Sets of the family, as indices. -/
noncomputable def FF (A : Type) [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] : Finset ℕ := by
  classical exact (Finset.univ.filter (fun a : A => SSFam a)).image ix
/-- Incidence, on indices. -/
def MM (A : Type) [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] (i j : ℕ) : Prop :=
  ∃ a b : A, ix a = i ∧ ix b = j ∧ SSMem a b

noncomputable instance (A : Type) [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] :
    DecidableRel (MM A) := Classical.decRel _

theorem mem_EE (a : A) : ix a ∈ EE A ↔ SSElem a := by
  classical
  unfold EE
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, e⟩; rw [ix_inj] at e; rwa [← e]
  · intro h; exact ⟨a, h, rfl⟩

theorem mem_FF (a : A) : ix a ∈ FF A ↔ SSFam a := by
  classical
  unfold FF
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, e⟩; rw [ix_inj] at e; rwa [← e]
  · intro h; exact ⟨a, h, rfl⟩

theorem MM_iff (a b : A) : MM A (ix a) (ix b) ↔ SSMem a b := by
  constructor
  · rintro ⟨a', b', h1, h2, h⟩; rw [ix_inj] at h1 h2; rwa [← h1, ← h2]
  · intro h; exact ⟨a, b, rfl, rfl, h⟩

theorem EE_lt : ∀ e ∈ EE A, e < Fintype.card A := by
  classical
  intro e he; unfold EE at he; simp only [Finset.mem_image] at he
  obtain ⟨a, _, rfl⟩ := he; exact ix_lt a

theorem FF_lt : ∀ f ∈ FF A, f < Fintype.card A := by
  classical
  intro e he; unfold FF at he; simp only [Finset.mem_image] at he
  obtain ⟨a, _, rfl⟩ := he; exact ix_lt a

theorem exists_of_EE {e : ℕ} (he : e ∈ EE A) : ∃ a : A, SSElem a ∧ ix a = e := by
  classical
  unfold EE at he; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he

theorem exists_of_FF {f : ℕ} (hf : f ∈ FF A) : ∃ a : A, SSFam a ∧ ix a = f := by
  classical
  unfold FF at hf; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  exact hf

end Model

end Proof.Red
