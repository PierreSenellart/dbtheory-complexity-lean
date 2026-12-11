import Spec

/-!
# Ranks of time points in well-formed structures

In a finite structure satisfying the well-formedness sentence, `lt` is a strict
linear order on the time points, and the rank is an order isomorphism from the
time points onto `[0, n)`, `n` the number of time points.
-/

namespace Mem

open Problem Spec FirstOrder Language

variable {q : Param} {A : Type} [(L q).Structure A]

/-- The number of time points. -/
noncomputable def nT (q : Param) (A : Type) [(L q).Structure A] : ℕ :=
  Nat.card {a : A // IsTime q a}

section

variable [Finite A] (hw : WF q A)
include hw

theorem lt_irrefl' (a : A) : ¬ Lt q a a := hw.2.1 a

theorem lt_trans' {a b c : A} (h1 : Lt q a b) (h2 : Lt q b c) : Lt q a c := hw.2.2.1 a b c ⟨h1, h2⟩

theorem lt_asymm' {a b : A} (h1 : Lt q a b) (h2 : Lt q b a) : False :=
  lt_irrefl' hw a (lt_trans' hw h1 h2)

theorem lt_time {a b : A} (h : Lt q a b) : IsTime q a ∧ IsTime q b := hw.1 a b h

theorem trich {a b : A} (ha : IsTime q a) (hb : IsTime q b) : a = b ∨ Lt q a b ∨ Lt q b a :=
  hw.2.2.2.1 a b ⟨ha, hb⟩

theorem rank_lt_rank {a b : A} (h : Lt q a b) : rank q a < rank q b := by
  classical
  unfold rank
  have hb := (lt_time hw h).2
  let f : {c : A // IsTime q c ∧ Lt q c a} → {c : A // IsTime q c ∧ Lt q c b} :=
    fun c => ⟨c.1, c.2.1, lt_trans' hw c.2.2 h⟩
  have hf : Function.Injective f := fun c c' e => Subtype.ext (by simpa [f] using congrArg Subtype.val e)
  have hns : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨c, hc⟩ := hs ⟨a, (lt_time hw h).1, h⟩
    have e : c.1 = a := by simpa [f] using congrArg Subtype.val hc
    have h2 := c.2.2
    rw [e] at h2
    exact lt_irrefl' hw a h2
  have := Nat.card_le_card_of_injective f hf
  rcases lt_or_eq_of_le this with h' | h'
  · exact h'
  · exact absurd ((Function.Injective.bijective_of_nat_card_le hf h'.ge).2) hns

theorem rank_inj {a b : A} (ha : IsTime q a) (hb : IsTime q b) (h : rank q a = rank q b) :
    a = b := by
  rcases trich hw ha hb with e | e | e
  · exact e
  · exact absurd h (rank_lt_rank hw e).ne
  · exact absurd h (rank_lt_rank hw e).ne'

theorem rank_lt_nT {a : A} (ha : IsTime q a) : rank q a < nT q A := by
  classical
  unfold rank nT
  let f : {c : A // IsTime q c ∧ Lt q c a} → {c : A // IsTime q c} := fun c => ⟨c.1, c.2.1⟩
  have hf : Function.Injective f := fun c c' e => Subtype.ext (by simpa [f] using congrArg Subtype.val e)
  have hns : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨c, hc⟩ := hs ⟨a, ha⟩
    have e : c.1 = a := by simpa [f] using congrArg Subtype.val hc
    have h2 := c.2.2
    rw [e] at h2
    exact lt_irrefl' hw a h2
  have := Nat.card_le_card_of_injective f hf
  rcases lt_or_eq_of_le this with h' | h'
  · exact h'
  · exact absurd ((Function.Injective.bijective_of_nat_card_le hf h'.ge).2) hns

theorem exists_rank {i : ℕ} (hi : i < nT q A) : ∃ a : A, IsTime q a ∧ rank q a = i := by
  classical
  by_contra hc
  push Not at hc
  -- the rank maps the time points injectively into `[0, n) \ {i}`
  let f : {c : A // IsTime q c} → {k : Fin (nT q A) // (k : ℕ) ≠ i} :=
    fun c => ⟨⟨rank q c.1, rank_lt_nT hw c.2⟩, hc c.1 c.2⟩
  have hf : Function.Injective f := by
    intro c c' e
    have : rank q c.1 = rank q c'.1 := by
      have := congrArg (fun x => (x.1 : ℕ)) e
      simpa [f] using this
    exact Subtype.ext (rank_inj hw c.2 c'.2 this)
  have h1 := Nat.card_le_card_of_injective f hf
  have h2 : Nat.card {k : Fin (nT q A) // (k : ℕ) ≠ i} < nT q A := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp only [Fintype.card_fin]
    have : Fintype.card {k : Fin (nT q A) // (k : ℕ) = i} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨⟨i, hi⟩, rfl⟩, fun ⟨k, hk⟩ => Subtype.ext (Fin.ext hk)⟩
    omega
  unfold nT at h2 h1
  omega

theorem rank_succ_iff {a b : A} (ha : IsTime q a) (hb : IsTime q b) :
    (Lt q a b ∧ ∀ c, IsTime q c → ¬ (Lt q a c ∧ Lt q c b)) ↔ rank q b = rank q a + 1 := by
  constructor
  · rintro ⟨hab, hbet⟩
    have h1 := rank_lt_rank hw hab
    by_contra hne
    obtain ⟨c, hc, hrc⟩ := exists_rank hw (i := rank q a + 1)
      (by have := rank_lt_nT hw hb; omega)
    rcases trich hw ha hc with e | e | e
    · rw [← e] at hrc; omega
    · rcases trich hw hc hb with e' | e' | e'
      · rw [e'] at hrc; omega
      · exact hbet c hc ⟨e, e'⟩
      · have := rank_lt_rank hw e'; omega
    · have := rank_lt_rank hw e; omega
  · intro h
    rcases trich hw ha hb with e | e | e
    · rw [e] at h; omega
    · refine ⟨e, fun c hc ⟨h1, h2⟩ => ?_⟩
      have := rank_lt_rank hw h1
      have := rank_lt_rank hw h2
      omega
    · have := rank_lt_rank hw e; omega

theorem rank_zero_iff {a : A} (ha : IsTime q a) :
    (∀ c, IsTime q c → ¬ Lt q c a) ↔ rank q a = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, hc, hrc⟩ := exists_rank hw (i := 0) (by have := rank_lt_nT hw ha; omega)
    rcases trich hw hc ha with e | e | e
    · rw [e] at hrc; omega
    · exact h c hc e
    · have := rank_lt_rank hw e; omega
  · intro h c hc hca
    have := rank_lt_rank hw hca
    omega

theorem rank_max_iff {a : A} (ha : IsTime q a) :
    (∀ c, IsTime q c → ¬ Lt q a c) ↔ rank q a + 1 = nT q A := by
  constructor
  · intro h
    have h1 := rank_lt_nT hw ha
    by_contra hne
    obtain ⟨c, hc, hrc⟩ := exists_rank hw (i := rank q a + 1) (by omega)
    rcases trich hw ha hc with e | e | e
    · rw [e] at hrc; omega
    · exact h c hc e
    · have := rank_lt_rank hw e; omega
  · intro h c hc hac
    have := rank_lt_rank hw hac
    have := rank_lt_nT hw hc
    omega

theorem absFact_bound {t : ℤ} {R : ℕ} {ds : List A} (h : AbsFact q A t R ds) :
    0 ≤ t ∧ t < nT q A := by
  obtain ⟨a, ha, hr, -⟩ := h
  have := rank_lt_nT hw ha
  omega

end

end Mem
