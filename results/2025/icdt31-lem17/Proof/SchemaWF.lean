import Proof.Schema

/-! # Programs of the schema are connected linear monadic queries -/

namespace Proof

open Problem

namespace Sch

variable {Λ : Type} {S : Sch Λ} {P : List Rule}

theorem Good.shape (hS : S.Good P) {r : Rule} (hr : r ∈ P) :
    ∃ h tail, r = ⟨⟨h, [S.x 0]⟩, S.path ++ tail⟩ ∧ (h = S.nG ∨ h = S.nF) ∧
      (∀ t ∈ tail, (∃ i ≤ S.W, t.args = [S.x i]) ∧ t.pred ≠ S.nN) ∧
      (∀ t ∈ tail, ∀ t' ∈ tail, (t.pred = S.nG ∨ t.pred = S.nF) →
        (t'.pred = S.nG ∨ t'.pred = S.nF) → t = t') := by
  have hW := hS.hW
  rcases (hS.hP r).mp hr with rfl | ⟨ℓ, rfl⟩ | ⟨k, ℓ, hk, -, rfl⟩ | ⟨a, b, c, d, -, rfl⟩
  · refine ⟨_, _, rfl, Or.inl rfl, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨⟨0, by omega, rfl⟩, fun h => hS.hNF h.symm⟩
    · simp
  · refine ⟨_, _, rfl, Or.inr rfl, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨0, by omega, rfl⟩, hS.hqN ℓ⟩, ⟨1, by omega, rfl⟩, fun h => hS.hNF h.symm⟩
    · have h1 := hS.hqG ℓ; have h2 := hS.hqF ℓ
      intro t ht t' ht' e1 e2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ht'
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> simp_all
  · refine ⟨_, _, rfl, Or.inl rfl, ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨⟨k, by omega, rfl⟩, hS.hqN ℓ⟩
    · simp
  · refine ⟨_, _, rfl, Or.inr rfl, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨0, by omega, rfl⟩, hS.hqN a⟩, ⟨⟨1, by omega, rfl⟩, hS.hqN b⟩,
        ⟨⟨2, by omega, rfl⟩, hS.hqN c⟩, ⟨S.W, le_refl _, rfl⟩, hS.hqN d⟩
    · have h1 := hS.hqG; have h2 := hS.hqF
      intro t ht t' ht' e1 e2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp_all

theorem Good.isIDB (hS : S.Good P) (R : ℕ) : IsIDB P R ↔ R = S.nG ∨ R = S.nF := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨h, tail, rfl, hh, -⟩ := hS.shape hr
    exact hh
  · have := hS.hne
    rintro (rfl | rfl)
    · exact ⟨_, (hS.hP _).mpr (Or.inl rfl), rfl⟩
    · exact ⟨_, (hS.hP _).mpr (Or.inr (Or.inl ⟨Classical.arbitrary Λ, rfl⟩)), rfl⟩

theorem Good.atom_cases (hS : S.Good P) {a : Atom} (ha : a ∈ programAtoms P) :
    (a.pred = S.nN ∧ a.args.length = 2) ∨ (a.pred ≠ S.nN ∧ a.args.length = 1) := by
  simp only [programAtoms, List.mem_flatMap, List.mem_cons] at ha
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨h, tail, rfl, hh, ht, -⟩ := hS.shape hr
  rcases ha with rfl | ha
  · right
    refine ⟨?_, rfl⟩
    rcases hh with rfl | rfl
    · exact fun e => hS.hNG e.symm
    · exact fun e => hS.hNF e.symm
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, -, rfl⟩ := (hS.hpath a).mp ha
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨⟨i, -, hi⟩, hp⟩ := ht a ha
      exact Or.inr ⟨hp, by simp [hi]⟩

theorem Good.wellFormed (hS : S.Good P) : WellFormed ⟨P, S.nG⟩ := by
  have hW := hS.hW
  refine ⟨?_, fun r hr => ?_, (hS.isIDB _).mpr (Or.inl rfl)⟩
  · intro a ha b hb hab
    rcases hS.atom_cases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hS.atom_cases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h2, h4]
    · exact absurd (hab ▸ h1) h3
    · exact absurd (hab ▸ h3) h1
    · rw [h2, h4]
  obtain ⟨h, tail, rfl, hh, ht, hlin⟩ := hS.shape hr
  have hp0 : (⟨S.nN, [S.x 0, S.x 1]⟩ : Atom) ∈ S.path := (hS.hpath _).mpr ⟨0, by omega, rfl⟩
  -- every body variable is a path variable
  have hvars : ∀ v ∈ bodyVars (S.path ++ tail), ∃ i ≤ S.W, v = S.x i := by
    intro v hv
    simp only [bodyVars, List.mem_flatMap, List.mem_append] at hv
    obtain ⟨b, hb | hb, hvb⟩ := hv
    · obtain ⟨i, hi, rfl⟩ := (hS.hpath b).mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvb
      rcases hvb with rfl | rfl
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨i + 1, by omega, rfl⟩
    · obtain ⟨⟨i, hi, hargs⟩, -⟩ := ht b hb
      rw [hargs, List.mem_singleton] at hvb
      exact ⟨i, hi, hvb⟩
  have hreach : ∀ i ≤ S.W, Relation.ReflTransGen (GaifmanAdj (S.path ++ tail)) (S.x 0) (S.x i) := by
    intro i hi
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih =>
      refine (ih (by omega)).tail ⟨⟨S.nN, [S.x i, S.x (i + 1)]⟩, ?_, by simp, by simp⟩
      exact List.mem_append_left _ ((hS.hpath _).mpr ⟨i, by omega, rfl⟩)
  have hsymm : ∀ u v, Relation.ReflTransGen (GaifmanAdj (S.path ++ tail)) u v →
      Relation.ReflTransGen (GaifmanAdj (S.path ++ tail)) v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨a, ha, hu, hv⟩ := hbc
      exact Relation.ReflTransGen.head ⟨a, ha, hv, hu⟩ ih
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_singleton] at hv
    exact ⟨_, List.mem_append_left _ hp0, by simp [hv]⟩
  · intro a ha b hb hia hib
    rw [hS.isIDB] at hia hib
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, -, rfl⟩ := (hS.hpath a).mp ha
      exact absurd hia (by simp only; exact fun h => h.elim hS.hNG hS.hNF)
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, -, rfl⟩ := (hS.hpath b).mp hb
      exact absurd hib (by simp only; exact fun h => h.elim hS.hNG hS.hNF)
    exact hlin a ha b hb hia hib
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := hvars u hu
    obtain ⟨j, hj, rfl⟩ := hvars v hv
    exact (hsymm _ _ (hreach i hi)).trans (hreach j hj)

end Sch

end Proof
