import Proof.Weitzman
import Proof.Agree

/-!
# The tuple elements, the marked elements, and their cardinalities
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity
open Classical

set_option linter.unusedSectionVars false

noncomputable instance : Fintype Tg := Fintype.ofFinite Tg

theorem sum_TK (f : TK → ℕ) : ∑ k, f k = f .ex + f .ey + f .ez + f .ep := by
  change ∑ k ∈ ({TK.ex, TK.ey, TK.ez, TK.ep} : Finset TK), f k = _
  simp [add_assoc]

section Count

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A]

noncomputable instance instFintypeMap : Fintype (interp.Map A) :=
  inferInstanceAs (Fintype (Tg × (Fin 3 → A)))

variable (A) in
/-- The valid triples. -/
noncomputable def VS : Finset (Fin 3 → A) := Finset.univ.filter Valid

variable (A) in
/-- The class `s` as a finset. -/
noncomputable def RS (s : Fin 3) : Finset A := Finset.univ.filter (Role s)

variable (A) in
/-- The total size of the three classes. -/
noncomputable def bB : ℕ := (RS A 0).card + (RS A 1).card + (RS A 2).card

variable (A) in
/-- The tuple elements. -/
noncomputable def TT : Finset (interp.Map A) := Finset.univ.filter fun x => IsTupS x.1 x.2

variable (A) in
/-- The marked elements. -/
noncomputable def MM : Finset (interp.Map A) := Finset.univ.filter fun x => IsThrS x.1 x.2

theorem pt_eq_iff {s s' : Tg} {v v' : Fin 3 → A} : pt s v = pt s' v' ↔ s = s' ∧ v = v' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem mem_VS {v : Fin 3 → A} : v ∈ VS A ↔ Valid v := by simp [VS]

theorem mem_RS {s : Fin 3} {a : A} : a ∈ RS A s ↔ Role s a := by simp [RS]

theorem mem_TT {x : interp.Map A} : x ∈ TT A ↔ IsTupS x.1 x.2 := by simp [TT]

theorem mem_MM {x : interp.Map A} : x ∈ MM A ↔ IsThrS x.1 x.2 := by simp [MM]

theorem mem_TT_pt {s : Tg} {v : Fin 3 → A} : pt s v ∈ TT A ↔ IsTupS s v := mem_TT

theorem mem_MM_pt {s : Tg} {v : Fin 3 → A} : pt s v ∈ MM A ↔ IsThrS s v := mem_MM

variable [Nonempty A]

variable (A) in
/-- The minimum of the order. -/
noncomputable def a0 : A := (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem isBot_a0 : IsBot (a0 A) := fun b => Finset.min'_le _ _ (Finset.mem_univ b)

theorem isBot_iff {a : A} : IsBot a ↔ a = a0 A :=
  ⟨fun h => le_antisymm (h _) (isBot_a0 a), fun h => h ▸ isBot_a0⟩

variable (A) in
/-- The isolated tuple. -/
noncomputable def isoPt : interp.Map A := pt .iso fun _ => a0 A

theorem isTupS_iso {v : Fin 3 → A} : IsTupS .iso v ↔ v = fun _ => a0 A := by
  simp only [IsTupS, isBot_iff]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

theorem isoPt_mem_TT : isoPt A ∈ TT A := mem_TT.mpr (isTupS_iso.mpr rfl)

theorem TT_eq : TT A = insert (isoPt A)
    (((Finset.univ : Finset (TK × Fin 3)) ×ˢ VS A).image fun p => pt (.g p.1.1 p.1.2) p.2) := by
  ext x
  rcases x with ⟨s, v⟩
  change pt s v ∈ _ ↔ pt s v ∈ _
  rw [mem_TT_pt, Finset.mem_insert, Finset.mem_image]
  cases s with
  | g k r =>
    simp only [IsTupS, isoPt, pt_eq_iff, reduceCtorEq, false_and, false_or]
    constructor
    · intro h; exact ⟨((k, r), v), by simp [mem_VS, h], by simp⟩
    · rintro ⟨⟨⟨k', r'⟩, v'⟩, hm, he⟩
      simp only [Tg.g.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      simpa [mem_VS] using hm
  | iso =>
    simp only [isTupS_iso, isoPt]
    constructor
    · intro h; exact Or.inl (by rw [h])
    · rintro (h | ⟨p, -, h⟩)
      · exact (pt_eq_iff.mp h).2
      · exact absurd (pt_eq_iff.mp h).1 (by simp)
  | vl r =>
    simp only [IsTupS, false_iff, not_or, not_exists, not_and, isoPt]
    exact ⟨fun h => by simp [pt_eq_iff] at h, fun p _ h => by simp [pt_eq_iff] at h⟩
  | mk j =>
    simp only [IsTupS, false_iff, not_or, not_exists, not_and, isoPt]
    exact ⟨fun h => by simp [pt_eq_iff] at h, fun p _ h => by simp [pt_eq_iff] at h⟩
  | mb j s =>
    simp only [IsTupS, false_iff, not_or, not_exists, not_and, isoPt]
    exact ⟨fun h => by simp [pt_eq_iff] at h, fun p _ h => by simp [pt_eq_iff] at h⟩

theorem card_TT : (TT A).card = 12 * (VS A).card + 1 := by
  have hinj : Function.Injective
      (fun p : (TK × Fin 3) × (Fin 3 → A) => pt (A := A) (.g p.1.1 p.1.2) p.2) := by
    rintro ⟨⟨k, r⟩, v⟩ ⟨⟨k', r'⟩, v'⟩ h
    simp only [pt_eq_iff, Tg.g.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  have hnot : isoPt A ∉ ((Finset.univ : Finset (TK × Fin 3)) ×ˢ VS A).image
      fun p => pt (.g p.1.1 p.1.2) p.2 := by
    simp [isoPt, pt_eq_iff]
  rw [TT_eq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_product, Finset.card_univ, Fintype.card_prod, TK.card, Fintype.card_fin]

variable (A) in
/-- The class memberships, as pairs. -/
noncomputable def RB : Finset (Fin 3 × A) := Finset.univ.filter fun p => Role p.1 p.2

theorem card_RB : (RB A).card = bB A := by
  rw [RB, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three, bB]
  simp only [RS, Finset.card_filter]

theorem MM_eq : MM A =
    (((Finset.univ : Finset (Fin 51)) ×ˢ VS A).image fun p => pt (.mk p.1) p.2) ∪
    (((Finset.univ : Finset (Fin 2)) ×ˢ RB A).image fun p => pt (.mb p.1 p.2.1) fun _ => p.2.2) := by
  ext x
  rcases x with ⟨s, v⟩
  change pt s v ∈ _ ↔ pt s v ∈ _
  rw [mem_MM_pt, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  cases s with
  | mk j =>
    simp only [IsThrS]
    constructor
    · intro h; exact Or.inl ⟨(j, v), by simp [mem_VS, h], rfl⟩
    · rintro (⟨⟨j', v'⟩, hm, he⟩ | ⟨p, -, he⟩)
      · simp only [pt_eq_iff, Tg.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simpa [mem_VS] using hm
      · simp [pt_eq_iff] at he
  | mb j s =>
    simp only [IsThrS]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine Or.inr ⟨(j, (s, v 0)), by simp [RB, h0], ?_⟩
      simp only [pt_eq_iff, true_and]
      exact fin3_ext rfl h1.symm h2.symm
    · rintro (⟨p, -, he⟩ | ⟨⟨j', s', a⟩, hm, he⟩)
      · simp [pt_eq_iff] at he
      · simp only [pt_eq_iff, Tg.mb.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        simpa [RB] using hm
  | g k r =>
    simp only [IsThrS, false_iff, not_or, not_exists, not_and]
    exact ⟨fun p _ h => by simp [pt_eq_iff] at h, fun p _ h => by simp [pt_eq_iff] at h⟩
  | vl r =>
    simp only [IsThrS, false_iff, not_or, not_exists, not_and]
    exact ⟨fun p _ h => by simp [pt_eq_iff] at h, fun p _ h => by simp [pt_eq_iff] at h⟩
  | iso =>
    simp only [IsThrS, false_iff, not_or, not_exists, not_and]
    exact ⟨fun p _ h => by simp [pt_eq_iff] at h, fun p _ h => by simp [pt_eq_iff] at h⟩

theorem card_MM : (MM A).card = 51 * (VS A).card + 2 * bB A := by
  rw [MM_eq, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_product, Finset.card_product, Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, card_RB]
  · rintro ⟨j, s, a⟩ ⟨j', s', a'⟩ h
    simp only [pt_eq_iff, Tg.mb.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rw [congrFun h 0]
  · rintro ⟨j, v⟩ ⟨j', v'⟩ h
    simp only [pt_eq_iff, Tg.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [Finset.disjoint_left]
    rintro x hx hx'
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, h⟩ := Finset.mem_image.mp hx'
    simp [pt_eq_iff] at h

end Count

end Proof
