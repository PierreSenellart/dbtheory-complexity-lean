import Proof.HardReads

/-!
# The reduction from Clique: correctness

The interpreted structure is well formed (`clean_map`), reads as the instance
`inst nm` (`readsWith_map`), both queries of which are cores (`promise_inst`), and
`inst nm` is a yes-instance iff the marked graph has a clique at least as large as its
marked set (`isYes_inst_iff`).
-/

namespace Proof.Hard

open FirstOrder Language Structure DescriptiveComplexity Spec Problem
open Classical

variable {A : Type} [Language.markedGraph.Structure A] [LinearOrder A]

local notation "𝕄" => interp.Map A

/-! ### Well-formedness -/

section Clean

variable {m : A} (hm : ∀ a, m ≤ a)
include hm

theorem clean_map : Clean 𝕄 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h
    rw [lt_iff] at h
    obtain ⟨rfl, rfl, h1, h2⟩ := h
    exact ⟨(isPos_iff _ _).mpr ⟨rfl, h1⟩, (isPos_iff _ _).mpr ⟨rfl, h2⟩⟩
  · rintro ⟨t, w⟩ h
    rw [lt_iff] at h
    obtain ⟨rfl, h, -⟩ := h
    exact absurd h (by decide)
  · rintro ⟨t, w⟩ ⟨t', w'⟩ ⟨t'', w''⟩ h1 h2
    rw [lt_iff] at h1 h2
    obtain ⟨-, rfl, -⟩ := h1
    exact absurd h2.1 (by decide)
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h1 h2
    rw [isPos_iff] at h1 h2
    rw [lt_iff, lt_iff]
    have e1 := (canon_iff hm w).mp h1.2
    have e2 := (canon_iff hm w').mp h2.2
    subst e1 e2
    cases t <;> cases t' <;> simp_all [HT.isPos] <;> rfl
  · exact ⟨fun p x h => absurd h (not_head1 p x), fun p x _ h => absurd h (not_head1 p x),
      fun p _ x h => absurd h (not_head1 p x)⟩
  · exact ⟨fun p x h => absurd h (not_head2 p x), fun p x _ h => absurd h (not_head2 p x),
      fun p _ x h => absurd h (not_head2 p x)⟩
  · rintro ⟨t, w⟩ h
    rw [inQ1_iff, inQ2_iff] at h
    have hc : Canon (fun _ => m : Fin 2 → A) := (canon_iff hm _).mpr rfl
    have key : ∃ T : HT, T.isRel ∧ ∀ tr wr, RelOf (A := 𝕄) (t, w) (tr, wr) ↔ Canon wr ∧ tr = T := by
      rcases h with ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> subst h
      · exact ⟨.rE, rfl, fun tr wr => by rw [relOf_iff]; simp⟩
      · exact ⟨.rS, rfl, fun tr wr => by rw [relOf_iff]; simp⟩
      · by_cases ha : Adj2 (w 0) (w 1)
        · exact ⟨.rE, rfl, fun tr wr => by rw [relOf_iff]; simp [ha]⟩
        · exact ⟨.rN, rfl, fun tr wr => by rw [relOf_iff]; simp [ha]⟩
      · exact ⟨.rS, rfl, fun tr wr => by rw [relOf_iff]; simp⟩
    obtain ⟨T, hT, hrel⟩ := key
    refine ⟨(T, fun _ => m), (hrel _ _).mpr ⟨hc, rfl⟩, (isRel_iff _ _).mpr ⟨hT, hc⟩, ?_⟩
    rintro ⟨tr, wr⟩ hs
    obtain ⟨h1, rfl⟩ := (hrel _ _).mp hs
    rw [(canon_iff hm wr).mp h1]
  · rintro ⟨t, w⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨tp, wp⟩ ⟨tx, wx⟩ h
      rw [arg_iff] at h
      obtain ⟨-, rfl, hc, hd, hp⟩ := h
      refine ⟨(isPos_iff _ _).mpr ⟨?_, hc⟩, (isVar_iff _ _).mpr ⟨rfl, hd⟩⟩
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    · rintro ⟨tp, wp⟩ ⟨tx, wx⟩ ⟨ty, wy⟩ h1 h2
      rw [arg_iff] at h1 h2
      obtain ⟨-, rfl, -, hx, hx'⟩ := h1
      obtain ⟨-, rfl, -, hy, hy'⟩ := h2
      have e0 : wx 0 = wy 0 := by
        rcases hx' with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases hy' with ⟨h', h''⟩ | ⟨h', h''⟩ <;>
          first | exact absurd h' (by decide) | exact h.trans h''.symm
      have : wx = wy := by
        funext i; fin_cases i
        · exact e0
        · simp only [Fin.mk_one, Fin.isValue]; rw [← hx, ← hy, e0]
      rw [this]
    · rintro ⟨tp, wp⟩ ⟨tq, wq⟩ ⟨tx, wx⟩ h1 h2
      rw [arg_iff] at h1
      rw [lt_iff] at h2
      obtain ⟨ht, rfl, -, -, -⟩ := h1
      obtain ⟨rfl, -, hq, -⟩ := h2
      exact ⟨(HT.var, fun _ => w 0), (arg_iff _ _ _ _ _ _).mpr ⟨ht, rfl, hq, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

end Clean

/-! ### The instance -/

section Inst

variable [Fintype A] (nm : A → ℕ)

/-- Ordered pairs of distinct vertices. -/
noncomputable def pairs : Finset (A × A) := Finset.univ.filter fun p => p.1 ≠ p.2
/-- Ordered pairs of distinct marked vertices. -/
noncomputable def pK : Finset (A × A) := (pairs (A := A)).filter fun p => Mk p.1 ∧ Mk p.2
/-- Ordered pairs of distinct vertices, not both marked. -/
noncomputable def pNK : Finset (A × A) := (pairs (A := A)).filter fun p => ¬(Mk p.1 ∧ Mk p.2)

/-- The atom `E(u, v)`. -/
def atE (p : A × A) : Atom := ⟨0, [nm p.1, nm p.2]⟩
/-- The atom `S(u, v)`. -/
def atS (p : A × A) : Atom := ⟨2, [nm p.1, nm p.2]⟩
/-- The atom `E(u, v)` or `N(u, v)`. -/
noncomputable def atX (p : A × A) : Atom := ⟨if Adj2 p.1 p.2 then 0 else 1, [nm p.1, nm p.2]⟩

/-- The canonical instance of `q₁`. -/
noncomputable def I1s : Finset Atom := (pK (A := A)).image (atE nm) ∪ (pK (A := A)).image (atS nm)
/-- The canonical instance of `q₂`. -/
noncomputable def I2s : Finset Atom :=
  (pairs (A := A)).image (atX nm) ∪ (pairs (A := A)).image (atS nm)

variable (A) in
/-- The instance read from the interpreted structure. -/
noncomputable def inst : Instance :=
  ⟨⟨[], (I1s nm).toList⟩, ⟨[], (I2s nm).toList⟩, Nat.card {x : 𝕄 // Bound x}⟩

theorem mem_I1s (α : Atom) : α ∈ I1s nm ↔
    ∃ u v, u ≠ v ∧ Mk u ∧ Mk v ∧ (α = atE nm (u, v) ∨ α = atS nm (u, v)) := by
  simp only [I1s, pK, pairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨u, v, ⟨h1, h2, h3⟩, rfl⟩ | ⟨u, v, ⟨h1, h2, h3⟩, rfl⟩)
    · exact ⟨u, v, h1, h2, h3, Or.inl rfl⟩
    · exact ⟨u, v, h1, h2, h3, Or.inr rfl⟩
  · rintro ⟨u, v, h1, h2, h3, rfl | rfl⟩
    · exact Or.inl ⟨u, v, ⟨h1, h2, h3⟩, rfl⟩
    · exact Or.inr ⟨u, v, ⟨h1, h2, h3⟩, rfl⟩

theorem mem_I2s (α : Atom) : α ∈ I2s nm ↔
    ∃ u v, u ≠ v ∧ (α = atX nm (u, v) ∨ α = atS nm (u, v)) := by
  simp only [I2s, pairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨u, v, h1, rfl⟩ | ⟨u, v, h1, rfl⟩)
    · exact ⟨u, v, h1, Or.inl rfl⟩
    · exact ⟨u, v, h1, Or.inr rfl⟩
  · rintro ⟨u, v, h1, rfl | rfl⟩
    · exact Or.inl ⟨u, v, h1, rfl⟩
    · exact Or.inr ⟨u, v, h1, rfl⟩

variable {m : A} (hm : ∀ a, m ≤ a) {nm} (hnm : Function.Injective nm)

include hm hnm in
theorem readsWith_map : ReadsWith (ν nm) (inst A nm) where
  var_inj := by
    rintro ⟨t, w⟩ ⟨t', w'⟩ h1 h2 h
    rw [isVar_iff] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    simp only [ν, ite_true] at h
    have e0 := hnm h
    have : w = w' := by
      funext i; fin_cases i
      · exact e0
      · simp only [Fin.mk_one, Fin.isValue]; rw [← h1, ← h2, e0]
    rw [this]
  rel_inj := by
    rintro ⟨t, w⟩ ⟨t', w'⟩ h1 h2 h
    rw [isRel_iff] at h1 h2
    rw [(canon_iff hm w).mp h1.2, (canon_iff hm w').mp h2.2]
    obtain ⟨h1, -⟩ := h1
    obtain ⟨h2, -⟩ := h2
    simp only [ν] at h
    cases t <;> cases t' <;> simp_all [HT.isRel, relNum] <;> rfl
  head1 := ⟨fun p x => by simp [not_head1 p x, inst], fun j hj => by simp [inst] at hj⟩
  head2 := ⟨fun p x => by simp [not_head2 p x, inst], fun j hj => by simp [inst] at hj⟩
  body1 := by
    have hc : Canon (fun _ => m : Fin 2 → A) := (canon_iff hm _).mpr rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨t, w⟩ h
      rw [inQ1_iff] at h
      obtain ⟨ht, hne, h0, h1⟩ := h
      rcases ht with rfl | rfl
      · refine ⟨atE nm (w 0, w 1), ?_, ?_⟩
        · simp only [inst, Finset.mem_toList]
          exact (mem_I1s nm _).mpr ⟨_, _, hne, h0, h1, Or.inl rfl⟩
        · exact atomReads_of hm _ rfl w .rE rfl (fun tr wr => by rw [relOf_iff]; simp) hnm
      · refine ⟨atS nm (w 0, w 1), ?_, ?_⟩
        · simp only [inst, Finset.mem_toList]
          exact (mem_I1s nm _).mpr ⟨_, _, hne, h0, h1, Or.inr rfl⟩
        · exact atomReads_of hm _ rfl w .rS rfl (fun tr wr => by rw [relOf_iff]; simp) hnm
    · intro α hα
      simp only [inst, Finset.mem_toList] at hα
      obtain ⟨u, v, hne, h0, h1, rfl | rfl⟩ := (mem_I1s nm α).mp hα
      · refine ⟨(HT.a1E, ![u, v]), (inQ1_iff _ _).mpr ⟨Or.inl rfl, hne, h0, h1⟩, ?_⟩
        exact atomReads_of hm _ rfl ![u, v] .rE rfl (fun tr wr => by rw [relOf_iff]; simp) hnm
      · refine ⟨(HT.a1S, ![u, v]), (inQ1_iff _ _).mpr ⟨Or.inr rfl, hne, h0, h1⟩, ?_⟩
        exact atomReads_of hm _ rfl ![u, v] .rS rfl (fun tr wr => by rw [relOf_iff]; simp) hnm
  body2 := by
    have hX : ∀ w : Fin 2 → A, AtomReads (ν nm) ((HT.a2X, w) : 𝕄) (atX nm (w 0, w 1)) := by
      intro w
      by_cases ha : Adj2 (w 0) (w 1)
      · have := atomReads_of hm HT.a2X rfl w .rE rfl (fun tr wr => by rw [relOf_iff]; simp [ha]) hnm
        simpa [atX, ha, relNum] using this
      · have := atomReads_of hm HT.a2X rfl w .rN rfl (fun tr wr => by rw [relOf_iff]; simp [ha]) hnm
        simpa [atX, ha, relNum] using this
    refine ⟨?_, ?_⟩
    · rintro ⟨t, w⟩ h
      rw [inQ2_iff] at h
      obtain ⟨ht, hne⟩ := h
      rcases ht with rfl | rfl
      · refine ⟨atX nm (w 0, w 1), ?_, hX w⟩
        simp only [inst, Finset.mem_toList]
        exact (mem_I2s nm _).mpr ⟨_, _, hne, Or.inl rfl⟩
      · refine ⟨atS nm (w 0, w 1), ?_, ?_⟩
        · simp only [inst, Finset.mem_toList]
          exact (mem_I2s nm _).mpr ⟨_, _, hne, Or.inr rfl⟩
        · exact atomReads_of hm _ rfl w .rS rfl (fun tr wr => by rw [relOf_iff]; simp) hnm
    · intro α hα
      simp only [inst, Finset.mem_toList] at hα
      obtain ⟨u, v, hne, rfl | rfl⟩ := (mem_I2s nm α).mp hα
      · exact ⟨(HT.a2X, ![u, v]), (inQ2_iff _ _).mpr ⟨Or.inl rfl, hne⟩, by simpa using hX ![u, v]⟩
      · refine ⟨(HT.a2S, ![u, v]), (inQ2_iff _ _).mpr ⟨Or.inr rfl, hne⟩, ?_⟩
        exact atomReads_of hm _ rfl ![u, v] .rS rfl (fun tr wr => by rw [relOf_iff]; simp) hnm
  bound := rfl

end Inst

section Inst2

variable [Fintype A] (nm : A → ℕ)

theorem atE_inj (hnm : Function.Injective nm) : Function.Injective (atE nm) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [atE, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
  rw [hnm h.1, hnm h.2]

theorem atS_inj (hnm : Function.Injective nm) : Function.Injective (atS nm) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [atS, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
  rw [hnm h.1, hnm h.2]

theorem atX_inj (hnm : Function.Injective nm) : Function.Injective (atX nm) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [atX, Atom.mk.injEq, List.cons.injEq, and_true] at h
  rw [hnm h.2.1, hnm h.2.2]

theorem card_I1s (hnm : Function.Injective nm) : (I1s nm).card = 2 * (pK (A := A)).card := by
  rw [I1s, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (atE_inj nm hnm),
    Finset.card_image_of_injective _ (atS_inj nm hnm)]
  · ring
  · rw [Finset.disjoint_left]
    intro α h1 h2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, -, h⟩ := Finset.mem_image.mp h2
    simp [atE, atS] at h

theorem card_I2s (hnm : Function.Injective nm) : (I2s nm).card = 2 * (pairs (A := A)).card := by
  rw [I2s, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (atX_inj nm hnm),
    Finset.card_image_of_injective _ (atS_inj nm hnm)]
  · ring
  · rw [Finset.disjoint_left]
    intro α h1 h2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨q, -, h⟩ := Finset.mem_image.mp h2
    simp only [atX, atS, Atom.mk.injEq] at h
    split_ifs at h <;> simp at h

theorem card_pairs : (pairs (A := A)).card = (pK (A := A)).card + (pNK (A := A)).card :=
  (Finset.card_filter_add_card_filter_not _).symm

/-- The bound elements: two per pair of distinct vertices not both marked. -/
theorem card_bound : Nat.card {x : 𝕄 // Bound x} = 2 * (pNK (A := A)).card := by
  have e : {x : 𝕄 // Bound x} ≃ Bool × {p // p ∈ pNK (A := A)} :=
    { toFun := fun x => (decide (x.1.1 = .b2), ⟨(x.1.2 0, x.1.2 1), by
        obtain ⟨⟨t, w⟩, h⟩ := x
        rw [bound_iff] at h
        simp only [pNK, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h.2.1, h.2.2⟩⟩)
      invFun := fun b => ⟨(if b.1 then .b2 else .b1, ![b.2.1.1, b.2.1.2]), by
        obtain ⟨b, ⟨⟨u, v⟩, h⟩⟩ := b
        simp only [pNK, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h
        rw [bound_iff]
        cases b <;> simp [h.1, h.2]⟩
      left_inv := by
        rintro ⟨⟨t, w⟩, h⟩
        rw [bound_iff] at h
        apply Subtype.ext
        rcases h.1 with rfl | rfl
        · simp only [decide_false, Bool.false_eq_true, if_false]
          refine Prod.ext rfl ?_
          funext i; fin_cases i <;> rfl
        · simp only [decide_true, if_true]
          refine Prod.ext rfl ?_
          funext i; fin_cases i <;> rfl
      right_inv := by
        rintro ⟨b, ⟨⟨u, v⟩, h⟩⟩
        cases b <;> rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_bool, Fintype.card_coe]

theorem n_add (hnm : Function.Injective nm) :
    Nat.card {x : 𝕄 // Bound x} + (I1s nm).card = (I2s nm).card := by
  rw [card_bound, card_I1s nm hnm, card_I2s nm hnm, card_pairs (A := A)]
  ring

/-! ### Cores -/

omit [Fintype A] [LinearOrder A] [Language.markedGraph.Structure A] in
/-- A set of atoms containing `S(x, y)` for all distinct `x`, `y` of its active domain and
no `S(x, x)` is a core: endomorphisms are injective on the active domain. -/
theorem isCore_of_S (I : Finset Atom)
    (hS : ∀ x ∈ adom I, ∀ y ∈ adom I, x ≠ y → (⟨2, [x, y]⟩ : Atom) ∈ I)
    (hno : ∀ x, (⟨2, [x, x]⟩ : Atom) ∉ I) : IsCoreExample I [] := by
  intro h hh v hv
  have hmaps : Set.MapsTo h (adom I) (adom I) := by
    rintro x ⟨α, hα, hx⟩
    exact ⟨α.rename h, hh.1 α hα, by rw [rename_args]; exact List.mem_map_of_mem hx⟩
  have hinj : Set.InjOn h (adom I) := by
    intro x hx y hy e
    by_contra hne
    have := hh.1 _ (hS x hx y hy hne)
    simp only [Atom.rename, List.map_cons, List.map_nil, e] at this
    exact hno _ this
  have hb := ((adom_finite I).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj
  obtain ⟨u, hu, e⟩ := hb.surjOn hv
  exact ⟨u, hu, e⟩

theorem adom_I2s {x : ℕ} (hx : x ∈ adom (I2s nm)) : ∃ a, x = nm a := by
  obtain ⟨α, hα, hx⟩ := hx
  obtain ⟨u, v, -, rfl | rfl⟩ := (mem_I2s nm α).mp hα <;>
    simp only [atX, atS, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩

theorem adom_I1s {x : ℕ} (hx : x ∈ adom (I1s nm)) : ∃ a, Mk a ∧ x = nm a := by
  obtain ⟨α, hα, hx⟩ := hx
  obtain ⟨u, v, -, hu, hv, rfl | rfl⟩ := (mem_I1s nm α).mp hα <;>
    simp only [atE, atS, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> exact ⟨_, ‹_›, rfl⟩

theorem core_I1s (hnm : Function.Injective nm) : IsCoreExample (I1s nm) [] := by
  refine isCore_of_S _ (fun x hx y hy hne => ?_) (fun x hx => ?_)
  · obtain ⟨a, ha, rfl⟩ := adom_I1s nm hx
    obtain ⟨b, hb, rfl⟩ := adom_I1s nm hy
    exact (mem_I1s nm _).mpr ⟨a, b, fun h => hne (h ▸ rfl), ha, hb, Or.inr rfl⟩
  · obtain ⟨u, v, hne, -, -, h | h⟩ := (mem_I1s nm _).mp hx
    · simp [atE] at h
    · simp only [atS, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact hne (hnm (h.1.symm.trans h.2))

theorem core_I2s (hnm : Function.Injective nm) : IsCoreExample (I2s nm) [] := by
  refine isCore_of_S _ (fun x hx y hy hne => ?_) (fun x hx => ?_)
  · obtain ⟨a, rfl⟩ := adom_I2s nm hx
    obtain ⟨b, rfl⟩ := adom_I2s nm hy
    exact (mem_I2s nm _).mpr ⟨a, b, fun h => hne (h ▸ rfl), Or.inr rfl⟩
  · obtain ⟨u, v, hne, h | h⟩ := (mem_I2s nm _).mp hx
    · simp only [atX, Atom.mk.injEq] at h
      split_ifs at h <;> simp at h
    · simp only [atS, Atom.mk.injEq, List.cons.injEq, and_true, true_and] at h
      exact hne (hnm (h.1.symm.trans h.2))

theorem promise_inst (hnm : Function.Injective nm) : Promise (inst A nm) := by
  refine ⟨?_, ?_⟩
  · unfold CQ.IsCore CQ.canonicalInstance
    simp only [inst, Finset.toList_toFinset]
    exact core_I1s nm hnm
  · unfold CQ.IsCore CQ.canonicalInstance
    simp only [inst, Finset.toList_toFinset]
    exact core_I2s nm hnm

/-! ### Yes-instances -/

theorem wellFormed_inst : WellFormed (inst A nm) := by
  refine ⟨rfl, List.nodup_nil, List.nodup_nil, fun x hx => by simp [inst] at hx,
    fun x hx => by simp [inst] at hx, ?_⟩
  have h2 : ∀ α ∈ (inst A nm).q1.body ++ (inst A nm).q2.body, α.args.length = 2 := by
    intro α hα
    simp only [inst, List.mem_append, Finset.mem_toList] at hα
    rcases hα with hα | hα
    · obtain ⟨u, v, -, -, -, rfl | rfl⟩ := (mem_I1s nm α).mp hα <;> rfl
    · obtain ⟨u, v, -, rfl | rfl⟩ := (mem_I2s nm α).mp hα <;> rfl
  intro α hα β hβ _
  rw [h2 α hα, h2 β hβ]

theorem isYes_inst_iff (hnm : Function.Injective nm) :
    IsYes (inst A nm) ↔ ∃ ρ : Equiv.Perm ℕ, I1s nm ⊆ (I2s nm).image (Atom.rename ρ) := by
  have hp := promise_inst nm hnm
  unfold IsYes
  rw [and_iff_right (wellFormed_inst nm), editDist_le_iff_of_core hp.1 hp.2 ⟨1, rfl⟩]
  have hc1 : (inst A nm).q1.canonicalInstance = I1s nm := by
    simp [inst, CQ.canonicalInstance]
  have hc2 : (inst A nm).q2.canonicalInstance = I2s nm := by
    simp [inst, CQ.canonicalInstance]
  rw [hc1, hc2]
  refine exists_congr fun ρ => ?_
  rw [show (inst A nm).n = Nat.card {x : 𝕄 // Bound x} from rfl,
    card_symmDiff_le_iff _ _ ρ _ (n_add nm hnm)]
  simp [inst]

/-! ### Cliques -/

theorem rename_atX (ρ : Equiv.Perm ℕ) (p : A × A) :
    (atX nm p).rename ρ = ⟨(atX nm p).rel, [ρ (nm p.1), ρ (nm p.2)]⟩ := rfl

theorem key_edge (hnm : Function.Injective nm) {ρ : Equiv.Perm ℕ}
    (h : I1s nm ⊆ (I2s nm).image (Atom.rename ρ)) {u v : A} (hne : u ≠ v) (hu : Mk u)
    (hv : Mk v) : ∃ a b, ρ (nm a) = nm u ∧ ρ (nm b) = nm v ∧ Adj2 a b := by
  have := h ((mem_I1s nm _).mpr ⟨u, v, hne, hu, hv, Or.inl rfl⟩)
  obtain ⟨β, hβ, he⟩ := Finset.mem_image.mp this
  obtain ⟨a, b, -, rfl | rfl⟩ := (mem_I2s nm β).mp hβ
  · simp only [atX, atE, Atom.rename, List.map_cons, List.map_nil, Atom.mk.injEq,
      List.cons.injEq, and_true] at he
    refine ⟨a, b, he.2.1, he.2.2, ?_⟩
    by_contra hn
    simp [hn] at he
  · simp [atS, atE, Atom.rename] at he

theorem cliqueOn_of (hnm : Function.Injective nm) {ρ : Equiv.Perm ℕ}
    (h : I1s nm ⊆ (I2s nm).image (Atom.rename ρ)) :
    CliqueOn (MGAdj (A := A)) (MGMarked (A := A)) := by
  by_cases two : ∃ u v : A, u ≠ v ∧ Mk u ∧ Mk v
  · obtain ⟨u0, v0, hne0, hu0, hv0⟩ := two
    have pre : ∀ u, Mk u → ∃ x, ρ (nm x) = nm u := by
      intro u hu
      by_cases hu' : u = u0
      · subst hu'
        obtain ⟨a, -, ha, -, -⟩ := key_edge nm hnm h hne0 hu hv0
        exact ⟨a, ha⟩
      · obtain ⟨a, -, ha, -, -⟩ := key_edge nm hnm h hu' hu hu0
        exact ⟨a, ha⟩
    refine ⟨fun x => ∃ u, Mk u ∧ ρ (nm x) = nm u, ?_, ?_⟩
    · rintro x y ⟨u, hu, hx⟩ ⟨w, hw, hy⟩ hxy
      have huw : u ≠ w := by
        rintro rfl
        exact hxy (hnm (ρ.injective (hx.trans hy.symm)))
      obtain ⟨a, b, ha, hb, hab⟩ := key_edge nm hnm h huw hu hw
      have : a = x := hnm (ρ.injective (ha.trans hx.symm))
      subst this
      have : b = y := hnm (ρ.injective (hb.trans hy.symm))
      subst this
      exact hab.1
    · choose f hf using pre
      refine Set.ncard_le_ncard_of_injOn (fun u => if hu : Mk u then f u hu else u) ?_ ?_
        (Set.toFinite _)
      · intro u hu
        have hu' : Mk u := hu
        refine ⟨u, hu', ?_⟩
        simp only [dif_pos hu', hf]
      · intro u hu w hw e
        have hu' : Mk u := hu
        have hw' : Mk w := hw
        have := congrArg (fun x => ρ (nm x)) e
        simp only [dif_pos hu', dif_pos hw', hf] at this
        exact hnm this
  · refine ⟨fun x => MGMarked x, ?_, le_rfl⟩
    intro x y hx hy hxy
    exact absurd ⟨x, y, hxy, hx, hy⟩ two

theorem exists_of_cliqueOn (hnm : Function.Injective nm)
    (hc : CliqueOn (MGAdj (A := A)) (MGMarked (A := A))) :
    ∃ ρ : Equiv.Perm ℕ, I1s nm ⊆ (I2s nm).image (Atom.rename ρ) := by
  obtain ⟨S, hS, ⟨g⟩⟩ := (cliqueOn_iff_embedding _ _).mp hc
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun u : {x // MGMarked (A := A) x} => nm (g u).1) (fun u => nm u.1)
    (fun a b e => g.injective (Subtype.ext (hnm e))) (fun a b e => Subtype.ext (hnm e))
  refine ⟨σ, fun α hα => ?_⟩
  obtain ⟨u, v, hne, hu, hv, rfl | rfl⟩ := (mem_I1s nm α).mp hα
  · set gu := (g ⟨u, hu⟩).1
    set gv := (g ⟨v, hv⟩).1
    have hgne : gu ≠ gv := fun e => hne (congrArg Subtype.val
      (g.injective (Subtype.ext e)))
    have hadj : Adj2 gu gv :=
      ⟨hS _ _ (g ⟨u, hu⟩).2 (g ⟨v, hv⟩).2 hgne, hS _ _ (g ⟨v, hv⟩).2 (g ⟨u, hu⟩).2 hgne.symm⟩
    refine Finset.mem_image.mpr ⟨atX nm (gu, gv), (mem_I2s nm _).mpr ⟨_, _, hgne, Or.inl rfl⟩, ?_⟩
    have h1 := hσ ⟨u, hu⟩
    have h2 := hσ ⟨v, hv⟩
    simp only at h1 h2
    simp [atX, atE, Atom.rename, hadj, h1, h2, gu, gv]
  · set gu := (g ⟨u, hu⟩).1
    set gv := (g ⟨v, hv⟩).1
    have hgne : gu ≠ gv := fun e => hne (congrArg Subtype.val
      (g.injective (Subtype.ext e)))
    refine Finset.mem_image.mpr ⟨atS nm (gu, gv), (mem_I2s nm _).mpr ⟨_, _, hgne, Or.inr rfl⟩, ?_⟩
    have h1 := hσ ⟨u, hu⟩
    have h2 := hσ ⟨v, hv⟩
    simp only at h1 h2
    simp [atS, Atom.rename, h1, h2, gu, gv]

theorem isYes_inst_iff_clique (hnm : Function.Injective nm) :
    IsYes (inst A nm) ↔ Clique A := by
  rw [isYes_inst_iff nm hnm]
  change _ ↔ Finite A ∧ _
  rw [and_iff_right (Finite.of_fintype A)]
  exact ⟨fun ⟨ρ, h⟩ => cliqueOn_of nm hnm h, exists_of_cliqueOn nm hnm⟩

end Inst2

end Proof.Hard
