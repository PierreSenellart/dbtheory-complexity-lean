import Proof.Red7

/-!
# The size `k` read off the interpreted structure
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Marks

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The marked positions, decoded. -/
def markN (A : Type) [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (t.1 = 6 ∧ t.2.2.2 ≠ 3 ∧ t.2.1 ∈ FF A ∧ t.2.2.1 = t.2.1) ∨
  (t.1 = 6 ∧ t.2.2.2 = 3 ∧ t.2.1 ∈ EE A ∧ t.2.2.1 = t.2.1) ∨
  (t.1 = 7 ∧ t.2.2.2 = 0 ∧ t.2.1 ∈ EE A ∧ t.2.2.1 ∈ FF A ∧ MM A t.2.1 t.2.2.1) ∨
  (t.1 = 7 ∧ t.2.2.2 ≠ 0 ∧ t.2.1 = 0 ∧ t.2.2.1 = 0)

theorem mark_enum (j : Fin (NP A)) : DVMark (enum j) ↔ markN A (dec (Fintype.card A) j) := by
  rw [mark_iff]
  have key : (∃ g r, tg (enum j) = Tg.ps g r ∧ markS g r (cw (enum j))) ↔
      markS ⟨(dec (Fintype.card A) j).1, (dec_bounds j j.2 card_pos').1⟩
        ⟨(dec (Fintype.card A) j).2.2.2, (dec_bounds j j.2 card_pos').2.2.2⟩ (cw (enum j)) := by
    constructor
    · rintro ⟨g, r, h1, h2⟩; rw [tg_enum] at h1; simp only [Tg.ps.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1; exact h2
    · intro h; exact ⟨_, _, tg_enum j, h⟩
  rw [key]
  obtain ⟨e0, e1⟩ := ix_cw_enum j
  have hE0 : SSElem (cw (enum j) 0) ↔ (dec (Fintype.card A) j).2.1 ∈ EE A := by rw [← e0, mem_EE]
  have hF0 : SSFam (cw (enum j) 0) ↔ (dec (Fintype.card A) j).2.1 ∈ FF A := by rw [← e0, mem_FF]
  have hF1 : SSFam (cw (enum j) 1) ↔ (dec (Fintype.card A) j).2.2.1 ∈ FF A := by rw [← e1, mem_FF]
  have hM : SSMem (cw (enum j) 0) (cw (enum j) 1) ↔ MM A (dec (Fintype.card A) j).2.1 (dec (Fintype.card A) j).2.2.1 := by
    rw [← e0, ← e1, MM_iff]
  have hm0 : (∀ a, cw (enum j) 0 ≤ a) ↔ (dec (Fintype.card A) j).2.1 = 0 := by rw [min_iff, e0]
  have hm1 : (∀ a, cw (enum j) 1 ≤ a) ↔ (dec (Fintype.card A) j).2.2.1 = 0 := by rw [min_iff, e1]
  have heq : cw (enum j) 1 = cw (enum j) 0 ↔ (dec (Fintype.card A) j).2.2.1 = (dec (Fintype.card A) j).2.1 := by
    rw [← e0, ← e1, ix_inj]
  have hne3 : ∀ (R : ℕ) (h : R < 4), (⟨R, h⟩ : Fin 4) ≠ 3 ↔ R ≠ 3 := fun R h => by rw [Ne, fin4_eq]; rfl
  have hne0 : ∀ (R : ℕ) (h : R < 4), (⟨R, h⟩ : Fin 4) ≠ 0 ↔ R ≠ 0 := fun R h => by rw [Ne, fin4_eq]; rfl
  unfold markS markN
  simp only [fin8_eq, fin4_eq, hne3, hne0, hE0, hF0, hF1, hM, hm0, hm1, heq]
  rfl

end Marks

end Proof.Red

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Count

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical in
theorem card_fin_filter (N : ℕ) (q : ℕ → Prop) :
    (Finset.univ.filter (fun j : Fin N => q j)).card = ((Finset.range N).filter q).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨i, h1⟩, h2, rfl⟩

open Classical in
theorem kOf_eq_card : kOf (B A) = ((Finset.range (NP A)).filter (fun j => markN A (dec (Fintype.card A) j))).card := by
  unfold kOf
  have hset : {a : B A | DVMark a} = (enum (A := A)) '' {j | markN A (dec (Fintype.card A) j)} := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro h
      have hp : DVPosn a := by
        obtain ⟨g, r, h1, -⟩ := (mark_iff a).mp h; exact (posn_iff a).mpr ⟨g, r, h1⟩
      obtain ⟨j, rfl⟩ := (binEnum.posn_iff a).mp hp
      exact ⟨j, (mark_enum j).mp h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact (mark_enum j).mpr hj
  rw [hset, Set.ncard_image_of_injective _ binEnum.injective, ← card_fin_filter]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j; simp

end Count

end Proof.Red

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Count2

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

open Classical in
theorem card_pairs :
    ((EE A ×ˢ FF A).filter (fun p => MM A p.1 p.2)).card = ∑ f ∈ FF A, ((EE A).filter (fun e => MM A e f)).card := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro f _
  rw [Finset.card_filter]

open Classical in
theorem card_marks :
    ((Finset.range (NP A)).filter (fun j => markN A (dec (Fintype.card A) j))).card = kk (EE A) (FF A) (MM A) := by
  set n := Fintype.card A with hn_def
  have hn : 1 ≤ n := card_pos'
  set P1 := (FF A ×ˢ Finset.range 3).image (fun p => pos n 6 p.1 p.1 p.2)
  set P2 := (EE A).image (fun e => pos n 6 e e 3)
  set P3 := ((EE A ×ˢ FF A).filter (fun p => MM A p.1 p.2)).image (fun p => pos n 7 p.1 p.2 0)
  set P4 := (Finset.Icc 1 3).image (fun r => pos n 7 0 0 r)
  have hsplit : (Finset.range (NP A)).filter (fun j => markN A (dec n j)) = P1 ∪ P2 ∪ P3 ∪ P4 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc, P1, P2, P3, P4]
    constructor
    · rintro ⟨hj, hm⟩
      obtain ⟨ha, hb, hr⟩ := dec_lt hn j
      have hjp := (pos_dec hn j).symm
      unfold markN at hm
      rcases hm with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
      · left; left; left
        refine ⟨((dec n j).2.1, (dec n j).2.2.2), ⟨h3, by simp; omega⟩, ?_⟩
        simp only
        calc pos n 6 (dec n j).2.1 (dec n j).2.1 (dec n j).2.2.2
            = pos n (dec n j).1 (dec n j).2.1 (dec n j).2.2.1 (dec n j).2.2.2 := by rw [h1, h4]
          _ = j := pos_dec hn j
      · left; left; right
        refine ⟨(dec n j).2.1, h3, ?_⟩
        calc pos n 6 (dec n j).2.1 (dec n j).2.1 3
            = pos n (dec n j).1 (dec n j).2.1 (dec n j).2.2.1 (dec n j).2.2.2 := by rw [h1, h4, h2]
          _ = j := pos_dec hn j
      · left; right
        refine ⟨((dec n j).2.1, (dec n j).2.2.1), ⟨⟨h3, h4⟩, h5⟩, ?_⟩
        simp only
        calc pos n 7 (dec n j).2.1 (dec n j).2.2.1 0
            = pos n (dec n j).1 (dec n j).2.1 (dec n j).2.2.1 (dec n j).2.2.2 := by rw [h1, h2]
          _ = j := pos_dec hn j
      · right
        refine ⟨(dec n j).2.2.2, ⟨by omega, by omega⟩, ?_⟩
        calc pos n 7 0 0 (dec n j).2.2.2
            = pos n (dec n j).1 (dec n j).2.1 (dec n j).2.2.1 (dec n j).2.2.2 := by rw [h1, h3, h4]
          _ = j := pos_dec hn j
    · have hE := EE_lt (A := A)
      have hF := FF_lt (A := A)
      rintro (((⟨⟨f, r⟩, ⟨hf, hr⟩, rfl⟩ | ⟨e, he, rfl⟩) | ⟨⟨e, f⟩, ⟨⟨he, hf⟩, hm⟩, rfl⟩) | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
      · simp only [Finset.mem_range] at hr
        refine ⟨pos_lt_NP' (by norm_num) (hF f hf) (hF f hf) (by omega), ?_⟩
        rw [dec_pos (hF f hf) (hF f hf) (by omega)]
        unfold markN; left; exact ⟨rfl, by simp only; omega, hf, rfl⟩
      · refine ⟨pos_lt_NP' (by norm_num) (hE e he) (hE e he) (by norm_num), ?_⟩
        rw [dec_pos (hE e he) (hE e he) (by norm_num)]
        unfold markN; right; left; exact ⟨rfl, rfl, he, rfl⟩
      · refine ⟨pos_lt_NP' (by norm_num) (hE e he) (hF f hf) (by norm_num), ?_⟩
        rw [dec_pos (hE e he) (hF f hf) (by norm_num)]
        unfold markN; right; right; left; exact ⟨rfl, rfl, he, hf, hm⟩
      · refine ⟨pos_lt_NP' (by norm_num) (by omega) (by omega) (by omega), ?_⟩
        rw [dec_pos (by omega) (by omega) (by omega)]
        unfold markN; right; right; right; exact ⟨rfl, by simp only; omega, rfl, rfl⟩
  have hE := EE_lt (A := A)
  have hF := FF_lt (A := A)
  have hd : ∀ x y, x ∈ P1 ∪ P2 ∪ P3 ∪ P4 → y ∈ P1 ∪ P2 ∪ P3 ∪ P4 → True := fun _ _ _ _ => trivial
  have dj1 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [P1, P2, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx1 hx2
    obtain ⟨⟨f, r⟩, ⟨hf, hr⟩, rfl⟩ := hx1
    obtain ⟨e, he, h⟩ := hx2
    have := pos_inj (hE e he) (hE e he) (by norm_num) (hF f hf) (hF f hf) (by omega) h
    simp only at this; omega
  have dj2 : Disjoint (P1 ∪ P2) P3 := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [P1, P2, P3, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter] at hx1 hx2
    obtain ⟨⟨e, f⟩, ⟨⟨he, hf⟩, -⟩, rfl⟩ := hx2
    rcases hx1 with ⟨⟨f', r⟩, ⟨hf', hr⟩, h⟩ | ⟨e', he', h⟩
    · have := pos_inj (hF f' hf') (hF f' hf') (by omega) (hE e he) (hF f hf) (by norm_num) h; omega
    · have := pos_inj (hE e' he') (hE e' he') (by norm_num) (hE e he) (hF f hf) (by norm_num) h; omega
  have dj3 : Disjoint (P1 ∪ P2 ∪ P3) P4 := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    simp only [P1, P2, P3, P4, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
    obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := hx2
    rcases hx1 with (⟨⟨f', r'⟩, ⟨hf', hr'⟩, h⟩ | ⟨e', he', h⟩) | ⟨⟨e, f⟩, ⟨⟨he, hf⟩, -⟩, h⟩
    · have := pos_inj (hF f' hf') (hF f' hf') (by omega) (by omega : 0 < n) (by omega : 0 < n) (by omega) h; omega
    · have := pos_inj (hE e' he') (hE e' he') (by norm_num) (by omega : 0 < n) (by omega : 0 < n) (by omega) h; omega
    · have := pos_inj (hE e he) (hF f hf) (by norm_num) (by omega : 0 < n) (by omega : 0 < n) (by omega) h; omega
  rw [hsplit, Finset.card_union_of_disjoint dj3, Finset.card_union_of_disjoint dj2,
    Finset.card_union_of_disjoint dj1]
  have c1 : P1.card = (FF A).card * 3 := by
    simp only [P1]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    rintro ⟨f, r⟩ h ⟨f', r'⟩ h' e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h h'
    have := pos_inj (hF f h.1) (hF f h.1) (by omega) (hF f' h'.1) (hF f' h'.1) (by omega) e
    simp only [Prod.mk.injEq]; exact ⟨this.2.1, this.2.2.2⟩
  have c2 : P2.card = (EE A).card := by
    simp only [P2]
    rw [Finset.card_image_of_injOn]
    intro e h e' h' eq
    exact (pos_inj (hE e h) (hE e h) (by norm_num) (hE e' h') (hE e' h') (by norm_num) eq).2.1
  have c3 : P3.card = ((EE A ×ˢ FF A).filter (fun p => MM A p.1 p.2)).card := by
    simp only [P3]
    rw [Finset.card_image_of_injOn]
    rintro ⟨e, f⟩ h ⟨e', f'⟩ h' eq
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at h h'
    have := pos_inj (hE e h.1.1) (hF f h.1.2) (by norm_num) (hE e' h'.1.1) (hF f' h'.1.2) (by norm_num) eq
    simp only [Prod.mk.injEq]; exact ⟨this.2.1, this.2.2.1⟩
  have c4 : P4.card = 3 := by
    simp only [P4]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro r h r' h' eq
      simp only [Finset.coe_Icc, Set.mem_Icc] at h h'
      exact (pos_inj (by omega : 0 < n) (by omega : 0 < n) (by omega) (by omega : 0 < n) (by omega : 0 < n)
        (by omega) eq).2.2.2
  rw [c1, c2, c3, c4, card_pairs]
  unfold kk; ring

end Count2

end Proof.Red
