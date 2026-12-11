import Proof.Answers

/-!
# Counting the positive and nonpositive answers on a coalition
-/

namespace Proof

open Problem

/-- Number of covered vertices: covered left vertices plus covered right vertices. -/
def ucov (C : Finset (ℕ × ℕ)) : ℕ := (C.image Prod.fst).card + (C.image Prod.snd).card

theorem card_vset {n : ℕ} {C : Finset (ℕ × ℕ)} (hC : ∀ e ∈ C, e.1 < n) :
    (vset n C).card = ucov C := by
  unfold vset ucov
  rw [Finset.card_union_of_disjoint]
  · congr 1
    rw [show (fun e : ℕ × ℕ => n + e.2) = (fun j => n + j) ∘ Prod.snd from rfl,
      ← Finset.image_image, Finset.card_image_of_injective _ (add_right_injective n)]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_image] at hv hv'
    obtain ⟨e, he, rfl⟩ := hv
    obtain ⟨e', _, he'⟩ := hv'
    have := hC e he
    omega

section parts

variable (c : Cfg) (n : ℕ) (C : Finset (ℕ × ℕ)) (hf : Bool)

/-- The five parts of `labs`. -/
def P1 : Finset Lab := (Finset.range c.oP).image Lab.exoP
def P2 : Finset Lab := (Finset.range c.oN).image Lab.exoN
def P3 : Finset Lab := if hf then {Lab.fresh} else ∅
def P4 : Finset Lab := (vset n C ×ˢ Finset.range c.K).image (fun p => Lab.vert p.1 p.2)
def P5 : Finset Lab := (C ×ˢ Finset.range c.Z).image (fun p => Lab.priv p.1.1 p.1.2 p.2)

theorem labs_eq : labs c n C hf = P1 c ∪ P2 c ∪ P3 hf ∪ P4 c n C ∪ P5 c C := rfl

theorem card_P1 : (P1 c).card = c.oP := by
  unfold P1; rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp

theorem card_P2 : (P2 c).card = c.oN := by
  unfold P2; rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp

theorem card_P3 : (P3 hf).card = if hf then 1 else 0 := by
  unfold P3; cases hf <;> simp

theorem card_P4 (hC : ∀ e ∈ C, e.1 < n) : (P4 c n C).card = c.K * ucov C := by
  unfold P4
  rw [Finset.card_image_of_injective _ (fun a b h => by
    simp only [Lab.vert.injEq] at h; exact Prod.ext h.1 h.2), Finset.card_product,
    card_vset hC]
  simp [mul_comm]

theorem card_P5 : (P5 c C).card = c.Z * C.card := by
  unfold P5
  rw [Finset.card_image_of_injective _ (fun a b h => by
    simp only [Lab.priv.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2),
    Finset.card_product]
  simp [mul_comm]

end parts

theorem filter_image_const {s : Finset α} {f : α → Lab} {p : Lab → Prop} [DecidablePred p]
    (b : Prop) (hb : ∀ a, p (f a) ↔ b) [Decidable b] :
    (s.image f).filter p = if b then s.image f else ∅ := by
  ext l
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · exact fun h' => h'.1
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha, rfl⟩, (hb a).2 h⟩
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨a, _, rfl⟩; exact fun h' => h ((hb a).1 h')

/-- Disjointness of parts built from different constructors. -/
theorem disj_of {s t : Finset Lab} (h : ∀ l ∈ s, ∀ l' ∈ t, l ≠ l') : Disjoint s t :=
  Finset.disjoint_left.2 fun l hl hl' => h l hl l hl' rfl

theorem card_labs_pos (c : Cfg) (n : ℕ) (C : Finset (ℕ × ℕ)) (hf : Bool)
    (hC : ∀ e ∈ C, e.1 < n) :
    ((labs c n C hf).filter (fun l => pos c.vpos l = true)).card =
      c.oP + (if hf then 1 else 0) + (if c.vpos then c.K * ucov C else 0) := by
  rw [labs_eq]
  simp only [Finset.filter_union]
  have e1 : (P1 c).filter (fun l => pos c.vpos l = true) = P1 c :=
    (filter_image_const True (fun _ => by simp [pos])).trans (if_pos trivial)
  have e2 : (P2 c).filter (fun l => pos c.vpos l = true) = ∅ :=
    (filter_image_const False (fun _ => by simp [pos])).trans (if_neg id)
  have e3 : (P3 hf).filter (fun l => pos c.vpos l = true) = P3 hf := by
    unfold P3; cases hf <;> simp [pos]
  have e4 : (P4 c n C).filter (fun l => pos c.vpos l = true) =
      if c.vpos = true then P4 c n C else ∅ :=
    filter_image_const (c.vpos = true) (fun _ => by simp [pos])
  have e5 : (P5 c C).filter (fun l => pos c.vpos l = true) = ∅ :=
    (filter_image_const False (fun _ => by simp [pos])).trans (if_neg id)
  rw [e1, e2, e3, e4, e5]
  have d13 : Disjoint (P1 c) (P3 hf) := disj_of (by unfold P1 P3; cases hf <;> simp <;> aesop)
  have d14 : Disjoint (P1 c ∪ P3 hf) (P4 c n C) := disj_of (by unfold P1 P3 P4; cases hf <;> simp <;> aesop)
  cases hv : c.vpos
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
    rw [Finset.card_union_of_disjoint d13, card_P1, card_P3]
    simp
  · simp only [↓reduceIte, Finset.union_empty]
    rw [Finset.card_union_of_disjoint d14, Finset.card_union_of_disjoint d13, card_P1, card_P3,
      card_P4 c n C hC]

theorem card_labs_neg (c : Cfg) (n : ℕ) (C : Finset (ℕ × ℕ)) (hf : Bool)
    (hC : ∀ e ∈ C, e.1 < n) :
    ((labs c n C hf).filter (fun l => ¬ pos c.vpos l = true)).card =
      c.oN + c.Z * C.card + (if c.vpos then 0 else c.K * ucov C) := by
  rw [labs_eq]
  simp only [Finset.filter_union]
  have e1 : (P1 c).filter (fun l => ¬ pos c.vpos l = true) = ∅ :=
    (filter_image_const False (fun _ => by simp [pos])).trans (if_neg id)
  have e2 : (P2 c).filter (fun l => ¬ pos c.vpos l = true) = P2 c :=
    (filter_image_const True (fun _ => by simp [pos])).trans (if_pos trivial)
  have e3 : (P3 hf).filter (fun l => ¬ pos c.vpos l = true) = ∅ := by
    unfold P3; cases hf <;> simp [pos]
  have e4 : (P4 c n C).filter (fun l => ¬ pos c.vpos l = true) =
      if ¬ c.vpos = true then P4 c n C else ∅ :=
    filter_image_const (¬ c.vpos = true) (fun _ => by simp [pos])
  have e5 : (P5 c C).filter (fun l => ¬ pos c.vpos l = true) = P5 c C :=
    (filter_image_const True (fun _ => by simp [pos])).trans (if_pos trivial)
  rw [e1, e2, e3, e4, e5]
  have d24 : Disjoint (P2 c) (P4 c n C) := disj_of (by unfold P2 P4; simp <;> aesop)
  have d25 : Disjoint (P2 c) (P5 c C) := disj_of (by unfold P2 P5; simp <;> aesop)
  have d245 : Disjoint (P2 c ∪ P4 c n C) (P5 c C) := disj_of (by unfold P2 P4 P5; simp <;> aesop)
  cases hv : c.vpos
  · simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Finset.empty_union,
      Finset.union_empty]
    rw [Finset.card_union_of_disjoint d245, Finset.card_union_of_disjoint d24, card_P2,
      card_P4 c n C hC, card_P5]
    ring
  · simp only [not_true_eq_false, ↓reduceIte, Finset.empty_union, Finset.union_empty]
    rw [Finset.card_union_of_disjoint d25, card_P2, card_P5]
    ring

end Proof
