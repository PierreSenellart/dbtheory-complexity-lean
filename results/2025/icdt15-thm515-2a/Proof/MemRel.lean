import Proof.MemExp

/-!
# Membership: the expanded relations, on the points
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure DescriptiveComplexity Spec

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

theorem rm_eq {n : ℕ} (r : Proof.ME.Relations n) (xs : Fin n → memX.Map A) :
    RelMap r xs ↔ @Sentence.Realize (Lc n) A (strc fun i => (xs i).1.2) (relS r fun i => (xs i).1.1) :=
  ExpExpansion.relMap_map memX r xs

/-- The realization of a defining sentence at the points `xs`. -/
abbrev RS {n : ℕ} (xs : Fin n → memX.Map A) (φ : (Lc n).Sentence) : Prop :=
  @Sentence.Realize (Lc n) A (strc fun i => (xs i).1.2) φ

theorem rm_eq' {n : ℕ} (r : Proof.ME.Relations n) (xs : Fin n → memX.Map A) :
    RelMap r xs ↔ RS xs (relS r fun i => (xs i).1.1) := rm_eq r xs

theorem rs_bot {n : ℕ} (xs : Fin n → memX.Map A) : RS xs ⊥ ↔ False := realize_botS _
theorem rs_top {n : ℕ} (xs : Fin n → memX.Map A) : RS xs ⊤ ↔ True := realize_topS _

theorem rm_isEl (p : memX.Map A) : RelMap meIsEl ![p] ↔ p.1.1 = .el := by
  rw [rm_eq']
  by_cases h : p.1.1 = .el
  · rw [show relS meIsEl (fun i => (![p] i).1.1) = ⊤ from if_pos h, rs_top]; simp [h]
  · rw [show relS meIsEl (fun i => (![p] i).1.1) = ⊥ from if_neg h, rs_bot]; simp [h]

theorem rm_isFn (p : memX.Map A) : RelMap meIsFn ![p] ↔ p.1.1 = .fn := by
  rw [rm_eq']
  by_cases h : p.1.1 = .fn
  · rw [show relS meIsFn (fun i => (![p] i).1.1) = ⊤ from if_pos h, rs_top]; simp [h]
  · rw [show relS meIsFn (fun i => (![p] i).1.1) = ⊥ from if_neg h, rs_bot]; simp [h]

theorem rm_isSel (p : memX.Map A) : RelMap meIsSel ![p] ↔ p.1.1 = .sel := by
  rw [rm_eq']
  by_cases h : p.1.1 = .sel
  · rw [show relS meIsSel (fun i => (![p] i).1.1) = ⊤ from if_pos h, rs_top]; simp [h]
  · rw [show relS meIsSel (fun i => (![p] i).1.1) = ⊥ from if_neg h, rs_bot]; simp [h]

theorem rm_bad (p : memX.Map A) : RelMap meBad ![p] ↔ ¬ WF A ∨ ¬ StructWF A :=
  (rm_eq' _ _).trans (realize_badS _)

theorem rm_neg (p : memX.Map A) : RelMap meNeg ![p] ↔ ∃ a, p = elP a ∧ IsNeg a := by
  rw [rm_eq']
  by_cases h : p.1.1 = .el
  · obtain ⟨a, rfl⟩ := pt_el h
    rw [show relS meNeg (fun i => (![elP a] i).1.1) = negS from if_pos rfl]
    refine (realize_negS _).trans ?_
    simp only [Matrix.cons_val_zero, elP_asg, RA_elA]
    constructor
    · intro h'; exact ⟨a, rfl, h' a ⟨rfl, rfl⟩⟩
    · rintro ⟨b, hb, hn⟩ x ⟨rfl, -⟩; rwa [elP_inj hb]
  · rw [show relS meNeg (fun i => (![p] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨a, rfl, -⟩; exact h rfl

theorem rm_headPos (p : memX.Map A) : RelMap meHeadPos ![p] ↔ ∃ a, p = elP a ∧ HeadPos a := by
  rw [rm_eq']
  by_cases h : p.1.1 = .el
  · obtain ⟨a, rfl⟩ := pt_el h
    rw [show relS meHeadPos (fun i => (![elP a] i).1.1) = headPosS from if_pos rfl]
    refine (realize_headPosS _).trans ?_
    simp only [Matrix.cons_val_zero, elP_asg, RA_elA]
    constructor
    · intro h'; exact ⟨a, rfl, h' a ⟨rfl, rfl⟩⟩
    · rintro ⟨b, hb, hn⟩ x ⟨rfl, -⟩; rwa [elP_inj hb]
  · rw [show relS meHeadPos (fun i => (![p] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨a, rfl, -⟩; exact h rfl

theorem rm_hasEnt (p q : memX.Map A) :
    RelMap meHasEnt ![p, q] ↔ ∃ a k, p = elP a ∧ q = elP k ∧ HasEntry a k := by
  rw [rm_eq']
  by_cases h : p.1.1 = .el ∧ q.1.1 = .el
  · obtain ⟨a, rfl⟩ := pt_el h.1
    obtain ⟨k, rfl⟩ := pt_el h.2
    rw [show relS meHasEnt (fun i => (![elP a, elP k] i).1.1) = hasEntS from if_pos ⟨rfl, rfl⟩]
    refine (realize_hasEntS _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, elP_asg, RA_elA]
    constructor
    · intro h'; exact ⟨a, k, rfl, rfl, h' a k ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
    · rintro ⟨a', k', ha, hk, hn⟩ x y ⟨⟨rfl, -⟩, rfl, -⟩
      rwa [elP_inj ha, elP_inj hk]
  · rw [show relS meHasEnt (fun i => (![p, q] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨a, k, rfl, rfl, -⟩; exact h ⟨rfl, rfl⟩

theorem rm_pf (p q : memX.Map A) :
    RelMap mePf ![p, q] ↔ ∃ a f, p = elP a ∧ q = fnP f ∧ ProdFact a f := by
  rw [rm_eq']
  by_cases h : p.1.1 = .el ∧ q.1.1 = .fn
  · obtain ⟨a, rfl⟩ := pt_el h.1
    obtain ⟨f, rfl⟩ := pt_fn h.2
    rw [show relS mePf (fun i => (![elP a, fnP f] i).1.1) = pfS from if_pos ⟨rfl, rfl⟩]
    refine (realize_pfS _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, elP_asg, fnP_asg, RA_elA, RA_fnA]
    have key : (∀ x, x = a ∧ x = a → IsAtomEl x ∧ ∀ e y, (∃ h : IsPos e, y = f ⟨e, h⟩) →
        Fact e y ∧ SameRel y x ∧ SameShape y x) ↔ ProdFact a f := by
      constructor
      · intro h'
        obtain ⟨h1, h2⟩ := h' a ⟨rfl, rfl⟩
        exact ⟨h1, fun e => h2 e.1 (f e) ⟨e.2, rfl⟩⟩
      · rintro ⟨h1, h2⟩ x ⟨rfl, -⟩
        refine ⟨h1, fun e y ⟨he, hy⟩ => ?_⟩
        subst hy
        exact h2 ⟨e, he⟩
    rw [key]
    constructor
    · intro h'; exact ⟨a, f, rfl, rfl, h'⟩
    · rintro ⟨a', f', ha, hf, hn⟩
      rwa [elP_inj ha, fnP_inj hf]
  · rw [show relS mePf (fun i => (![p, q] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨a, f, rfl, rfl, -⟩; exact h ⟨rfl, rfl⟩

theorem rm_argOf (p q r : memX.Map A) :
    RelMap meArgOf ![p, q, r] ↔ ∃ f k g, p = fnP f ∧ q = elP k ∧ r = fnP g ∧ ArgOf f k g := by
  rw [rm_eq']
  by_cases h : p.1.1 = .fn ∧ q.1.1 = .el ∧ r.1.1 = .fn
  · obtain ⟨f, rfl⟩ := pt_fn h.1
    obtain ⟨k, rfl⟩ := pt_el h.2.1
    obtain ⟨g, rfl⟩ := pt_fn h.2.2
    rw [show relS meArgOf (fun i => (![fnP f, elP k, fnP g] i).1.1) = argOfS from
      if_pos ⟨rfl, rfl, rfl⟩]
    refine (realize_argOfS _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, elP_asg, fnP_asg,
      RA_elA, RA_fnA, Matrix.tail_cons, Matrix.head_cons]
    have key : (∀ x, x = k ∧ x = k → ∀ e y z, (∃ h : IsPos e, y = f ⟨e, h⟩) ∧
        (∃ h : IsPos e, z = g ⟨e, h⟩) → Entry y x z) ↔ ArgOf f k g := by
      constructor
      · intro h' e
        exact h' k ⟨rfl, rfl⟩ e.1 (f e) (g e) ⟨⟨e.2, rfl⟩, ⟨e.2, rfl⟩⟩
      · rintro h' x ⟨rfl, -⟩ e y z ⟨⟨he, rfl⟩, ⟨_, rfl⟩⟩
        exact h' ⟨e, he⟩
    rw [key]
    constructor
    · intro h'; exact ⟨f, k, g, rfl, rfl, rfl, h'⟩
    · rintro ⟨f', k', g', hf, hk, hg, hn⟩
      rwa [fnP_inj hf, elP_inj hk, fnP_inj hg]
  · rw [show relS meArgOf (fun i => (![p, q, r] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨f, k, g, rfl, rfl, rfl, -⟩; exact h ⟨rfl, rfl, rfl⟩

theorem rm_app (p q r : memX.Map A) :
    RelMap meApp ![p, q, r] ↔ ∃ s k v, p = selP s ∧ q = elP k ∧ r = elP v ∧ v = s k := by
  rw [rm_eq']
  by_cases h : p.1.1 = .sel ∧ q.1.1 = .el ∧ r.1.1 = .el
  · obtain ⟨s, rfl⟩ := pt_sel h.1
    obtain ⟨k, rfl⟩ := pt_el h.2.1
    obtain ⟨v, rfl⟩ := pt_el h.2.2
    rw [show relS meApp (fun i => (![selP s, elP k, elP v] i).1.1) = appS from
      if_pos ⟨rfl, rfl, rfl⟩]
    refine (realize_appS _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, elP_asg, selP_asg,
      RA_elA, RA_selA, Matrix.tail_cons, Matrix.head_cons]
    constructor
    · intro h'; exact ⟨s, k, v, rfl, rfl, rfl, h' k v ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
    · rintro ⟨s', k', v', hs, hk, hv, hn⟩ x y ⟨⟨rfl, -⟩, rfl, -⟩
      rw [selP_inj hs, elP_inj hk, elP_inj hv]; exact hn
  · rw [show relS meApp (fun i => (![p, q, r] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨s, k, v, rfl, rfl, rfl, -⟩; exact h ⟨rfl, rfl, rfl⟩

theorem argTup_iff (f : PosT A → A) (a b : A) :
    (∀ e y, (∃ h : IsPos e, y = f ⟨e, h⟩) → ∃ z, Entry y a z ∧ Entry e b z) ↔
      ∃ p, ArgOf f a p ∧ TupOf b p := by
  constructor
  · intro h
    choose p hp using fun e : PosT A => h e.1 (f e) ⟨e.2, rfl⟩
    exact ⟨p, fun e => (hp e).1, fun e => (hp e).2⟩
  · rintro ⟨p, h1, h2⟩ e y ⟨he, rfl⟩
    exact ⟨p ⟨e, he⟩, h1 _, h2 ⟨e, he⟩⟩

theorem rm_argTup (p q r : memX.Map A) :
    RelMap meArgTup ![p, q, r] ↔
      ∃ f a b, p = fnP f ∧ q = elP a ∧ r = elP b ∧ ∃ g, ArgOf f a g ∧ TupOf b g := by
  rw [rm_eq']
  by_cases h : p.1.1 = .fn ∧ q.1.1 = .el ∧ r.1.1 = .el
  · obtain ⟨f, rfl⟩ := pt_fn h.1
    obtain ⟨a, rfl⟩ := pt_el h.2.1
    obtain ⟨b, rfl⟩ := pt_el h.2.2
    rw [show relS meArgTup (fun i => (![fnP f, elP a, elP b] i).1.1) = argTupS from
      if_pos ⟨rfl, rfl, rfl⟩]
    refine (realize_argTupS _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, elP_asg, fnP_asg,
      RA_elA, RA_fnA, Matrix.tail_cons, Matrix.head_cons]
    have key : (∀ x y, (x = a ∧ x = a) ∧ y = b ∧ y = b → ∀ e z, (∃ h : IsPos e, z = f ⟨e, h⟩) →
        ∃ w, Entry z x w ∧ Entry e y w) ↔ ∃ g, ArgOf f a g ∧ TupOf b g := by
      rw [← argTup_iff]
      constructor
      · intro h'; exact h' a b ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro h' x y ⟨⟨rfl, -⟩, rfl, -⟩; exact h'
    rw [key]
    constructor
    · intro h'; exact ⟨f, a, b, rfl, rfl, rfl, h'⟩
    · rintro ⟨f', a', b', hf, ha, hb, hn⟩
      rwa [fnP_inj hf, elP_inj ha, elP_inj hb]
  · rw [show relS meArgTup (fun i => (![p, q, r] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨f, a, b, rfl, rfl, rfl, -⟩; exact h ⟨rfl, rfl, rfl⟩

theorem rm_vc2 (p1 p2 p3 p4 p5 : memX.Map A) :
    RelMap meVc2 ![p1, p2, p3, p4, p5] ↔
      ∃ E f k s j, p1 = elP E ∧ p2 = fnP f ∧ p3 = elP k ∧ p4 = selP s ∧ p5 = elP j ∧
        HeadPos j ∧ (∃ g, ArgOf f k g ∧ TupOf j g) ∧ Entry E j (s k) := by
  rw [rm_eq']
  by_cases h : p1.1.1 = .el ∧ p2.1.1 = .fn ∧ p3.1.1 = .el ∧ p4.1.1 = .sel ∧ p5.1.1 = .el
  · obtain ⟨E, rfl⟩ := pt_el h.1
    obtain ⟨f, rfl⟩ := pt_fn h.2.1
    obtain ⟨k, rfl⟩ := pt_el h.2.2.1
    obtain ⟨s, rfl⟩ := pt_sel h.2.2.2.1
    obtain ⟨j, rfl⟩ := pt_el h.2.2.2.2
    rw [show relS meVc2 (fun i => (![elP E, fnP f, elP k, selP s, elP j] i).1.1) = vc2S from
      if_pos ⟨rfl, rfl, rfl, rfl, rfl⟩]
    refine (realize_vc2S _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, elP_asg, fnP_asg, selP_asg, RA_elA, RA_fnA,
      RA_selA, Matrix.tail_cons, Matrix.head_cons]
    have key : (∀ x y z, (x = E ∧ x = E) ∧ (y = k ∧ y = k) ∧ z = j ∧ z = j →
        HeadPos z ∧ (∀ e w, (∃ h : IsPos e, w = f ⟨e, h⟩) → ∃ u, Entry w y u ∧ Entry e z u) ∧
          ∀ v, v = s y → Entry x z v) ↔
        HeadPos j ∧ (∃ g, ArgOf f k g ∧ TupOf j g) ∧ Entry E j (s k) := by
      rw [← argTup_iff]
      constructor
      · intro h'
        obtain ⟨h1, h2, h3⟩ := h' E k j ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨h1, h2, h3 _ rfl⟩
      · rintro ⟨h1, h2, h3⟩ x y z ⟨⟨rfl, -⟩, ⟨rfl, -⟩, rfl, -⟩
        exact ⟨h1, h2, fun v hv => hv ▸ h3⟩
    rw [key]
    constructor
    · intro h'; exact ⟨E, f, k, s, j, rfl, rfl, rfl, rfl, rfl, h'⟩
    · rintro ⟨E', f', k', s', j', h1, h2, h3, h4, h5, hn⟩
      rwa [elP_inj h1, fnP_inj h2, elP_inj h3, selP_inj h4, elP_inj h5]
  · rw [show relS meVc2 (fun i => (![p1, p2, p3, p4, p5] i).1.1) = ⊥ from if_neg h, rs_bot,
      false_iff]
    rintro ⟨E, f, k, s, j, rfl, rfl, rfl, rfl, rfl, -⟩; exact h ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rm_conc (p q r : memX.Map A) :
    RelMap meConc ![p, q, r] ↔ ∃ E a s, p = elP E ∧ q = elP a ∧ r = selP s ∧
      ∃ b, Fact E b ∧ SameRel b a ∧ ∀ k x, Entry b k x ↔ (HasEntry a k ∧ x = s k) := by
  rw [rm_eq']
  by_cases h : p.1.1 = .el ∧ q.1.1 = .el ∧ r.1.1 = .sel
  · obtain ⟨E, rfl⟩ := pt_el h.1
    obtain ⟨a, rfl⟩ := pt_el h.2.1
    obtain ⟨s, rfl⟩ := pt_sel h.2.2
    rw [show relS meConc (fun i => (![elP E, elP a, selP s] i).1.1) = concS from
      if_pos ⟨rfl, rfl, rfl⟩]
    refine (realize_concS _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, elP_asg, selP_asg,
      RA_elA, RA_selA, Matrix.tail_cons, Matrix.head_cons]
    have key : (∀ x y, (x = E ∧ x = E) ∧ y = a ∧ y = a → ∃ b, Fact x b ∧ SameRel b y ∧
        ∀ k z, Entry b k z ↔ (HasEntry y k ∧ z = s k)) ↔
        ∃ b, Fact E b ∧ SameRel b a ∧ ∀ k x, Entry b k x ↔ (HasEntry a k ∧ x = s k) := by
      constructor
      · intro h'; exact h' E a ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro h' x y ⟨⟨rfl, -⟩, rfl, -⟩; exact h'
    rw [key]
    constructor
    · intro h'; exact ⟨E, a, s, rfl, rfl, rfl, h'⟩
    · rintro ⟨E', a', s', h1, h2, h3, hn⟩
      rwa [elP_inj h1, elP_inj h2, selP_inj h3]
  · rw [show relS meConc (fun i => (![p, q, r] i).1.1) = ⊥ from if_neg h, rs_bot, false_iff]
    rintro ⟨E, a, s, rfl, rfl, rfl, -⟩; exact h ⟨rfl, rfl, rfl⟩

end Proof
