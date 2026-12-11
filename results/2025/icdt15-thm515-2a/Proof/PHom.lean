import Proof.Fit

/-!
# The obstruction for Boolean queries over binary atoms

When the query has no answer variables and every atom has exactly two positions, the
homomorphism condition `HomCond` is a plain product-homomorphism condition.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proof
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Problem Spec

variable {A : Type} [Spec.L.Structure A] [Finite A] (hW : WF A) (hnh : ∀ k : A, ¬ HeadPos k)
  {i0 i1 : A} (hi : ∀ a : A, IsAtomEl a → ∀ k, HasEntry a k ↔ (k = i0 ∨ k = i1))

/-- The product-homomorphism condition. -/
def PHom (i0 i1 E : A) (g : (PosT A → A) → A) : Prop :=
  ∀ a0, IsAtomEl a0 → ∀ φ0 φ1 : PosT A → A,
    (∀ e : PosT A, ∃ a, Fact e.1 a ∧ SameRel a a0 ∧ Entry a i0 (φ0 e) ∧ Entry a i1 (φ1 e)) →
    ∃ b, Fact E b ∧ SameRel b a0 ∧ Entry b i0 (g φ0) ∧ Entry b i1 (g φ1)

include hW hnh hi

theorem homCond_iff {E : A} (hE : IsNeg E) (g : (PosT A → A) → A) :
    HomCond E g ↔ PHom i0 i1 E g := by
  have hfun : ∀ l k x x', Entry l k x → Entry l k x' → x = x' :=
    fun l k x x' h1 h2 => hW.2.2.2.2.2.1 l k x x' ⟨h1, h2⟩
  have hv1 : ∀ k v, ¬ VCond E g (fun _ => k) k v ∨ True := fun _ _ => Or.inr trivial
  classical
  constructor
  · intro hg a0 ha0 φ0 φ1 hφ
    choose F hF1 hF2 hF3 hF4 using hφ
    have hFat : ∀ e, IsAtomEl (F e) := fun e => Or.inr ⟨e.1, Or.inl e.2, hF1 e⟩
    have hPF : ProdFact a0 F := ⟨ha0, fun e => ⟨hF1 e, hF2 e, fun k => by
      rw [hi _ (hFat e), hi _ ha0]⟩⟩
    let s : A → A := fun k => if k = i0 then g φ0 else g φ1
    have harg0 : ∀ p, ArgOf F i0 p → p = φ0 := fun p hp => funext fun e => hfun _ _ _ _ (hp e) (hF3 e)
    have harg1 : ∀ p, ArgOf F i1 p → p = φ1 := fun p hp => funext fun e => hfun _ _ _ _ (hp e) (hF4 e)
    obtain ⟨b, hb1, hb2, hb3⟩ := hg a0 F hPF s (fun k hk => by
      left
      intro p hp
      rcases (hi _ ha0 k).mp hk with rfl | rfl
      · simp only [s, ite_true]; rw [harg0 p hp]
      · by_cases h01 : k = i0
        · subst h01; simp only [s, ite_true]; rw [harg0 p hp]
        · simp only [s, h01, ite_false]; rw [harg1 p hp])
    have hk0 : HasEntry a0 i0 := (hi _ ha0 i0).mpr (Or.inl rfl)
    have hk1 : HasEntry a0 i1 := (hi _ ha0 i1).mpr (Or.inr rfl)
    refine ⟨b, hb1, hb2, (hb3 _ _).mpr ⟨hk0, by simp [s]⟩, (hb3 _ _).mpr ⟨hk1, ?_⟩⟩
    by_cases h01 : i1 = i0
    · simp only [s, h01, ite_true]
      have : φ1 = φ0 := funext fun e => hfun _ _ _ _ (hF4 e) (h01 ▸ hF3 e)
      rw [this]
    · simp [s, h01]
  · intro hg a0 F hPF s hs
    have hvc : ∀ k, HasEntry a0 k → ∀ p, ArgOf F k p → s k = g p := by
      intro k hk p hp
      rcases hs k hk with h | ⟨j, hj, -⟩
      · exact h p hp
      · exact absurd hj (hnh j)
    have hent : ∀ e k, HasEntry a0 k → HasEntry (F e) k := fun e k hk => ((hPF.2 e).2.2 k).mpr hk
    have hk0 : HasEntry a0 i0 := (hi _ hPF.1 i0).mpr (Or.inl rfl)
    have hk1 : HasEntry a0 i1 := (hi _ hPF.1 i1).mpr (Or.inr rfl)
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := hg a0 hPF.1 (argFun F i0) (argFun F i1) (fun e =>
      ⟨F e, (hPF.2 e).1, (hPF.2 e).2.1, argFun_spec (hent e i0 hk0), argFun_spec (hent e i1 hk1)⟩)
    have hs0 : s i0 = g (argFun F i0) := hvc i0 hk0 _ fun e => argFun_spec (hent e i0 hk0)
    have hs1 : s i1 = g (argFun F i1) := hvc i1 hk1 _ fun e => argFun_spec (hent e i1 hk1)
    have hbat : IsAtomEl b := Or.inr ⟨E, Or.inr hE, hb1⟩
    refine ⟨b, hb1, hb2, fun k x => ?_⟩
    constructor
    · intro hx
      have hk := (hi _ hbat k).mp ⟨x, hx⟩
      refine ⟨(hi _ hPF.1 k).mpr hk, ?_⟩
      rcases hk with rfl | rfl
      · rw [hs0]; exact hfun _ _ _ _ hx hb3
      · rw [hs1]; exact hfun _ _ _ _ hx hb4
    · rintro ⟨hk, rfl⟩
      rcases (hi _ hPF.1 k).mp hk with rfl | rfl
      · rw [hs0]; exact hb3
      · rw [hs1]; exact hb4

end Proof
