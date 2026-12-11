import Proof.WF

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The binary numbers of the output

The bit positions of the output are, in this order, `low`, the positions of the instance (in the
order `le`), the copy `hi` of the universe, and `top`. So the rank of the copy of a position of
the instance is its rank there plus one, and the rank of `top` is `1 + P + |A|` for `P` positions.
A set of bit positions made of `low`, copies of positions of the instance carrying the number `N`
and `top` therefore reads `[low] + 2N + [top] · 2^(1 + P + |A|)`.
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

namespace Cor11

open Tg

variable {n : ℕ} {spec : Fin n → RowSpec} {sel : Fin n → Bool}
variable {A : Type} [Language.binWeights.Structure A] [LinearOrder A] [Finite A]

/-- The number of bit positions of the instance. -/
noncomputable def posCount (A : Type) [Language.binWeights.Structure A] : ℕ :=
  ({p : A | BWPosn p} : Set A).ncard

/-- The place value of `top`. -/
noncomputable def bigH (A : Type) [Language.binWeights.Structure A] : ℕ :=
  2 ^ (1 + posCount A + Nat.card A)

instance outFinite : Finite ((interp n spec sel).MapRel A) :=
  (interp n spec sel).mapRel_finite A

/-- Elements of a tag are counted by the points of its domain. -/
theorem ncard_tag (t : Tg n) (Q : A → Prop) :
    ({x : (interp n spec sel).MapRel A | tg x = t ∧ Q (pt x)} : Set _).ncard =
      ({a : A | domP t a ∧ Q a} : Set A).ncard := by
  refine Set.ncard_congr (fun x _ => pt x) ?_ ?_ ?_
  · rintro x ⟨hx, hq⟩
    refine ⟨?_, hq⟩
    have := dom_pt x
    rwa [hx] at this
  · rintro x y ⟨hx, -⟩ ⟨hy, -⟩ h
    exact (ext_iff' x y).mpr ⟨hx.trans hy.symm, h⟩
  · rintro a ⟨hd, hq⟩
    exact ⟨mk t a hd, ⟨rfl, hq⟩, rfl⟩

theorem ncard_isBot (a₀ : A) (h₀ : IsBot a₀) : ({a : A | IsBot a} : Set A).ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨a₀, Set.ext fun a => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h => le_antisymm (h a₀) (h₀ a), fun h => h ▸ h₀⟩

section Rank

variable (a₀ : A) (h₀ : IsBot a₀)
include h₀

theorem bitRank_low (x : (interp n spec sel).MapRel A) (hx : tg x = low) :
    bitRank (MXLe (A := (interp n spec sel).MapRel A)) MXPos x = 0 := by
  rw [bitRank, Set.ncard_eq_zero]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq hle hne
  rw [mxPos_iff] at hq
  rw [mxLe_iff, hx] at hle
  have hdq := dom_pt q
  have hdx := dom_pt x
  rw [hx] at hdx
  cases h : tg q <;> simp_all [isPos, Tg.key]
  exact hne (eq_of_bot (h.trans hx.symm) (by simpa [h, domP] using hdq) hdx)

theorem bitRank_ipos (x : (interp n spec sel).MapRel A) (hx : tg x = ipos) :
    bitRank (MXLe (A := (interp n spec sel).MapRel A)) MXPos x =
      1 + bitRank BWLe BWPosn (pt x) := by
  have hset : {q : (interp n spec sel).MapRel A | MXPos q ∧ MXLe q x ∧ q ≠ x} =
      {q | tg q = low ∧ True} ∪ {q | tg q = ipos ∧ (BWLe (pt q) (pt x) ∧ pt q ≠ pt x)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union, and_true]
    rw [mxPos_iff, mxLe_iff, hx, ne_eq, ext_iff', hx]
    cases h : tg q <;> simp [isPos, Tg.key, withinP]
  rw [bitRank, hset, Set.ncard_union_eq, ncard_tag low (fun _ => True),
    ncard_tag ipos (fun a => BWLe a (pt x) ∧ a ≠ pt x)]
  · congr 1
    simp only [domP, and_true]
    exact ncard_isBot a₀ h₀
  · rw [Set.disjoint_left]
    rintro q ⟨h1, -⟩ ⟨h2, -⟩
    rw [h1] at h2; simp at h2

theorem bitRank_top (x : (interp n spec sel).MapRel A) (hx : tg x = top) :
    bitRank (MXLe (A := (interp n spec sel).MapRel A)) MXPos x =
      1 + posCount A + Nat.card A := by
  have hset : {q : (interp n spec sel).MapRel A | MXPos q ∧ MXLe q x ∧ q ≠ x} =
      {q | tg q = low ∧ True} ∪ ({q | tg q = ipos ∧ True} ∪ {q | tg q = hi ∧ True}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union, and_true]
    rw [mxPos_iff, mxLe_iff, hx, ne_eq, ext_iff', hx]
    cases h : tg q <;> simp [isPos, Tg.key, withinP]
    have hdq := dom_pt q
    have hdx := dom_pt x
    rw [h] at hdq
    rw [hx] at hdx
    exact le_antisymm (hdq _) (hdx _)
  rw [bitRank, hset, Set.ncard_union_eq, Set.ncard_union_eq, ncard_tag low (fun _ => True),
    ncard_tag ipos (fun _ => True), ncard_tag hi (fun _ => True)]
  · simp only [domP, and_true, Set.setOf_true, Set.ncard_univ]
    rw [ncard_isBot a₀ h₀, posCount, add_assoc]
  all_goals first
    | exact Set.toFinite _
    | (rw [Set.disjoint_left]
       rintro q h1 h2
       simp only [Set.mem_ofPred_eq, Set.mem_union, and_true] at h1 h2
       rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> simp at h2)
    | (rw [Set.disjoint_left]
       rintro q ⟨h1, -⟩ ⟨h2, -⟩
       rw [h1] at h2; simp at h2)

open Classical in
/-- **The number read on a set of positions of the output.** -/
theorem binNum_out (β : (interp n spec sel).MapRel A → Prop) (bl bt : Prop) (γ : A → Prop)
    (hβ : ∀ q, MXPos q ∧ β q ↔
      (tg q = low ∧ bl) ∨ (tg q = ipos ∧ γ (pt q)) ∨ (tg q = top ∧ bt)) :
    binNum (MXLe (A := (interp n spec sel).MapRel A)) MXPos β =
      (if bl then 1 else 0) + 2 * binNum BWLe BWPosn γ + (if bt then bigH A else 0) := by
  classical
  have hset : {q : (interp n spec sel).MapRel A | MXPos q ∧ β q} =
      {q | tg q = low ∧ bl} ∪ ({q | tg q = ipos ∧ γ (pt q)} ∪ {q | tg q = top ∧ bt}) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact hβ q
  have hfin : ∀ s : Set ((interp n spec sel).MapRel A), s.Finite := fun s => Set.toFinite s
  rw [binNum, hset, finsum_mem_union, finsum_mem_union, add_assoc]
  rotate_left
  · rw [Set.disjoint_left]
    rintro q ⟨h1, -⟩ ⟨h2, -⟩
    rw [h1] at h2; simp at h2
  · exact hfin _
  · exact hfin _
  · rw [Set.disjoint_left]
    rintro q ⟨h1, -⟩ h2
    rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1] at h2 <;> simp at h2
  · exact hfin _
  · exact hfin _
  congr 1
  · by_cases hb : bl
    · have : {q : (interp n spec sel).MapRel A | tg q = low ∧ bl} = {mk low a₀ h₀} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hb, and_true]
        constructor
        · intro h
          have hd := dom_pt q
          rw [h] at hd
          exact eq_of_bot h hd h₀
        · rintro rfl; rfl
      rw [this, finsum_mem_singleton, bitRank_low a₀ h₀ _ rfl, if_pos hb, pow_zero]
    · rw [if_neg hb]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun q hq => absurd hq.2 hb
  congr 1
  · rw [binNum, mul_finsum_mem]
    refine finsum_mem_eq_of_bijOn pt ⟨?_, ?_, ?_⟩ fun q hq => ?_
    · rintro q ⟨hq, hg⟩
      refine ⟨?_, hg⟩
      have := dom_pt q
      rwa [hq] at this
    · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ h
      exact (ext_iff' x y).mpr ⟨hx.trans hy.symm, h⟩
    · rintro a ⟨hd, hg⟩
      exact ⟨mk ipos a hd, ⟨rfl, hg⟩, rfl⟩
    · rw [bitRank_ipos a₀ h₀ q hq.1, pow_add, pow_one]
  · by_cases hb : bt
    · have : {q : (interp n spec sel).MapRel A | tg q = top ∧ bt} = {mk top a₀ h₀} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hb, and_true]
        constructor
        · intro h
          have hd := dom_pt q
          rw [h] at hd
          exact eq_of_bot h hd h₀
        · rintro rfl; rfl
      rw [this, finsum_mem_singleton, bitRank_top a₀ h₀ _ rfl, if_pos hb, bigH]
    · rw [if_neg hb]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun q hq => absurd hq.2 hb

end Rank

end Cor11
