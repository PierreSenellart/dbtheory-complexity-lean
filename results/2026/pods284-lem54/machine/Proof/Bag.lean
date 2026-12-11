import Proof.ShapleySum

/-!
# The bags of values on a coalition
-/

namespace Proof

open Problem

theorem val_pos_iff (vpos : Bool) (l : Lab) : 0 < val vpos l ↔ pos vpos l = true := by
  have h := mag_pos l
  have h' : (0 : ℚ) < mag l := by exact_mod_cast h
  unfold val
  split_ifs with hp
  · simp [hp, h']
  · simp only [Left.neg_pos_iff, hp, Bool.false_eq_true, iff_false, not_lt]; exact h'.le

theorem image_val_map (vpos : Bool) (s : Finset Lab) (τ : ℚ → ℚ) :
    (s.image (val vpos)).val.map τ = s.val.map (τ ∘ val vpos) := by
  rw [Finset.image_val_of_injOn ((val_injective vpos).injOn), Multiset.map_map]

theorem map_split (s : Finset Lab) (p : Lab → Prop) [DecidablePred p] (g : Lab → ℚ) (c0 c1 : ℚ)
    (h1 : ∀ l ∈ s, p l → g l = c1) (h0 : ∀ l ∈ s, ¬ p l → g l = c0) :
    s.val.map g = Multiset.replicate (s.filter (fun l => ¬ p l)).card c0 +
      Multiset.replicate (s.filter p).card c1 := by
  conv_lhs => rw [← Multiset.filter_add_not p s.val]
  rw [Multiset.map_add, add_comm]
  congr 1
  · rw [Multiset.map_congr rfl (fun l hl => h0 l (Multiset.mem_filter.1 hl).1
      (Multiset.mem_filter.1 hl).2), Multiset.map_const']
    rfl
  · rw [Multiset.map_congr rfl (fun l hl => h1 l (Multiset.mem_filter.1 hl).1
      (Multiset.mem_filter.1 hl).2), Multiset.map_const']
    rfl

/-- The `τ_{>0}` bag on a coalition: zeros for the nonpositive answers, ones for the positive. -/
theorem bag_tauPos (c : Cfg) (A : List (List Bool)) {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A)
    (hf : Bool) :
    (answers (coal C hf ∪ (exoL c A).toFinset)).val.map tauPos =
      Multiset.replicate (c.oN + c.Z * C.card + (if c.vpos then 0 else c.K * ucov C)) 0 +
      Multiset.replicate (c.oP + (if hf then 1 else 0) + (if c.vpos then c.K * ucov C else 0)) 1 := by
  have hC' : ∀ e ∈ C, e.1 < A.length := fun e he => (mem_edgesF.1 (hC he)).1
  rw [answers_coal c A hC hf, image_val_map,
    map_split _ (fun l => pos c.vpos l = true) _ 0 1
      (fun l _ hl => by simp [tauPos, (val_pos_iff c.vpos l).2 hl])
      (fun l _ hl => by simp [tauPos, mt (val_pos_iff c.vpos l).1 hl]),
    card_labs_pos c _ C hf hC', card_labs_neg c _ C hf hC']

/-- The `τ_ReLU` bag on a coalition, when no vertex answer is positive. -/
theorem bag_tauReLU (c : Cfg) (A : List (List Bool)) {C : Finset (ℕ × ℕ)} (hC : C ⊆ edgesF A)
    (hf : Bool) (hv : c.vpos = false) (hoP : c.oP = 0) :
    (answers (coal C hf ∪ (exoL c A).toFinset)).val.map tauReLU =
      Multiset.replicate (c.oN + c.Z * C.card + c.K * ucov C) 0 +
      Multiset.replicate (if hf then 1 else 0) 4 := by
  have hC' : ∀ e ∈ C, e.1 < A.length := fun e he => (mem_edgesF.1 (hC he)).1
  rw [answers_coal c A hC hf, image_val_map,
    map_split _ (fun l => pos c.vpos l = true) _ 0 4
      (fun l hl hp => by
        rw [hv] at hp
        cases l with
        | fresh => simp [tauReLU, val, pos, mag]
        | exoP k => cases hf <;> simp [labs, hoP] at hl
        | _ => simp [pos] at hp)
      (fun l _ hl => by simp [tauReLU, mt (val_pos_iff c.vpos l).1 hl]),
    card_labs_pos c _ C hf hC', card_labs_neg c _ C hf hC', hv, hoP]
  simp

end Proof
