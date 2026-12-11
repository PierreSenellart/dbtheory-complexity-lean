import Proof.Red5

/-!
# The instance read off the interpreted structure
-/

namespace Proof.Red

open FirstOrder Language Structure DescriptiveComplexity Spec

section Read

variable {A : Type} [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The full instance. -/
noncomputable def S0 (A : Type) [Language.setSystem.Structure A] [LinearOrder A] [Fintype A] : Finset ℕ :=
  inst (Fintype.card A) (EE A) (FF A) (MM A) (fun _ => {0, 1}) (fun _ => {0, 1})

theorem valueOf_item (x : B A) (k : IK) (hx : tg x = Tg.it k) :
    valueOf x = ∑ i ∈ bsK k (cw x), 2 ^ i :=
  binNum_eq _ _ (bsK_lt k _) (bit_enum x k hx)

theorem ix_cw_enum (j : Fin (NP A)) :
    ix (cw (enum j) 0) = (dec (Fintype.card A) j).2.1 ∧ ix (cw (enum j) 1) = (dec (Fintype.card A) j).2.2.1 := by
  rw [cw_enum]; simp [ix_ofIx]

/-- An item point. -/
def itemPt (k : IK) (w : Fin 2 → A) (h : (domF (Tg.it k)).Realize w) : B A := ⟨(Tg.it k, w), h⟩

theorem one_le_bits : (∀ e, 1 ≤ sepB (Fintype.card A) e) ∧ (∀ e f, 1 ≤ valB (Fintype.card A) e f) ∧
    (∀ f, 1 ≤ top1 (Fintype.card A) f) ∧ (∀ f, 1 ≤ top2 (Fintype.card A) f) := by
  refine ⟨fun e => ?_, fun e f => ?_, fun f => ?_, fun f => ?_⟩ <;>
    simp only [sepB, valB, top1, top2, pos] <;> omega

theorem valB_ne_top1 (a b : A) : valB (Fintype.card A) (ix a) (ix b) ≠ top1 (Fintype.card A) (ix b) := by
  intro h; have := pos_inj (ix_lt a) (ix_lt b) (by norm_num) (ix_lt b) card_pos' (by norm_num) h; omega

theorem values_eq : Spec.values (B A) = ↑(S0 A) := by
  ext m
  simp only [Spec.values, Set.mem_setOf_eq, Finset.mem_coe]
  obtain ⟨b1, b2, b3, b4⟩ := one_le_bits (A := A)
  constructor
  · rintro ⟨x, hit, rfl⟩
    obtain ⟨k, hk⟩ := (item_iff x).mp hit
    have hd := dom_iff x
    rw [hk] at hd
    rw [valueOf_item x k hk]
    unfold S0
    rw [mem_inst]
    cases k <;> simp only [domF, Formula.realize_inf, realize_faF, realize_eqF, realize_elF, realize_meF,
      realize_mnF] at hd <;> simp only [bsK]
    · right; right; left
      exact ⟨ix (cw x 0), (mem_FF _).mpr hd.1, Or.inl ⟨0, by simp, by simp⟩⟩
    · right; right; left
      refine ⟨ix (cw x 0), (mem_FF _).mpr hd.1, Or.inl ⟨1, by simp, ?_⟩⟩
      rw [Finset.sum_pair (by have := b3 (ix (cw x 0)); omega)]; simp
    · right; right; left
      refine ⟨ix (cw x 1), (mem_FF _).mpr hd.1.2, Or.inr ⟨ix (cw x 0), (mem_EE _).mpr hd.1.1,
        (MM_iff _ _).mpr hd.2, ?_⟩⟩
      rw [Finset.sum_pair (valB_ne_top1 _ _)]
    · right; right; right; left
      exact ⟨ix (cw x 0), (mem_FF _).mpr hd.1, 0, by simp, by simp⟩
    · right; right; right; left
      refine ⟨ix (cw x 0), (mem_FF _).mpr hd.1, 1, by simp, ?_⟩
      rw [Finset.sum_pair (by have := b4 (ix (cw x 0)); omega)]; simp
    · left; simp
    · right; left; exact ⟨ix (cw x 0), (mem_EE _).mpr hd.1, by simp⟩
    · right; right; right; right; left; simp
    · right; right; right; right; right; simp
  · intro hm
    unfold S0 at hm
    rw [mem_inst] at hm
    obtain a0 : A := Classical.arbitrary A
    let m0 : A := ofIx 0 card_pos'
    have hm0 : ∀ a : A, m0 ≤ a := (min_iff m0).mpr (ix_ofIx _ _)
    rcases hm with rfl | ⟨e, he, rfl⟩ | ⟨f, hf, (⟨y, hy, rfl⟩ | ⟨e, he, hme, rfl⟩)⟩ | ⟨f, hf, y, hy, rfl⟩ | rfl | rfl
    · refine ⟨itemPt IK.r0 ![m0, m0] (by simp [domF, hm0]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
      rw [valueOf_item _ IK.r0 rfl]; simp [bsK]
    · obtain ⟨a, ha, rfl⟩ := exists_of_EE he
      refine ⟨itemPt IK.rs ![a, a] (by simp [domF, ha]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
      rw [valueOf_item _ IK.rs rfl]; simp [bsK, itemPt, cw]
    · obtain ⟨a, ha, rfl⟩ := exists_of_FF hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · refine ⟨itemPt IK.mk0 ![a, a] (by simp [domF, ha]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
        rw [valueOf_item _ IK.mk0 rfl]; simp [bsK, itemPt, cw]
      · refine ⟨itemPt IK.mk1 ![a, a] (by simp [domF, ha]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
        rw [valueOf_item _ IK.mk1 rfl]
        simp only [bsK, itemPt, cw, Matrix.cons_val_zero]
        rw [Finset.sum_pair (by have := b3 (ix a); omega)]; simp
    · obtain ⟨a, ha, rfl⟩ := exists_of_FF hf
      obtain ⟨c, hc, rfl⟩ := exists_of_EE he
      refine ⟨itemPt IK.dm ![c, a] (by simp [domF, ha, hc, (MM_iff c a).mp hme]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
      rw [valueOf_item _ IK.dm rfl]
      simp only [bsK, itemPt, cw, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.sum_pair (valB_ne_top1 _ _)]
    · obtain ⟨a, ha, rfl⟩ := exists_of_FF hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · refine ⟨itemPt IK.pd0 ![a, a] (by simp [domF, ha]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
        rw [valueOf_item _ IK.pd0 rfl]; simp [bsK, itemPt, cw]
      · refine ⟨itemPt IK.pd1 ![a, a] (by simp [domF, ha]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
        rw [valueOf_item _ IK.pd1 rfl]
        simp only [bsK, itemPt, cw, Matrix.cons_val_zero]
        rw [Finset.sum_pair (by have := b4 (ix a); omega)]; simp
    · refine ⟨itemPt IK.z1 ![m0, m0] (by simp [domF, hm0]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
      rw [valueOf_item _ IK.z1 rfl]; simp [bsK]
    · refine ⟨itemPt IK.z2 ![m0, m0] (by simp [domF, hm0]), (item_iff _).mpr ⟨_, rfl⟩, ?_⟩
      rw [valueOf_item _ IK.z2 rfl]; simp [bsK]

end Read

end Proof.Red
