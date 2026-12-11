import Spec

/-!
# The Gallai–Roy–Vitaver theorem for three colors

A finite graph with a symmetric adjacency `a` is properly 3-colorable iff it is
2-orientable (`Spec.TwoOrientable`): some linear order of its nodes makes every
directed path of the orientation have at most 2 edges. This is the case `k = 3`
of the Gallai–Roy–Vitaver theorem, which the paper invokes for Proposition 11.
-/

namespace Proof

open Spec

/-- From a proper 3-coloring: order the nodes by color (ties broken by an
enumeration); every arc then strictly increases the color, so a directed path
visits at most 3 nodes. -/
theorem twoOrientable_of_coloring {N : Type} [Finite N] (a : N → N → Prop)
    (c : N → Fin 3) (hc : ∀ x y, a x y → c x ≠ c y) : TwoOrientable N a := by
  let e := Finite.equivFin N
  let k : N → Lex (Fin 3 × Fin (Nat.card N)) := fun v => toLex (c v, e v)
  have hk : Function.Injective k := by
    intro u v h
    have : (c u, e u) = (c v, e v) := toLex.injective h
    exact e.injective (Prod.ext_iff.mp this).2
  refine ⟨fun u v => k u ≤ k v, ?_, ?_⟩
  · exact
      { refl := fun x => le_refl _
        trans := fun x y z hxy hyz => le_trans hxy hyz
        antisymm := fun x y hxy hyx => hk (le_antisymm hxy hyx)
        total := fun x y => le_total _ _ }
  · rintro p ⟨-, -, hch⟩
    have hlt : p.IsChain (fun u v => c u < c v) := by
      refine hch.imp ?_
      rintro u v ⟨huv, hle⟩
      rcases Prod.Lex.toLex_le_toLex.mp hle with h | ⟨h, -⟩
      · exact h
      · exact absurd h (hc u v huv)
    have hmap : (p.map c).IsChain (· < ·) := (List.isChain_map c).mpr hlt
    have hnd : (p.map c).Nodup := hmap.pairwise.imp ne_of_lt
    have := hnd.length_le_card
    simp only [List.length_map, Fintype.card_fin] at this
    omega

/-- From a 2-orientation: color each node by the length (0, 1 or 2) of the
longest directed path ending at it. -/
theorem coloring_of_twoOrientable {N : Type} (a : N → N → Prop)
    (hirr : ∀ x, ¬ a x x) (hsymm : ∀ x y, a x y → a y x)
    (h : TwoOrientable N a) : ∃ c : N → Fin 3, ∀ x y, a x y → c x ≠ c y := by
  classical
  obtain ⟨le, hlin, hp⟩ := h
  let A : N → N → Prop := fun u v => a u v ∧ le u v
  have hne : ∀ u v, A u v → u ≠ v := by
    rintro u v ⟨huv, -⟩ rfl
    exact hirr u huv
  have hne2 : ∀ u v w, A u v → A v w → u ≠ w := by
    rintro u v w ⟨-, h1⟩ hvw rfl
    exact hne v u hvw (hlin.antisymm _ _ hvw.2 h1)
  have hle2 : ∀ u v w, A u v → A v w → le u w := fun u v w h1 h2 =>
    hlin.trans _ _ _ h1.2 h2.2
  let c : N → Fin 3 := fun v =>
    if ∃ u w, A u w ∧ A w v then 2 else if ∃ u, A u v then 1 else 0
  refine ⟨c, ?_⟩
  -- it suffices to show that an arc strictly increases the color
  have key : ∀ x y, A x y → c x ≠ c y := by
    intro x y hxy
    by_cases h2 : ∃ u w, A u w ∧ A w x
    · exfalso
      obtain ⟨u, w, huw, hwx⟩ := h2
      have hnd : [u, w, x, y].Nodup := by
        have huy : u ≠ y := by
          rintro rfl
          have : le u x := hle2 _ _ _ huw hwx
          exact hne x u hxy (hlin.antisymm _ _ hxy.2 this)
        have hwy : w ≠ y := hne2 _ _ _ hwx hxy
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, not_or]
        exact ⟨⟨hne _ _ huw, hne2 _ _ _ huw hwx, huy⟩, ⟨hne _ _ hwx, hwy⟩,
          hne _ _ hxy, by simp⟩
      have := hp [u, w, x, y] ⟨by simp, hnd, by simp [List.isChain_cons_cons]; exact
        ⟨huw, hwx, hxy⟩⟩
      simp at this
    · have hcy : c y = 2 ∨ c y = 1 := by
        simp only [c]
        split_ifs <;> simp_all
      have hcx : c x = if ∃ u, A u x then 1 else 0 := by simp only [c, h2, ite_false]
      by_cases h1 : ∃ u, A u x
      · simp only [hcx, h1, ite_true]
        have : c y = 2 := by
          obtain ⟨u, hux⟩ := h1
          have h3 : ∃ u w, A u w ∧ A w y := ⟨u, x, hux, hxy⟩
          simp only [c, h3, ite_true]
        rw [this]
        decide
      · simp only [hcx, h1, ite_false]
        rcases hcy with h | h <;> rw [h] <;> decide
  intro x y hxy
  rcases hlin.total x y with h | h
  · exact key x y ⟨hxy, h⟩
  · exact (key y x ⟨hsymm _ _ hxy, h⟩).symm

end Proof
