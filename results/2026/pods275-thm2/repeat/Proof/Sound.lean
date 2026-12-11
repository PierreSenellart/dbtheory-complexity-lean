import Proof.Compile

/-!
# Soundness: tight constraints in `D'` give a finite model of the encoded sentence
-/

namespace Proof

open Problem DescriptiveComplexity FinSat

section Sound

variable {A : Type} [FirstOrder.Language.finsat.Structure A] [Fintype A] (a0 : A)
  (els : List A) (rn : Sym A → ℕ)

theorem orank_lt' (hwf : IsWF A) {c g : A} (h : OrdLt c g) : orank c < orank g := by
  have hsub : ({x : A | OrdLt x c} : Set A) ⊆ ({x : A | OrdLt x g} : Set A) := by
    intro x hx
    refine ⟨hwf.ord_trans _ _ _ hx.1 h.1, ?_⟩
    intro hxg
    exact h.2 (hwf.ord_antisymm _ _ h.1 (hxg ▸ hx.1))
  exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).mpr
    ⟨c, h, fun hc => hc.2 rfl⟩) (Set.toFinite _)

theorem orank_child_lt' (hwf : IsWF A) {g c : A} (h : ChildG g c) : orank c < orank g :=
  orank_lt' hwf (hwf.child_lt g c h)

theorem argSel_spec (hwf : IsWF A) {g p x : A} (h : ArgG g p x) : argSel g p = x := by
  classical
  have hh : HasArgAt g p := ⟨x, h⟩
  unfold argSel
  rw [dif_pos hh]
  exact hwf.arg_fun _ _ _ _ (Classical.choose_spec hh) h

open Classical in
theorem sound (D : Str) (hU : 1 ≤ NU els rn D) (hwf : IsWF A) (hT : Tight a0 els rn D) :
    FinSatOn A := by
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8, T9, T10⟩ := hT
  let M := {d : D.Dom // uD els rn D d}
  have hM : Nonempty M := by
    have : 0 < Nat.card M := hU
    exact (Nat.card_pos_iff.mp this).1
  let I : A → (A → M) → Prop := fun s w =>
    ∃ w' : A → M, (∀ p, SigG s p → w' p = w p) ∧ rD els rn D s (fun p => (w' p).1)
  have hloc : Local I := by
    intro s w w₂ hw
    constructor
    · rintro ⟨w', hw', hr⟩; exact ⟨w', fun p hp => (hw' p hp).trans (hw p hp), hr⟩
    · rintro ⟨w', hw', hr⟩; exact ⟨w', fun p hp => (hw' p hp).trans (hw p hp).symm, hr⟩
  have hupd : ∀ (v : A → M) (x : A) (d : M),
      (fun a => (upd v x d a).1) = fun p => if p = x then d.1 else (v p).1 := by
    intro v x d; funext p; simp only [upd]; split_ifs <;> rfl
  have key : ∀ n (g : A) (v : A → M), orank g < n →
      tD els rn D g (fun a => (v a).1) → gval I n v g := by
    intro n
    induction n with
    | zero => intro g v h; omega
    | succ n ih =>
      intro g v hg ht
      have hchild : ∀ c, ChildG g c → orank c < n := fun c hc =>
        lt_of_lt_of_le (orank_child_lt' hwf hc) (by omega)
      have hK := T10 g (fun a => (v a).1) hwf ⟨fun a => (v a).2, ht⟩
      obtain ⟨k, a, b, hcl, hsc⟩ : ∃ k a b, clex k g a b ∧
          0 < sc els rn D k g a b (fun a => (v a).1) := by
        by_contra hno
        push_neg at hno
        have : Kc els rn D g (fun a => (v a).1) = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero
            fun b _ => by
              by_cases h : clex k g a b
              · rw [if_pos h]; exact Nat.le_zero.mp (hno k a b h)
              · rw [if_neg h]
        omega
      obtain ⟨⟨d, hd, hs⟩⟩ := (Nat.card_pos_iff.mp hsc).1
      rw [gval_succ]
      cases k with
      | and =>
        obtain ⟨hand, ha, hb⟩ := hcl
        rw [ha, hb] at hs
        refine Or.inl ⟨hand, fun c hc => ih c v (hchild c hc) ?_⟩
        exact T2 ![g, c, a0, a0, a0] ⟨hwf, ⟨hand, rfl, rfl⟩, hc,
          (padded2 a0 _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩ _ d (fun a => (v a).2) hd hs
      | or =>
        obtain ⟨hor, hc, hb⟩ := hcl
        rw [hb] at hs
        refine Or.inr (Or.inl ⟨hor, a, hc, ih a v (hchild a hc) ?_⟩)
        exact T3 ![g, a, a0, a0, a0] ⟨hwf, ⟨hor, hc, rfl⟩,
          (padded2 a0 _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩ _ d (fun a => (v a).2) hd hs
      | all =>
        obtain ⟨hall, ha, hb⟩ := hcl
        rw [ha, hb] at hs
        refine Or.inr (Or.inr (Or.inl ⟨hall, fun x hx z c hc => ih c _ (hchild c hc) ?_⟩))
        rw [hupd]
        exact T4 ![g, x, c, a0, a0] ⟨hwf, ⟨hall, rfl, rfl⟩, hx, hc,
          (padded3 a0 _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩ _ d z.1 (fun a => (v a).2) hd z.2 hs
      | ex =>
        obtain ⟨hex, hb, hc⟩ := hcl
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hex, a, hb, ⟨d, hd⟩, b, hc,
          ih b _ (hchild b hc) ?_⟩)))
        rw [hupd]
        exact T5 ![g, a, b, a0, a0] ⟨hwf, ⟨hex, hb, hc⟩,
          (padded3 a0 _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩ _ d (fun a => (v a).2) hd hs
      | eq =>
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hcl, Subtype.ext ?_⟩))))
        exact T6 ![g, a, b, a0, a0] ⟨hwf, hcl, (padded3 a0 _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩ _ d
          (fun a => (v a).2) hd hs
      | neq =>
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hcl, fun h => ?_⟩)))))
        exact T7 ![g, a, b, a0, a0] ⟨hwf, hcl, (padded3 a0 _ _ _ _ _).mpr ⟨rfl, rfl⟩⟩ _ d
          (fun a => (v a).2) hd hs (congrArg Subtype.val h)
      | pos =>
        obtain ⟨hpos, hb⟩ := hcl
        rw [hb] at hs
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hpos,
          fun p => v (argSel g p), fun p x hx => by show v (argSel g p) = v x; rw [argSel_spec hwf hx], ?_⟩))))))
        refine ⟨fun p => v (argSel g p), fun _ _ => rfl, ?_⟩
        exact T8 ![g, a, a0, a0, a0] ⟨hwf, ⟨hpos, rfl⟩,
          (padded2 a0 _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩ _ d (fun a => (v a).2) hd hs
      | neg =>
        obtain ⟨hneg, hb⟩ := hcl
        rw [hb] at hs
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, hneg,
          fun p => v (argSel g p), fun p x hx => by show v (argSel g p) = v x; rw [argSel_spec hwf hx], ?_⟩))))))
        rintro ⟨w', hw', hr⟩
        have hfun : (fun p => if HasArgAt g p then (v (argSel g p)).1 else (w' p).1) =
            fun p => (w' p).1 := by
          funext p
          split_ifs with hp
          · obtain ⟨x, hx⟩ := hp
            have hsig := hwf.arg_sig _ _ _ _ (Or.inr hneg) hx
            rw [hw' p hsig]
          · rfl
        refine T9 ![g, a, a0, a0, a0] ⟨hwf, ⟨hneg, rfl⟩,
          (padded2 a0 _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩ _ d (fun p => (w' p).1)
          (fun a => (v a).2) hd (fun a _ => (w' a).2) hs ?_
        change rD els rn D a (fun p => if HasArgAt g p then (v (argSel g p)).1 else (w' p).1)
        rw [hfun]; exact hr
  refine ⟨hwf, M, inferInstance, hM, I, hloc, fun v g hr => ⟨orank g + 1, key _ g v (by omega) ?_⟩⟩
  exact T1 ![g, a0, a0, a0, a0] ⟨hwf, hr, (padded1 a0 _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩ _
    fun a => (v a).2

end Sound

end Proof
