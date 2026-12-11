import Proof.Read

/-!
# Reading the interpreted structure: points and counts
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]
variable {q : Problem.Param} {prov : Bool}

/-! ### Classes -/

/-- The augmented class of a filler class. -/
noncomputable def fcls (A : Type) [Language.tripleSys.Structure A] [Fintype A] :
    FC → Finset (Option A)
  | .x1 => Xs A
  | .x2 => Xs A
  | .x3 => Xs A
  | .y => Ys A
  | .z => Zs A

theorem mem_fcls {f : FC} {a : Option A} :
    a ∈ fcls A f ↔ a = none ∨ ∃ y, FP f y ∧ a = some y := by
  cases f <;> simp only [fcls, FP, mem_Xs, mem_Ys, mem_Zs]

theorem mem_cls {c : VC} {a : Option A} :
    a ∈ cls (Xs A) (Ys A) (Zs A) c ↔ a = none ∨ ∃ y, VP c y ∧ a = some y := by
  cases c <;> simp only [cls, VP, mem_Xs, mem_Ys, mem_Zs]

theorem allBot_coordsOf_none : AllBot (coordsOf (none : Option A)) := allBot_iff.mpr rfl

theorem diag_coordsOf_some {P : A → Prop} {y : A} : Diag P (coordsOf (some y)) ↔ P y := by
  simp [Diag, coordsOf]

/-- An index of a class gives an element of the matching single-index tag. -/
theorem dom_one {P : A → Prop} {K : Bool → Tg}
    (hK : ∀ v : Fin 3 → A, Dom (K true) v ↔ AllBot v)
    (hK' : ∀ v : Fin 3 → A, Dom (K false) v ↔ Diag P v)
    {a : Option A} (ha : a = none ∨ ∃ y, P y ∧ a = some y) :
    Dom (K a.isNone) (coordsOf a) := by
  rcases ha with rfl | ⟨y, hy, rfl⟩
  · exact (hK _).mpr allBot_coordsOf_none
  · exact (hK' _).mpr (diag_coordsOf_some.mpr hy)

theorem ix_mkPt {t : Tg} {a : Option A} (h : Dom t (coordsOf a)) (hd : t.dflag = a.isNone) :
    ix (mkPt q prov t (coordsOf a)) = a := by
  rw [ix, mkPt_tg h, mkPt_co h, hd]
  cases a <;> rfl

/-- The index of an element with a single index lies in its class. -/
theorem ix_mem {x : BB q prov A} {P : A → Prop} {K : Bool → Tg}
    (hK' : ∀ v : Fin 3 → A, Dom (K false) v ↔ Diag P v) (hx : tg x = K (tg x).dflag) :
    ix x = none ∨ ∃ y, P y ∧ ix x = some y := by
  by_cases hd : (tg x).dflag = true
  · left; rw [ix, if_pos hd]
  · right
    refine ⟨co x 0, ?_, by rw [ix, if_neg hd]⟩
    have := dom x
    rw [hx, Bool.eq_false_iff.mpr hd, hK'] at this
    exact this.1

theorem tg_one {x : BB q prov A} {K : Bool → Tg} (hx : tg x = K (tg x).dflag) :
    tg x = K (ix x).isNone := by
  rw [hx]
  congr 1
  by_cases hd : (tg x).dflag = true
  · rw [hd, ix, if_pos hd]; rfl
  · rw [Bool.eq_false_iff.mpr hd, ix, if_neg hd]; rfl

/-! ### Counting fillers -/

/-- The pairs (filler class, element) of a filler class. -/
noncomputable def fillsOf (A : Type) [Language.tripleSys.Structure A] [Fintype A] (f : FC) :
    Finset (FC × Option A) :=
  (fcls A f).map ⟨fun a => (f, a), Prod.mk_right_injective f⟩

omit [LinearOrder A] [Nonempty A] in
theorem fillsOf_disj : ((Finset.univ : Finset FC) : Set FC).PairwiseDisjoint (fillsOf A) := by
  intro f _ f' _ hne
  simp only [Function.onFun, Finset.disjoint_left, fillsOf, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  rintro _ ⟨a, -, rfl⟩ ⟨a', -, h⟩
  exact hne (congrArg Prod.fst h).symm

/-- The pairs (filler class, element of its class). -/
noncomputable def fills (A : Type) [Language.tripleSys.Structure A] [Fintype A] :
    Finset (FC × Option A) :=
  (Finset.univ : Finset FC).disjiUnion (fillsOf A) fillsOf_disj

theorem mem_fills {p : FC × Option A} : p ∈ fills A ↔ p.2 ∈ fcls A p.1 := by
  obtain ⟨f, a⟩ := p
  rw [fills, Finset.mem_disjiUnion]
  simp only [fillsOf, Finset.mem_univ, Finset.mem_map, Function.Embedding.coeFn_mk,
    Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨f', a', ha', rfl, rfl⟩; exact ha'
  · intro h; exact ⟨f, a, h, rfl, rfl⟩

theorem card_fills : (fills A).card = 3 * (Xs A).card + (Ys A).card + (Zs A).card := by
  rw [fills, Finset.card_disjiUnion]
  simp only [fillsOf, Finset.card_map]
  rw [FC.sum_univ]
  simp only [fcls]
  ring

theorem dom_fill_true (f : FC) (v : Fin 3 → A) : Dom (.fill f true) v ↔ AllBot v := Iff.rfl
theorem dom_fill_false (f : FC) (v : Fin 3 → A) : Dom (.fill f false) v ↔ Diag (FP f) v := Iff.rfl
theorem dom_idp_true (c : VC) (v : Fin 3 → A) : Dom (.idp c true) v ↔ AllBot v := Iff.rfl
theorem dom_idp_false (c : VC) (v : Fin 3 → A) : Dom (.idp c false) v ↔ Diag (VP c) v := Iff.rfl
theorem dom_tupU_true (c : VC) (v : Fin 3 → A) : Dom (.tupU c true) v ↔ AllBot v := Iff.rfl
theorem dom_tupU_false (c : VC) (v : Fin 3 → A) :
    Dom (.tupU c false) v ↔ Diag (VP c) v := Iff.rfl
theorem dom_entU_true (c : VC) (v : Fin 3 → A) : Dom (.entU c true) v ↔ AllBot v := Iff.rfl
theorem dom_entU_false (c : VC) (v : Fin 3 → A) :
    Dom (.entU c false) v ↔ Diag (VP c) v := Iff.rfl

theorem tg_fill {x : BB q prov A} (h : (tg x).isFill = true) :
    tg x = .fill (tg x).fc (tg x).dflag := by
  rcases hx : tg x <;> rw [hx] at h <;> simp_all [Tg.isFill, Tg.fc, Tg.dflag]

theorem ncard_fill :
    Set.ncard {x : BB q prov A | (tg x).isFill = true} =
      3 * (Xs A).card + (Ys A).card + (Zs A).card := by
  rw [← card_fills, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ => ((tg x).fc, ix x)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_coe.mpr (mem_fills.mpr (mem_fcls.mpr (ix_mem (dom_fill_false _) (tg_fill hx))))
  · intro x y hx hy he
    simp only [Prod.mk.injEq] at he
    have hx' := tg_one (tg_fill hx)
    have hy' := tg_one (tg_fill hy)
    refine ext_one (by rw [hx']; rfl) ?_ he.2
    rw [hx', hy', he.1, he.2]
  · rintro ⟨f', a'⟩ hfa
    have ha' := mem_fills.mp (Finset.mem_coe.mp hfa)
    have hd := dom_one (dom_fill_true f') (dom_fill_false f') (mem_fcls.mp ha')
    refine ⟨mkPt q prov (.fill f' a'.isNone) (coordsOf a'), ?_, ?_⟩
    · show (tg (mkPt q prov _ _)).isFill = true
      rw [mkPt_tg hd]; rfl
    · simp only [Prod.mk.injEq]
      exact ⟨by rw [mkPt_tg hd]; rfl, ix_mkPt hd rfl⟩

theorem tg_idpX {x : BB q prov A} (h : (tg x).isIdpX = true) :
    tg x = .idp .x (tg x).dflag := by
  rcases hx : tg x with _ | _ | ⟨c, d⟩ | _ | _ | _ | _ <;> rw [hx] at h <;>
    simp_all [Tg.isIdpX, Tg.dflag]
  cases c <;> simp_all [Tg.isIdpX]

theorem ncard_idpX :
    Set.ncard {x : BB q prov A | (tg x).isIdpX = true} = (Xs A).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun x _ => ix x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_coe.mpr (mem_Xs.mpr (ix_mem (dom_idp_false .x) (tg_idpX hx)))
  · intro x y hx hy he
    have hx' := tg_one (tg_idpX hx)
    have hy' := tg_one (tg_idpX hy)
    exact ext_one (by rw [hx']; rfl) (by rw [hx', hy', he]) he
  · intro a ha
    have hd := dom_one (dom_idp_true .x) (dom_idp_false .x) (mem_Xs.mp ha)
    exact ⟨mkPt q prov (.idp .x a.isNone) (coordsOf a), by
      show (tg (mkPt q prov _ _)).isIdpX = true
      rw [mkPt_tg hd]; rfl, ix_mkPt hd rfl⟩

/-! ### Counting marked tuples -/

theorem ncard_marked {r : ℕ} (P : Tg → Prop) :
    Set.ncard {xs : Fin (r + 1) → BB q prov A |
        P (tg (xs 0)) ∧ ∀ i, i ≠ 0 → tg (xs i) = .mark} =
      Set.ncard {x : BB q prov A | P (tg x)} := by
  classical
  refine Set.ncard_congr (fun xs _ => xs 0) (fun xs hxs => hxs.1) ?_ ?_
  · intro xs ys hxs hys he
    funext i
    by_cases hi : i = 0
    · subst hi; exact he
    · rw [eq_markEl_iff.mpr (hxs.2 i hi), eq_markEl_iff.mpr (hys.2 i hi)]
  · intro x hx
    refine ⟨fun i => if i = 0 then x else markEl q prov, ⟨by simpa using hx, fun i hi => ?_⟩,
      by simp⟩
    simp [hi]

end Proof
