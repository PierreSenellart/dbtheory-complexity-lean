import Proof.KeyBase

/-!
# An element calculus for the gadget
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

variable {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

omit [(Language.qbf 2).Structure A] in
theorem selW_id_apply (r : ℕ) (w : Fin 3 → A) (i : Fin 3) :
    selW id r w i = if i.val < r then w i else m0 A := rfl

theorem V_iff (t : Tag VK AK LK) (a b d : A) :
    V t a b d ↔ G.DomParts t (selW id (tar t) ![a, b, d]) := domF_iff _ _

theorem eq_E' {x : G.M A} {t : Tag VK AK LK} {a b d : A} (ht : tag x = t)
    (hc : ∀ i : Fin 3, i.val < tar t → co x i = ![a, b, d] i) : x = E t a b d := by
  have hco : co x = selW id (tar t) ![a, b, d] := by
    have := canon_tar x
    rw [ht] at this
    exact canon_eq this (canon_selW _ _ _) (fun i hi => by rw [hc i hi, selW_lt i hi]; rfl)
  have hV : V t a b d := by
    unfold V; rw [← hco, ← ht]; exact dom_of x
  exact eq_E hV ht hc

theorem eq_E_self (x : G.M A) : x = E (tag x) (co x 0) (co x 1) (co x 2) :=
  eq_E' rfl (fun i _ => by fin_cases i <;> rfl)

theorem src_sel_lt (k : AK) (i : Fin 3) (hi : i.val < G.var_ar (G.src k).1) :
    ((G.src k).2 i).val < G.atom_ar k := by
  cases k <;> fin_cases i <;> simp_all [G]

theorem tgt_sel_lt (k : AK) (i : Fin 3) (hi : i.val < G.var_ar (G.tgt k).1) :
    ((G.tgt k).2 i).val < G.atom_ar k := by
  cases k <;> fin_cases i <;> simp_all [G, k1]

theorem let_sel_lt (k : AK) (l : LK) (σ : Sel) (hm : (l, σ) ∈ G.letsK k) (i : Fin 3)
    (hi : i.val < G.let_ar l) : (σ i).val < G.atom_ar k := by
  cases k <;> simp [letsK, G] at hm <;> obtain ⟨rfl, rfl⟩ := hm <;> fin_cases i <;>
    simp_all [G, k1, k2]

/-- The coordinates of an atom, as a vector. -/
abbrev vec (a b d : A) : Fin 3 → A := ![a, b, d]

theorem V_letter (l : LK) (a b d : A) : V (.letter (.inl l) : Tag VK AK LK) a b d := by
  rw [V_iff]; exact ⟨canon_selW _ _ _, by simp [lDom, G]⟩

theorem srcOf_E {k : AK} {a b d : A} (h : V (.atom (.inl k)) a b d) :
    srcOf (E (.atom (.inl k)) a b d) = E (.var (G.src k).1) (vec a b d ((G.src k).2 0))
      (vec a b d ((G.src k).2 1)) (vec a b d ((G.src k).2 2)) := by
  apply eq_E' (tag_srcOf (tag_E h))
  intro i hi
  rw [co_srcOf (tag_E h) i hi, co_E h _ (src_sel_lt k i hi)]
  fin_cases i <;> rfl

theorem tgtOf_E {k : AK} {a b d : A} (h : V (.atom (.inl k)) a b d) :
    tgtOf (E (.atom (.inl k)) a b d) = E (.var (G.tgt k).1) (vec a b d ((G.tgt k).2 0))
      (vec a b d ((G.tgt k).2 1)) (vec a b d ((G.tgt k).2 2)) := by
  apply eq_E' (tag_tgtOf (tag_E h))
  intro i hi
  rw [co_tgtOf (tag_E h) i hi, co_E h _ (tgt_sel_lt k i hi)]
  fin_cases i <;> rfl

theorem letE_E {k : AK} {a b d : A} (h : V (.atom (.inl k)) a b d) (ℓ : G.M A) :
    LetE (E (.atom (.inl k)) a b d) ℓ ↔ ∃ (l : LK) (σ : Sel), (l, σ) ∈ G.letsK k ∧
      ℓ = E (.letter (.inl l)) (vec a b d (σ 0)) (vec a b d (σ 1)) (vec a b d (σ 2)) := by
  rw [letE_iff (tag_E h)]
  constructor
  · rintro ⟨l, σ, hm, ht, hc⟩
    refine ⟨l, σ, hm, eq_E' ht (fun i hi => ?_)⟩
    rw [hc i hi, co_E h _ (let_sel_lt k l σ hm i hi)]
    fin_cases i <;> rfl
  · rintro ⟨l, σ, hm, rfl⟩
    have hV := V_letter (A := A) l (vec a b d (σ 0)) (vec a b d (σ 1)) (vec a b d (σ 2))
    refine ⟨l, σ, hm, ?_, fun i hi => ?_⟩
    · exact tag_E hV
    · rw [co_E hV i hi, co_E h _ (let_sel_lt k l σ hm i hi)]
      fin_cases i <;> rfl


/-- Two elements with the same tag of arity at most `r` and the same first `r`
coordinates are equal. -/
theorem E_congr {t : Tag VK AK LK} {a b d a' b' d' : A}
    (h0 : 0 < tar t → a = a') (h1 : 1 < tar t → b = b') (h2 : 2 < tar t → d = d') :
    E t a b d = E t a' b' d' := by
  unfold E
  congr 1
  funext i
  fin_cases i <;> simp only [selW_id_apply] <;> split_ifs with h <;> simp_all

theorem E_inj {t t' : Tag VK AK LK} {a b d a' b' d' : A} (hV : V t a b d)
    (hV' : V t' a' b' d') (h : E t a b d = E t' a' b' d') :
    t = t' ∧ ∀ i : Fin 3, i.val < tar t → vec a b d i = vec a' b' d' i := by
  have ht : t = t' := by rw [← tag_E hV, h, tag_E hV']
  subst ht
  refine ⟨rfl, fun i hi => ?_⟩
  have h1 := co_E hV i hi
  have h2 := co_E hV' i hi
  rw [h] at h1
  exact h1.symm.trans h2

end PQ
