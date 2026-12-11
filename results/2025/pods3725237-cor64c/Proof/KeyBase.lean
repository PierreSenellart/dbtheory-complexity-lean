import Proof.GadgetGood

/-!
# Infrastructure for the correctness of the gadget
-/

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

namespace PQ

open PF PF.Gadget

variable {A : Type} [(Language.qbf 2).Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The value of a variable under the two block assignments. -/
def val (ν₀ ν₁ : A → Prop) (x : A) : Prop := (QBlk 0 x ∧ ν₀ x) ∨ (QBlk 1 x ∧ ν₁ x)

theorem qbfPi2_iff : QBFPi 2 A ↔ ∀ ν₀ : A → Prop, ∃ ν₁ : A → Prop, ∀ c, QCl c →
    ∃ x, (QPos c x ∧ val ν₀ ν₁ x) ∨ (QNeg c x ∧ ¬val ν₀ ν₁ x) := by
  change altQuant A 2 _ false ↔ _
  simp only [altQuant, QbfMatrix, CnfSat, CnfSatWith, qbfVal, Fin.exists_fin_two, val, QCl, QPos,
    QNeg, QBlk]
  rfl

/-- The arity of a tag. -/
def tar : Tag VK AK LK → ℕ
  | .letter l => G.lar l
  | .kunit a => G.aar a
  | .disj => 0
  | .var v => G.var_ar v
  | .atom a => G.aar a
  | .fac a => G.aar a
  | .occ a _ => G.aar a

theorem canon_tar (x : G.M A) : Gadget.Canon (tar (tag x)) (co x) := by
  have h := dom_parts (dom_of x)
  rcases ht : tag x with l | a | _ | v | a | a | ⟨a, b⟩ <;> rw [ht] at h
  · exact h.1
  · exact h.1
  · exact h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1

theorem ext_lt {x y : G.M A} (ht : tag x = tag y)
    (hc : ∀ i : Fin 3, i.val < tar (tag x) → co x i = co y i) : x = y := by
  have hy := canon_tar y
  rw [← ht] at hy
  exact eq_of_tag_co ht (canon_eq (canon_tar x) hy hc)

/-- The element of a tag, from three coordinates (those beyond the arity are
ignored). -/
noncomputable def E (t : Tag VK AK LK) (a b d : A) : G.M A := mkElt t (selW id (tar t) ![a, b, d])

/-- The element is in the domain. -/
def V (t : Tag VK AK LK) (a b d : A) : Prop := (G.domF t).Realize (selW id (tar t) ![a, b, d])

theorem E_eq {t : Tag VK AK LK} {a b d : A} (h : V t a b d) :
    E t a b d = elt t (selW id (tar t) ![a, b, d]) h := mkElt_of h

theorem tag_E {t : Tag VK AK LK} {a b d : A} (h : V t a b d) : tag (E t a b d) = t := by
  rw [E_eq h]; rfl

theorem co_E {t : Tag VK AK LK} {a b d : A} (h : V t a b d) (i : Fin 3) (hi : i.val < tar t) :
    co (E t a b d) i = ![a, b, d] i := by
  rw [E_eq h]; exact selW_lt i hi

theorem eq_E {x : G.M A} {t : Tag VK AK LK} {a b d : A} (h : V t a b d) (ht : tag x = t)
    (hc : ∀ i : Fin 3, i.val < tar t → co x i = ![a, b, d] i) : x = E t a b d :=
  ext_lt (ht.trans (tag_E h).symm) (fun i hi => by
    rw [ht] at hi; rw [hc i hi, co_E h i hi])

/-! ### Sources, targets and letters of atoms -/

theorem tag_srcOf {T : G.M A} {k : AK} (h : tag T = .atom (.inl k)) :
    tag (srcOf T) = .var (G.src k).1 := (srcOf_parts good.toOk h).1

theorem co_srcOf {T : G.M A} {k : AK} (h : tag T = .atom (.inl k)) (i : Fin 3)
    (hi : i.val < G.var_ar (G.src k).1) : co (srcOf T) i = co T ((G.src k).2 i) := by
  rw [(srcOf_parts good.toOk h).2]; exact selW_lt i hi

theorem tag_tgtOf {T : G.M A} {k : AK} (h : tag T = .atom (.inl k)) :
    tag (tgtOf T) = .var (G.tgt k).1 := (tgtOf_parts good.toOk h).1

theorem co_tgtOf {T : G.M A} {k : AK} (h : tag T = .atom (.inl k)) (i : Fin 3)
    (hi : i.val < G.var_ar (G.tgt k).1) : co (tgtOf T) i = co T ((G.tgt k).2 i) := by
  rw [(tgtOf_parts good.toOk h).2]; exact selW_lt i hi

/-- The letters of an atom of the gadget, in terms of kinds and coordinates. -/
theorem letE_iff {T ℓ : G.M A} {k : AK} (h : tag T = .atom (.inl k)) :
    LetE T ℓ ↔ ∃ (l : LK) (σ : Sel), (l, σ) ∈ G.letsK k ∧ tag ℓ = .letter (.inl l) ∧
      ∀ i : Fin 3, i.val < G.let_ar l → co ℓ i = co T (σ i) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [h] at ha; cases ha
    obtain ⟨⟨l, σ⟩, hl⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨l', rfl, hm⟩ := aLet_inl hl
    obtain ⟨h1, h2⟩ := labOf_occ good.toOk h hl
    exact ⟨l', σ, hm, h1, fun i hi => by rw [h2]; exact selW_lt i hi⟩
  · rintro ⟨l, σ, hm, ht, hc⟩
    have hm' : ∃ b, G.aLet (.inl k) b = some (.inl l, σ) := by
      simp only [letsK, List.mem_cons, Option.mem_toList] at hm
      rcases hm with hm | hm
      · exact ⟨false, by simp [aLet, ← hm]⟩
      · exact ⟨true, by simp [aLet, hm]⟩
    obtain ⟨b, hb⟩ := hm'
    refine ⟨.inl k, b, h, by rw [hb]; rfl, ?_⟩
    obtain ⟨h1, h2⟩ := labOf_occ good.toOk h hb
    exact ext_lt (ht.trans h1.symm) (fun i hi => by
      rw [ht] at hi
      rw [hc i hi, h2, selW_lt (r := G.lar (.inl l)) i hi])

/-- The letters of a marker loop. -/
theorem letE_marker {T ℓ : G.M A} {v : VK} (h : tag T = .atom (.inr v)) (hl : LetE T ℓ) :
    tag ℓ = .letter (.inr v) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hl
  rw [h] at ha; cases ha
  obtain ⟨⟨l, σ⟩, hl⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨rfl, rfl, rfl⟩ := aLet_inr hl
  exact (labOf_occ good.toOk h hl).1

end PQ
