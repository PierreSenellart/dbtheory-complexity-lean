import Proof.StrInterp

/-!
# The output of the interpretation of a string program is its string
-/

namespace StrProg

open FirstOrder Language Structure DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}}

namespace Prog

/-- The relativized interpretation of a string program at level `0`, in dimension `D + 1`. -/
noncomputable def interp (P : Prog L 0) (D : ℕ) :
    RelFOInterpretation (L.sum Language.order) Spec.L (Fin (size P)) (D + 1) where
  relFormula := fun {n} R t => match n, R with
    | _, Spec.Rel.lt => ordF D P (t 0) (t 1)
    | _, Spec.Rel.tok tk => if tokOf P (t 0) = tk then ⊤ else ⊥
  domFormula := fun t => guard D P t ⊓ pinF D (depth P t)

section Iso

variable {A : Type} [L.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The elements in increasing order. -/
noncomputable def sorted (A : Type) [LinearOrder A] [Fintype A] : List A :=
  (Finset.univ : Finset A).sort (· ≤ ·)

theorem mem_sorted (a : A) : a ∈ sorted A := by simp [sorted]

theorem sorted_pairwise : (sorted A).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort (Finset.univ : Finset A) (· ≤ ·)
  have h2 := Finset.sort_nodup (Finset.univ : Finset A) (· ≤ ·)
  refine (h1.and (List.nodup_iff_pairwise_ne.mp h2)).imp ?_
  rintro a b ⟨h, h'⟩; exact lt_of_le_of_ne h h'

/-- The least element. -/
noncomputable def m0 (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  (Finset.univ : Finset A).min' Finset.univ_nonempty

theorem m0_le (a : A) : m0 A ≤ a := Finset.min'_le _ _ (Finset.mem_univ a)

theorem nodup_of_pairwise {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    (hi : ∀ x ∈ l, ¬ R x x) : l.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  refine List.Pairwise.imp_of_mem ?_ h
  rintro x y hx - hxy rfl
  exact hi x hx hxy

/-- In a list that is pairwise related by an irreflexive asymmetric relation, the relation
is the order of positions. -/
theorem rel_iff_lt {α : Type} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    (hi : ∀ x ∈ l, ¬ R x x) (ha : ∀ x ∈ l, ∀ y ∈ l, R x y → ¬ R y x) (i j : Fin l.length) :
    R (l.get i) (l.get j) ↔ i < j := by
  rw [List.pairwise_iff_get] at h
  constructor
  · intro hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · subst heq; exact absurd hij (hi _ (List.get_mem _ _))
    · exact absurd (h j i hgt) (ha _ (List.get_mem _ _) _ (List.get_mem _ _) hij)
  · exact h i j

variable (P : Prog L 0) (D : ℕ) (hP : LvlOK D P)

/-- The emitted elements. -/
noncomputable abbrev E : List (ℕ × List A) := elems (sorted A) P Fin.elim0

theorem E_nodup : (E (A := A) P).Nodup :=
  nodup_of_pairwise (pairwise_elems sorted_pairwise P _) (irrefl_elems P _)

/-- The list of own loop variables of an element of the interpreted universe. -/
def ownVars (x : (interp P D).MapRel A) : List A :=
  List.ofFn fun j : Fin (depth P x.1.1) => x.1.2 (cl D j)

theorem length_ownVars (x : (interp P D).MapRel A) : (ownVars P D x).length = depth P x.1.1 := by
  simp [ownVars]

variable {P D}

theorem tuple_eq (x : (interp P D).MapRel A) :
    x.1.2 = pad (D := D) (m0 A) 0 Fin.elim0 (ownVars P D x) := by
  have hdom := x.2
  change (guard D P x.1.1 ⊓ pinF D (depth P x.1.1)).Realize x.1.2 at hdom
  rw [Formula.realize_inf, realize_pinF] at hdom
  funext j
  simp only [pad, Nat.not_lt_zero, dif_neg, not_false_eq_true, Nat.sub_zero]
  by_cases hj : j.val < depth P x.1.1
  · rw [List.getD_eq_getElem _ _ (by simp [ownVars, hj])]
    simp only [ownVars, List.getElem_ofFn]
    have hcl : cl D j.val = j := by
      apply Fin.ext; simp only [cl]; have := j.isLt; omega
    rw [hcl]
  · rw [List.getD_eq_default _ _ (by simp [ownVars]; omega)]
    exact le_antisymm (hdom.2 j (by omega) _) (m0_le _)

theorem mem_E (x : (interp P D).MapRel A) (hP : LvlOK D P) :
    (x.1.1.val, ownVars P D x) ∈ E (A := A) P := by
  have hdom := x.2
  change (guard D P x.1.1 ⊓ pinF D (depth P x.1.1)).Realize x.1.2 at hdom
  rw [Formula.realize_inf] at hdom
  have := hdom.1
  rw [tuple_eq x] at this
  exact (guard_iff mem_sorted (m0 A) P hP Fin.elim0 _ _ (length_ownVars P D x) x.1.1.isLt).mp this

/-- An emitted element as an element of the interpreted universe. -/
noncomputable def ofE (hP : LvlOK D P) (y : {y // y ∈ E (A := A) P}) : (interp P D).MapRel A :=
  ⟨(⟨y.1.1, lt_size_of_mem P _ _ y.2⟩, pad (m0 A) 0 Fin.elim0 y.1.2), by
    change (guard D P _ ⊓ pinF D _).Realize _
    rw [Formula.realize_inf, realize_pinF]
    have hl := length_of_mem_elems P _ _ y.2
    refine ⟨(guard_iff mem_sorted (m0 A) P hP Fin.elim0 _ _ hl (lt_size_of_mem P _ _ y.2)).mpr y.2, ?_⟩
    intro j hj z
    change depth P y.1.1 ≤ j.val at hj
    simp only [pad, Nat.not_lt_zero, dif_neg, not_false_eq_true, Nat.sub_zero]
    rw [List.getD_eq_default _ _ (by omega)]
    exact m0_le z⟩

theorem ownVars_ofE (hP : LvlOK D P) (y : {y // y ∈ E (A := A) P}) :
    ownVars P D (ofE hP y) = y.1.2 := by
  have hl := length_of_mem_elems P _ _ y.2
  apply List.ext_getElem
  · rw [length_ownVars]; exact hl.symm
  · intro i h1 h2
    simp only [ownVars, List.getElem_ofFn, ofE, pad, Nat.not_lt_zero, dif_neg, not_false_eq_true,
      Nat.sub_zero]
    have : (cl D i).val = i := by
      simp [cl]
      have := depth_le P hP y.1.1
      simp only [length_ownVars] at h1
      change i < depth P y.1.1 at h1
      omega
    rw [this, List.getD_eq_getElem _ _ h2]

/-- The interpreted universe is in bijection with the emitted elements. -/
noncomputable def equivE (hP : LvlOK D P) : (interp P D).MapRel A ≃ {y // y ∈ E (A := A) P} where
  toFun x := ⟨_, mem_E x hP⟩
  invFun := ofE hP
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; rfl
    · show pad (m0 A) 0 Fin.elim0 (ownVars P D x) = x.1.2
      exact (tuple_eq x).symm
  right_inv y := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ownVars_ofE hP y

theorem length_E : (E (A := A) P).length = (eval (sorted A) P Fin.elim0).length := by
  rw [eval_eq, List.length_map]

/-- The interpreted universe is in bijection with the positions of the output. -/
noncomputable def equivFin (hP : LvlOK D P) :
    (interp P D).MapRel A ≃ Fin (eval (sorted A) P Fin.elim0).length :=
  (equivE hP).trans (((E_nodup (A := A) P).getEquiv _).symm.trans (finCongr length_E))

theorem get_equivFin (hP : LvlOK D P) (x : (interp P D).MapRel A) :
    (E (A := A) P).get ((finCongr length_E).symm (equivFin hP x)) = (x.1.1.val, ownVars P D x) := by
  simp only [equivFin, Equiv.trans_apply, Equiv.symm_apply_apply]
  have := ((E_nodup (A := A) P).getEquiv _).apply_symm_apply ⟨_, mem_E x hP⟩
  exact congrArg Subtype.val this

theorem lt_equivFin (hP : LvlOK D P) (x y : (interp P D).MapRel A) :
    (ordF D P x.1.1 y.1.1).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔
      equivFin hP x < equivFin hP y := by
  have hv : (fun p : Fin 2 × Fin (D + 1) => (![x, y] p.1).1.2 p.2) =
      pad2 (m0 A) 0 Fin.elim0 (ownVars P D x) (ownVars P D y) := by
    funext ⟨i, j⟩
    fin_cases i
    · simp [pad2, ← tuple_eq x]
    · simp [pad2, ← tuple_eq y]
  rw [hv]
  have := ordF_iff (us := sorted A) (m0 A) P hP Fin.elim0 _ (mem_E x hP) _ (mem_E y hP)
  simp only at this
  rw [this]
  have key := rel_iff_lt (pairwise_elems sorted_pairwise P Fin.elim0) (irrefl_elems P _)
    (asymm_elems P _) ((finCongr length_E).symm (equivFin hP x))
    ((finCongr length_E).symm (equivFin hP y))
  rw [get_equivFin, get_equivFin] at key
  rw [key, Fin.lt_def, Fin.lt_def]
  simp

theorem tok_equivFin (hP : LvlOK D P) (x : (interp P D).MapRel A) :
    (eval (sorted A) P Fin.elim0)[equivFin hP x] = tokOf P x.1.1 := by
  have h := get_equivFin hP x
  have : (eval (sorted A) P Fin.elim0)[equivFin hP x] =
      tokOf P ((E (A := A) P).get ((finCongr length_E).symm (equivFin hP x))).1 := by
    simp only [List.get_eq_getElem, finCongr_symm, finCongr_apply, Fin.val_cast]
    simp only [Fin.getElem_fin]
    have := eval_eq (sorted A) P Fin.elim0
    simp only [this, List.getElem_map]
  rw [this, h]

/-- **The output structure is the string structure of the output.** -/
noncomputable def isoEnc (hP : LvlOK D P) (x : Problem.Instance)
    (hx : eval (sorted A) P Fin.elim0 = Spec.serialize x) :
    (interp P D).MapRel A ≃[Spec.L] Spec.encoding.Univ x :=
  let f : (interp P D).MapRel A ≃ Fin (Spec.serialize x).length :=
    (equivFin hP).trans (finCongr (by rw [hx]))
  { toEquiv := f
    map_fun' := fun {_} g => isEmptyElim g
    map_rel' := fun {n} R xs => by
      match n, R with
      | _, Spec.Rel.lt =>
        rw [Spec.vec2_eta xs]
        erw [Spec.vec2_comp]
        change Spec.Lt (A := Spec.encoding.Univ x) (f (xs 0)) (f (xs 1)) ↔ _
        rw [Spec.lt_iff_enc]
        change _ ↔ (ordF D P (xs 0).1.1 (xs 1).1.1).Realize (fun p => (![xs 0, xs 1] p.1).1.2 p.2)
        rw [lt_equivFin hP, Fin.lt_def, Fin.lt_def]
        simp [f]
      | _, Spec.Rel.tok tk =>
        rw [Spec.vec1_eta xs]
        erw [Spec.vec1_comp]
        change Spec.TokAt (A := Spec.encoding.Univ x) tk (f (xs 0)) ↔ _
        rw [Spec.tokAt_iff_enc]
        change _ ↔ (if tokOf P (xs 0).1.1 = tk then ⊤ else ⊥ :
          (L.sum Language.order).Formula (Fin 1 × Fin (D + 1))).Realize _
        have := tok_equivFin hP (xs 0)
        have h2 : (Spec.serialize x)[f (xs 0)] = (eval (sorted A) P Fin.elim0)[equivFin hP (xs 0)] := by
          simp only [f, Equiv.trans_apply, finCongr_apply, Fin.getElem_fin, Fin.val_cast]
          congr 1; simp [hx]
        rw [h2, this]
        split <;> simp_all }

end Iso

end Prog

end StrProg
