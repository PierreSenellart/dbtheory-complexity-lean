import Proof.Backward

/-!
# The reduction from 3-dimensional matching: from a matching to a repair

Every cell of an element moves to the triple point of the matching covering it; in each
gadget, the lone cell of `gp a` moves to `gq a`.
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.tripleSys.Structure A] [LinearOrder A]

/-- The class index of the cell tag of an element. -/
def cidx : RT → Option (Fin 3)
  | .cx => some 0
  | .cy => some 1
  | .cz => some 2
  | _ => none

@[simp] theorem cidx_cT (i : Fin 3) : cidx (cT i) = some i := by fin_cases i <;> rfl

open Classical in
/-- The repair built from a matching `M`. -/
noncomputable def Erep (M : A → A → A → Prop) (p : interp.Map A) : interp.Map A :=
  match cidx p.1 with
  | some i =>
    if h : ∃ y : Fin 3 → A, M (y 0) (y 1) (y 2) ∧ y i = p.2 0 then mk .tr h.choose else p
  | none => if p.1 = .c1 ∨ p.1 = .c2 ∨ p.1 = .c3 then mk .gq p.2 else p

variable {M : A → A → A → Prop} (hM : IsMatchingOn TSXEl TSYEl TSZEl TSTrip M)
include hM

omit [LinearOrder A] in
theorem uniq {y y' : Fin 3 → A} (i : Fin 3) (h : M (y 0) (y 1) (y 2))
    (h' : M (y' 0) (y' 1) (y' 2)) (hi : y i = y' i) : y = y' := by
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := hM
  fin_cases i
  · change y 0 = y' 0 at hi
    rw [← hi] at h'
    obtain ⟨e1, e2⟩ := h5 _ _ _ _ _ h h'
    exact tuple_ext hi e1 e2
  · change y 1 = y' 1 at hi
    rw [← hi] at h'
    obtain ⟨e0, e2⟩ := h6 _ _ _ _ _ h h'
    exact tuple_ext e0 hi e2
  · change y 2 = y' 2 at hi
    rw [← hi] at h'
    obtain ⟨e0, e1⟩ := h7 _ _ _ _ _ h h'
    exact tuple_ext e0 e1 hi

omit [LinearOrder A] in
theorem cover {i : Fin 3} {a : A} (hk : K i a) : ∃ y : Fin 3 → A, M (y 0) (y 1) (y 2) ∧ y i = a := by
  obtain ⟨-, h2, h3, h4, -⟩ := hM
  fin_cases i
  · obtain ⟨b, c, h⟩ := h2 a hk
    exact ⟨![a, b, c], h, rfl⟩
  · obtain ⟨b, c, h⟩ := h3 a hk
    exact ⟨![b, a, c], h, rfl⟩
  · obtain ⟨b, c, h⟩ := h4 a hk
    exact ⟨![b, c, a], h, rfl⟩

theorem pt_of_M {y : Fin 3 → A} (h : M (y 0) (y 1) (y 2)) : Pt (mk .tr y) := by
  obtain ⟨h1, -⟩ := hM
  obtain ⟨htr, hx, hy, hz⟩ := h1 _ _ _ h
  rw [pt_tr_iff]
  refine ⟨htr, fun i => ?_⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

omit [LinearOrder A] in
theorem Erep_C (i : Fin 3) (a : A) (y : Fin 3 → A) :
    Erep M (C i a) = mk .tr y ↔ M (y 0) (y 1) (y 2) ∧ y i = a := by
  classical
  have key : Erep M (C i a) =
      if h : ∃ y : Fin 3 → A, M (y 0) (y 1) (y 2) ∧ y i = a then mk .tr h.choose else C i a := by
    fin_cases i <;> rfl
  rw [key]
  by_cases h : ∃ y : Fin 3 → A, M (y 0) (y 1) (y 2) ∧ y i = a
  · rw [dif_pos h]
    have hs := h.choose_spec
    rw [mk_eq_mk]
    constructor
    · rintro ⟨-, he⟩
      rw [← he]
      exact hs
    · rintro ⟨hy, hya⟩
      exact ⟨rfl, uniq hM i hs.1 hy (hs.2.trans hya.symm)⟩
  · rw [dif_neg h, C, mk_eq_mk]
    constructor
    · rintro ⟨he, -⟩
      exact absurd he (by fin_cases i <;> decide)
    · rintro ⟨hy, hya⟩
      exact absurd ⟨y, hy, hya⟩ h

omit [LinearOrder A] in
theorem Erep_C_exists {i : Fin 3} {a : A} (hk : K i a) :
    ∃ y, Erep M (C i a) = mk .tr y ∧ M (y 0) (y 1) (y 2) ∧ y i = a := by
  obtain ⟨y, hy, hya⟩ := cover hM hk
  exact ⟨y, (Erep_C hM i a y).mpr ⟨hy, hya⟩, hy, hya⟩

omit hM [Language.tripleSys.Structure A] [LinearOrder A] in
theorem Erep_g (x : Fin 3 → A) :
    Erep M (mk .c1 x) = mk .gq x ∧ Erep M (mk .c2 x) = mk .gq x ∧
      Erep M (mk .c3 x) = mk .gq x := by
  simp [Erep, cidx]

/-- Each cell moves to a triple point or to a `gq` point. -/
theorem Erep_tag {c : interp.Map A} (hc : Cell c) :
    (∃ y, Erep M c = mk .tr y ∧ M (y 0) (y 1) (y 2)) ∨ ∃ a, Erep M c = mk .gq (cst a) := by
  rcases cell_cases hc with ⟨i, a, hk, rfl⟩ | ⟨a, h | h | h⟩
  · obtain ⟨y, hy, hM', -⟩ := Erep_C_exists hM hk
    exact Or.inl ⟨y, hy, hM'⟩
  all_goals subst h; exact Or.inr ⟨a, by simp [Erep_g]⟩

variable [Finite A] [Nonempty A]

theorem holds_of_matching : Holds (interp.Map A) := by
  obtain ⟨m, hm⟩ := Finite.exists_min (id : A → A)
  have hm' : ∀ a, m ≤ a := hm
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hpt_g : ∀ (t : RT) (a : A), (t = .gp ∨ t = .gq) → Pt (mk t (cst a)) := by
    intro t a ht
    rw [pt_iff, ptL_iff]
    exact Or.inr (Or.inr ⟨ht, rfl⟩)
  refine ⟨inferInstance, fun x y _ _ => (metric hm' x y x).1,
    fun x y _ _ => (metric hm' x y x).2.1, fun x y _ _ => (metric hm' x y x).2.2.1,
    fun x y z _ _ _ => (metric hm' x y z).2.2.2, by rw [tauA_eq hm']; norm_num, ?_,
    Erep M, ?_, ?_, ?_⟩
  · -- the database is inconsistent: `gp a₀` holds a single cell
    intro hall
    have h := hall (mk .gp (cst a₀)) (hpt_g _ _ (Or.inl rfl))
    have hset : {c : interp.Map A | Cell c ∧ Val c (mk .gp (cst a₀))} = {mk .c1 (cst a₀)} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hc, hv⟩
        have hd := val_eq_vp hc (hpt_g _ _ (Or.inl rfl)) hv
        rcases cell_cases hc with ⟨i, a, -, rfl⟩ | ⟨a, rfl | rfl | rfl⟩
        · simp [vp, C] at hd
        · simp only [vp, mk_fst, mk_snd, vt, mk_eq_mk, true_and] at hd
          rw [hd]
        · simp [vp, vt] at hd
        · simp [vp, vt] at hd
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rw [cell_iff, cellL_iff]; simp
        · rw [val_iff]; rfl
    rw [hset, Set.ncard_singleton, gammaA_eq] at h
    simp at h
  · intro c hc
    rcases Erep_tag hM hc with ⟨y, hy, hMy⟩ | ⟨a, ha⟩
    · rw [hy]; exact pt_of_M hM hMy
    · rw [ha]; exact hpt_g _ _ (Or.inr rfl)
  · intro v hv
    rw [gammaA_eq]
    obtain ⟨t, y, rfl⟩ := mk_cases v
    have hv' := hv
    rw [pt_iff, ptL_iff] at hv'
    -- points that receive no cell
    have hempty : (t ≠ .tr ∧ t ≠ .gq) → {c | Cell c ∧ Erep M c = mk t y}.ncard ∈ ({0, 3} : Set ℕ) := by
      rintro ⟨h1, h2⟩
      left
      rw [show {c | Cell c ∧ Erep M c = mk t y} = (∅ : Set (interp.Map A)) by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hc he
        rcases Erep_tag hM hc with ⟨y', hy, -⟩ | ⟨a, ha⟩
        · rw [hy, mk_eq_mk] at he; exact h1 he.1.symm
        · rw [ha, mk_eq_mk] at he; exact h2 he.1.symm, Set.ncard_empty]
    rcases hv' with ⟨i, rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl | rfl, hy⟩
    · exact hempty ⟨eT_ne_tr i, eT_ne_gq i⟩
    · by_cases hMy : M (y 0) (y 1) (y 2)
      · right
        have hset : {c | Cell c ∧ Erep M c = mk .tr y} = Set.range fun i => C i (y i) := by
          ext c
          simp only [Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨hc, he⟩
            rcases cell_cases hc with ⟨i, a, -, rfl⟩ | ⟨a, rfl | rfl | rfl⟩
            · rw [Erep_C hM] at he
              exact ⟨i, by rw [he.2]⟩
            all_goals simp [Erep_g] at he
          · rintro ⟨i, rfl⟩
            have hk : K i (y i) := by
              rw [pt_tr_iff] at hv; exact hv.2 i
            exact ⟨cell_C hk, (Erep_C hM i _ y).mpr ⟨hMy, rfl⟩⟩
        rw [hset, Set.ncard_range_of_injective (fun i j h => (C_eq_C.mp h).1)]
        simp
      · left
        rw [show {c | Cell c ∧ Erep M c = mk .tr y} = (∅ : Set (interp.Map A)) by
          ext c
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hc he
          rcases Erep_tag hM hc with ⟨y', hy', hMy'⟩ | ⟨a, ha⟩
          · rw [hy', mk_eq_mk] at he
            obtain ⟨-, rfl⟩ := he
            exact hMy hMy'
          · rw [ha, mk_eq_mk] at he; exact absurd he.1 (by decide), Set.ncard_empty]
    · exact hempty ⟨by decide, by decide⟩
    · right
      have hset : {c | Cell c ∧ Erep M c = mk .gq y} =
          {mk .c1 (cst (y 0)), mk .c2 (cst (y 0)), mk .c3 (cst (y 0))} := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hc, he⟩
          rcases cell_cases hc with ⟨i, a, hk, rfl⟩ | ⟨a, rfl | rfl | rfl⟩
          · obtain ⟨y', hy', -⟩ := Erep_C_exists hM hk
            rw [hy', mk_eq_mk] at he
            exact absurd he.1 (by decide)
          all_goals
            simp only [Erep_g, mk_eq_mk, true_and] at he
            subst he
            simp
        · have hc : ∀ t, (t = .c1 ∨ t = .c2 ∨ t = .c3) → Cell (mk t (cst (y 0))) := by
            intro t ht
            rw [cell_iff, cellL_iff]
            exact Or.inr ⟨ht, rfl⟩
          rintro (rfl | rfl | rfl)
          · exact ⟨hc _ (Or.inl rfl), by rw [(Erep_g _).1, ← hy]⟩
          · exact ⟨hc _ (Or.inr (Or.inl rfl)), by rw [(Erep_g _).2.1, ← hy]⟩
          · exact ⟨hc _ (Or.inr (Or.inr rfl)), by rw [(Erep_g _).2.2, ← hy]⟩
      rw [hset, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
      rfl
  · intro c d hc hd hv
    rw [val_eq_vp hc hd hv, tauA_eq hm', dist_le_one hm']
    rcases cell_cases hc with ⟨i, a, hk, rfl⟩ | ⟨a, rfl | rfl | rfl⟩
    · obtain ⟨y, hy, -, hya⟩ := Erep_C_exists hM hk
      right
      rw [hy, vp_C]
      simp only [Pe, mk_fst, mk_snd, adjL_eT_iff, cst_apply, true_and]
      exact hya.symm
    · right
      rw [(Erep_g _).1]
      simp [vp, vt, adjL_gp_iff]
    · left
      rw [(Erep_g _).2.1]
      rfl
    · left
      rw [(Erep_g _).2.2]
      rfl

end Proof
