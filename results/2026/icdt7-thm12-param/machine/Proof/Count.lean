import Proof.Columns

/-!
# Counting the weight vectors that hit every clause row

The weight vectors are assignments `(d, x, y, z)` of the columns. They hit every clause row
exactly when `d`, the clauses of `φ` with `¬v_i` read as `y_i`, all `x_i ∨ y_i`, and all
`x_i ∨ z_{i,j}`, `y_i ∨ z_{i,j}` hold. For fixed `x, y` there are `2 ^ (t · |{i | x_i ∧ y_i}|)`
choices of `z`, so modulo `2 ^ t` only the assignments with `y = ¬x` count: these are the
satisfying assignments of `φ`.
-/

namespace Red

open Problem Cslib.Logic.PL Cslib.Complexity

/-- The clauses of `φ`, with `v_i` read as `X i` and `¬v_i` as `Y i`. -/
def Phi (φ : CNF ℕ) (X Y : Fin (nv φ) → Bool) : Prop :=
  ∀ C ∈ φ, ∃ i : Fin (nv φ), (C.contains ((vs φ).getD i 0, true) = true ∧ X i = true) ∨
    (C.contains ((vs φ).getD i 0, false) = true ∧ Y i = true)

/-- The positive formula on the structured columns. -/
def Good (φ : CNF ℕ) (w : Bool × ((Fin (nv φ) → Bool) × ((Fin (nv φ) → Bool) ×
    (Fin (nv φ) × Fin (tw φ) → Bool)))) : Prop :=
  w.1 = true ∧ Phi φ w.2.1 w.2.2.1 ∧ (∀ i, w.2.1 i = true ∨ w.2.2.1 i = true) ∧
    ∀ i j, (w.2.1 i = true ∨ w.2.2.2 (i, j) = true) ∧ (w.2.2.1 i = true ∨ w.2.2.2 (i, j) = true)

/-- Weight vectors as structured assignments of the columns. -/
def split (φ : CNF ℕ) : (Fin (nc φ) → Bool) ≃ Bool × ((Fin (nv φ) → Bool) ×
    ((Fin (nv φ) → Bool) × (Fin (nv φ) × Fin (tw φ) → Bool))) :=
  ((Equiv.arrowCongr (colEquiv φ).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.punitArrowEquiv Bool)
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))))

lemma split_apply (φ : CNF ℕ) (u : Fin (nc φ) → Bool) :
    split φ u = (u (colEquiv φ (Sum.inl ())), (fun i => u (colEquiv φ (Sum.inr (Sum.inl i))),
      (fun i => u (colEquiv φ (Sum.inr (Sum.inr (Sum.inl i)))),
        fun p => u (colEquiv φ (Sum.inr (Sum.inr (Sum.inr p))))))) := rfl

lemma good_iff (φ : CNF ℕ) (u : Fin (nc φ) → Bool) :
    (∀ R ∈ clauseRows φ, (hitRow (List.ofFn u) R).any id = true) ↔ Good φ (split φ u) := by
  rw [split_apply]
  unfold Good clauseRows gadRows gadRowsI gadPair Phi
  simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_flatMap, List.mem_range, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, hit_dRow, hit_clauseRow]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · intro h i; exact (hit_varRow φ u i).1 (h i i.isLt)
    · intro h i hi; exact (hit_varRow φ u ⟨i, hi⟩).2 (h ⟨i, hi⟩)
  · constructor
    · intro h i j
      exact ⟨(hit_gadRow_true φ u i j).1 (h i i.isLt j j.isLt).1,
        (hit_gadRow_false φ u i j).1 (h i i.isLt j j.isLt).2⟩
    · intro h i hi j hj
      exact ⟨(hit_gadRow_true φ u ⟨i, hi⟩ ⟨j, hj⟩).2 (h ⟨i, hi⟩ ⟨j, hj⟩).1,
        (hit_gadRow_false φ u ⟨i, hi⟩ ⟨j, hj⟩).2 (h ⟨i, hi⟩ ⟨j, hj⟩).2⟩

lemma card_Z {n t : ℕ} (X Y : Fin n → Bool) :
    (Finset.univ.filter (fun Z : Fin n × Fin t → Bool => ∀ i j,
      (X i = true ∨ Z (i, j) = true) ∧ (Y i = true ∨ Z (i, j) = true))).card =
      ∏ p : Fin n × Fin t, (if X p.1 = true ∧ Y p.1 = true then 2 else 1) := by
  have : Finset.univ.filter (fun Z : Fin n × Fin t → Bool => ∀ i j,
      (X i = true ∨ Z (i, j) = true) ∧ (Y i = true ∨ Z (i, j) = true)) =
      Fintype.piFinset (fun p : Fin n × Fin t => Finset.univ.filter
        (fun b : Bool => (X p.1 = true ∨ b = true) ∧ (Y p.1 = true ∨ b = true))) := by
    ext Z
    simp [Fintype.mem_piFinset, Prod.forall]
  rw [this, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro p _
  cases X p.1 <;> cases Y p.1 <;> decide

lemma prod_cast_eq {n t : ℕ} (X Y : Fin n → Bool) :
    ((∏ p : Fin n × Fin t, (if X p.1 = true ∧ Y p.1 = true then 2 else 1) : ℕ) : ZMod (2 ^ t)) =
      if ∃ i, X i = true ∧ Y i = true then 0 else 1 := by
  split_ifs with h
  · obtain ⟨i0, hi0⟩ := h
    rw [ZMod.natCast_eq_zero_iff, Fintype.prod_prod_type]
    have hdvd := Finset.dvd_prod_of_mem
      (fun i : Fin n => ∏ j : Fin t, (if X i = true ∧ Y i = true then 2 else 1))
      (Finset.mem_univ i0)
    refine dvd_trans ?_ hdvd
    simp [hi0]
  · push Not at h
    rw [Finset.prod_eq_one]
    · simp
    · intro p _
      have := h p.1
      split_ifs with h' <;> simp_all

open Classical in
lemma card_good_mod (φ : CNF ℕ) :
    ((Finset.univ.filter (Good φ)).card : ZMod (2 ^ tw φ)) =
      ((Finset.univ.filter (fun X : Fin (nv φ) → Bool => Phi φ X (fun i => !X i))).card :
        ZMod (2 ^ tw φ)) := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Good, Bool.false_eq_true, false_and, ite_false, Finset.sum_const_zero, add_zero,
    true_and]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro X _
  rw [Fintype.sum_prod_type]
  have hY : ∀ Y : Fin (nv φ) → Bool,
      (∑ Z : Fin (nv φ) × Fin (tw φ) → Bool,
        (if Phi φ X Y ∧ (∀ i, X i = true ∨ Y i = true) ∧
          ∀ i j, (X i = true ∨ Z (i, j) = true) ∧ (Y i = true ∨ Z (i, j) = true)
          then (1 : ZMod (2 ^ tw φ)) else 0)) =
      if Y = (fun i => !X i) ∧ Phi φ X (fun i => !X i) then 1 else 0 := by
    intro Y
    by_cases hA : Phi φ X Y ∧ (∀ i, X i = true ∨ Y i = true)
    · have : (∑ Z : Fin (nv φ) × Fin (tw φ) → Bool,
          (if Phi φ X Y ∧ (∀ i, X i = true ∨ Y i = true) ∧
            ∀ i j, (X i = true ∨ Z (i, j) = true) ∧ (Y i = true ∨ Z (i, j) = true)
            then (1 : ZMod (2 ^ tw φ)) else 0)) =
          ((Finset.univ.filter (fun Z : Fin (nv φ) × Fin (tw φ) → Bool => ∀ i j,
            (X i = true ∨ Z (i, j) = true) ∧ (Y i = true ∨ Z (i, j) = true))).card : ℕ) := by
        rw [Finset.card_filter]
        push_cast
        apply Finset.sum_congr rfl
        intro Z _
        simp only [hA, true_and, implies_true]
      rw [this, card_Z, prod_cast_eq]
      by_cases hY : Y = fun i => !X i
      · subst hY
        have : ¬ ∃ i, X i = true ∧ (!X i) = true := by
          rintro ⟨i, h1, h2⟩; simp [h1] at h2
        simp [hA.1]
      · have : ∃ i, X i = true ∧ Y i = true := by
          by_contra hc
          push Not at hc
          apply hY
          funext i
          have := hA.2 i
          have := hc i
          cases hX : X i <;> cases hYi : Y i <;> simp_all
        simp [this, hY]
    · have h1 : ∀ Z : Fin (nv φ) × Fin (tw φ) → Bool,
          ¬ (Phi φ X Y ∧ (∀ i, X i = true ∨ Y i = true) ∧
            ∀ i j, (X i = true ∨ Z (i, j) = true) ∧ (Y i = true ∨ Z (i, j) = true)) :=
        fun Z h => hA ⟨h.1, h.2.1⟩
      have h2 : ¬ (Y = (fun i => !X i) ∧ Phi φ X (fun i => !X i)) := by
        rintro ⟨rfl, hP⟩
        exact hA ⟨hP, fun i => by cases h : X i <;> simp [h]⟩
      simp [h1, h2]
  rw [Finset.sum_congr rfl (fun Y _ => hY Y)]
  simp only [ite_and]
  rw [Finset.sum_ite_eq']
  simp

lemma getD_mem_vars (φ : CNF ℕ) (i : Fin (nv φ)) : (vs φ).getD i 0 ∈ φ.vars := by
  rw [← CNF.mem_distinctVars, List.getD_eq_getElem _ _ i.isLt]
  exact List.getElem_mem _

lemma exists_idx_of_mem_vars (φ : CNF ℕ) {v : ℕ} (hv : v ∈ φ.vars) :
    ∃ i : Fin (nv φ), (vs φ).getD i 0 = v := by
  rw [← CNF.mem_distinctVars, List.mem_iff_getElem] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  exact ⟨⟨i, hi⟩, List.getD_eq_getElem _ _ hi⟩

lemma idxOf_getD (φ : CNF ℕ) (i : Fin (nv φ)) : (vs φ).idxOf ((vs φ).getD i 0) = i := by
  rw [List.getD_eq_getElem _ _ i.isLt]
  exact List.Nodup.idxOf_getElem (CNF.nodup_distinctVars φ) _ _

open Classical in
lemma modelCount_eq (φ : CNF ℕ) :
    φ.modelCount = (Finset.univ.filter (fun X : Fin (nv φ) → Bool =>
      Phi φ X (fun i => !X i))).card := by
  apply CNF.modelCount_eq_card_filter (fun σ (i : Fin (nv φ)) => σ ((vs φ).getD i 0))
  · intro σ τ _ _
    constructor
    · intro h v hv
      obtain ⟨i, rfl⟩ := exists_idx_of_mem_vars φ hv
      exact congrFun h i
    · intro h
      funext i
      exact h _ (getD_mem_vars φ i)
  · intro X
    constructor
    · intro hX
      refine ⟨fun v => if h : (vs φ).idxOf v < nv φ then X ⟨_, h⟩ else false, ?_, ?_⟩
      · rw [CNF.eval_eq_true_iff]
        intro C hC
        rw [Clause.eval_eq_true_iff]
        obtain ⟨i, hi⟩ := hX C hC
        have hσ : (fun v => if h : (vs φ).idxOf v < nv φ then X ⟨_, h⟩ else false)
            ((vs φ).getD i 0) = X i := by
          simp only [idxOf_getD, i.isLt, dite_true]
        dsimp only at hσ
        rcases hi with ⟨hm, hx⟩ | ⟨hm, hx⟩
        · exact ⟨_, List.contains_iff_mem.1 hm, by dsimp only; rw [hσ, hx]⟩
        · refine ⟨_, List.contains_iff_mem.1 hm, ?_⟩
          dsimp only; rw [hσ]; simpa using hx
      · funext i
        simp only [idxOf_getD, i.isLt, dite_true]
    · rintro ⟨σ, hσ, rfl⟩ C hC
      rw [CNF.eval_eq_true_iff] at hσ
      obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff σ C).1 (hσ C hC)
      have hv : l.1 ∈ φ.vars := CNF.mem_vars.2 ⟨C, hC, l.2, hl⟩
      obtain ⟨i, hi⟩ := exists_idx_of_mem_vars φ hv
      refine ⟨i, ?_⟩
      rcases l with ⟨v, b⟩
      dsimp only at hi hlv
      subst hi
      cases b
      · right
        exact ⟨List.contains_iff_mem.2 hl, by dsimp only; rw [hlv]; rfl⟩
      · left
        exact ⟨List.contains_iff_mem.2 hl, hlv⟩

open Classical in
/-- **The number of weight vectors hitting every clause row** is, modulo `2 ^ (n + 1)`, the number
of satisfying assignments of `φ`. -/
lemma card_hit_mod (φ : CNF ℕ) (N : ℕ) (h : N = nc φ) :
    (Finset.univ.filter (fun u : Fin N → Bool =>
      ∀ R ∈ clauseRows φ, (hitRow (List.ofFn u) R).any id = true)).card % 2 ^ tw φ =
      φ.modelCount := by
  subst h
  have hcard : (Finset.univ.filter (fun u : Fin (nc φ) → Bool =>
      ∀ R ∈ clauseRows φ, (hitRow (List.ofFn u) R).any id = true)).card =
      (Finset.univ.filter (Good φ)).card :=
    Finset.card_equiv (split φ) (fun u => by simp only [Finset.mem_filter, Finset.mem_univ,
      true_and, good_iff])
  have hz := card_good_mod φ
  rw [← modelCount_eq, ← hcard, ZMod.natCast_eq_natCast_iff'] at hz
  rw [hz]
  apply Nat.mod_eq_of_lt
  have h1 := CNF.modelCount_le_two_pow_numVars φ
  have h2 : φ.numVars = nv φ := by rw [nv, vs, CNF.length_distinctVars]
  rw [h2] at h1
  calc φ.modelCount ≤ 2 ^ nv φ := h1
    _ < 2 ^ tw φ := Nat.pow_lt_pow_right (by norm_num) (by simp [tw])

end Red
