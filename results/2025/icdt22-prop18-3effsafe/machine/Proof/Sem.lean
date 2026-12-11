import Proof.Defs

namespace RAProof

open Problem Cslib.Logic.FO RawFormula

section Sem

variable (lam : ℕ → Set (List ℕ)) (D : ℕ → Set (List ℕ))

theorem mem_pow (hD0 : ∀ u ∈ D 0, u.length = 1) : ∀ (k : ℕ) (t : List ℕ),
    t ∈ (pow k).sem lam D ↔ t.length = k ∧ ∀ a ∈ t, [a] ∈ D 0
  | 0, t => by
    simp only [pow, Expr.sem, Set.mem_singleton_iff, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | k + 1, t => by
    simp only [pow, Expr.sem, Set.mem_ofPred_eq, mem_pow hD0 k]
    constructor
    · rintro ⟨t1, h1, t2, ⟨hl, ha⟩, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a, t1 = [a] := by
        have := hD0 _ h1
        match t1, this with
        | [a], _ => exact ⟨a, rfl⟩
      refine ⟨by simp [hl], ?_⟩
      intro b hb
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact h1
      · exact ha b hb
    · rintro ⟨hl, ha⟩
      match t, hl, ha with
      | a :: t', hl, ha =>
        exact ⟨[a], ha a (by simp), t',
          ⟨by simpa using hl, fun b hb => ha b (by simp [hb])⟩, rfl⟩

theorem mem_selAll (ps : List (ℕ × ℕ)) (e : Expr) (t : List ℕ) :
    t ∈ (selAll ps e).sem lam D ↔ t ∈ e.sem lam D ∧ ∀ p ∈ ps, at' t p.1 = at' t p.2 := by
  induction ps with
  | nil => simp [selAll]
  | cons p ps ih =>
    simp only [selAll, List.foldr_cons] at ih ⊢
    simp only [Expr.sem, Set.mem_ofPred_eq, ih, List.mem_cons, forall_eq_or_imp]
    tauto

end Sem

theorem at'_succ (t : List ℕ) (i : ℕ) : at' t (i + 1) = t.getD i 0 := rfl

theorem at'_append_left {w u : List ℕ} {i : ℕ} (h : i < w.length) :
    at' (w ++ u) (i + 1) = at' w (i + 1) := by
  simp [at'_succ, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem at'_append_right (w u : List ℕ) (i : ℕ) :
    at' (w ++ u) (w.length + i + 1) = at' u (i + 1) := by
  simp [at'_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem proj_id {w : List ℕ} {N : ℕ} (hw : w.length = N) (u : List ℕ) :
    (idProj N).map (at' (w ++ u)) = w := by
  subst hw
  apply List.ext_getElem
  · simp [idProj]
  · intro i h1 h2
    simp only [idProj, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [at'_append_left h2, at'_succ, List.getD_eq_getElem _ _ h2]

theorem at'_vec {M : Type*} (e : M → ℕ) {N : ℕ} (v : ℕ → M) {i : ℕ} (h : i < N) :
    at' (vec e N v) (i + 1) = e (v i) := by
  simp [at'_succ, vec, List.getD_eq_getElem?_getD, h]

theorem length_vec {M : Type*} (e : M → ℕ) (N : ℕ) (v : ℕ → M) : (vec e N v).length = N := by
  simp [vec]

theorem vec_ext {M : Type*} (e : M → ℕ) (N : ℕ) (v : ℕ → M) (t : List ℕ) (ht : t.length = N)
    (h : ∀ i < N, at' t (i + 1) = e (v i)) : t = vec e N v := by
  apply List.ext_getElem
  · simp [vec, ht]
  · intro i h1 h2
    have := h i (by omega)
    rw [at'_succ, List.getD_eq_getElem _ _ h1] at this
    simp [vec, this]

section Main

variable (lam : ℕ → Set (List ℕ)) (D : ℕ → Set (List ℕ))

theorem tr_sub_pow (N : ℕ) (φ : RawFormula) (hD0 : ∀ u ∈ D 0, u.length = 1) (t : List ℕ)
    (h : t ∈ (tr N φ).sem lam D) : t ∈ (pow N).sem lam D := by
  cases φ with
  | falsum => exact h.1
  | equal x y => exact h.1
  | imp φ ψ => exact h.1
  | all x φ => exact h.1
  | rel r args =>
    obtain ⟨u', hu', rfl⟩ := h
    rw [mem_selAll] at hu'
    obtain ⟨⟨w, hw, u, _, rfl⟩, _⟩ := hu'
    rwa [proj_id ((mem_pow lam D hD0 N w).1 hw).1]

variable {M : Type*} (e : M → ℕ)

theorem vec_mem_pow (hD0 : ∀ u ∈ D 0, u.length = 1) (hU : ∀ a, [a] ∈ D 0 ↔ ∃ m, e m = a)
    (N : ℕ) (v : ℕ → M) : vec e N v ∈ (pow N).sem lam D := by
  rw [mem_pow lam D hD0]
  refine ⟨length_vec e N v, fun a ha => ?_⟩
  simp only [vec, List.mem_map, List.mem_range] at ha
  obtain ⟨i, _, rfl⟩ := ha
  exact (hU _).2 ⟨_, rfl⟩

theorem exists_vec (hD0 : ∀ u ∈ D 0, u.length = 1) (hU : ∀ a, [a] ∈ D 0 ↔ ∃ m, e m = a)
    (N : ℕ) (v0 : ℕ → M) (t : List ℕ) (ht : t ∈ (pow N).sem lam D) :
    ∃ v : ℕ → M, t = vec e N v := by
  rw [mem_pow lam D hD0] at ht
  have : ∀ i, ∃ m, i < N → e m = at' t (i + 1) := by
    intro i
    by_cases hi : i < N
    · have hmem : t.getD i 0 ∈ t := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      obtain ⟨m, hm⟩ := (hU _).1 (ht.2 _ hmem)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨v0 i, fun h => absurd h hi⟩
  choose f hf using this
  exact ⟨f, vec_ext e N f t ht.1 fun i hi => (hf i hi).symm⟩

theorem tr_sem (he : Function.Injective e) (I : ℕ → List M → Prop)
    (hD0 : ∀ u ∈ D 0, u.length = 1) (hU : ∀ a, [a] ∈ D 0 ↔ ∃ m, e m = a) (N : ℕ) :
    ∀ φ : RawFormula, φ.varBound ≤ N →
      (∀ p ∈ φ.atoms, (∀ u ∈ D (relIdx p.1 p.2), u.length = p.2) ∧
        ∀ as : List M, as.length = p.2 → (I p.1 as ↔ as.map e ∈ D (relIdx p.1 p.2))) →
      ∀ v : ℕ → M, (vec e N v ∈ (tr N φ).sem lam D ↔ φ.Realize I v)
  | falsum, _, _, v => by simp [tr, Expr.sem]
  | equal x y, hb, _, v => by
    simp only [varBound] at hb
    simp only [tr, Expr.sem, Set.mem_ofPred_eq, realize_equal]
    rw [at'_vec e v (by omega), at'_vec e v (by omega), he.eq_iff]
    simp [vec_mem_pow lam D e hD0 hU]
  | imp φ ψ, hb, ha, v => by
    simp only [varBound, max_le_iff] at hb
    simp only [atoms, List.mem_append] at ha
    have ih1 := tr_sem he I hD0 hU N φ hb.1 (fun p hp => ha p (Or.inl hp)) v
    have ih2 := tr_sem he I hD0 hU N ψ hb.2 (fun p hp => ha p (Or.inr hp)) v
    simp only [tr, Expr.sem, Set.mem_sdiff, realize_imp, ih1, ih2,
      vec_mem_pow lam D e hD0 hU, true_and]
    tauto
  | all x φ, hb, ha, v => by
    simp only [varBound, max_le_iff] at hb
    simp only [atoms] at ha
    have ih : ∀ w, vec e N w ∈ (tr N φ).sem lam D ↔ φ.Realize I w :=
      tr_sem he I hD0 hU N φ hb.2 ha
    simp only [tr, Expr.sem, Set.mem_sdiff, vec_mem_pow lam D e hD0 hU, true_and,
      realize_all, exProj, Set.mem_ofPred_eq, mem_selAll]
    rw [← not_iff_not, not_not, not_forall]
    constructor
    · rintro ⟨_, ⟨⟨w, hw, u, ⟨hu, hnu⟩, rfl⟩, hsel⟩, hvec⟩
      have hwl := ((mem_pow lam D hD0 N w).1 hw).1
      rw [proj_id hwl] at hvec
      subst hvec
      obtain ⟨v', rfl⟩ := exists_vec lam D e hD0 hU N v u hu
      refine ⟨v' x, fun hr => hnu ?_⟩
      rw [← ih] at hr
      convert hr using 1
      apply vec_ext e N _ _ (length_vec _ _ _)
      intro i hi
      rw [at'_vec e _ hi]
      by_cases hix : i = x
      · subst hix; simp
      · rw [Function.update_of_ne hix]
        have := hsel (i + 1, N + i + 1) (by
          simp only [exPairs, List.mem_map, List.mem_range]
          exact ⟨i, hi, by simp [hix]⟩)
        simp only at this
        rw [at'_append_left (by rw [length_vec]; omega), at'_vec e v hi] at this
        rw [this, show N + i + 1 = (vec e N v).length + i + 1 by rw [length_vec],
          at'_append_right, at'_vec e _ hi]
    · rintro ⟨m, hm⟩
      rw [← ih] at hm
      refine ⟨_, ⟨⟨vec e N v, vec_mem_pow lam D e hD0 hU N v, vec e N (Function.update v x m),
        ⟨vec_mem_pow lam D e hD0 hU N _, hm⟩, rfl⟩, ?_⟩, (proj_id (length_vec e N v) _).symm⟩
      intro p hp
      simp only [exPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      by_cases hix : i = x
      · simp [hix]
      · simp only [hix, ite_false]
        rw [at'_append_left (by rw [length_vec]; omega),
          show N + i + 1 = (vec e N v).length + i + 1 by rw [length_vec],
          at'_append_right, at'_vec e _ hi, at'_vec e _ hi, Function.update_of_ne hix]
  | rel r args, hb, ha, v => by
    simp only [atoms, List.mem_singleton, forall_eq] at ha
    obtain ⟨hlen, hI⟩ := ha
    have hargs : ∀ a ∈ args, a < N := fun a h => lt_of_lt_of_le (lt_varBound_of_mem h) hb
    simp only [tr, trRel, Expr.sem, Set.mem_ofPred_eq, mem_selAll, realize_rel]
    rw [hI _ (by simp)]
    constructor
    · rintro ⟨_, ⟨⟨w, hw, u, hu, rfl⟩, hsel⟩, hvec⟩
      have hwl := ((mem_pow lam D hD0 N w).1 hw).1
      rw [proj_id hwl] at hvec
      subst hvec
      convert hu using 1
      have hul := hlen u hu
      apply List.ext_getElem
      · simp [hul]
      · intro j h1 h2
        have := hsel (N + 1 + j, args.getD j 0 + 1) (by
          simp only [relPairs, List.mem_map, List.mem_range]
          exact ⟨j, by simpa using h1, rfl⟩)
        simp only at this
        have hj : j < args.length := by simpa using h1
        have hlt := hargs (args.getD j 0) (by
          rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
        rw [at'_append_left (by rw [length_vec]; omega), at'_vec e v hlt,
          show N + 1 + j = (vec e N v).length + j + 1 by rw [length_vec]; omega,
          at'_append_right, at'_succ, List.getD_eq_getElem _ _ h2] at this
        rw [this, List.getD_eq_getElem _ _ hj]
        simp
    · intro hu
      refine ⟨_, ⟨⟨vec e N v, vec_mem_pow lam D e hD0 hU N v, _, hu, rfl⟩, ?_⟩,
        (proj_id (length_vec e N v) _).symm⟩
      intro p hp
      simp only [relPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      have hlt := hargs (args.getD j 0) (by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
      simp only
      rw [at'_append_left (by rw [length_vec]; omega), at'_vec e v hlt,
        show N + 1 + j = (vec e N v).length + j + 1 by rw [length_vec]; omega,
        at'_append_right, at'_succ]
      simp [List.getD_eq_getElem?_getD, hj]

end Main

end RAProof
