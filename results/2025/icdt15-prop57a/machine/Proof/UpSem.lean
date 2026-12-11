import Proof.UpPlumb
import CslibFrontier.Computability.Complexity.Problems.Graph

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace Up

/-! ### Generic lemmas -/

theorem mem_adom {I : DBInstance} {v : ℕ} : v ∈ adom I ↔ ∃ f ∈ I, v ∈ f.2 := by
  simp [adom]

theorem mem_mapInst {h : ℕ → ℕ} {I : DBInstance} {f : Fact} :
    f ∈ mapInst h I ↔ ∃ g ∈ I, (g.1, g.2.map h) = f := by
  simp [mapInst]

theorem map_eq_self_iff {h : ℕ → ℕ} {l : List ℕ} : l.map h = l ↔ ∀ x ∈ l, h x = x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem map_congr_mem {h h' : ℕ → ℕ} {l : List ℕ} (H : ∀ x ∈ l, h x = h' x) : l.map h = l.map h' :=
  List.map_congr_left H

theorem map_injOn {ρ : ℕ → ℕ} {S : Set ℕ} (hρ : Set.InjOn ρ S) :
    ∀ {l₁ l₂ : List ℕ}, (∀ x ∈ l₁, x ∈ S) → (∀ x ∈ l₂, x ∈ S) → l₁.map ρ = l₂.map ρ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hρ (h₁ a (by simp)) (h₂ b (by simp)) h.1,
      map_injOn hρ (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) h.2]

/-- An injective map on a finite set extends to a permutation of `ℕ`. -/
theorem exists_perm_extend (S : Finset ℕ) (φ : ℕ → ℕ) (h : Set.InjOn φ S) :
    ∃ σ : Equiv.Perm ℕ, ∀ x ∈ S, σ x = φ x := by
  classical
  let e : {x // x ∈ S} ≃ {x // x ∈ S.image φ} :=
    Equiv.ofBijective (fun x => ⟨φ x, Finset.mem_image_of_mem φ x.2⟩)
      ⟨fun x y hxy => Subtype.ext (h x.2 y.2 (congrArg Subtype.val hxy)), fun ⟨y, hy⟩ => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨⟨x, hx⟩, rfl⟩⟩
  refine ⟨e.extendSubtype, fun x hx => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  rfl

/-- The symmetric difference of two duplicate-free lists of facts. -/
theorem card_symmDiff_lists {L M : List Fact} (hL : L.Nodup) (hM : M.Nodup) :
    (symmDiff L.toFinset M.toFinset).card =
      (L.filter (fun f => decide (f ∉ M))).length + (M.filter (fun f => decide (f ∉ L))).length := by
  have h1 : L.toFinset \ M.toFinset = (L.filter (fun f => decide (f ∉ M))).toFinset := by
    ext f; simp
  have h2 : M.toFinset \ L.toFinset = (M.filter (fun f => decide (f ∉ L))).toFinset := by
    ext f; simp
  rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, h1, h2,
    List.toFinset_card_of_nodup (hL.filter _), List.toFinset_card_of_nodup (hM.filter _)]

/-! ### Decoding -/

theorem length_decodeL (n : ℕ) (T : List ℕ) (w : List Bool) : (decodeL n T w).length = n := by
  simp [decodeL]

theorem app_of_mem {V gl : List ℕ} {x : ℕ} (hx : x ∈ V) : app V gl x = gl.getD (V.idxOf x) 0 := by
  simp [app, hx]

theorem app_of_not_mem {V gl : List ℕ} {x : ℕ} (hx : x ∉ V) : app V gl x = x := by
  simp [app, hx]

theorem getD_append_of_lt {l l' : List Bool} {i : ℕ} (h : i < l.length) :
    (l ++ l').getD i false = l.getD i false := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h,
    List.getElem_append_left h]

theorem decodeL_append {n : ℕ} {T : List ℕ} {w : List Bool} (hw : T.length * n ≤ w.length)
    (rest : List Bool) : decodeL n T (w ++ rest) = decodeL n T w := by
  unfold decodeL
  apply List.map_congr_left
  intro a ha
  rw [List.mem_range] at ha
  congr 1
  apply List.countP_congr
  intro c hc
  rw [List.mem_range] at hc
  rw [getD_append_of_lt]
  calc T.length * a + c < T.length * (a + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ T.length * n := Nat.mul_le_mul_left _ ha
    _ ≤ w.length := hw

theorem getD_idxOf {T : List ℕ} {y : ℕ} (hy : y ∈ T) : T.getD (T.idxOf y) 0 = y := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hy), List.getElem_idxOf]

/-- Every map from `V` into `T` is described by a certificate of length `|T| |V|`. -/
theorem encode_exists (V T : List ℕ) (φ : ℕ → ℕ) (hφ : ∀ x ∈ V, φ x ∈ T) :
    ∃ e : List Bool, e.length = T.length * V.length ∧
      ∀ rest, ∀ x ∈ V, app V (decodeL V.length T (e ++ rest)) x = φ x := by
  refine ⟨unaryBlocks T.length (T.length * V.length) (fun a => T.idxOf (φ (V.getD a 0))),
    length_unaryBlocks .., fun rest x hx => ?_⟩
  rw [decodeL_append (by simp), app_of_mem hx]
  have hi : V.idxOf x < V.length := List.idxOf_lt_length_iff.2 hx
  rw [List.getD_eq_getElem _ _ (by rw [length_decodeL]; exact hi)]
  simp only [decodeL, List.getElem_map, List.getElem_range]
  have hVx : V.getD (V.idxOf x) 0 = x := getD_idxOf hx
  rw [countP_unaryBlocks (f := fun a => T.idxOf (φ (V.getD a 0)))
    (by simp only [hVx]; exact (List.idxOf_lt_length_iff.2 (hφ x hx)).le)
    (Nat.mul_le_mul_left _ hi)]
  simp only [hVx]
  exact getD_idxOf (hφ x hx)

/-! ### Masks -/

theorem sel_mask {q : CQ} {C : DBInstance} (hC : C ⊆ canonInst q) (rest : List Bool) (f : Fact) :
    f ∈ sel q (q.body.map (fun f => decide (f ∈ C)) ++ rest) ↔ f ∈ C := by
  unfold sel
  rw [mem_selectDistinct]
  constructor
  · rintro ⟨hf, hm⟩
    have hi := (@List.idxOf_lt_length_iff Fact instBEqOfDecidableEq _ _ _).2 hf
    rw [getD_append_of_lt (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)] at hm
    rw [List.getElem_map, @List.getElem_idxOf Fact instBEqOfDecidableEq _ f q.body] at hm
    simpa using hm
  · intro hf
    have hb : f ∈ q.body := List.mem_toFinset.1 (hC hf)
    have hi := (@List.idxOf_lt_length_iff Fact instBEqOfDecidableEq _ _ _).2 hb
    refine ⟨hb, ?_⟩
    rw [getD_append_of_lt (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    rw [List.getElem_map, @List.getElem_idxOf Fact instBEqOfDecidableEq _ f q.body]
    simpa using hf

theorem sel_sub (q : CQ) (m : List Bool) : (sel q m).toFinset ⊆ canonInst q := by
  intro f hf
  exact List.mem_toFinset.2 (mem_selectDistinct.1 (List.mem_toFinset.1 hf)).1

theorem sel_nodup (q : CQ) (m : List Bool) : (sel q m).Nodup := nodup_selectDistinct _ _

/-! ### The Boolean checks -/

theorem homB_iff {V gl : List ℕ} {src dst : List Fact} {ans : List ℕ} :
    homB V gl src dst ans = true ↔ IsHom (app V gl) src.toFinset ans dst.toFinset ans := by
  unfold homB IsHom
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_toFinset, mapF]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf => of_decide_eq_true (h1 f hf), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf => decide_eq_true (h1 f hf), h2⟩

theorem mem_adomL {C : List Fact} {v : ℕ} : v ∈ adomL C ↔ v ∈ adom C.toFinset := by
  simp [adomL, adom]

theorem surjB_iff {V gl : List ℕ} {C : List Fact} :
    surjB V gl C = true ↔ ∀ v ∈ adom C.toFinset, ∃ u ∈ adom C.toFinset, app V gl u = v := by
  simp only [surjB, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, mem_adomL]

theorem injB_iff {V gl : List ℕ} : injB V gl = true ↔ Set.InjOn (app V gl) {x | x ∈ V} := by
  simp only [injB, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h x hx y hy hxy
    rcases h x hx y hy with h | h
    · exact h
    · exact absurd hxy h
  · intro h x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr fun he => hxy (h hx hy he)

theorem nodupB_iff {l : List ℕ} : nodupB l = true ↔ l.Nodup := by
  simp only [nodupB, decide_eq_true_eq, length_selectDistinct_replicate]
  have := Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset ℕ))
  simpa using this

theorem wfB_iff {x : Instance} : wfB x = true ↔ WellFormed x := by
  simp only [wfB, Bool.and_eq_true, nodupB_iff, decide_eq_true_eq, WellFormed, WellFormedCQ, Safe,
    safeB, schemaB, List.all_eq_true, List.any_eq_true, CommonSchema, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨⟨h1, h2⟩, ⟨h3, h4⟩, fun f hf g hg hfg => ?_, h6⟩
    rcases h5 f hf g hg with h | h
    · exact absurd hfg h
    · exact h
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun f hf g hg => ?_⟩, h6⟩
    by_cases hfg : f.1 = g.1
    · exact Or.inr (h5 f hf g hg hfg)
    · exact Or.inl hfg

end Up
