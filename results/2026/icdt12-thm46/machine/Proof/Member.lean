import Proof.Defs

/-!
# Membership of `MA^PJ_bound` in NP (Theorem 4.6 (1), upper bound)

The paper derives membership from Proposition 3.8 (polynomially bounded repairs and `Eval^UCQ¬ ∈
NP`). For PJ queries, which are monotone, we use the following direct characterization: a repair
of size at most `k` exists iff some assignment `g` sends the head to `a` and the set of body
images `α[g]` missing from `I` has at most `k` elements (that set, inserted, is a minimal repair
witnessed by `g`, as deletions are useless). The assignment can moreover be chosen with values in
the active domain of `I` and `a` (or `0`), which gives polynomially short witnesses.
-/

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace MAProof

/-! ### The Boolean checks -/

theorem wtB_iff (Sig : Param) (f : ℕ × List ℕ) : wtB Sig.arities f = true ↔ WellTyped Sig f := by
  unfold wtB WellTyped
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [List.getD_eq_getElem _ _ h1] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rwa [List.getD_eq_getElem _ _ h1]⟩

theorem nodupB_iff (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  unfold nodupB
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rw [List.nodup_iff_injective_get]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.get_eq_getElem] at hij
    have hi' : l.idxOf l[i] = i := h (l[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    have hj' : l.idxOf l[j] = j := h (l[j], j) (List.mem_zipIdx_iff_getElem?.2 (by simp))
    rw [hij] at hi'
    exact Fin.ext (hi'.symm.trans hj')
  · intro hnd e he
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
    rw [← heq, hnd.idxOf_getElem]

theorem wfB_iff (Sig : Param) (x : Instance) : wfB Sig.arities x = true ↔
    (IsPJ Sig x.query ∧ IsDatabase Sig x.db ∧ x.tuple.length = x.query.head.length) := by
  simp only [wfB, IsPJ, IsDatabase, Bool.and_eq_true, List.all_eq_true, wtB_iff, nodupB_iff,
    List.any_eq_true, List.contains_iff_mem, decide_eq_true_eq]
  tauto

theorem mem_newFacts {x : Instance} {g : ℕ → ℕ} {f : Fact} :
    f ∈ newFacts x g ↔ (∃ α ∈ x.query.body, (α.1, α.2.map g) = f) ∧ f ∉ x.db := by
  simp [newFacts, List.mem_filter]

theorem distinctCount_eq (l : List Fact) : distinctCount l = l.toFinset.card :=
  length_selectDistinct_replicate l

/-! ### Characterization of yes-instances -/

theorem isYes_iff (Sig : Param) (x : Instance) : IsYes Sig x ↔
    (IsPJ Sig x.query ∧ IsDatabase Sig x.db ∧ x.tuple.length = x.query.head.length) ∧
    ∃ g : ℕ → ℕ, x.query.head.map g = x.tuple ∧ (newFacts x g).toFinset.card ≤ x.bound := by
  constructor
  · rintro ⟨hpj, hdb, hlen, Ins, Del, ⟨⟨-, -, -⟩, g, hhead, hbody⟩, hcard⟩
    refine ⟨⟨hpj, hdb, hlen⟩, g, hhead, ?_⟩
    have hsub : (newFacts x g).toFinset ⊆ Ins := by
      intro f hf
      rw [List.mem_toFinset, mem_newFacts] at hf
      obtain ⟨⟨α, hα, rfl⟩, hnot⟩ := hf
      have h := hbody α hα
      simp only [applyUpdate, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset] at h
      exact h.1.resolve_left hnot
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_le_card Finset.subset_union_left).trans hcard)
  · rintro ⟨⟨hpj, hdb, hlen⟩, g, hhead, hcard⟩
    refine ⟨hpj, hdb, hlen, (newFacts x g).toFinset, ∅, ⟨⟨?_, ?_, ?_⟩, g, hhead, ?_⟩, ?_⟩
    · intro f hf
      rw [List.mem_toFinset, mem_newFacts] at hf
      obtain ⟨⟨α, hα, rfl⟩, -⟩ := hf
      obtain ⟨h1, h2⟩ := (hpj.1 α hα).1
      exact ⟨h1, by simpa using h2⟩
    · rw [Finset.disjoint_left]
      intro f hf
      rw [List.mem_toFinset, mem_newFacts] at hf
      rw [List.mem_toFinset]
      exact hf.2
    · exact Finset.empty_subset _
    · intro α hα
      simp only [applyUpdate, Finset.sdiff_empty, Finset.mem_union, List.mem_toFinset]
      by_cases h : (α.1, α.2.map g) ∈ x.db
      · exact Or.inl h
      · exact Or.inr (mem_newFacts.2 ⟨⟨α, hα, rfl⟩, h⟩)
    · simpa using hcard

/-! ### Soundness of the check -/

theorem check_sound (Sig : Param) (x : Instance) (w : List (ℕ × ℕ))
    (h : check Sig.arities (x, w) = true) : IsYes Sig x := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, distinctCount_eq] at h
  obtain ⟨⟨hwf, hhead⟩, hcard⟩ := h
  exact (isYes_iff Sig x).2 ⟨(wfB_iff Sig x).1 hwf, gOf w, hhead, hcard⟩

/-! ### Short witnesses -/

/-- The variables of the query. -/
def vars (x : Instance) : List ℕ := x.query.head ++ x.query.body.flatMap (·.2)

/-- The constants of the database and of the tuple. -/
def consts (x : Instance) : List ℕ := x.db.flatMap (·.2) ++ x.tuple

/-- Retract every constant outside `consts x` to `0`. -/
def retract (x : Instance) (c : ℕ) : ℕ := if c ∈ consts x then c else 0

/-- The witness of an assignment: its graph on the query variables. -/
def witnessOf (x : Instance) (g : ℕ → ℕ) : List (ℕ × ℕ) := (vars x).map fun v => (v, g v)

theorem gOf_witnessOf (x : Instance) (g : ℕ → ℕ) {v : ℕ} (hv : v ∈ vars x) :
    gOf (witnessOf x g) v = g v := by
  unfold gOf witnessOf
  have hall : ∀ c ∈ ((((vars x).map fun v => (v, g v)).filter fun p => decide (p.1 = v)).map
      Prod.snd), c = g v := by
    intro c hc
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨p, ⟨⟨u, -, rfl⟩, rfl⟩, rfl⟩ := hc
    rfl
  have hne : (((vars x).map fun v => (v, g v)).filter fun p => decide (p.1 = v)).map
      Prod.snd ≠ [] := by
    intro hnil
    have : g v ∈ ((((vars x).map fun v => (v, g v)).filter fun p => decide (p.1 = v)).map
        Prod.snd) := by
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(v, g v), ⟨⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    rw [hnil] at this
    simp at this
  revert hall hne
  generalize ((((vars x).map fun v => (v, g v)).filter fun p => decide (p.1 = v)).map
      Prod.snd) = l
  intro hall hne
  cases l with
  | nil => exact absurd rfl hne
  | cons c l => exact hall c (by simp)

theorem map_retract_of_subset (x : Instance) {l : List ℕ} (hl : ∀ c ∈ l, c ∈ consts x) :
    l.map (retract x) = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun c hc => by simp [retract, hl c hc]

theorem card_newFacts_retract (x : Instance) (g : ℕ → ℕ) :
    (newFacts x (retract x ∘ g)).toFinset.card ≤ (newFacts x g).toFinset.card := by
  classical
  let hf : Fact → Fact := fun f => (f.1, f.2.map (retract x))
  have hsub : (newFacts x (retract x ∘ g)).toFinset ⊆ (newFacts x g).toFinset.image hf := by
    intro f hf'
    rw [List.mem_toFinset, mem_newFacts] at hf'
    obtain ⟨⟨α, hα, rfl⟩, hnot⟩ := hf'
    rw [Finset.mem_image]
    refine ⟨(α.1, α.2.map g), ?_, by simp [hf, List.map_map]⟩
    rw [List.mem_toFinset, mem_newFacts]
    refine ⟨⟨α, hα, rfl⟩, fun hin => hnot ?_⟩
    have hc : ∀ c ∈ α.2.map g, c ∈ consts x := fun c hc =>
      List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hin, hc⟩)
    have := map_retract_of_subset x hc
    rw [List.map_map] at this
    rw [this]
    exact hin
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem check_witnessOf (Sig : Param) (x : Instance) (hx : IsYes Sig x) :
    ∃ g : ℕ → ℕ, (∀ v, g v = 0 ∨ g v ∈ consts x) ∧
      check Sig.arities (x, witnessOf x g) = true := by
  obtain ⟨hwf, g, hhead, hcard⟩ := (isYes_iff Sig x).1 hx
  refine ⟨retract x ∘ g, fun v => ?_, ?_⟩
  · simp only [Function.comp, retract]
    split_ifs with h
    · exact Or.inr h
    · exact Or.inl rfl
  have hhead' : x.query.head.map (gOf (witnessOf x (retract x ∘ g))) = x.tuple := by
    have h1 : x.query.head.map (gOf (witnessOf x (retract x ∘ g))) =
        x.query.head.map (retract x ∘ g) :=
      List.map_congr_left fun v hv => gOf_witnessOf x _ (List.mem_append_left _ hv)
    rw [h1, ← List.map_map, hhead]
    exact map_retract_of_subset x fun c hc => List.mem_append_right _ hc
  have hnew : newFacts x (gOf (witnessOf x (retract x ∘ g))) = newFacts x (retract x ∘ g) := by
    unfold newFacts
    congr 1
    refine List.map_congr_left fun α hα => ?_
    congr 1
    exact List.map_congr_left fun v hv =>
      gOf_witnessOf x _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨α, hα, hv⟩))
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, distinctCount_eq]
  exact ⟨⟨(wfB_iff Sig x).2 hwf, hhead'⟩, hnew ▸ (card_newFacts_retract x g).trans hcard⟩

/-! ### Length bounds -/

theorem length_le_encList_of_mem {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : (enc a).length ≤ (encList enc l).length :=
  (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => (enc a).length) ha)).trans
    (sum_length_le_length_encList enc l)

theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

end MAProof
