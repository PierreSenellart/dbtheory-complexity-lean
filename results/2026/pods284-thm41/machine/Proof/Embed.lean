import Problem

/-! Embedding of the query `R(x), S(x,y), T(y)` into a query that is not all-hierarchical. -/

namespace Proof

open Problem

/-- The witnesses of non-all-hierarchy: variables `x ≠ y` and atoms `i1 ∋ x` (without `y`),
`i2 ∋ x, y`, `i3 ∋ y` (without `x`). -/
structure Witness (Q : CQ) where
  x : ℕ
  y : ℕ
  i1 : Fin Q.body.length
  i2 : Fin Q.body.length
  i3 : Fin Q.body.length
  x1 : Term.var x ∈ (Q.body.get i1).args
  y1 : Term.var y ∉ (Q.body.get i1).args
  x2 : Term.var x ∈ (Q.body.get i2).args
  y2 : Term.var y ∈ (Q.body.get i2).args
  x3 : Term.var x ∉ (Q.body.get i3).args
  y3 : Term.var y ∈ (Q.body.get i3).args

theorem exists_witness (Q : CQ) (h : ¬ Q.AllHierarchical) : Nonempty (Witness Q) := by
  classical
  unfold CQ.AllHierarchical CQ.HierarchicalWrt at h
  push_neg at h
  obtain ⟨x, -, y, -, h1, h2, h3⟩ := h
  obtain ⟨i1, hi1x, hi1y⟩ := Finset.not_subset.1 h1
  obtain ⟨i3, hi3y, hi3x⟩ := Finset.not_subset.1 h2
  obtain ⟨i2, hi2x, hi2y⟩ := Finset.not_disjoint_iff.1 h3
  simp only [CQ.atomsOf, Finset.mem_filter, Finset.mem_univ, true_and] at *
  exact ⟨⟨x, y, i1, i2, i3, hi1x, hi1y, hi2x, hi2y, hi3x, hi3y⟩⟩

variable {Q : CQ} (W : Witness Q)

/-- The assignment `x ↦ a`, `y ↦ b`, every other variable `↦ 0`. -/
def assign (a b : ℕ) : ℕ → ℕ := fun v => if v = W.x then a else if v = W.y then b else 0

/-- The image of atom `j` under `assign a b`. -/
def fact (j : Fin Q.body.length) (a b : ℕ) : Fact := CQ.atomImage (assign W a b) (Q.body.get j)

lemma fact_rel (j : Fin Q.body.length) (a b : ℕ) : (fact W j a b).rel = (Q.body.get j).rel := rfl

lemma x_ne_y : W.x ≠ W.y := by
  intro h; exact W.y1 (h ▸ W.x1)

/-- Two assignments with the same image of an atom agree on its variables. -/
lemma eq_of_atomImage_eq {h h' : ℕ → ℕ} {a : Atom} (he : CQ.atomImage h a = CQ.atomImage h' a)
    {v : ℕ} (hv : Term.var v ∈ a.args) : h v = h' v := by
  simp only [CQ.atomImage, Fact.mk.injEq, true_and] at he
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hv
  have := congrArg (fun l => l[k]?) he
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, hkv, Option.map_some,
    Option.some.injEq, CQ.evalTerm] at this
  exact this

/-- Two assignments that agree on the variables of an atom give the same image. -/
lemma atomImage_congr {h h' : ℕ → ℕ} {a : Atom} (hv : ∀ v, Term.var v ∈ a.args → h v = h' v) :
    CQ.atomImage h a = CQ.atomImage h' a := by
  simp only [CQ.atomImage, Fact.mk.injEq, true_and]
  refine List.map_congr_left fun t ht => ?_
  cases t with
  | var v => exact hv v ht
  | const c => rfl

lemma fact_x_eq {j : Fin Q.body.length} (hx : Term.var W.x ∈ (Q.body.get j).args) {a b a' b' : ℕ}
    (he : fact W j a b = fact W j a' b') : a = a' := by
  have := eq_of_atomImage_eq he hx
  simpa [assign] using this

lemma fact_y_eq {j : Fin Q.body.length} (hy : Term.var W.y ∈ (Q.body.get j).args) {a b a' b' : ℕ}
    (he : fact W j a b = fact W j a' b') : b = b' := by
  have := eq_of_atomImage_eq he hy
  simpa [assign, (x_ne_y W).symm] using this

lemma fact_i1 (a b : ℕ) : fact W W.i1 a b = fact W W.i1 a 0 := by
  refine atomImage_congr fun v hv => ?_
  simp only [assign]
  split_ifs with h1 h2 <;> try rfl
  subst h2; exact absurd hv W.y1

lemma fact_i3 (a b : ℕ) : fact W W.i3 a b = fact W W.i3 0 b := by
  refine atomImage_congr fun v hv => ?_
  simp only [assign]
  split_ifs with h1 <;> try rfl
  subst h1; exact absurd hv W.x3

lemma rel_inj (hQ : Q.SelfJoinFree) {j j' : Fin Q.body.length}
    (h : (Q.body.get j).rel = (Q.body.get j').rel) : j = j' := by
  have hn : (Q.body.map Atom.rel).Nodup := hQ
  have := (List.Nodup.get_inj_iff hn (i := ⟨j, by simp⟩) (j := ⟨j', by simp⟩)).1 (by simpa using h)
  exact Fin.ext (by simpa using congrArg Fin.val this)

lemma i1_ne_i2 : W.i1 ≠ W.i2 := fun h => W.y1 (h ▸ W.y2)
lemma i3_ne_i2 : W.i3 ≠ W.i2 := fun h => W.x3 (h ▸ W.x2)
lemma i1_ne_i3 : W.i1 ≠ W.i3 := fun h => W.x3 (h ▸ W.x1)


/-- A bipartite structure: endogenous `R`-values `xs`, endogenous and exogenous `T`-values `ys`
and `yx`, exogenous `S`-pairs `es`, and the `R`-value `a0` of the fact `f`. -/
structure RST where
  xs : List ℕ
  ys : List ℕ
  yx : List ℕ
  es : List (ℕ × ℕ)
  a0 : ℕ

/-- The atoms other than `i1` and `i3`. -/
def others : List (Fin Q.body.length) :=
  (List.finRange Q.body.length).filter fun j => j ≠ W.i1 ∧ j ≠ W.i3

def endoList (D : RST) : List Fact :=
  D.xs.map (fun a => fact W W.i1 a 0) ++ D.ys.map (fun b => fact W W.i3 0 b)

def exoList (D : RST) : List Fact :=
  D.yx.map (fun b => fact W W.i3 0 b) ++ (others W).flatMap fun j => D.es.map fun e => fact W j e.1 e.2

/-- The instance of the problem. -/
def inst (D : RST) : Instance :=
  ⟨(endoList W D).toFinset, (exoList W D).toFinset, fact W W.i1 D.a0 0⟩

lemma mem_endoList {D : RST} {u : Fact} :
    u ∈ endoList W D ↔ (∃ a ∈ D.xs, u = fact W W.i1 a 0) ∨ (∃ b ∈ D.ys, u = fact W W.i3 0 b) := by
  simp only [endoList, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩

lemma mem_others {j : Fin Q.body.length} : j ∈ others W ↔ j ≠ W.i1 ∧ j ≠ W.i3 := by
  simp [others]

lemma mem_exoList {D : RST} {u : Fact} :
    u ∈ exoList W D ↔ (∃ b ∈ D.yx, u = fact W W.i3 0 b) ∨
      (∃ j, j ≠ W.i1 ∧ j ≠ W.i3 ∧ ∃ e ∈ D.es, u = fact W j e.1 e.2) := by
  simp only [exoList, List.mem_append, List.mem_map, List.mem_flatMap, mem_others]
  constructor
  · rintro (⟨b, hb, rfl⟩ | ⟨j, ⟨hj1, hj3⟩, e, he, rfl⟩)
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr ⟨j, hj1, hj3, e, he, rfl⟩
  · rintro (⟨b, hb, rfl⟩ | ⟨j, hj1, hj3, e, he, rfl⟩)
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr ⟨j, ⟨hj1, hj3⟩, e, he, rfl⟩

variable (hQ : Q.SelfJoinFree)
include hQ

/-- **The embedding.** On a set of endogenous facts `C` together with the exogenous facts, the
query has an answer exactly when some pair `(a, b) ∈ es` has its `R`-fact in `C` and its
`T`-fact in `C` or exogenous. -/
theorem eval_nonempty_iff (hS : Q.Safe) (D : RST) (C : Finset Fact)
    (hC : C ⊆ (endoList W D).toFinset) :
    (Q.eval (C ∪ (exoList W D).toFinset)).Nonempty ↔
      ∃ e ∈ D.es, fact W W.i1 e.1 0 ∈ C ∧ (fact W W.i3 0 e.2 ∈ C ∨ e.2 ∈ D.yx) := by
  have relne := fun {j j' : Fin Q.body.length} (h : j ≠ j')
      (he : (Q.body.get j).rel = (Q.body.get j').rel) => h (rel_inj hQ he)
  have endo_of : ∀ u ∈ C, (∃ a ∈ D.xs, u = fact W W.i1 a 0) ∨ (∃ b ∈ D.ys, u = fact W W.i3 0 b) :=
    fun u hu => (mem_endoList W).1 (List.mem_toFinset.1 (hC hu))
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨h, hh, -⟩ := (CQ.mem_eval Q hS _ t).1 ht
    have img : ∀ j : Fin Q.body.length, CQ.atomImage h (Q.body.get j) ∈ C ∪ (exoList W D).toFinset :=
      fun j => hh _ (List.get_mem _ _)
    -- atom i2
    have h2 := img W.i2
    have hrel2 : (CQ.atomImage h (Q.body.get W.i2)).rel = (Q.body.get W.i2).rel := rfl
    obtain ⟨e, he, he2⟩ : ∃ e ∈ D.es, CQ.atomImage h (Q.body.get W.i2) = fact W W.i2 e.1 e.2 := by
      rcases Finset.mem_union.1 h2 with h2 | h2
      · rcases endo_of _ h2 with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
        · exact absurd (by rw [← hrel2, ha]; rfl) (relne (i1_ne_i2 W).symm)
        · exact absurd (by rw [← hrel2, hb]; rfl) (relne (i3_ne_i2 W).symm)
      · rcases (mem_exoList W).1 (List.mem_toFinset.1 h2) with ⟨b, -, hb⟩ | ⟨j, -, -, e, he, hje⟩
        · exact absurd (by rw [← hrel2, hb]; rfl) (relne (i3_ne_i2 W).symm)
        · have : j = W.i2 := rel_inj hQ (by rw [← fact_rel W j e.1 e.2, ← hje]; rfl)
          subst this
          exact ⟨e, he, hje⟩
    have hx : h W.x = e.1 := by
      have := eq_of_atomImage_eq he2 W.x2; simpa [assign] using this
    have hy : h W.y = e.2 := by
      have := eq_of_atomImage_eq he2 W.y2; simpa [assign, (x_ne_y W).symm] using this
    refine ⟨e, he, ?_, ?_⟩
    · have h1 := img W.i1
      have hrel1 : (CQ.atomImage h (Q.body.get W.i1)).rel = (Q.body.get W.i1).rel := rfl
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases endo_of _ h1 with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
        · have : h W.x = a := by
            have := eq_of_atomImage_eq ha W.x1; simpa [assign] using this
          rw [← hx, this, ← ha]; exact h1
        · exact absurd (by rw [← hrel1, hb]; rfl) (relne (i1_ne_i3 W))
      · rcases (mem_exoList W).1 (List.mem_toFinset.1 h1) with ⟨b, -, hb⟩ | ⟨j, hj1, -, e', -, hje⟩
        · exact absurd (by rw [← hrel1, hb]; rfl) (relne (i1_ne_i3 W))
        · exact absurd (rel_inj hQ (by rw [← fact_rel W j e'.1 e'.2, ← hje]; rfl)) hj1
    · have h3 := img W.i3
      have hrel3 : (CQ.atomImage h (Q.body.get W.i3)).rel = (Q.body.get W.i3).rel := rfl
      rcases Finset.mem_union.1 h3 with h3 | h3
      · rcases endo_of _ h3 with ⟨a, -, ha⟩ | ⟨b, -, hb⟩
        · exact absurd (by rw [← hrel3, ha]; rfl) (relne (i1_ne_i3 W).symm)
        · have : h W.y = b := by
            have := eq_of_atomImage_eq hb W.y3; simpa [assign, (x_ne_y W).symm] using this
          left; rw [← hy, this, ← hb]; exact h3
      · rcases (mem_exoList W).1 (List.mem_toFinset.1 h3) with ⟨b, hb', hb⟩ | ⟨j, -, hj3, e', -, hje⟩
        · have : h W.y = b := by
            have := eq_of_atomImage_eq hb W.y3; simpa [assign, (x_ne_y W).symm] using this
          right; rw [← hy, this]; exact hb'
        · exact absurd (rel_inj hQ (by rw [← fact_rel W j e'.1 e'.2, ← hje]; rfl)) hj3
  · rintro ⟨e, he, h1, h3⟩
    refine ⟨Q.headImage (assign W e.1 e.2), (CQ.mem_eval Q hS _ _).2 ⟨_, ?_, rfl⟩⟩
    intro atm hatm
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hatm
    change fact W j e.1 e.2 ∈ _
    by_cases hj1 : j = W.i1
    · subst hj1; rw [fact_i1]; exact Finset.mem_union_left _ h1
    by_cases hj3 : j = W.i3
    · subst hj3; rw [fact_i3]
      rcases h3 with h3 | h3
      · exact Finset.mem_union_left _ h3
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 ((mem_exoList W).2 (Or.inl ⟨_, h3, rfl⟩)))
    · exact Finset.mem_union_right _
        (List.mem_toFinset.2 ((mem_exoList W).2 (Or.inr ⟨j, hj1, hj3, e, he, rfl⟩)))

omit hQ in
/-- With `τ ≡ 1`, each of the aggregate functions is the indicator of a nonempty answer. -/
theorem aggQuery_one (α : AggFn) (D' : Database) :
    aggQuery α Q (fun _ => 1) D' = if (Q.eval D').Nonempty then 1 else 0 := by
  unfold aggQuery
  by_cases hne : (Q.eval D').Nonempty
  · have hset : (Multiset.map (fun _ => (1 : ℚ)) (Q.eval D').val).toFinset = {1} := by
      ext q
      simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; obtain ⟨t, ht⟩ := hne; exact ⟨t, ht, rfl⟩
    rw [if_pos hne]
    cases α <;> simp only [AggFn.apply, hset] <;> simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [if_neg (by rw [hne]; simp), hne]
    cases α <;> simp [AggFn.apply]

end Proof
