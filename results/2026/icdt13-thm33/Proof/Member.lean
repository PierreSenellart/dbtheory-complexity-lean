import Proof.Query

/-!
# Membership in NL

Every evaluation problem `wellFormed q ⊓ problem q` is defined by an FO(TC)
sentence, hence is in NL (the upper bound of Theorem 3.3).
-/

namespace GQLProof

open FirstOrder Language Structure DescriptiveComplexity Spec Problem Fml

/-! ### Listings of well-formed structures -/

section Listing

variable {A : Type} [PG.Structure A]

theorem exists_listing [Finite A] (hlin : IsLinOrd (fun a b : A => PGLe a b)) :
    ∃ l, IsListing A l := by
  classical
  let := Fintype.ofFinite A
  let le : A → A → Bool := fun a b => decide (PGLe a b)
  refine ⟨(Finset.univ : Finset A).toList.mergeSort le, ?_, fun a => ?_, ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  · exact (List.mergeSort_perm _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a))
  · have htrans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      intro a b c h1 h2
      simp only [le, decide_eq_true_eq] at h1 h2 ⊢
      exact hlin.2.1 a b c h1 h2
    have htot : ∀ a b, (le a b || le b a) = true := by
      intro a b
      rcases hlin.2.2.2 a b with h | h <;> simp [le, h]
    have := List.pairwise_mergeSort htrans htot (Finset.univ : Finset A).toList
    exact this.imp fun h => of_decide_eq_true h

theorem holds_iff_isYes (q : Param) {l : List A} (hl : IsListing A l)
    (hlin : IsLinOrd (fun a b : A => PGLe a b)) :
    Holds A q ↔ IsYes q (inst l) := by
  constructor
  · rintro ⟨l', hl', hy⟩
    rwa [listing_unique hlin.2.2.1 hl' hl] at hy
  · intro h
    exact ⟨l, hl, h⟩

end Listing

/-! ### Well-formedness of the graph, as a formula -/

namespace Fml

/-- “The entry `x` is about an object of the graph.” -/
noncomputable def isObjF {β : Type} (x : β) : Fml PG β :=
  and (imp (rel1 pgIsEdge x) (ex1 (and (rel1 pgEdge (Sum.inr ()))
      (numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl x)))))
    (imp (not (rel1 pgIsEdge x)) (ex1 (and (rel1 pgNode (Sum.inr ()))
      (numEqF pgBitA (Sum.inr ()) pgBitA (Sum.inl x)))))

/-- “The entries `x` and `y` are about the same object.” -/
noncomputable def entryEqF {β : Type} (x y : β) : Fml PG β :=
  and (iff (rel1 pgIsEdge x) (rel1 pgIsEdge y)) (numEqF pgBitA x pgBitA y)

/-- “The number of `R` at `x` is the identifier of a node.” -/
noncomputable def isNodeNumF {β : Type} (R : PG.Relations 2) (x : β) : Fml PG β :=
  ex1 (and (rel1 pgNode (Sum.inr ())) (numEqF R (Sum.inl x) pgBitA (Sum.inr ())))

/-- The lists describe a property graph. -/
noncomputable def graphWFF : Fml PG Empty :=
  andL
    [all1 (imp (rel1 pgEdge (Sum.inr ()))
      (and (isNodeNumF pgBitB (Sum.inr ())) (isNodeNumF pgBitC (Sum.inr ())))),
     all1 (all1 (imp (andL [rel1 pgEdge (Sum.inl (Sum.inr ())), rel1 pgEdge (Sum.inr ()),
        numEqF pgBitA (Sum.inl (Sum.inr ())) pgBitA (Sum.inr ())])
      (and (numEqF pgBitB (Sum.inl (Sum.inr ())) pgBitB (Sum.inr ()))
        (numEqF pgBitC (Sum.inl (Sum.inr ())) pgBitC (Sum.inr ()))))),
     all1 (imp (rel1 pgProp (Sum.inr ())) (isObjF (Sum.inr ()))),
     all1 (all1 (imp (andL [rel1 pgProp (Sum.inl (Sum.inr ())), rel1 pgProp (Sum.inr ()),
        entryEqF (Sum.inl (Sum.inr ())) (Sum.inr ()),
        numEqF pgBitB (Sum.inl (Sum.inr ())) pgBitB (Sum.inr ())])
      (numEqF pgBitC (Sum.inl (Sum.inr ())) pgBitC (Sum.inr ())))),
     all1 (imp (rel1 pgLabel (Sum.inr ())) (isObjF (Sum.inr ())))]

variable {A : Type} [PG.Structure A] {l : List A} (hl : IsListing A l) {β : Type} (v : β → A)
include hl

omit hl in
theorem entryObj_eq_iff (x y : A) :
    entryObj l x = entryObj l y ↔ (PGIsEdge x ↔ PGIsEdge y) ∧ num l pgBitA x = num l pgBitA y := by
  classical
  unfold entryObj readObj
  by_cases hx : PGIsEdge x <;> by_cases hy : PGIsEdge y <;>
    simp [relOf, PGIsEdge] at * <;> simp_all

theorem eval_isObjF (x : β) : (isObjF x).eval v ↔ (inst l).graph.IsObj (entryObj l (v x)) := by
  classical
  unfold entryObj readObj
  by_cases h : PGIsEdge (v x)
  · have : relOf A pgIsEdge ![v x] = true := (relOf_eq_true _ _).mpr h
    simp only [this, if_true, Graph.IsObj]
    simp only [isObjF, eval_and, eval_imp, eval_rel1, eval_ex1, eval_numEqF hl, Sum.elim_inl,
      Sum.elim_inr, eval_not]
    have h' : RelMap pgIsEdge ![v x] := h
    simp only [h', true_implies, not_true_eq_false, false_implies, and_true]
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨num l pgBitB y, num l pgBitC y, (mem_edges hl _ _ _).mpr ⟨y, hy, he, rfl, rfl⟩⟩
    · rintro ⟨s, t, he⟩
      obtain ⟨y, hy, h1, -, -⟩ := (mem_edges hl _ _ _).mp he
      exact ⟨y, hy, h1⟩
  · have : relOf A pgIsEdge ![v x] = false := by
      rcases h2 : relOf A pgIsEdge ![v x]
      · rfl
      · exact absurd ((relOf_eq_true _ _).mp h2) h
    simp only [this, Bool.false_eq_true, if_false, Graph.IsObj]
    simp only [isObjF, eval_and, eval_imp, eval_rel1, eval_ex1, eval_numEqF hl, Sum.elim_inl,
      Sum.elim_inr, eval_not, mem_nodes hl]
    have h' : ¬ RelMap pgIsEdge ![v x] := h
    simp only [h', false_implies, not_false_eq_true, true_implies, true_and]
    rfl

theorem eval_entryEqF (x y : β) : (entryEqF x y).eval v ↔ entryObj l (v x) = entryObj l (v y) := by
  rw [entryObj_eq_iff]
  simp [entryEqF, eval_numEqF hl, PGIsEdge]

theorem eval_isNodeNumF (R : PG.Relations 2) (x : β) :
    (isNodeNumF R x).eval v ↔ num l R (v x) ∈ (inst l).graph.nodes := by
  simp only [isNodeNumF, eval_ex1, eval_and, eval_rel1, eval_numEqF hl, Sum.elim_inl,
    Sum.elim_inr, mem_nodes hl]
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, h.symm⟩
  · rintro ⟨y, hy, h⟩; exact ⟨y, hy, h.symm⟩

theorem eval_graphWFF : graphWFF.eval (fun e : Empty => (e.elim : A)) ↔ (inst l).graph.WellFormed := by
  simp only [graphWFF, eval_andL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, eval_all1, eval_imp, eval_rel1, eval_and, eval_isNodeNumF hl, eval_andL,
    eval_numEqF hl, eval_isObjF hl, eval_entryEqF hl, Sum.elim_inr, Sum.elim_inl,
    Graph.WellFormed]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · constructor
    · intro h e s t he
      obtain ⟨x, hx, -, rfl, rfl⟩ := (mem_edges hl _ _ _).mp he
      exact h x hx
    · intro h x hx
      exact h _ _ _ ((mem_edges hl _ _ _).mpr ⟨x, hx, rfl, rfl, rfl⟩)
  · constructor
    · intro h e s t s' t' he he'
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := (mem_edges hl _ _ _).mp he
      obtain ⟨x', hx', h1, rfl, rfl⟩ := (mem_edges hl _ _ _).mp he'
      exact h x x' ⟨hx, hx', h1.symm⟩
    · intro h x x' hxx
      obtain ⟨hx, hx', h1⟩ := hxx
      exact h _ _ _ _ _ ((mem_edges hl _ _ _).mpr ⟨x, hx, rfl, rfl, rfl⟩)
        ((mem_edges hl _ _ _).mpr ⟨x', hx', h1.symm, rfl, rfl⟩)
  · constructor
    · intro h o k w ho
      obtain ⟨x, hx, rfl, -, -⟩ := (mem_props hl _ _ _).mp ho
      exact h x hx
    · intro h x hx
      exact h _ _ _ ((mem_props hl _ _ _).mpr ⟨x, hx, rfl, rfl, rfl⟩)
  · constructor
    · intro h o k w w' ho ho'
      obtain ⟨x, hx, rfl, rfl, rfl⟩ := (mem_props hl _ _ _).mp ho
      obtain ⟨x', hx', h1, h2, rfl⟩ := (mem_props hl _ _ _).mp ho'
      exact h x x' ⟨hx, hx', h1.symm, h2.symm⟩
    · intro h x x' hxx
      obtain ⟨hx, hx', h1, h2⟩ := hxx
      exact h _ _ _ _ ((mem_props hl _ _ _).mpr ⟨x, hx, rfl, rfl, rfl⟩)
        ((mem_props hl _ _ _).mpr ⟨x', hx', h1.symm, h2.symm, rfl⟩)
  · constructor
    · intro h o k ho
      obtain ⟨x, hx, rfl, -⟩ := (mem_labels hl _ _).mp ho
      exact h x hx
    · intro h x hx
      exact h _ _ ((mem_labels hl _ _).mpr ⟨x, hx, rfl, rfl⟩)

end Fml

/-! ### The sentence of a query -/

/-- The FO(TC) sentence defining `wellFormed q ⊓ problem q`. -/
noncomputable def finalF (q : Param) : Fml PG Empty :=
  .and (.fo (wfSentence q))
    (.ex q.query.sch.length (andL
      [compsF q.query.sch.length Sum.inr,
       .sub graphWFF Sum.inl,
       .sub (queryF q.query) Sum.inr]))

theorem tuple_eq (A : Type) [PG.Structure A] (l : List A) :
    (inst l).tuple = (ofKind (relOf A) l pgComp).map (valOf l) := by
  refine List.map_congr_left fun x hx => ?_
  have : PGComp x := by
    simp only [ofKind, List.mem_filter] at hx
    exact (relOf_eq_true _ _).mp hx.2
  classical
  simp [valOf, this]

theorem holds_iff_finalF (q : Param) (A : Type) [PG.Structure A] [Finite A] :
    (Spec.wellFormed q ⊓ Spec.problem q) A ↔ (finalF q).eval (fun e : Empty => (e.elim : A)) := by
  rw [DecisionProblem.min_holds]
  change A ⊨ wfSentence q ∧ Holds A q ↔ _
  simp only [finalF, eval_and, eval_fo]
  have hwfr : A ⊨ wfSentence q ↔ Formula.Realize (wfSentence q) (fun e : Empty => (e.elim : A)) := by
    show Formula.Realize _ default ↔ _
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  rw [← hwfr]
  refine and_congr_right fun hs => ?_
  have hwf : WF A := (realize_wfSentence q A).mp hs
  obtain ⟨l, hl⟩ := exists_listing hwf.1
  rw [holds_iff_isYes q hl hwf.1]
  simp only [eval_ex, eval_andL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, eval_sub, eval_compsF hl _ hwf.1, IsYes]
  have hG : ∀ c : Fin q.query.sch.length → A,
      graphWFF.eval ((Sum.elim (fun e : Empty => (e.elim : A)) c) ∘ Sum.inl) ↔
        (inst l).graph.WellFormed := by
    intro c
    rw [← eval_graphWFF hl]
    exact iff_of_eq (congrArg _ (funext fun e => e.elim))
  simp only [hG]
  constructor
  · rintro ⟨hGwf, hlen, hin⟩
    rw [tuple_eq] at hlen hin
    rw [List.length_map] at hlen
    refine ⟨fun i => (ofKind (relOf A) l pgComp)[(i : ℕ)]'(by omega), ?_, hGwf, ?_⟩
    · refine List.ext_getElem (by simp [hlen]) fun n h1 h2 => ?_
      simp
    · rw [eval_queryF hl hwf hGwf q.query q.wellFormed]
      convert hin using 2
      refine List.ext_getElem (by simp [hlen]) fun n h1 h2 => ?_
      simp
  · rintro ⟨c, hc, hGwf, hq⟩
    refine ⟨hGwf, ?_, ?_⟩
    · rw [tuple_eq, List.length_map]
      simp only [Function.comp_def, Sum.elim_inr] at hc
      rw [hc, List.length_ofFn]
    · rw [eval_queryF hl hwf hGwf q.query q.wellFormed] at hq
      rw [tuple_eq]
      simp only [Function.comp_def, Sum.elim_inr] at hc hq
      rw [hc, List.map_ofFn]
      exact hq

/-- **The upper bound of Theorem 3.3**: every evaluation problem is in NL. -/
theorem mem_NL (q : Param) : (Spec.wellFormed q ⊓ Spec.problem q) ∈ DescriptiveComplexity.NL :=
  Fml.mem_NL _ (finalF q) fun A _ _ _ => holds_iff_finalF q A

end GQLProof
