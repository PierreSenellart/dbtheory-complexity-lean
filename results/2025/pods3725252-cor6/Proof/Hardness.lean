import Proof.Interp

/-!
# Hardness of MCS Counting on binary strings

The interpreted word of a graph `G` spells the strings `S(H(G))` of
`Proof.Comb` for the hypergraph `H(G)` of `Proof.Hyper`, so it has
`#IS(G) + 1` maximal common subsequences (`MCSProof.problem_word`). Counting all
the independent sets of a graph is one-call `#P`-hard
(`DescriptiveComplexity.sharpAllIndependentSets_sharpP_oneCallComplete`), hence so
is MCS Counting, with the post-processing `oracle - 1`.
-/

namespace MCSProof

open FirstOrder Language Structure DescriptiveComplexity List

theorem Sx_append_single : ∀ (l : List Bool) (b : Bool),
    Sx (l ++ [b]) = l.flatMap (fun x => zo x ++ [false, true]) ++ zo b
  | [], _ => rfl
  | x :: l, b => by
    obtain ⟨c, r, h⟩ : ∃ c r, l ++ [b] = c :: r :=
      ⟨(l ++ [b]).head (by simp), (l ++ [b]).tail, (List.cons_head_tail _).symm⟩
    rw [cons_append, h]
    show zo x ++ false :: true :: Sx (c :: r) = _
    rw [← h, Sx_append_single l b]
    simp

section Strings

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] (as : List A)

/-- The enumeration of the vertices of the hypergraph. -/
def vsOf : List (Option (A × Bool)) :=
  as.flatMap (fun w => [some (w, false), some (w, true)]) ++ [none]

theorem length_vsOf : (vsOf as).length = 2 * as.length + 1 := by
  induction as with
  | nil => rfl
  | cons a l ih =>
    simp only [vsOf, length_append, length_flatMap, length_cons, length_nil] at ih ⊢
    simp only [map_cons, sum_cons] at ih ⊢
    omega

theorem Sx_vsOf (e : Option (A × Bool) → Bool) :
    Sx ((vsOf as).map e) = as.flatMap (fun w => zo (e (some (w, false))) ++ [false, true] ++
      zo (e (some (w, true))) ++ [false, true]) ++ zo (e none) := by
  rw [vsOf, map_append, map_flatMap, map_singleton, Sx_append_single, flatMap_assoc]
  simp

theorem word_two (u v : A) : word as u v 2 = Sx ((vsOf as).map (euv GAdj u v)) := by
  rw [Sx_vsOf, word]
  simp only [zblk, euv, Fin.reduceEq, ↓reduceIte, nil_append, zo, Bool.false_eq_true,
    append_nil]
  refine flatMap_congr fun w _ => ?_
  by_cases h1 : w = u ∨ w = v <;> by_cases h2 : w = u ∧ (u = v ∨ ¬GAdj u v) <;>
    simp [e0, e1, h1, h2]

theorem word_one (u v : A) : word as u v 1 = Sx ((vsOf as).map ez) := by
  rw [Sx_vsOf, word]
  simp [e0, e1, ez, zblk, zo]

theorem word_zero (u v : A) : word as u v 0 = ab (2 * as.length + 1) := by
  rw [word]
  simp only [e0, e1, Fin.reduceEq, false_and, decide_false, zo, Bool.false_eq_true,
    ↓reduceIte, nil_append, zblk]
  induction as with
  | nil => rfl
  | cons a l ih =>
    rw [flatMap_cons, append_assoc, ih]
    rfl

end Strings

section Count

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

theorem exists_sorted [Finite A] : ∃ as : List A, as.Pairwise (· < ·) ∧ ∀ x, x ∈ as := by
  let := Fintype.ofFinite A
  refine ⟨(Finset.univ : Finset A).sort (· ≤ ·), ?_, fun x => by simp⟩
  have h1 := Finset.pairwise_sort (Finset.univ : Finset A) (· ≤ ·)
  have h2 := Finset.sort_nodup (Finset.univ : Finset A) (· ≤ ·)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

theorem nodup_vsOf {as : List A} (has : as.Pairwise (· < ·)) : (vsOf as).Nodup := by
  rw [vsOf, nodup_append]
  refine ⟨?_, nodup_singleton _, ?_⟩
  · rw [nodup_flatMap]
    refine ⟨fun w _ => by simp, has.imp fun {a b} h => ?_⟩
    simp only [Function.onFun, disjoint_cons_left, mem_cons, Option.some.injEq, Prod.mk.injEq,
      mem_singleton, disjoint_singleton, not_or]
    have := ne_of_lt h
    tauto
  · intro a ha b hb
    simp only [mem_singleton] at hb
    subst hb
    simp only [mem_flatMap, mem_cons, mem_singleton] at ha
    obtain ⟨x, _, ha⟩ := ha
    rcases ha with rfl | rfl | ha <;> simp_all

theorem mem_vsOf {as : List A} (hall : ∀ x, x ∈ as) (x : Option (A × Bool)) : x ∈ vsOf as := by
  rcases x with _ | ⟨w, b⟩
  · simp [vsOf]
  · simp only [vsOf, mem_append, mem_flatMap, mem_cons, Option.some.injEq, Prod.mk.injEq,
      mem_singleton, reduceCtorEq, or_false]
    refine Or.inl ⟨w, hall w, ?_⟩
    cases b <;> simp

/-- The hyperedges, as lists. -/
noncomputable def esOf (as : List A) : List (List Bool) :=
  (gEdges GAdj (as ×ˢ as)).map fun e => (vsOf as).map e

theorem isCommon_iff [Nonempty A] {as : List A} (has : as.Pairwise (· < ·)) (hall : ∀ x, x ∈ as)
    (X : List Bool) :
    Spec.IsCommon (Word A) X ↔ Problem.IsCommonSubseq (strs (vsOf as).length (esOf as)) X := by
  rw [common_iff, length_vsOf]
  have hsub : ∀ u v k, Spec.SubseqOf X (dlm u v k) ↔ X <+ word as u v k :=
    fun u v k => subseqOf_dlm as has hall u v k X
  simp only [esOf, gEdges, map_cons, mem_cons, mem_map, forall_eq_or_imp, mem_product,
    forall_exists_index, and_imp]
  obtain ⟨a⟩ := ‹Nonempty A›
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← word_zero as a a, ← hsub]; exact h _ (delim_dlm _ _ _)
    · rw [← word_one as a a, ← hsub]; exact h _ (delim_dlm _ _ _)
    · intro l e p _ he hl
      subst he hl
      rw [← word_two as p.1 p.2, ← hsub]; exact h _ (delim_dlm _ _ _)
  · rintro ⟨h0, h1, h2⟩ s hs
    rw [eq_dlm hs, hsub]
    generalize s.1.1.1 = k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
    rcases hk with rfl | rfl | rfl
    · rw [word_zero]; exact h0
    · rw [word_one]; exact h1
    · rw [word_two]; exact h2 _ _ (_, _) (mem_product.mpr ⟨hall _, hall _⟩) rfl rfl

/-- **The count of the interpreted word**: one more than the number of
independent sets of the graph. -/
theorem problem_word [Finite A] [Nonempty A] :
    Spec.problem (Word A) = Nat.card {W : A → Prop // IndepSet GAdj W} + 1 := by
  obtain ⟨as, has, hall⟩ := exists_sorted (A := A)
  rw [Spec.count_eq (Word A) _ (isCommon_iff has hall)]
  have hne : as ≠ [] := by
    obtain ⟨a⟩ := ‹Nonempty A›
    intro h; have := hall a; rw [h] at this; simp at this
  have hm : 2 ≤ (vsOf as).length := by
    rw [length_vsOf]
    have : 0 < as.length := length_pos_iff.mpr hne
    omega
  have hlen : ∀ e ∈ esOf as, e.length = (vsOf as).length := by
    intro e he
    simp only [esOf, mem_map] at he
    obtain ⟨_, _, rfl⟩ := he
    simp
  have hcov : ∀ i (h : i < (vsOf as).length), ∃ e ∈ esOf as, ∃ h' : i < e.length, e[i] = false := by
    intro i hi
    obtain ⟨a⟩ := ‹Nonempty A›
    cases hx : (vsOf as)[i] with
    | none =>
      refine ⟨(vsOf as).map (euv GAdj a a), ?_, by simpa using hi, ?_⟩
      · simp only [esOf, gEdges, map_cons, mem_cons, mem_map]
        exact Or.inr ⟨_, ⟨(a, a), mem_product.mpr ⟨hall a, hall a⟩, rfl⟩, rfl⟩
      · simp [hx, euv]
    | some y =>
      refine ⟨(vsOf as).map ez, ?_, by simpa using hi, ?_⟩
      · simp [esOf, gEdges]
      · simp [hx, ez]
  rw [count_eq hm hlen hcov, esOf, card_MISL_eq (nodup_vsOf has) (mem_vsOf hall),
    card_MISF_eq (fun p => mem_product.mpr ⟨hall p.1, hall p.2⟩)]

end Count

/-! ### The reduction -/

theorem dom_nonempty_aux (A : Type) [Language.graph.Structure A] [LinearOrder A] (a : A) :
    (mcsInterp.domFormula ((0, 0, 0) : Tg)).Realize (fun _ : Fin 3 => a) :=
  (realize_domF (A := A) (0, 0, 0) (fun _ => a)).mpr (by simp [domP])

/-- **Counting the independent sets of a graph reduces, with one call, to MCS
Counting on binary strings.** -/
noncomputable def sharpAllIndependentSets_oneCall_mcs :
    SharpAllIndependentSets ≤ᶜ[≤] Spec.problem.restrict Spec.wfSentence where
  Tag := Tg
  dim := 3
  toRelInterpretation := mcsInterp
  dom_nonempty := fun A _ _ _ _ =>
    ⟨(0, 0, 0), fun _ => Classical.arbitrary A, dom_nonempty_aux A _⟩
  post := .sub .oracle (.poly (.num 1))
  correct := fun A _ _ _ _ => by
    change SharpAllIndependentSets A =
      (Spec.problem.restrict Spec.wfSentence) (Word A) - 1
    rw [CountingProblem.restrict_of_realize _ _ _ (Spec.realize_wfSentence.mpr word_isWF),
      problem_word, sharpAllIndependentSets_apply]
    rfl

/-- **MCS Counting on binary strings is one-call `#P`-hard.** -/
theorem mcs_oneCallHard : SharpP.OneCallHard (Spec.problem.restrict Spec.wfSentence) :=
  CountingClass.OneCallHard.of_oneCall sharpAllIndependentSets_oneCall_mcs
    sharpAllIndependentSets_sharpP_oneCallComplete.oneCallHard

end MCSProof
