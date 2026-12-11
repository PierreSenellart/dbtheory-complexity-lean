import Spec
import Proof.Fo
import DescriptiveComplexity.OrderWalk

/-!
# Layouts: positions of a word laid out by nested loops over the elements

A layout is a tree whose leaves are positions; `cat` concatenates, `loop i c b` repeats `b` for
every element `a` (in increasing order) satisfying `c`, with coordinate `i` set to `a`. Each
position is identified by its path in the tree together with the final coordinates.
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec

variable (LB : FirstOrder.Language.{0, 0}) (D : ℕ)

/-- A condition on the coordinates: a formula over some of them. -/
structure Cond where
  vars : List (Fin D)
  φ : (LB.sum Language.order).Formula (Fin vars.length)

/-- The letter of a leaf. -/
inductive LSpec
  | const (c : Sym)
  | bitF (K : Kind) (c : Cond LB D)
  | zo (K : Kind) (c : Cond LB D)

/-- Layouts. -/
inductive Lay
  | leaf (s : LSpec LB D)
  | nil
  | cat (a b : Lay)
  | loop (i : Fin D) (c : Cond LB D) (b : Lay)

/-- Steps of a path in a layout. -/
inductive PStep
  | c0 | c1 | lp (i : Fin D)
  deriving DecidableEq

variable {LB D}

/-- The condition as a formula over all the coordinates. -/
def Cond.formula (c : Cond LB D) : (LB.sum Language.order).Formula (Fin D) := c.φ.relabel c.vars.get

section Eval

variable {A : Type} [LB.Structure A] [LinearOrder A]

/-- Evaluation of a condition. -/
def Cond.eval (c : Cond LB D) (x : Fin D → A) : Prop := c.formula.Realize x

open Classical in
/-- The letter of a leaf at given coordinates. -/
noncomputable def LSpec.eval : LSpec LB D → (Fin D → A) → Sym
  | .const c, _ => c
  | .bitF K c, x => .bit K (decide (c.eval x))
  | .zo K c, x => if c.eval x then .one K else .zero K

variable [Fintype A]

/-- The elements in increasing order. -/
noncomputable def els (A : Type) [LinearOrder A] [Fintype A] : List A :=
  (Finset.univ : Finset A).sort (· ≤ ·)

theorem els_pairwise : (els A).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise

theorem mem_els (a : A) : a ∈ els A := by simp [els]

/-- Prepending a step to the path of a position. -/
def pre (s : PStep D) (t : Sym × List (PStep D) × (Fin D → A)) :
    Sym × List (PStep D) × (Fin D → A) := (t.1, s :: t.2.1, t.2.2)

open Classical in
/-- The positions of a layout, with their letters. -/
noncomputable def enum : Lay LB D → (Fin D → A) → List (Sym × List (PStep D) × (Fin D → A))
  | .leaf s, x => [(s.eval x, [], x)]
  | .nil, _ => []
  | .cat a b, x => (enum a x).map (pre .c0) ++ (enum b x).map (pre .c1)
  | .loop i c b, x => ((els A).filter fun a => decide (c.eval (Function.update x i a))).flatMap
      fun a => (enum b (Function.update x i a)).map (pre (.lp i))

/-- The key of a position. -/
def key (P : List (PStep D)) (x : Fin D → A) : List (ℕ ⊕ₗ A) :=
  P.map fun s => match s with
    | .c0 => toLex (Sum.inl 0)
    | .c1 => toLex (Sum.inl 1)
    | .lp i => toLex (Sum.inr (x i))

end Eval

/-- Well-formed layouts: loops bind fresh coordinates, and conditions only read bound ones. -/
def Lay.WF : Lay LB D → Finset (Fin D) → Prop
  | .leaf _, _ => True
  | .nil, _ => True
  | .cat a b, B => a.WF B ∧ b.WF B
  | .loop i c b, B => i ∉ B ∧ (∀ v ∈ c.vars, v ∈ insert i B) ∧ b.WF (insert i B)

section Props

variable {A : Type} [LB.Structure A] [LinearOrder A] [Fintype A]

theorem enum_coord (Ly : Lay LB D) (B : Finset (Fin D)) (hW : Ly.WF B) (x : Fin D → A) :
    ∀ t ∈ enum Ly x, ∀ j ∈ B, t.2.2 j = x j := by
  induction Ly generalizing B x with
  | leaf s => intro t ht j _; simp [enum] at ht; subst ht; rfl
  | nil => intro t ht; simp [enum] at ht
  | cat a b iha ihb =>
    intro t ht j hj
    simp only [enum, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
    · exact iha B hW.1 x t' ht' j hj
    · exact ihb B hW.2 x t' ht' j hj
  | loop i c b ih =>
    intro t ht j hj
    simp only [enum, List.mem_flatMap, List.mem_filter, List.mem_map] at ht
    obtain ⟨a, -, t', ht', rfl⟩ := ht
    have := ih (insert i B) hW.2.2 _ t' ht' j (Finset.mem_insert_of_mem hj)
    simp only [pre]
    rw [this, Function.update_of_ne]
    rintro rfl; exact hW.1 hj

theorem enum_coord_i (i : Fin D) (b : Lay LB D) (B : Finset (Fin D)) (hW : b.WF (insert i B))
    (x : Fin D → A) (a : A) : ∀ t ∈ enum b (Function.update x i a), t.2.2 i = a := by
  intro t ht
  rw [enum_coord b (insert i B) hW _ t ht i (Finset.mem_insert_self i B)]
  simp

theorem key_cons_lt (s : PStep D) (x y : Fin D → A) (P P' : List (PStep D))
    (hs : ∀ (i : Fin D), s = .lp i → x i = y i) (h : key P x < key P' y) :
    key (s :: P) x < key (s :: P') y := by
  rcases s with _ | _ | i
  · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h⟩)
  · exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h⟩)
  · change toLex (Sum.inr (x i)) :: key P x < toLex (Sum.inr (y i)) :: key P' y
    rw [hs i rfl]
    exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h⟩)

/-- **Positions are enumerated in increasing key order.** -/
theorem enum_sorted (Ly : Lay LB D) (B : Finset (Fin D)) (hW : Ly.WF B) (x : Fin D → A) :
    (enum Ly x).Pairwise fun t t' => key t.2.1 t.2.2 < key t'.2.1 t'.2.2 := by
  induction Ly generalizing B x with
  | leaf s => simp [enum]
  | nil => simp [enum]
  | cat a b iha ihb =>
    simp only [enum, List.pairwise_append, List.pairwise_map]
    refine ⟨(iha B hW.1 x).imp fun h => key_cons_lt _ _ _ _ _ (by simp) h,
      (ihb B hW.2 x).imp fun h => key_cons_lt _ _ _ _ _ (by simp) h, ?_⟩
    intro t ht t' ht'
    simp only [List.mem_map] at ht ht'
    obtain ⟨u, -, rfl⟩ := ht
    obtain ⟨u', -, rfl⟩ := ht'
    simp only [pre, key, List.map_cons]
    exact List.cons_lt_cons_iff.mpr (Or.inl (Sum.Lex.inl_lt_inl_iff.mpr (by norm_num)))
  | loop i c b ih =>
    simp only [enum]
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (ih (insert i B) hW.2.2 _).imp_of_mem fun {t t'} ht ht' h => ?_
      apply key_cons_lt _ _ _ _ _ _ h
      rintro i' ⟨⟩
      rw [enum_coord_i i b B hW.2.2 x a t ht, enum_coord_i i b B hW.2.2 x a t' ht']
    · refine ((els_pairwise (A := A)).filter _).imp_of_mem fun {a a'} _ _ haa => ?_
      intro t ht t' ht'
      simp only [List.mem_map] at ht ht'
      obtain ⟨u, hu, rfl⟩ := ht
      obtain ⟨u', hu', rfl⟩ := ht'
      simp only [pre, key, List.map_cons]
      rw [enum_coord_i i b B hW.2.2 x a u hu, enum_coord_i i b B hW.2.2 x a' u' hu']
      exact List.cons_lt_cons_iff.mpr (Or.inl (Sum.Lex.inr_lt_inr_iff.mpr haa))

end Props

/-! ### Membership, letters, and the order formula -/

/-- A finite conjunction. -/
noncomputable def andList {α : Type} : List ((LB.sum Language.order).Formula α) →
    (LB.sum Language.order).Formula α
  | [] => ⊤
  | φ :: l => φ ⊓ andList l

theorem realize_andList {α A : Type} [LB.Structure A] [LinearOrder A] (l : List ((LB.sum Language.order).Formula α))
    (v : α → A) : (andList l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [andList]
  | cons φ l ih => simp [andList, ih]

/-- The domain formula of a path. -/
noncomputable def domF : Lay LB D → List (PStep D) → Finset (Fin D) → (LB.sum Language.order).Formula (Fin D)
  | .leaf _, [], B => andList (((List.finRange D).filter fun j => j ∉ B).map fun j => minF j)
  | .cat a _, .c0 :: P, B => domF a P B
  | .cat _ b, .c1 :: P, B => domF b P B
  | .loop i c b, .lp i' :: P, B => if i' = i then c.formula ⊓ domF b P (insert i B) else ⊥
  | _, _, _ => ⊥

/-- The leaf at the end of a path. -/
def leafSpec : Lay LB D → List (PStep D) → Option (LSpec LB D)
  | .leaf s, [] => some s
  | .cat a _, .c0 :: P => leafSpec a P
  | .cat _ b, .c1 :: P => leafSpec b P
  | .loop _ _ b, .lp _ :: P => leafSpec b P
  | _, _ => none

/-- The leaf paths of a layout. -/
def leafPaths : Lay LB D → List (List (PStep D))
  | .leaf _ => [([] : List (PStep D))]
  | .nil => []
  | .cat a b => (leafPaths a).map (List.cons .c0) ++ (leafPaths b).map (List.cons .c1)
  | .loop i _ b => (leafPaths b).map (List.cons (.lp i))

section Mem

variable {A : Type} [LB.Structure A] [LinearOrder A] [Fintype A]

theorem cond_eval_congr (c : Cond LB D) (x y : Fin D → A) (h : ∀ v ∈ c.vars, x v = y v) :
    c.eval x ↔ c.eval y := by
  unfold Cond.eval Cond.formula
  rw [Formula.realize_relabel, Formula.realize_relabel]
  have : x ∘ c.vars.get = y ∘ c.vars.get := by
    funext k; exact h _ (List.getElem_mem _)
  rw [this]

theorem mem_enum_iff (Ly : Lay LB D) (B : Finset (Fin D)) (hW : Ly.WF B) (m : A)
    (hm : ∀ a, m ≤ a) (x : Fin D → A) (hx : ∀ j ∉ B, x j = m) (P : List (PStep D)) (y : Fin D → A) :
    (∃ c, (c, P, y) ∈ enum Ly x) ↔ (domF Ly P B).Realize y ∧ ∀ j ∈ B, y j = x j := by
  induction Ly generalizing B x P y with
  | leaf s =>
    cases P with
    | nil =>
      have hmem : ∀ c, (c, ([] : List (PStep D)), y) ∈ enum (Lay.leaf s) x ↔ c = s.eval x ∧ y = x := by
        intro c; simp [enum]
      simp only [hmem, domF, realize_andList, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, forall_exists_index, and_imp]
      constructor
      · rintro ⟨c, -, rfl⟩
        refine ⟨fun φ j hj hφ => ?_, fun _ _ => rfl⟩
        subst hφ
        rw [realize_minF]
        intro a
        rw [hx j (by simpa using hj)]
        exact hm a
      · rintro ⟨h1, h2⟩
        refine ⟨_, rfl, ?_⟩
        funext j
        by_cases hj : j ∈ B
        · exact h2 j hj
        · have := h1 _ j (by simpa using hj) rfl
          rw [realize_minF] at this
          rw [hx j hj]; exact le_antisymm (this m) (hm _)
    | cons s' P => simp [enum, domF]
  | nil => simp [enum, domF]
  | cat a b iha ihb =>
    cases P with
    | nil => simp [enum, domF, pre]
    | cons s P =>
      rcases s with _ | _ | i'
      · rw [show domF (Lay.cat a b) (PStep.c0 :: P) B = domF a P B from rfl,
          ← iha B hW.1 x hx P y]
        simp only [enum, List.mem_append, List.mem_map, pre, Prod.mk.injEq]
        constructor
        · rintro ⟨c, ⟨t, ht, h1, h2, h3⟩ | ⟨t, ht, h1, h2, h3⟩⟩
          · obtain ⟨c', P', y'⟩ := t; simp at h2; subst h1 h2 h3; exact ⟨c', ht⟩
          · simp at h2
        · rintro ⟨c, hc⟩; exact ⟨c, Or.inl ⟨_, hc, rfl, rfl, rfl⟩⟩
      · rw [show domF (Lay.cat a b) (PStep.c1 :: P) B = domF b P B from rfl,
          ← ihb B hW.2 x hx P y]
        simp only [enum, List.mem_append, List.mem_map, pre, Prod.mk.injEq]
        constructor
        · rintro ⟨c, ⟨t, ht, h1, h2, h3⟩ | ⟨t, ht, h1, h2, h3⟩⟩
          · simp at h2
          · obtain ⟨c', P', y'⟩ := t; simp at h2; subst h1 h2 h3; exact ⟨c', ht⟩
        · rintro ⟨c, hc⟩; exact ⟨c, Or.inr ⟨_, hc, rfl, rfl, rfl⟩⟩
      · simp [enum, domF, pre]
  | loop i c b ih =>
    cases P with
    | nil => simp [enum, domF, pre]
    | cons s P =>
      rcases s with _ | _ | i'
      · simp [enum, domF, pre]
      · simp [enum, domF, pre]
      · by_cases hii : i' = i
        · subst hii
          simp only [domF, ite_true, Formula.realize_inf]
          have hx' : ∀ (a : A), ∀ j ∉ insert i' B, Function.update x i' a j = m := by
            intro a j hj
            rw [Function.update_of_ne (by rintro rfl; exact hj (Finset.mem_insert_self _ _))]
            exact hx j (fun h => hj (Finset.mem_insert_of_mem h))
          constructor
          · rintro ⟨c', hc'⟩
            simp only [enum, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
              List.mem_map] at hc'
            obtain ⟨a, ⟨-, hca⟩, t, ht, heq⟩ := hc'
            simp only [pre, Prod.mk.injEq, List.cons.injEq, true_and] at heq
            obtain ⟨-, hP, hy⟩ := heq
            have ht' : (t.1, P, y) ∈ enum b (Function.update x i' a) := by
              rw [← hP, ← hy]; exact ht
            obtain ⟨hd, hyy⟩ := (ih (insert i' B) hW.2.2 _ (hx' a) P y).mp ⟨t.1, ht'⟩
            have hya : y i' = a := by rw [hyy i' (Finset.mem_insert_self _ _)]; simp
            refine ⟨⟨?_, hd⟩, fun j hj => ?_⟩
            · rw [← Cond.eval, ← cond_eval_congr c (Function.update x i' a) y (fun v hv => ?_)]
              · exact hca
              · rw [hyy v (hW.2.1 v hv)]
            · have hji : j ≠ i' := by rintro rfl; exact hW.1 hj
              rw [hyy j (Finset.mem_insert_of_mem hj), Function.update_of_ne hji]
          · rintro ⟨⟨hc, hd⟩, hy⟩
            have hy' : ∀ j ∈ insert i' B, y j = Function.update x i' (y i') j := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hjB
              · simp
              · have hji : j ≠ i' := fun h => hW.1 (h ▸ hjB)
                rw [Function.update_of_ne hji]; exact hy j hjB
            obtain ⟨c'', hc''⟩ := (ih (insert i' B) hW.2.2 _ (hx' (y i')) P y).mpr ⟨hd, hy'⟩
            refine ⟨c'', ?_⟩
            simp only [enum, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_map]
            refine ⟨y i', ⟨mem_els _, ?_⟩, _, hc'', rfl⟩
            rw [cond_eval_congr c _ y (fun v hv => (hy' v (hW.2.1 v hv)).symm)]
            exact hc
        · have hd : domF (Lay.loop i c b) (PStep.lp i' :: P) B = ⊥ := by simp [domF, hii]
          rw [hd]
          simp only [Formula.realize_bot, false_and, iff_false, not_exists]
          intro c' hc'
          simp only [enum, List.mem_flatMap, List.mem_map, pre, Prod.mk.injEq,
            List.cons.injEq] at hc'
          obtain ⟨a, -, t, -, -, ⟨h, -⟩, -⟩ := hc'
          injection h with h
          exact hii h.symm

theorem enum_letter (Ly : Lay LB D) (x : Fin D → A) (c : Sym) (P : List (PStep D))
    (y : Fin D → A) (h : (c, P, y) ∈ enum Ly x) : ∃ s, leafSpec Ly P = some s ∧ c = s.eval y := by
  induction Ly generalizing x P with
  | leaf s => simp [enum] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨s, rfl, rfl⟩
  | nil => simp [enum] at h
  | cat a b iha ihb =>
    simp only [enum, List.mem_append, List.mem_map, pre, Prod.mk.injEq] at h
    rcases h with ⟨⟨c', P', y'⟩, ht, rfl, rfl, rfl⟩ | ⟨⟨c', P', y'⟩, ht, rfl, rfl, rfl⟩
    · exact iha x P' ht
    · exact ihb x P' ht
  | loop i cnd b ih =>
    simp only [enum, List.mem_flatMap, List.mem_map, pre, Prod.mk.injEq] at h
    obtain ⟨a, -, ⟨c', P', y'⟩, ht, rfl, rfl, rfl⟩ := h
    exact ih _ P' ht

theorem enum_leafPath (Ly : Lay LB D) (x : Fin D → A) (c : Sym) (P : List (PStep D))
    (y : Fin D → A) (h : (c, P, y) ∈ enum Ly x) : P ∈ leafPaths Ly := by
  induction Ly generalizing x P with
  | leaf s => simp [enum] at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp [leafPaths]
  | nil => simp [enum] at h
  | cat a b iha ihb =>
    simp only [enum, List.mem_append, List.mem_map, pre, Prod.mk.injEq] at h
    rcases h with ⟨⟨c', P', y'⟩, ht, rfl, rfl, rfl⟩ | ⟨⟨c', P', y'⟩, ht, rfl, rfl, rfl⟩
    · simp only [leafPaths, List.mem_append, List.mem_map]; exact Or.inl ⟨P', iha x P' ht, rfl⟩
    · simp only [leafPaths, List.mem_append, List.mem_map]; exact Or.inr ⟨P', ihb x P' ht, rfl⟩
  | loop i cnd b ih =>
    simp only [enum, List.mem_flatMap, List.mem_map, pre, Prod.mk.injEq] at h
    obtain ⟨a, -, ⟨c', P', y'⟩, ht, rfl, rfl, rfl⟩ := h
    simp only [leafPaths, List.mem_map]; exact ⟨P', ih _ P' ht, rfl⟩

end Mem

/-! ### The order formula -/

/-- Comparing the keys of two positions (coordinates `(0, ·)` and `(1, ·)`). -/
noncomputable def keyLtF : List (PStep D) → List (PStep D) →
    (LB.sum Language.order).Formula (Fin 2 × Fin D)
  | [], [] => ⊥
  | [], _ :: _ => ⊤
  | _ :: _, [] => ⊥
  | .c0 :: P, .c0 :: P' => keyLtF P P'
  | .c1 :: P, .c1 :: P' => keyLtF P P'
  | .c0 :: _, .c1 :: _ => ⊤
  | .c1 :: _, .c0 :: _ => ⊥
  | .c0 :: _, .lp _ :: _ => ⊤
  | .c1 :: _, .lp _ :: _ => ⊤
  | .lp _ :: _, .c0 :: _ => ⊥
  | .lp _ :: _, .c1 :: _ => ⊥
  | .lp i :: P, .lp i' :: P' => ltF (0, i) (1, i') ⊔ (Term.equal (Term.var (0, i))
      (Term.var (1, i')) ⊓ keyLtF P P')

theorem realize_keyLtF {A : Type} [LB.Structure A] [LinearOrder A] (P P' : List (PStep D))
    (v : Fin 2 × Fin D → A) :
    (keyLtF (LB := LB) P P').Realize v ↔ key P (fun j => v (0, j)) < key P' (fun j => v (1, j)) := by
  induction P generalizing P' with
  | nil =>
    cases P' with
    | nil => simp [keyLtF, key]
    | cons s P' => simp only [keyLtF, Formula.realize_top, key, List.map_cons, List.map_nil, true_iff];
                   exact List.nil_lt_cons _ _
  | cons s P ih =>
    cases P' with
    | nil => simp only [keyLtF, Formula.realize_bot, key, List.map_nil, false_iff]; exact List.not_lt_nil _
    | cons s' P' =>
      rcases s with _ | _ | i <;> rcases s' with _ | _ | i' <;>
        simp only [keyLtF, key, List.map_cons, Formula.realize_top, Formula.realize_bot,
          Formula.realize_sup, Formula.realize_inf, realize_ltF (L := LB), Formula.realize_equal,
          Term.realize_var, List.cons_lt_cons_iff, ih] <;>
        simp [Sum.Lex.inl_lt_inr, Sum.Lex.inl_lt_inl_iff, Sum.Lex.inr_lt_inr_iff, key]

end FCD
