import Spec

/-! Preorder token serializations of ordered trees, generic in the label type. -/

namespace PT

open Problem

variable {α β : Type}

/-- Induction principle for ordered trees. -/
theorem OTree.ind {P : OTree α → Prop} (h : ∀ a cs, (∀ c ∈ cs, P c) → P (.node a cs)) :
    ∀ t, P t
  | .node a cs => h a cs (fun c _ => OTree.ind h c)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹c ∈ cs›
  simp_wf
  omega

/-- Preorder serialization: `(label, number of children)` per node. -/
def gtoks : OTree α → List (α × ℕ)
  | .node a cs => (a, cs.length) :: (cs.map gtoks).flatten

theorem gtoks_node (a : α) (cs : List (OTree α)) :
    gtoks (.node a cs) = (a, cs.length) :: (cs.map gtoks).flatten := by
  rw [gtoks]

/-- Sum of the arities of a token list. -/
def ar (L : List (α × ℕ)) : ℕ := (L.map Prod.snd).sum

@[simp] theorem ar_nil : ar ([] : List (α × ℕ)) = 0 := rfl
@[simp] theorem ar_cons (x : α × ℕ) (L : List (α × ℕ)) : ar (x :: L) = x.2 + ar L := by
  simp [ar]
@[simp] theorem ar_append (L M : List (α × ℕ)) : ar (L ++ M) = ar L + ar M := by
  simp [ar]
theorem ar_flatten (Ls : List (List (α × ℕ))) : ar Ls.flatten = (Ls.map ar).sum := by
  induction Ls with
  | nil => simp
  | cons L Ls ih => simp [ih]

theorem gtoks_ne_nil (t : OTree α) : gtoks t ≠ [] := by
  cases t; simp [gtoks_node]

theorem length_gtoks (t : OTree α) : (gtoks t).length = ar (gtoks t) + 1 := by
  induction t using OTree.ind with
  | h a cs ih =>
    rw [gtoks_node]
    simp only [List.length_cons, ar_cons, ar_flatten, List.length_flatten, List.map_map]
    have : ∀ l : List (OTree α), (∀ c ∈ l, (gtoks c).length = ar (gtoks c) + 1) →
        (l.map (List.length ∘ gtoks)).sum = (l.map (ar ∘ gtoks)).sum + l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons c l ih' =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons]
        rw [hl c (by simp), ih' (fun c hc => hl c (by simp [hc]))]
        omega
    rw [this cs ih]
    omega

/-- Proper prefixes of a serialization have at most as many tokens as their arity sum. -/
theorem prefix_le (t : OTree α) :
    ∀ P S, gtoks t = P ++ S → S ≠ [] → P.length ≤ ar P := by
  induction t using OTree.ind with
  | h a cs ih =>
    -- forest statement
    have hF : ∀ (l : List (OTree α)), (∀ c ∈ l, ∀ P S, gtoks c = P ++ S → S ≠ [] →
        P.length ≤ ar P) → ∀ P S, (l.map gtoks).flatten = P ++ S → S ≠ [] →
        P.length + 1 ≤ ar P + l.length := by
      intro l hl
      induction l with
      | nil => intro P S h hS; simp at h; exact absurd h.2 hS
      | cons c l ihl =>
        intro P S h hS
        simp only [List.map_cons, List.flatten_cons] at h
        rcases List.append_eq_append_iff.1 h with ⟨a', hP, h'⟩ | ⟨c', hc, h'⟩
        · -- P = gtoks c ++ a'
          have := ihl (fun c hc => hl c (by simp [hc])) a' S h' hS
          have hlen := length_gtoks c
          subst hP
          simp only [List.length_append, ar_append, List.length_cons]
          omega
        · -- gtoks c = P ++ c'
          rcases c' with _ | ⟨x, c'⟩
          · simp at hc
            have := ihl (fun c hc => hl c (by simp [hc])) [] S (by simpa using h'.symm) hS
            have hlen := length_gtoks c
            subst hc
            simp only [List.length_cons]
            simp at this
            omega
          · have := hl c (by simp) P (x :: c') hc (by simp)
            simp only [List.length_cons]
            omega
    intro P S h hS
    rw [gtoks_node] at h
    rcases P with _ | ⟨x, P⟩
    · simp
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := hF cs ih P S h hS
      simp only [List.length_cons, ar_cons]
      omega

/-- Prefix-freeness of serializations. -/
theorem gtoks_append_inj (t : OTree α) :
    ∀ (t' : OTree α) (x y : List (α × ℕ)), gtoks t ++ x = gtoks t' ++ y → t = t' ∧ x = y := by
  induction t using OTree.ind with
  | h a cs ih =>
    have hF : ∀ (l : List (OTree α)), (∀ c ∈ l, ∀ (t' : OTree α) (x y : List (α × ℕ)),
        gtoks c ++ x = gtoks t' ++ y → c = t' ∧ x = y) →
        ∀ (l' : List (OTree α)) x y, l.length = l'.length →
        (l.map gtoks).flatten ++ x = (l'.map gtoks).flatten ++ y → l = l' ∧ x = y := by
      intro l hl
      induction l with
      | nil =>
        intro l' x y hlen h
        cases l' with
        | nil => simpa using h
        | cons _ _ => simp at hlen
      | cons c l ihl =>
        intro l' x y hlen h
        cases l' with
        | nil => simp at hlen
        | cons c' l' =>
          simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
          obtain ⟨rfl, h2⟩ := hl c (by simp) c' _ _ h
          obtain ⟨rfl, rfl⟩ := ihl (fun c hc => hl c (by simp [hc])) l' x y
            (by simpa using hlen) h2
          exact ⟨rfl, rfl⟩
    intro t' x y h
    obtain ⟨a', cs'⟩ := t'
    rw [gtoks_node, gtoks_node] at h
    simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hl⟩, h⟩ := h
    obtain ⟨rfl, rfl⟩ := hF cs ih cs' x y hl h
    exact ⟨rfl, rfl⟩

theorem gtoks_injective : Function.Injective (gtoks (α := α)) := fun t t' h =>
  (gtoks_append_inj t t' [] [] (by simpa using h)).1


/-! ### Segments of serializations are subtrees -/

theorem subtree?_nil (t : OTree α) : t.subtree? [] = some t := by
  cases t; rfl

theorem subtree?_cons (a : α) (cs : List (OTree α)) (i : ℕ) (p : List ℕ) :
    (OTree.node a cs).subtree? (i :: p) = (cs[i]?).bind (fun c => c.subtree? p) := rfl

theorem replaceAt_nil (t u : OTree α) : t.replaceAt [] u = u := by
  cases t; rfl

theorem replaceAt_cons (a : α) (cs : List (OTree α)) (i : ℕ) (p : List ℕ) (u : OTree α) :
    (OTree.node a cs).replaceAt (i :: p) u = .node a (cs.modify i (fun c => c.replaceAt p u)) :=
  rfl

/-- A segment of the serialization of `t` that serializes a tree `u` is the subtree of `t` at some
position, and replacing that segment is replacing that subtree. -/
theorem seg (t : OTree α) : ∀ (u : OTree α) (A B : List (α × ℕ)),
    gtoks t = A ++ gtoks u ++ B →
      ∃ v, t.subtree? v = some u ∧ ∀ u', gtoks (t.replaceAt v u') = A ++ gtoks u' ++ B := by
  induction t using OTree.ind with
  | h a cs ih =>
    intro u
    have hF : ∀ (l : List (OTree α)), (∀ c ∈ l, ∀ (A B : List (α × ℕ)),
        gtoks c = A ++ gtoks u ++ B → ∃ v, c.subtree? v = some u ∧
          ∀ u', gtoks (c.replaceAt v u') = A ++ gtoks u' ++ B) →
        ∀ A B, (l.map gtoks).flatten = A ++ gtoks u ++ B →
        ∃ i v c, l[i]? = some c ∧ c.subtree? v = some u ∧ ∀ u',
          ((l.modify i (fun c => c.replaceAt v u')).map gtoks).flatten = A ++ gtoks u' ++ B := by
      intro l hl
      induction l with
      | nil =>
        intro A B h
        have := gtoks_ne_nil u
        simp at h
        exact absurd h.2.1 this
      | cons c l ihl =>
        intro A B h
        simp only [List.map_cons, List.flatten_cons, List.append_assoc] at h
        have case1 : ∀ a', A = gtoks c ++ a' → (l.map gtoks).flatten = a' ++ gtoks u ++ B →
            ∃ i v c', (c :: l)[i]? = some c' ∧ c'.subtree? v = some u ∧ ∀ u',
              (((c :: l).modify i (fun c => c.replaceAt v u')).map gtoks).flatten =
                A ++ gtoks u' ++ B := by
          intro a' hA hl'
          obtain ⟨i, v, c', hi, hv, hr⟩ := ihl (fun c hc => hl c (by simp [hc])) a' B hl'
          refine ⟨i + 1, v, c', by simpa using hi, hv, fun u' => ?_⟩
          rw [List.modify_succ_cons]
          simp only [List.map_cons, List.flatten_cons, hr u', hA, List.append_assoc]
        have case2 : ∀ m, gtoks c = A ++ gtoks u ++ m → B = m ++ (l.map gtoks).flatten →
            ∃ i v c', (c :: l)[i]? = some c' ∧ c'.subtree? v = some u ∧ ∀ u',
              (((c :: l).modify i (fun c => c.replaceAt v u')).map gtoks).flatten =
                A ++ gtoks u' ++ B := by
          intro m hc hB
          obtain ⟨v, hv, hr⟩ := hl c (by simp) A m hc
          refine ⟨0, v, c, rfl, hv, fun u' => ?_⟩
          rw [List.modify_zero_cons]
          simp only [List.map_cons, List.flatten_cons, hr u', hB, List.append_assoc]
        rcases List.append_eq_append_iff.1 h with ⟨a', hA, h'⟩ | ⟨c', hc, h2⟩
        · exact case1 a' hA (by rw [h']; simp)
        · rcases List.append_eq_append_iff.1 h2 with ⟨m, hc', hB⟩ | ⟨m, hu, hF'⟩
          · exact case2 m (by rw [hc, hc']; simp) hB
          · rcases m with _ | ⟨y, m⟩
            · simp at hu hF'
              exact case2 [] (by rw [hc, hu]; simp) (by rw [hF']; simp)
            · rcases c' with _ | ⟨x, c'⟩
              · exact case1 [] (by simpa using hc.symm) (by rw [hF', hu]; simp)
              · exfalso
                have h1 := prefix_le u (x :: c') (y :: m) hu (by simp)
                have h2 := prefix_le c A (x :: c') hc (by simp)
                have h3 := length_gtoks c
                rw [hc] at h3
                simp only [List.length_append, ar_append] at h3
                omega
    intro A B h
    rw [gtoks_node] at h
    rcases A with _ | ⟨x, A⟩
    · have h' : gtoks (.node a cs) ++ [] = gtoks u ++ B := by
        rw [gtoks_node]; simpa using h
      obtain ⟨rfl, rfl⟩ := gtoks_append_inj _ _ _ _ h'
      exact ⟨[], subtree?_nil _, fun u' => by simp [replaceAt_nil]⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨i, v, c, hi, hv, hr⟩ := hF cs (fun c hc => ih c hc u) A B (by rw [h]; try simp)
      refine ⟨i :: v, by rw [subtree?_cons, hi]; simpa using hv, fun u' => ?_⟩
      rw [replaceAt_cons, gtoks_node, hr u', List.length_modify]
      simp

/-- The serialization of a subtree is a segment, and replacing the subtree replaces the
segment. -/
theorem seg_rev : ∀ (v : List ℕ) (t u : OTree α), t.subtree? v = some u →
    ∃ A B, gtoks t = A ++ gtoks u ++ B ∧
      ∀ u', gtoks (t.replaceAt v u') = A ++ gtoks u' ++ B
  | [], t, u, h => by
    rw [subtree?_nil] at h
    cases h
    exact ⟨[], [], by simp, fun u' => by simp [replaceAt_nil]⟩
  | i :: p, .node a cs, u, h => by
    rw [subtree?_cons] at h
    obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨A₀, B₀, h₀, hr₀⟩ := seg_rev p c u hp
    have hi : i < cs.length := by
      by_contra hn; rw [List.getElem?_eq_none (by omega)] at hc; cases hc
    have hci : cs[i] = c := by rw [List.getElem?_eq_getElem hi] at hc; exact Option.some.inj hc
    have hcs : cs = cs.take i ++ c :: cs.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i cs]
      rw [List.drop_eq_getElem_cons hi, hci]
    refine ⟨(a, cs.length) :: ((cs.take i).map gtoks).flatten ++ A₀,
      B₀ ++ ((cs.drop (i + 1)).map gtoks).flatten, ?_, fun u' => ?_⟩
    · rw [gtoks_node]
      conv_lhs => rw [hcs]
      simp [h₀, List.length_append]
      omega
    · rw [replaceAt_cons, gtoks_node, List.length_modify, List.modify_eq_take_cons_drop hi, hci]
      simp [hr₀ u']

theorem subtree?_replaceAt : ∀ (v : List ℕ) (t u u' : OTree α), t.subtree? v = some u →
    (t.replaceAt v u').subtree? v = some u'
  | [], t, u, u', _ => by rw [replaceAt_nil, subtree?_nil]
  | i :: p, .node a cs, u, u', h => by
    rw [subtree?_cons] at h
    obtain ⟨c, hc, hp⟩ := Option.bind_eq_some_iff.1 h
    rw [replaceAt_cons, subtree?_cons, List.getElem?_modify, hc]
    simpa using subtree?_replaceAt p c u u' hp

/-! ### Recognizing serializations -/

/-- Whether a token list is the serialization of a single tree. -/
def wf (L : List (α × ℕ)) : Bool :=
  decide (L.length = (L.map Prod.snd).sum + 1) &&
    (List.range L.length).all (fun j => decide (j ≤ ((L.take j).map Prod.snd).sum))

theorem build : ∀ (L : List (α × ℕ)) (p : ℕ), (∀ j < L.length, j < p + ar (L.take j)) →
    L.length = p + ar L → ∃ cs : List (OTree α), cs.length = p ∧ (cs.map gtoks).flatten = L
  | [], p, _, hl => ⟨[], by simp at hl; omega, rfl⟩
  | (a, k) :: L, p, hj, hl => by
    have h0 := hj 0 (by simp)
    simp at h0
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    obtain ⟨ds, hds, hdL⟩ := build L (q + k) (fun j hjL => by
      have := hj (j + 1) (by simp; omega)
      simp only [List.take_succ_cons, ar_cons] at this
      omega) (by simp at hl; omega)
    refine ⟨.node a (ds.take k) :: ds.drop k, by simp; omega, ?_⟩
    simp only [List.map_cons, List.flatten_cons, gtoks_node, List.length_take, List.cons_append]
    rw [show min k ds.length = k by omega, ← List.flatten_append, ← List.map_append,
      List.take_append_drop, hdL]

theorem wf_iff (L : List (α × ℕ)) : wf L = true ↔ ∃ t : OTree α, gtoks t = L := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hl, hj⟩
    obtain ⟨cs, hcs, hL⟩ := build L 1 (fun j hjL => by have := hj j hjL; unfold ar; omega)
      (by unfold ar; omega)
    match cs, hcs with
    | [t], _ => exact ⟨t, by simpa using hL⟩
  · rintro ⟨t, rfl⟩
    refine ⟨by have := length_gtoks t; simpa [ar] using this, fun j hj => ?_⟩
    have := prefix_le t ((gtoks t).take j) ((gtoks t).drop j) (List.take_append_drop _ _).symm
      (by simp; omega)
    have hl : ((gtoks t).take j).length = j := by simp; omega
    unfold ar at this
    rw [hl] at this
    exact this

end PT
