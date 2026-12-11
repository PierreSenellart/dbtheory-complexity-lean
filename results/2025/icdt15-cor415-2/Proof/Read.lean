import Proof.Rels
import Proof.ListAux

/-!
# Reading the tree of the instance off the interpreted structure
-/

set_option linter.unusedSectionVars false

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Spec

variable {A : Type} [Language.satPair.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-! ## Basic facts -/

/-- The minimum of `A`. -/
noncomputable def mn (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : A :=
  Finset.univ.min' Finset.univ_nonempty

theorem isMin_mn : IsMinP (mn A) := fun z => Finset.min'_le _ _ (Finset.mem_univ z)

theorem eq_of_isMin {x y : A} (hx : IsMinP x) (hy : IsMinP y) : x = y :=
  le_antisymm (hx y) (hy x)

theorem eq_mn {x : A} (hx : IsMinP x) : x = mn A := eq_of_isMin hx isMin_mn

/-- An element of the interpreted structure. -/
def mkE (t : Tg) (w : Fin 5 → A) (h : DomSpec t w) : E A := ⟨(t, w), (dom_iff t w).mpr h⟩

@[simp] theorem mkE_val (t : Tg) (w : Fin 5 → A) (h : DomSpec t w) :
    (mkE t w h).1 = (t, w) := rfl

open Classical in
/-- The element `(t, w)`, if it is in the domain. -/
noncomputable def toE (t : Tg) (w : Fin 5 → A) : Option (E A) :=
  if h : DomSpec t w then some (mkE t w h) else none

theorem toE_isSome (t : Tg) (w : Fin 5 → A) : (toE t w).isSome ↔ DomSpec t w := by
  unfold toE; split_ifs with h <;> simp [h]

theorem mem_toE {t : Tg} {w : Fin 5 → A} {e : E A} : e ∈ toE t w ↔ e.1 = (t, w) := by
  unfold toE
  split_ifs with h
  · simp only [Option.mem_def, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro he; exact Subtype.ext he.symm
  · simp only [Option.mem_def, reduceCtorEq, false_iff]
    intro he
    have := e.dom
    rw [he] at this
    exact h this

theorem ltR_mkE {t t' : Tg} {w w' : Fin 5 → A} (h : DomSpec t w) (h' : DomSpec t' w') :
    LtR (mkE t w h) (mkE t' w' h') ↔ LtSpec t w t' w' := ltR_iff _ _

theorem E.ext' {e e' : E A} (h : e.1 = e'.1) : e = e' := Subtype.ext h

theorem hasLabel_iff (e : E A) (k : Kind) (b : Bool) (hk : kindOf e.1.1 = k)
    (hb : OneSpec e.1.1 e.1.2 ↔ b = true) : HasLabel e k b :=
  ⟨fun k' => by rw [kindR_iff, hk]; exact eq_comm, by rw [oneR_iff, hb]⟩

/-- The tuple `(w 0, w 1, w 2, m, m)`. -/
noncomputable def c5 (w : Fin 3 → A) : Fin 5 → A := ![w 0, w 1, w 2, mn A, mn A]

/-- The constant tuple `m`. -/
noncomputable def cm (A : Type) [LinearOrder A] [Fintype A] [Nonempty A] : Fin 5 → A :=
  fun _ => mn A

theorem allMin_cm : AllMin (cm A) := fun _ => isMin_mn

theorem eq_cm {w : Fin 5 → A} (h : AllMin w) : w = cm A := funext fun i => eq_mn (h i)

theorem w3_c5 (w : Fin 3 → A) : w3 (c5 w) = w := by
  funext i; fin_cases i <;> rfl

theorem eq_c5 {w : Fin 5 → A} (h3 : IsMinP (w 3)) (h4 : IsMinP (w 4)) : w = c5 (w3 w) := by
  funext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · exact eq_mn h3
  · exact eq_mn h4

theorem eq_of_same3 {w w' : Fin 5 → A} (h : Same3 w w') (h3 : w 3 = w' 3) (h4 : w 4 = w' 4) :
    w = w' := by
  funext i; fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · exact h3
  · exact h4

theorem same3_refl (w : Fin 5 → A) : Same3 w w := ⟨rfl, rfl, rfl⟩

theorem Same3.symm {w w' : Fin 5 → A} (h : Same3 w w') : Same3 w' w :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Same3.trans {w w' w'' : Fin 5 → A} (h : Same3 w w') (h' : Same3 w' w'') : Same3 w w'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

/-! ## Leaves -/

theorem no_child_nbit (e c : E A) {k g i} (h : e.1.1 = .nbit k g i) : ¬ ChildR c e := by
  rw [childR_iff, h]
  obtain ⟨⟨t, w⟩, _⟩ := c
  cases t <;> simp [ChildSpec]

theorem no_child_abit (e c : E A) {k g j σ} (h : e.1.1 = .abit k g j σ) : ¬ ChildR c e := by
  rw [childR_iff, h]
  obtain ⟨⟨t, w⟩, _⟩ := c
  cases t <;> simp [ChildSpec]

theorem read_nbit (e : E A) {k g i} (h : e.1.1 = .nbit k g i) :
    ReadTree e (.node .bit ((atomName g (w3 e.1.2)).testBit i) []) :=
  readTree_leaf (hasLabel_iff e _ _ (by rw [h]; rfl) (by rw [h]; rfl))
    (fun c => no_child_nbit e c h)

open Classical in
theorem read_abit (e : E A) {k g j σ} (h : e.1.1 = .abit k g j σ) :
    ReadTree e (.node .bit (decide (mkV σ (e.1.2 3) (e.1.2 4) = target g j (w3 e.1.2))) []) :=
  readTree_leaf (hasLabel_iff e _ _ (by rw [h]; rfl) (by rw [h]; simp [OneSpec]))
    (fun c => no_child_abit e c h)

/-! ## Global facts on `lt` -/

theorem treeRel_child_iff (u' u : U CT) :
    treeRel CT Rel.child ![u', u] = true ↔ ∃ i, u'.1 = i :: u.1 :=
  childR_U u' u

theorem treeRel_lt_iff (u' u : U CT) :
    treeRel CT Rel.lt ![u', u] = true ↔ ∃ p i j, u'.1 = i :: p ∧ u.1 = j :: p ∧ i < j :=
  ltR_U u' u

theorem lt_asymm' (e e' : E A) (h : LtR e e') : ¬ LtR e' e := by
  rw [ltR_iff] at h ⊢
  obtain ⟨⟨t, w⟩, _⟩ := e
  obtain ⟨⟨t', w'⟩, _⟩ := e'
  cases t <;> cases t' <;> simp only [LtSpec] at h ⊢ <;> try (simp_all; done)
  · rw [treeRel_lt_iff] at h ⊢
    rintro ⟨p, i, j, h1, h2, h3⟩
    obtain ⟨p', i', j', h1', h2', h3'⟩ := h
    rw [h1] at h2'; rw [h2] at h1'
    simp only [List.cons.injEq] at h1' h2'
    omega
  · rintro ⟨-, h2⟩
    exact lt_asymm h.2 h2
  · rintro ⟨-, -, h2, -⟩
    exact lt_asymm h.2.2.1 h2
  · rintro ⟨-, -, h2, -⟩
    exact lt_asymm h.2.2.1 h2
  · rintro ⟨-, -, -, -, h2⟩
    exact lt_asymm h.2.2.2.2 h2

/-! ## Numbers -/

theorem bits_two_pow (r : ℕ) : (2 ^ r).bits = List.replicate r false ++ [true] := by
  induction r with
  | zero => simp [Nat.one_bits]
  | succ r ih =>
    rw [pow_succ, mul_comm, Nat.bit0_bits _ (by positivity), ih]
    simp [List.replicate_succ]

theorem bitsOf_nm (s : Bool) (i : Fin 5) :
    bitsOf (nm s i) = (List.finRange 5).map fun j : Fin 5 => (nm s i).testBit j.val := by
  revert s i; decide

theorem atomName_eq (g : Fin 6) (w : Fin 3 → A) : ∃ s i, atomName g w = nm s i := by
  unfold atomName; split_ifs <;> exact ⟨_, _, rfl⟩

theorem bitsOf_atomName (g : Fin 6) (w : Fin 3 → A) :
    bitsOf (atomName g w) = (List.finRange 5).map fun j : Fin 5 => (atomName g w).testBit j.val := by
  obtain ⟨s, i, h⟩ := atomName_eq g w
  rw [h, bitsOf_nm]

theorem vList_sorted : (vList (A := A)).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise

theorem aList_sorted : (aList (A := A)).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise

theorem mem_map_mkE {ι : Type} (l : List ι) (t : ι → Tg) (wf : ι → Fin 5 → A)
    (hd : ∀ i, DomSpec (t i) (wf i)) (c : E A) :
    c ∈ l.map (fun i => mkE (t i) (wf i) (hd i)) ↔ ∃ i ∈ l, c.1 = (t i, wf i) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, he⟩; exact ⟨i, hi, E.ext' he.symm⟩

theorem mem_filterMap_toE {ι : Type} (l : List ι) (t : ι → Tg) (wf : ι → Fin 5 → A) (c : E A) :
    c ∈ l.filterMap (fun i => toE (t i) (wf i)) ↔ ∃ i ∈ l, c.1 = (t i, wf i) := by
  simp only [List.mem_filterMap, ← Option.mem_def, mem_toE]

theorem read_name (e : E A) {k g} (h : e.1.1 = .name k g) :
    ReadTree e (numT (atomName g (w3 e.1.2))) := by
  have hdom : AtomDom g e.1.2 := by have := e.dom; rw [h] at this; exact this
  let l : List (E A) := (List.finRange 5).map fun i => mkE (.nbit k g i) e.1.2 hdom
  refine readTree_of_list (l := l) (hasLabel_iff _ _ _ (by rw [h]; rfl) (by rw [h]; simp [OneSpec]))
    (fun c => ?_) ?_ (fun c _ d _ => lt_asymm' c d) ?_
  · have hcd := c.dom
    rw [childR_iff, h]
    rw [show c ∈ l ↔ _ from mem_map_mkE (List.finRange 5) (fun i => .nbit k g i) (fun _ => e.1.2)
      (fun _ => hdom) c]
    generalize c.1 = p at hcd ⊢
    obtain ⟨tc, wc⟩ := p
    cases tc <;> simp only [ChildSpec, false_iff, reduceCtorEq, Prod.mk.injEq, false_and,
      and_false, exists_false, not_false_eq_true]
    rename_i k' g' i'
    simp only [List.mem_finRange, true_and, Tg.nbit.injEq]
    constructor
    · rintro ⟨rfl, rfl, h3⟩
      refine ⟨i', ⟨rfl, rfl, rfl⟩, ?_⟩
      exact eq_of_same3 h3 (eq_of_isMin hcd.2.1 hdom.2.1) (eq_of_isMin hcd.2.2 hdom.2.2)
    · rintro ⟨i, ⟨rfl, rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl, same3_refl _⟩
  · simp only [l, List.pairwise_map]
    refine (List.pairwise_lt_finRange 5).imp fun {i i'} hii => ?_
    rw [ltR_iff]
    exact ⟨rfl, rfl, hii, same3_refl _⟩
  · rw [bitsOf_atomName, List.map_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun i _ => ?_
    exact read_nbit _ rfl

open Classical in
theorem read_arg (e : E A) {k g j} (h : e.1.1 = .arg k g j) :
    ReadTree e (numT (varNum (target g j (w3 e.1.2)))) := by
  have hdom : j.val < arity g ∧ AtomDom g e.1.2 := by
    have := e.dom; rw [h] at this; exact this
  let w := e.1.2
  let cw : V A → Fin 5 → A := fun v =>
    ![w 0, w 1, w 2, (ofLex (ofLex v).2).1, (ofLex (ofLex v).2).2]
  have hw3 : ∀ v, w3 (cw v) = w3 w := fun v => by funext i; fin_cases i <;> rfl
  have hmk : ∀ v, mkV (ofLex v).1 (cw v 3) (cw v 4) = v := fun v => (mkV_surj v).symm
  let f : V A → Option (E A) := fun v => toE (.abit k g j (ofLex v).1) (cw v)
  let l : List (E A) := vList.filterMap f
  have hf : ∀ v, (f v).isSome ↔ v ≤ target g j (w3 w) := by
    intro v
    simp only [f, toE_isSome, DomSpec, hw3, hmk]
    exact ⟨fun h => h.2.2, fun h => ⟨hdom.1, hdom.2.1, h⟩⟩
  refine readTree_of_list (l := l) (hasLabel_iff _ _ _ (by rw [h]; rfl) (by rw [h]; simp [OneSpec]))
    (fun c => ?_) ?_ (fun c _ d _ => lt_asymm' c d) ?_
  · rw [childR_iff, h]
    rw [show c ∈ l ↔ _ from mem_filterMap_toE vList (fun v => .abit k g j (ofLex v).1) cw c]
    generalize c.1 = p
    obtain ⟨tc, wc⟩ := p
    cases tc <;> simp only [ChildSpec, false_iff, reduceCtorEq, Prod.mk.injEq, false_and,
      and_false, exists_false, not_false_eq_true]
    rename_i k' g' j' σ
    simp only [Tg.abit.injEq]
    constructor
    · rintro ⟨rfl, rfl, rfl, h3⟩
      refine ⟨mkV σ (wc 3) (wc 4), mem_vList _, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      exact eq_of_same3 h3 rfl rfl
    · rintro ⟨v, -, ⟨rfl, rfl, rfl, -⟩, rfl⟩
      exact ⟨rfl, rfl, rfl, same3_refl _⟩
  · refine List.Pairwise.filterMap f (fun v v' hvv e he e' he' => ?_)
      vList_sorted
    rw [← Option.mem_def, mem_toE] at he he'
    rw [ltR_iff, he, he']
    refine ⟨rfl, rfl, rfl, same3_refl _, ?_⟩
    rw [hmk, hmk]
    exact hvv
  · simp only [numT, varNum]
    have hb : bitsOf (2 ^ vList.idxOf (target g j (w3 w))) =
        (vList.filter fun v => decide (v ≤ target g j (w3 w))).map
          (fun v => decide (v = target g j (w3 w))) := by
      rw [filter_le_map_eq _ vList_sorted (mem_vList _)]
      simp only [bitsOf, pow_eq_zero_iff', OfNat.ofNat_ne_zero, ne_eq, false_and, ↓reduceIte]
      exact bits_two_pow _
    rw [hb, List.map_map]
    refine forall₂_filterMap f _ _ vList (fun v _ => by rw [hf]; simp) (fun v _ e he => ?_)
    rw [mem_toE] at he
    have := read_abit e (k := k) (g := g) (j := j) (σ := (ofLex v).1) (by rw [he])
    rw [he] at this
    simp only [Function.comp, hw3, hmk] at this ⊢
    exact this

/-! ## Atoms and queries -/

theorem read_atom (e : E A) {k g} (h : e.1.1 = .atom k g) :
    ReadTree e (atomT (atomOf g (w3 e.1.2))) := by
  have hdom : AtomDom g e.1.2 := by have := e.dom; rw [h] at this; exact this
  let w := e.1.2
  let hd : E A := mkE (.name k g) w hdom
  let args : List (E A) := (List.finRange 3).filterMap fun j => toE (.arg k g j) w
  refine readTree_of_list (l := hd :: args)
    (hasLabel_iff _ _ _ (by rw [h]; rfl) (by rw [h]; simp [OneSpec]))
    (fun c => ?_) ?_ (fun c _ d _ => lt_asymm' c d) ?_
  · have hcd := c.dom
    rw [childR_iff, h, List.mem_cons]
    rw [show c ∈ args ↔ _ from mem_filterMap_toE (List.finRange 3) (fun j => .arg k g j)
      (fun _ => w) c]
    rw [show c = hd ↔ c.1 = (.name k g, w) from ⟨fun h => h ▸ rfl, fun h => E.ext' h⟩]
    generalize c.1 = p at hcd ⊢
    obtain ⟨tc, wc⟩ := p
    cases tc <;> simp only [ChildSpec, false_iff, reduceCtorEq, Prod.mk.injEq, false_and,
      and_false, exists_false, not_false_eq_true, false_or, or_false]
    · rename_i k' g'
      simp only [Tg.name.injEq]
      constructor
      · rintro ⟨rfl, rfl, h3⟩
        exact ⟨⟨rfl, rfl⟩, eq_of_same3 h3 (eq_of_isMin hcd.2.1 hdom.2.1)
          (eq_of_isMin hcd.2.2 hdom.2.2)⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl, same3_refl _⟩
    · rename_i k' g' j'
      simp only [Tg.arg.injEq, List.mem_finRange, true_and]
      constructor
      · rintro ⟨rfl, rfl, h3⟩
        exact ⟨j', ⟨rfl, rfl, rfl⟩, eq_of_same3 h3 (eq_of_isMin hcd.2.2.1 hdom.2.1)
          (eq_of_isMin hcd.2.2.2 hdom.2.2)⟩
      · rintro ⟨j, ⟨rfl, rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl, same3_refl _⟩
  · refine List.pairwise_cons.mpr ⟨fun a ha => ?_, ?_⟩
    · rw [show a ∈ args ↔ _ from mem_filterMap_toE (List.finRange 3) (fun j => .arg k g j)
        (fun _ => w) a] at ha
      obtain ⟨j, -, hj⟩ := ha
      rw [ltR_iff, hj]
      exact ⟨rfl, rfl, same3_refl _⟩
    · refine List.Pairwise.filterMap _ (fun j j' hjj e he e' he' => ?_)
        (List.pairwise_lt_finRange 3)
      rw [← Option.mem_def, mem_toE] at he he'
      rw [ltR_iff, he, he']
      exact ⟨rfl, rfl, hjj, same3_refl _⟩
  · simp only [atomT, atomOf, List.map_cons, List.map_map]
    refine List.Forall₂.cons (read_name hd rfl) ?_
    refine forall₂_filterMap _ _ _ _ (fun j _ => ?_) (fun j _ e he => ?_)
    · rw [toE_isSome]
      simp only [DomSpec, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hdom⟩⟩
    · rw [mem_toE] at he
      have := read_arg e (k := k) (g := g) (j := j) (by rw [he])
      rw [he] at this
      exact this

open Classical in
theorem read_cq (e : E A) {k} (h : e.1.1 = .cq k) :
    ReadTree e (cqT (if k then .cand else .qry) (query A)) := by
  let l : List (E A) := aList.filterMap fun a => toE (.atom k (aG a)) (c5 (aW a))
  refine readTree_of_list (l := l)
    (hasLabel_iff _ _ _ (by rw [h]; rfl) (by rw [h]; simp [OneSpec]))
    (fun c => ?_) ?_ (fun c _ d _ => lt_asymm' c d) ?_
  · have hcd := c.dom
    rw [childR_iff, h]
    rw [show c ∈ l ↔ _ from mem_filterMap_toE aList (fun a => .atom k (aG a))
      (fun a => c5 (aW a)) c]
    generalize c.1 = p at hcd ⊢
    obtain ⟨tc, wc⟩ := p
    cases tc <;> simp only [ChildSpec, false_iff, reduceCtorEq, Prod.mk.injEq, false_and,
      and_false, exists_false, not_false_eq_true]
    rename_i k' g'
    simp only [Tg.atom.injEq]
    constructor
    · rintro rfl
      refine ⟨mkA g' (wc 0) (wc 1) (wc 2), mem_aList _, ⟨rfl, rfl⟩, ?_⟩
      exact eq_c5 hcd.2.1 hcd.2.2
    · rintro ⟨a, -, ⟨rfl, -⟩, -⟩
      rfl
  · refine List.Pairwise.filterMap _ (fun a a' haa e he e' he' => ?_) aList_sorted
    rw [← Option.mem_def, mem_toE] at he he'
    rw [ltR_iff, he, he']
    refine ⟨rfl, ?_⟩
    exact haa
  · simp only [cqT, query, List.map_nil, List.nil_append, body, List.map_map]
    refine forall₂_filterMap _ _ _ _ (fun a _ => ?_) (fun a _ e he => ?_)
    · rw [toE_isSome]
      simp only [DomSpec, AtomDom, w3_c5, decide_eq_true_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, isMin_mn, isMin_mn⟩⟩
    · rw [mem_toE] at he
      have := read_atom e (k := k) (g := aG a) (by rw [he])
      rw [he] at this
      simp only [w3_c5] at this
      exact this

/-! ## The constant part and the root -/

theorem U.ne_nil_child (u : U CT) (i : Fin u.label.children.length) : (u.child i).1 ≠ [] := by
  simp [U.child]

/-- The element of a node of the constant part. -/
noncomputable def cstE (u : U CT) (h : u.1 ≠ []) : E A := mkE (.cst u) (cm A) ⟨h, allMin_cm⟩

theorem getElem_of_eq' {l l' : List T} (h : l = l') {i : ℕ} (h1 : i < l.length)
    (h2 : i < l'.length) : l[i] = l'[i] := by subst h; rfl

theorem read_cst : ∀ (s : T) (e : E A) (u : U CT), e.1.1 = .cst u → u.label = s → ReadTree e s
  | .node kd b cs, e, u, h, hu => by
    have hdom : u.1 ≠ [] ∧ AllMin e.1.2 := by have := e.dom; rw [h] at this; exact this
    have hlen : u.label.children.length = cs.length := by rw [hu]; rfl
    let l : List (E A) := (List.finRange u.label.children.length).map fun i =>
      cstE (u.child i) (U.ne_nil_child u i)
    refine readTree_of_list (l := l)
      (hasLabel_iff _ _ _ (by rw [h, kindOf, hu]; rfl) (by rw [h, OneSpec, hu]; rfl))
      (fun c => ?_) ?_ (fun c _ d _ => lt_asymm' c d) ?_
    · have hcd := c.dom
      rw [childR_iff, h]
      rw [show c ∈ l ↔ _ from mem_map_mkE _ (fun i => .cst (u.child i)) (fun _ => cm A)
        (fun i => ⟨U.ne_nil_child u i, allMin_cm⟩) c]
      generalize c.1 = p at hcd ⊢
      obtain ⟨tc, wc⟩ := p
      cases tc <;> simp only [ChildSpec, false_iff, reduceCtorEq, Prod.mk.injEq, false_and,
        and_false, exists_false, not_false_eq_true]
      rename_i u'
      rw [treeRel_child_iff]
      simp only [List.mem_finRange, true_and, Tg.cst.injEq]
      constructor
      · rintro ⟨i, hi⟩
        have hi' := U.lt_length_of_cons u u' hi
        exact ⟨⟨i, hi'⟩, Subtype.ext hi, eq_cm hcd.2⟩
      · rintro ⟨i, rfl, -⟩
        exact ⟨i.1, rfl⟩
    · simp only [l, List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp fun {i j} hij => ?_
      rw [ltR_iff]
      change treeRel CT Rel.lt ![u.child i, u.child j] = true
      rw [treeRel_lt_iff]
      exact ⟨u.1, i.1, j.1, rfl, rfl, hij⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp [l, hlen], fun i h1 h2 => ?_⟩
      have hi : i < u.label.children.length := by simpa [l] using h1
      simp only [l, List.get_eq_getElem, List.getElem_map, List.getElem_finRange]
      have hl : (u.child ⟨i, hi⟩).label = cs[i] :=
        (U.label_child u ⟨i, hi⟩).trans (getElem_of_eq' (congrArg T.children hu) _ _)
      exact read_cst cs[i] _ (u.child ⟨i, hi⟩) rfl hl
termination_by s => s
decreasing_by exact T.sizeOf_lt _ _ _ (List.getElem_mem _)

/-- The two root children of the constant part. -/
def u0 : U CT := ⟨[0], rfl⟩
/-- The second root child of the constant part. -/
def u1 : U CT := ⟨[1], rfl⟩

theorem u0_label : u0.label = exT .pos (exE false) := rfl
theorem u1_label : u1.label = exT .neg (exE true) := rfl

/-- The root element. -/
noncomputable def rootE : E A := mkE .root (cm A) allMin_cm
/-- The query or candidate element. -/
noncomputable def cqE (k : Bool) : E A := mkE (.cq k) (cm A) allMin_cm

theorem cst_root_child (u : U CT) (h : u.1.length = 1) : u = u0 ∨ u = u1 := by
  obtain ⟨l, hl⟩ := u
  rcases l with _ | ⟨i, _ | ⟨j, t⟩⟩
  · simp at h
  · have : i < 2 := by
      by_contra hi
      simp [T.getR, CT] at hl
      omega
    interval_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp at h

theorem read_root (e : E A) (h : e.1.1 = .root) : ReadTree e (toTree (inst A)) := by
  have hdom : AllMin e.1.2 := by have := e.dom; rw [h] at this; exact this
  let l : List (E A) := [cqE false, cstE u0 (by simp [u0]), cstE u1 (by simp [u1]), cqE true]
  refine readTree_of_list (l := l)
    (hasLabel_iff _ _ _ (by rw [h]; rfl) (by rw [h]; simp [OneSpec]))
    (fun c => ?_) ?_ (fun c _ d _ => lt_asymm' c d) ?_
  · have hcd := c.dom
    rw [childR_iff, h]
    have hl : c ∈ l ↔ c.1 = (.cq false, cm A) ∨ c.1 = (.cst u0, cm A) ∨ c.1 = (.cst u1, cm A) ∨
        c.1 = (.cq true, cm A) := by
      simp only [l, List.mem_cons, List.not_mem_nil, or_false]
      refine or_congr ⟨fun h => h ▸ rfl, fun h => E.ext' h⟩ (or_congr
        ⟨fun h => h ▸ rfl, fun h => E.ext' h⟩ (or_congr ⟨fun h => h ▸ rfl, fun h => E.ext' h⟩
          ⟨fun h => h ▸ rfl, fun h => E.ext' h⟩))
    rw [hl]
    generalize c.1 = p at hcd ⊢
    obtain ⟨tc, wc⟩ := p
    cases tc <;> simp only [ChildSpec, false_iff, reduceCtorEq, Prod.mk.injEq, false_and,
      and_false, exists_false, not_false_eq_true, or_false, false_or, true_iff]
    · rename_i k
      have := eq_cm (w := wc) hcd
      cases k <;> simp [this]
    · rename_i u
      have hw : wc = cm A := eq_cm hcd.2
      simp only [Tg.cst.injEq]
      constructor
      · intro h1
        rcases cst_root_child u h1 with rfl | rfl
        exacts [Or.inl ⟨rfl, hw⟩, Or.inr ⟨rfl, hw⟩]
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> rfl
  · simp only [l, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ h => h.elim⟩ <;> rw [ltR_iff]
    all_goals first
      | exact ⟨rfl, rfl⟩
      | (change treeRel CT Rel.lt ![u0, u1] = true
         rw [treeRel_lt_iff]
         exact ⟨[], 0, 1, rfl, rfl, by norm_num⟩)
  · simp only [toTree, inst, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    have h0 : ReadTree (cqE false : E A) (cqT .qry (query A)) := by
      simpa using read_cq (cqE false : E A) (k := false) rfl
    have h1 : ReadTree (cqE true : E A) (cqT .cand (query A)) := by
      simpa using read_cq (cqE true : E A) (k := true) rfl
    exact .cons h0 (.cons (read_cst _ _ u0 rfl u0_label)
      (.cons (read_cst _ _ u1 rfl u1_label) (.cons h1 .nil)))

/-! ## Parents -/

theorem puniq (a p p' : E A) (h : ChildR a p) (h' : ChildR a p') : p = p' := by
  have hpd := p.dom; have hpd' := p'.dom
  rw [childR_iff] at h h'
  apply E.ext'
  generalize a.1 = x at h h'
  generalize p.1 = y at h hpd ⊢
  generalize p'.1 = y' at h' hpd' ⊢
  obtain ⟨ta, wa⟩ := x; obtain ⟨tp, wp⟩ := y; obtain ⟨tp', wp'⟩ := y'
  cases ta <;> cases tp <;> simp only [ChildSpec] at h <;> cases tp' <;>
    simp only [ChildSpec] at h' <;> simp only [DomSpec] at hpd hpd' ⊢
  · rw [eq_cm hpd, eq_cm hpd']
  · rw [eq_cm hpd, eq_cm hpd']
  · exfalso
    rw [treeRel_child_iff] at h'
    obtain ⟨i, hi⟩ := h'
    rw [hi] at h
    simp only [List.length_cons, add_eq_right, List.length_eq_zero_iff] at h
    exact hpd'.1 h
  · exfalso
    rw [treeRel_child_iff] at h
    obtain ⟨i, hi⟩ := h
    rw [hi] at h'
    simp only [List.length_cons, add_eq_right, List.length_eq_zero_iff] at h'
    exact hpd.1 h'
  · rw [treeRel_child_iff] at h h'
    obtain ⟨i, hi⟩ := h
    obtain ⟨i', hi'⟩ := h'
    rw [hi] at hi'
    simp only [List.cons.injEq] at hi'
    rw [eq_cm hpd.2, eq_cm hpd'.2, Subtype.ext hi'.2]
  · rw [← h, ← h', eq_cm hpd, eq_cm hpd']
  all_goals
    obtain ⟨rfl, rfl, h3⟩ := h
    obtain ⟨rfl, rfl, h3'⟩ := h'
  · rw [eq_of_same3 (h3.symm.trans h3') (eq_of_isMin hpd.2.1 hpd'.2.1)
      (eq_of_isMin hpd.2.2 hpd'.2.2)]
  · rw [eq_of_same3 (h3.symm.trans h3') (eq_of_isMin hpd.2.1 hpd'.2.1)
      (eq_of_isMin hpd.2.2 hpd'.2.2)]
  · rw [eq_of_same3 (h3.symm.trans h3') (eq_of_isMin hpd.2.1 hpd'.2.1)
      (eq_of_isMin hpd.2.2 hpd'.2.2)]
  · obtain ⟨rfl, h3⟩ := h3
    obtain ⟨rfl, h3'⟩ := h3'
    rw [eq_of_same3 (h3.symm.trans h3') (eq_of_isMin hpd.2.2.1 hpd'.2.2.1)
      (eq_of_isMin hpd.2.2.2 hpd'.2.2.2)]

/-- The depth of the nodes of a tag. -/
def depth : Tg → ℕ
  | .root => 0
  | .cq _ => 1
  | .cst u => u.1.length
  | .atom _ _ => 2
  | .name _ _ => 3
  | .arg _ _ _ => 3
  | .nbit _ _ _ => 4
  | .abit _ _ _ _ => 4

theorem childR_of_val {e p : E A} {t t' : Tg} {w w' : Fin 5 → A} (he : e.1 = (t, w))
    (hp : p.1 = (t', w')) (h : ChildSpec t w t' w') : ChildR e p := by
  rw [childR_iff, he, hp]; exact h

theorem ltR_of_val {e p : E A} {t t' : Tg} {w w' : Fin 5 → A} (he : e.1 = (t, w))
    (hp : p.1 = (t', w')) : LtR e p ↔ LtSpec t w t' w' := by
  rw [ltR_iff, he, hp]

theorem getR_prefix {i : ℕ} {q : List ℕ} (h : (CT.getR (i :: q)).isSome) :
    (CT.getR q).isSome := by
  simp only [T.getR] at h
  rcases hq : CT.getR q with _ | s
  · rw [hq] at h; simp at h
  · simp

/-- The parent of a node of the constant part, given by its address. -/
theorem cst_parent (u : U CT) (i : ℕ) (q : List ℕ) (hu : u.1 = i :: q) :
    (q = [] ∧ ChildSpec (.cst u) (cm A) .root (cm A)) ∨
      ∃ (v : U CT) (hv : v.1 ≠ []), v.1 = q ∧ ChildSpec (.cst u) (cm A) (.cst v) (cm A) := by
  rcases q with _ | ⟨j, q⟩
  · left; exact ⟨rfl, by simp [ChildSpec, hu]⟩
  · right
    have hv : (CT.getR (j :: q)).isSome := getR_prefix (hu ▸ u.2)
    refine ⟨⟨j :: q, hv⟩, by simp, rfl, ?_⟩
    exact (treeRel_child_iff _ _).mpr ⟨i, hu⟩

theorem exists_parent (e : E A) (h : e.1.1 ≠ .root) :
    ∃ p : E A, ChildR e p ∧ depth p.1.1 < depth e.1.1 := by
  have hd := e.dom
  obtain ⟨⟨t, w⟩, hw⟩ := e
  simp only at h hd ⊢
  cases t with
  | root => exact absurd rfl h
  | cq k =>
    exact ⟨rootE, childR_of_val (t := .cq k) (w := w) rfl rfl trivial,
      show depth Tg.root < depth (Tg.cq k) by simp [depth]⟩
  | cst u =>
    obtain ⟨hne, hall⟩ := hd
    obtain ⟨i, q, hu⟩ : ∃ i q, u.1 = i :: q := by
      rcases hu : u.1 with _ | ⟨i, q⟩
      · exact absurd hu hne
      · exact ⟨i, q, rfl⟩
    have hw : w = cm A := eq_cm hall
    subst hw
    rcases cst_parent (A := A) u i q hu with ⟨rfl, hc⟩ | ⟨v, hv, hvq, hc⟩
    · exact ⟨rootE, childR_of_val (t := .cst u) rfl rfl hc,
        show depth Tg.root < depth (Tg.cst u) by simp [depth, hu]⟩
    · exact ⟨cstE v hv, childR_of_val (t := .cst u) rfl rfl hc,
        show depth (Tg.cst v) < depth (Tg.cst u) by simp [depth, hu, hvq]⟩
  | atom k g =>
    exact ⟨cqE k, childR_of_val (t := .atom k g) (w := w) rfl rfl rfl,
      show depth (Tg.cq k) < depth (Tg.atom k g) by simp [depth]⟩
  | name k g =>
    exact ⟨mkE (.atom k g) w hd, childR_of_val (t := .name k g) rfl rfl ⟨rfl, rfl, same3_refl _⟩,
      show depth (Tg.atom k g) < depth (Tg.name k g) by simp [depth]⟩
  | arg k g j =>
    exact ⟨mkE (.atom k g) w hd.2, childR_of_val (t := .arg k g j) rfl rfl
      ⟨rfl, rfl, same3_refl _⟩, show depth (Tg.atom k g) < depth (Tg.arg k g j) by simp [depth]⟩
  | nbit k g i =>
    exact ⟨mkE (.name k g) w hd, childR_of_val (t := .nbit k g i) rfl rfl
      ⟨rfl, rfl, same3_refl _⟩, show depth (Tg.name k g) < depth (Tg.nbit k g i) by simp [depth]⟩
  | abit k g j σ =>
    have hd' : DomSpec (.arg k g j) (c5 (w3 w)) :=
      ⟨hd.1, by rw [w3_c5]; exact hd.2.1, isMin_mn, isMin_mn⟩
    exact ⟨mkE (.arg k g j) (c5 (w3 w)) hd', childR_of_val (t := .abit k g j σ) rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      show depth (Tg.arg k g j) < depth (Tg.abit k g j σ) by simp [depth]⟩

theorem reach (e : E A) : Relation.ReflTransGen (fun a b => ChildR b a) rootE e := by
  induction hn : depth e.1.1 using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    by_cases h : e.1.1 = .root
    · have hd := e.dom
      rw [h] at hd
      have : e = rootE := E.ext' (by
        change e.1 = (Tg.root, cm A)
        rw [← h, ← eq_cm (w := e.1.2) hd])
      rw [this]
    · obtain ⟨p, hp, hlt⟩ := exists_parent e h
      exact Relation.ReflTransGen.tail (ih _ (hn ▸ hlt) p rfl) hp

theorem ltsib (a b : E A) (h : LtR a b) : ∃ p, ChildR a p ∧ ChildR b p := by
  have had := a.dom; have hbd := b.dom
  rw [ltR_iff] at h
  have ea : a.1 = (a.1.1, a.1.2) := rfl
  have eb : b.1 = (b.1.1, b.1.2) := rfl
  generalize a.1.1 = ta at h had ea
  generalize b.1.1 = tb at h hbd eb
  generalize a.1.2 = wa at h had ea
  generalize b.1.2 = wb at h hbd eb
  cases ta <;> cases tb <;> simp only [LtSpec] at h
  · exact ⟨rootE, childR_of_val ea rfl trivial, childR_of_val eb rfl trivial⟩
  · exact ⟨rootE, childR_of_val ea rfl trivial, childR_of_val eb rfl h.2⟩
  · exact ⟨rootE, childR_of_val ea rfl h.2, childR_of_val eb rfl trivial⟩
  · rename_i u u'
    rw [treeRel_lt_iff] at h
    obtain ⟨q, i, j, hu, hu', -⟩ := h
    rcases q with _ | ⟨i', q⟩
    · exact ⟨rootE, childR_of_val ea rfl (by simp [ChildSpec, hu]),
        childR_of_val eb rfl (by simp [ChildSpec, hu'])⟩
    · have hv : (CT.getR (i' :: q)).isSome := getR_prefix (hu ▸ u.2)
      refine ⟨cstE ⟨i' :: q, hv⟩ (by simp), childR_of_val ea rfl ?_, childR_of_val eb rfl ?_⟩
      · exact (treeRel_child_iff _ _).mpr ⟨i, hu⟩
      · exact (treeRel_child_iff _ _).mpr ⟨j, hu'⟩
  · rename_i k g k' g'
    obtain ⟨rfl, -⟩ := h
    exact ⟨cqE k, childR_of_val ea rfl rfl, childR_of_val eb rfl rfl⟩
  · rename_i k g k' g' j
    obtain ⟨rfl, rfl, h3⟩ := h
    exact ⟨mkE (.atom k g) wa (show AtomDom g wa from had), childR_of_val ea rfl
      ⟨rfl, rfl, same3_refl _⟩,
      childR_of_val eb rfl ⟨rfl, rfl, h3.symm⟩⟩
  · rename_i k g i k' g' i'
    obtain ⟨rfl, rfl, -, h3⟩ := h
    exact ⟨mkE (.name k g) wa (show AtomDom g wa from had), childR_of_val ea rfl
      ⟨rfl, rfl, same3_refl _⟩,
      childR_of_val eb rfl ⟨rfl, rfl, h3.symm⟩⟩
  · rename_i k g j k' g' j'
    obtain ⟨rfl, rfl, -, h3⟩ := h
    exact ⟨mkE (.atom k g) wa (show AtomDom g wa from had.2), childR_of_val ea rfl
      ⟨rfl, rfl, same3_refl _⟩,
      childR_of_val eb rfl ⟨rfl, rfl, h3.symm⟩⟩
  · rename_i k g j σ k' g' j' σ'
    obtain ⟨rfl, rfl, rfl, h3, -⟩ := h
    have hd' : DomSpec (.arg k g j) (c5 (w3 wa)) :=
      ⟨had.1, by rw [w3_c5]; exact had.2.1, isMin_mn, isMin_mn⟩
    exact ⟨mkE (.arg k g j) (c5 (w3 wa)) hd', childR_of_val ea rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      childR_of_val eb rfl ⟨rfl, rfl, rfl, h3.symm.trans ⟨rfl, rfl, rfl⟩⟩⟩

end Red
