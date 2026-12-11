import Proof.InterpSem

/-!
# The elements of the output, in order
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

variable (A : Type) [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The quadruple of least elements. -/
noncomputable def mins : Fin 4 → A := fun _ => amin A

variable {A} in
/-- A quadruple with one meaningful coordinate. -/
noncomputable def vec (a : A) : Fin 4 → A := ![a, amin A, amin A, amin A]

/-- The digits, in increasing order. -/
noncomputable def digits : List A := (els A).filter fun a => decide (WTDig a)

/-- The atoms of the query: `K`, `L_*`, and `L_a` for the digits `a`. -/
noncomputable def atomList : List (Kind × A) :=
  [(.K, amin A), (.Ls, amin A)] ++ (digits A).map fun a => (.Ld, a)

/-- The initial state tags of an atom kind, in index order. -/
noncomputable def initList (κ : Kind) : List STag := stagList.filter fun s => decide (s ∈ inits κ)
/-- The final state tags of an atom kind, in index order. -/
noncomputable def finalList (κ : Kind) : List STag := stagList.filter fun s => decide (s ∈ finals κ)

variable {A} in
/-- A valid transition, given by its rule and coordinates. -/
def TransOk (κ : Kind) (j : A) (n : Rule) (p l r : A) : Prop :=
  n.applies κ = true ∧ OkS (n.tags.1, p) ∧ OkL (n.tags.2.1, l) ∧ OkS (n.tags.2.2, r) ∧
    n.sem j p l r

/-- The valid transitions of an atom, in order. -/
noncomputable def transList (κ : Kind) (j : A) : List (Rule × A × A × A) :=
  ruleList.flatMap fun n => (els A).flatMap fun p => (els A).flatMap fun l =>
    ((els A).filter fun r => decide (TransOk κ j n p l r)).map fun r => (n, p, l, r)

/-- The elements of an atom. -/
noncomputable def atomElems (a : Kind × A) : List (Tag × (Fin 4 → A)) :=
  [(.atom a.1 .item, vec a.2), (.atom a.1 .src, vec a.2)] ++
    (initList a.1).map (fun s => (.atom a.1 (.init s), vec a.2)) ++ [(.atom a.1 .initClose, vec a.2)] ++
    (finalList a.1).map (fun s => (.atom a.1 (.final s), vec a.2)) ++
    [(.atom a.1 .finalClose, vec a.2)] ++
    (transList A a.1 a.2).flatMap (fun τ => (List.finRange 4).map fun sub =>
      (.atom a.1 (.trans τ.1 sub), ![a.2, τ.2.1, τ.2.2.1, τ.2.2.2])) ++
    [(.atom a.1 .transClose, vec a.2), (.atom a.1 .tgt, vec a.2)]

/-- The coordinates of a state identifier. -/
noncomputable def okListS (s : STag) : List A := if s.coord then els A else [amin A]
/-- The coordinates of a letter identifier. -/
noncomputable def okListL (l : LTag) : List A := if l.coord then els A else [amin A]

/-- The bit positions: the identifiers. -/
noncomputable def posElems : List (Tag × (Fin 4 → A)) :=
  stagList.flatMap (fun s => (okListS A s).map fun a => (.posS s, vec a)) ++
    ltagList.flatMap (fun l => (okListL A l).map fun a => (.posL l, vec a)) ++
    (List.finRange 4).map fun v => (.posV v, mins A)

/-- **The elements of the output, in order.** -/
noncomputable def lst0 : List (Tag × (Fin 4 → A)) :=
  [(.outClose, mins A)] ++ (atomList A).flatMap (atomElems A) ++
    [(.atomsClose, mins A), (.stop, mins A)] ++ posElems A

/-! ### Membership -/

theorem mem_stagList (s : STag) : s ∈ stagList := by
  simp only [stagList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fintype.equivFin STag s, by simp⟩

theorem mem_ltagList (l : LTag) : l ∈ ltagList := by
  simp only [ltagList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fintype.equivFin LTag l, by simp⟩

theorem mem_ruleList (n : Rule) : n ∈ ruleList := by
  simp only [ruleList, List.mem_map, List.mem_finRange, true_and]
  exact ⟨Fintype.equivFin Rule n, by simp⟩

variable {A}

theorem vec_eq (x : Fin 4 → A) (h1 : x 1 = amin A) (h2 : x 2 = amin A) (h3 : x 3 = amin A) :
    x = vec (x 0) := by
  funext i; fin_cases i <;> simp [vec, h1, h2, h3]

theorem quad_eq (x : Fin 4 → A) : x = ![x 0, x 1, x 2, x 3] := by
  funext i; fin_cases i <;> rfl

theorem mem_okListS {s : STag} {a : A} : a ∈ okListS A s ↔ OkS (s, a) := by
  unfold okListS OkS
  split_ifs with h <;> simp [h, mem_els]

theorem mem_okListL {l : LTag} {a : A} : a ∈ okListL A l ↔ OkL (l, a) := by
  unfold okListL OkL
  split_ifs with h <;> simp [h, mem_els]

theorem mem_atomList {κ : Kind} {j : A} : (κ, j) ∈ atomList A ↔ AtomJ κ j := by
  simp only [atomList, digits, List.mem_append, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
    or_false, List.mem_map, List.mem_filter, decide_eq_true_eq]
  cases κ <;> simp [AtomJ, mem_els, eq_comm]

theorem mem_transList {κ : Kind} {j : A} {τ : Rule × A × A × A} :
    τ ∈ transList A κ j ↔ TransOk κ j τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 := by
  obtain ⟨n, p, l, r⟩ := τ
  simp [transList, mem_ruleList, mem_els]

theorem vec_apply0 (a : A) : vec a 0 = a := rfl
theorem vec_apply1 (a : A) : vec a 1 = amin A := rfl
theorem vec_apply2 (a : A) : vec a 2 = amin A := rfl
theorem vec_apply3 (a : A) : vec a 3 = amin A := rfl

theorem mem_atomElems {a : Kind × A} {e : Tag × (Fin 4 → A)} (h : e ∈ atomElems A a) :
    ∃ pt, e.1 = .atom a.1 pt ∧ e.2 0 = a.2 ∧ PartDom a.1 pt e.2 := by
  simp only [atomElems, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.mem_nil_iff, or_false, List.mem_finRange, true_and] at h
  rcases h with ((((((rfl | rfl) | ⟨s, hs, rfl⟩) | rfl) | ⟨s, hs, rfl⟩) | rfl) | ⟨τ, hτ, sub, rfl⟩) |
    rfl | rfl
  all_goals first
    | (refine ⟨_, rfl, rfl, ?_⟩; simp [PartDom, vec_apply1, vec_apply2, vec_apply3]; done)
    | skip
  · refine ⟨_, rfl, rfl, ?_⟩
    simp only [initList, List.mem_filter, decide_eq_true_eq] at hs
    exact ⟨hs.2, rfl, rfl, rfl⟩
  · refine ⟨_, rfl, rfl, ?_⟩
    simp only [finalList, List.mem_filter, decide_eq_true_eq] at hs
    exact ⟨hs.2, rfl, rfl, rfl⟩
  · refine ⟨_, rfl, rfl, ?_⟩
    exact (mem_transList.1 hτ)

/-- Elements of the list are in the domain. -/
theorem dom_of_mem {e : Tag × (Fin 4 → A)} (h : e ∈ lst0 A) : DomSem e.1 e.2 := by
  simp only [lst0, posElems, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_nil_iff, or_false, List.mem_finRange, true_and] at h
  rcases h with (((rfl | ⟨a, ha, he⟩) | (rfl | rfl)) | ((⟨s, -, b, hb, rfl⟩ |
    ⟨l, -, b, hb, rfl⟩) | ⟨v, rfl⟩))
  · simp [DomSem, mins]
  · obtain ⟨pt, h1, h2, h3⟩ := mem_atomElems he
    obtain ⟨t, x⟩ := e
    simp only at h1 h2 h3; subst h1
    refine ⟨?_, h3⟩
    change AtomJ a.1 (x 0)
    rw [h2]; exact (mem_atomList (κ := a.1) (j := a.2)).1 ha
  · simp [DomSem, mins]
  · simp [DomSem, mins]
  · exact ⟨mem_okListS.1 hb, rfl, rfl, rfl⟩
  · exact ⟨mem_okListL.1 hb, rfl, rfl, rfl⟩
  · simp [DomSem, mins]

/-- Elements of the domain are in the list. -/
theorem mem_of_dom {t : Tag} {x : Fin 4 → A} (h : DomSem t x) : (t, x) ∈ lst0 A := by
  have hmins : ∀ x : Fin 4 → A, x 0 = amin A → x 1 = amin A → x 2 = amin A → x 3 = amin A →
      x = mins A := fun x h0 h1 h2 h3 => by
    funext i; fin_cases i <;> simp [mins, h0, h1, h2, h3]
  simp only [lst0, posElems, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_nil_iff, or_false, List.mem_finRange, true_and, Prod.mk.injEq]
  rcases t with _ | ⟨κ, pt⟩ | _ | _ | s | l | v
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact Or.inl (Or.inl (Or.inl ⟨rfl, hmins x h0 h1 h2 h3⟩))
  · obtain ⟨hj, hp⟩ := h
    refine Or.inl (Or.inl (Or.inr ⟨(κ, x 0), (mem_atomList (κ := κ)).2 hj, ?_⟩))
    simp only [atomElems, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
      List.mem_nil_iff, or_false, List.mem_finRange, true_and, Prod.mk.injEq]
    rcases pt with _ | _ | s | _ | s | _ | ⟨n, sub⟩ | _ | _ <;> simp only [PartDom] at hp
    all_goals first
      | (obtain ⟨h1, h2, h3⟩ := hp; have hx := vec_eq x h1 h2 h3; set j := x 0; rw [hx]; simp; done)
      | skip
    · obtain ⟨hs, h1, h2, h3⟩ := hp
      have hx := vec_eq x h1 h2 h3; set j := x 0; rw [hx]
      simp [initList, mem_stagList, hs]
    · obtain ⟨hs, h1, h2, h3⟩ := hp
      have hx := vec_eq x h1 h2 h3; set j := x 0; rw [hx]
      simp [finalList, mem_stagList, hs]
    · refine Or.inl (Or.inr ⟨(n, x 1, x 2, x 3), mem_transList.2 hp, sub, ?_⟩)
      simp only [and_true, true_and]
      exact (quad_eq x).symm
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact Or.inl (Or.inr (Or.inl ⟨rfl, hmins x h0 h1 h2 h3⟩))
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact Or.inl (Or.inr (Or.inr ⟨rfl, hmins x h0 h1 h2 h3⟩))
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact Or.inr (Or.inl (Or.inl ⟨s, mem_stagList s, x 0, mem_okListS.2 h0, rfl,
      (vec_eq x h1 h2 h3).symm⟩))
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact Or.inr (Or.inl (Or.inr ⟨l, mem_ltagList l, x 0, mem_okListL.2 h0, rfl,
      (vec_eq x h1 h2 h3).symm⟩))
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact Or.inr (Or.inr ⟨v, rfl, (hmins x h0 h1 h2 h3).symm⟩)

end Proof

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

/-! ### Sortedness -/

theorem stagList_pairwise : stagList.Pairwise (fun a b => sIdx a < sIdx b) := by
  unfold stagList
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp fun {a b} h => ?_
  simpa [sIdx] using h

theorem ltagList_pairwise : ltagList.Pairwise (fun a b => lIdx a < lIdx b) := by
  unfold ltagList
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp fun {a b} h => ?_
  simpa [lIdx] using h

theorem ruleList_pairwise : ruleList.Pairwise (fun a b => rIdx a < rIdx b) := by
  unfold ruleList
  rw [List.pairwise_map]
  refine (List.pairwise_lt_finRange _).imp fun {a b} h => ?_
  simpa [rIdx] using h

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

/-- The order on elements. -/
def ER (e e' : Tag × (Fin 4 → A)) : Prop := KeyLt (key e.1 e.2) (key e'.1 e'.2)

theorem key_atom (κ : Kind) (pt : Part) (x : Fin 4 → A) :
    key (.atom κ pt) x = .inl 1 :: .inl κ.rk :: .inr (x 0) :: pt.shape.map (Sum.map id x) := by
  simp [key, Tag.shape]

/-- The first entry of the key of a part. -/
def Part.head : Part → ℕ
  | .item => 0 | .src => 1 | .init _ => 2 | .initClose => 3 | .final _ => 4
  | .finalClose => 5 | .trans _ _ => 6 | .transClose => 7 | .tgt => 8

theorem Part.shape_eq (pt : Part) : ∃ s, pt.shape = .inl pt.head :: s := by
  cases pt <;> simp [Part.shape, Part.head]

theorem er_atom_head {κ : Kind} {pt pt' : Part} {x x' : Fin 4 → A} (hx : x 0 = x' 0)
    (h : pt.head < pt'.head) : ER (.atom κ pt, x) (.atom κ pt', x') := by
  obtain ⟨s, hs⟩ := pt.shape_eq
  obtain ⟨s', hs'⟩ := pt'.shape_eq
  simp only [ER, key_atom, hs, hs', List.map_cons, hx, KeyLt, eltLt_irrefl, true_and, false_or]
  exact Or.inl h

/-- The first entry of a key. -/
def Tag.head : Tag → ℕ
  | .outClose => 0 | .atom _ _ => 1 | .atomsClose => 2 | .stop => 3
  | .posS _ | .posL _ | .posV _ => 4

theorem Tag.shape_eq (t : Tag) : ∃ s, t.shape = .inl t.head :: s := by
  cases t <;> simp [Tag.shape, Tag.head]

theorem er_head {t t' : Tag} {x x' : Fin 4 → A} (h : t.head < t'.head) : ER (t, x) (t', x') := by
  obtain ⟨s, hs⟩ := t.shape_eq
  obtain ⟨s', hs'⟩ := t'.shape_eq
  simp only [ER, key, hs, hs', List.map_cons, KeyLt]
  exact Or.inl h

theorem els_pairwise' : (els A).Pairwise (· < ·) := els_pairwise

theorem digits_pairwise : (digits A).Pairwise (· < ·) := els_pairwise.filter _

theorem atomList_pairwise : (atomList A).Pairwise
    (fun a b => a.1.rk < b.1.rk ∨ (a.1.rk = b.1.rk ∧ a.2 < b.2)) := by
  unfold atomList
  rw [List.pairwise_append, List.pairwise_map]
  refine ⟨by simp [Kind.rk], digits_pairwise.imp fun h => Or.inr ⟨rfl, h⟩, ?_⟩
  intro a ha b hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at ha hb
  obtain ⟨d, -, rfl⟩ := hb
  rcases ha with rfl | rfl <;> simp [Kind.rk]

theorem okListS_pairwise (s : STag) : (okListS A s).Pairwise (· < ·) := by
  unfold okListS; split_ifs <;> simp [els_pairwise]

theorem okListL_pairwise (l : LTag) : (okListL A l).Pairwise (· < ·) := by
  unfold okListL; split_ifs <;> simp [els_pairwise]

/-- The key of a transition. -/
noncomputable def tkey (τ : Rule × A × A × A) : List (ℕ ⊕ A) :=
  [.inl (rIdx τ.1), .inr τ.2.1, .inr τ.2.2.1, .inr τ.2.2.2]

theorem transList_pairwise (κ : Kind) (j : A) :
    (transList A κ j).Pairwise (fun τ τ' => KeyLt (tkey τ) (tkey τ')) := by
  unfold transList
  rw [List.pairwise_flatMap]
  refine ⟨fun n _ => ?_, ruleList_pairwise.imp fun {n n'} h => ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, els_pairwise.imp fun {p p'} h => ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun l _ => ?_, els_pairwise.imp fun {l l'} h => ?_⟩
      · rw [List.pairwise_map]
        refine (els_pairwise.filter _).imp fun {r r'} h => ?_
        simp [tkey, KeyLt, EltLt, h, eltLt_irrefl]
      · intro x hx y hy
        simp only [List.mem_map, List.mem_filter] at hx hy
        obtain ⟨r, -, rfl⟩ := hx
        obtain ⟨r', -, rfl⟩ := hy
        simp [tkey, KeyLt, EltLt, h, eltLt_irrefl]
    · intro x hx y hy
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hx hy
      obtain ⟨l, -, r, -, rfl⟩ := hx
      obtain ⟨l', -, r', -, rfl⟩ := hy
      simp [tkey, KeyLt, EltLt, h, eltLt_irrefl]
  · intro x hx y hy
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hx hy
    obtain ⟨p, -, l, -, r, -, rfl⟩ := hx
    obtain ⟨p', -, l', -, r', -, rfl⟩ := hy
    simp [tkey, KeyLt, EltLt, h]

/-- Atom elements, with their part and index. -/
def InBlock (κ : Kind) (j : A) (lo hi : ℕ) (l : List (Tag × (Fin 4 → A))) : Prop :=
  ∀ e ∈ l, ∃ pt, e.1 = .atom κ pt ∧ e.2 0 = j ∧ lo ≤ pt.head ∧ pt.head ≤ hi

theorem pw_blocks {κ : Kind} {j : A} {l₁ l₂ : List (Tag × (Fin 4 → A))} {a b c d : ℕ}
    (h1 : l₁.Pairwise ER) (h2 : l₂.Pairwise ER) (hb1 : InBlock κ j a b l₁)
    (hb2 : InBlock κ j c d l₂) (hbc : b < c) (hab : a ≤ b) (hcd : c ≤ d) :
    (l₁ ++ l₂).Pairwise ER ∧ InBlock κ j a d (l₁ ++ l₂) := by
  refine ⟨List.pairwise_append.2 ⟨h1, h2, fun e he e' he' => ?_⟩, fun e he => ?_⟩
  · obtain ⟨pt, h1, h2, -, h3⟩ := hb1 e he
    obtain ⟨pt', h1', h2', h3', -⟩ := hb2 e' he'
    obtain ⟨t, x⟩ := e
    obtain ⟨t', x'⟩ := e'
    simp only at h1 h1' h2 h2'
    subst h1 h1'
    exact er_atom_head (h2.trans h2'.symm) (by omega)
  · rcases List.mem_append.1 he with he | he
    · obtain ⟨pt, h1, h2, h3, h4⟩ := hb1 e he
      exact ⟨pt, h1, h2, h3, by omega⟩
    · obtain ⟨pt, h1, h2, h3, h4⟩ := hb2 e he
      exact ⟨pt, h1, h2, by omega, h4⟩

theorem inBlock_single {κ : Kind} {j : A} (pt : Part) :
    InBlock κ j pt.head pt.head [(.atom κ pt, vec j)] := by
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact ⟨pt, rfl, rfl, le_rfl, le_rfl⟩

theorem atomElems_pairwise (a : Kind × A) : (atomElems A a).Pairwise ER := by
  obtain ⟨κ, j⟩ := a
  have hI : ((initList κ).map fun s => ((Tag.atom κ (.init s)), vec j)).Pairwise ER ∧
      InBlock κ j 2 2 ((initList κ).map fun s => ((Tag.atom κ (.init s)), vec j)) := by
    refine ⟨?_, fun e he => ?_⟩
    · rw [List.pairwise_map]
      refine (stagList_pairwise.filter _).imp fun {s s'} h => ?_
      simp [ER, key_atom, Part.shape, KeyLt, EltLt, h, eltLt_irrefl]
    · simp only [List.mem_map] at he
      obtain ⟨s, -, rfl⟩ := he
      exact ⟨_, rfl, rfl, le_rfl, le_rfl⟩
  have hF : ((finalList κ).map fun s => ((Tag.atom κ (.final s)), vec j)).Pairwise ER ∧
      InBlock κ j 4 4 ((finalList κ).map fun s => ((Tag.atom κ (.final s)), vec j)) := by
    refine ⟨?_, fun e he => ?_⟩
    · rw [List.pairwise_map]
      refine (stagList_pairwise.filter _).imp fun {s s'} h => ?_
      simp [ER, key_atom, Part.shape, KeyLt, EltLt, h, eltLt_irrefl]
    · simp only [List.mem_map] at he
      obtain ⟨s, -, rfl⟩ := he
      exact ⟨_, rfl, rfl, le_rfl, le_rfl⟩
  have hT : ((transList A κ j).flatMap fun τ => (List.finRange 4).map fun sub =>
        ((Tag.atom κ (.trans τ.1 sub)), ![j, τ.2.1, τ.2.2.1, τ.2.2.2])).Pairwise ER ∧
      InBlock κ j 6 6 ((transList A κ j).flatMap fun τ => (List.finRange 4).map fun sub =>
        ((Tag.atom κ (.trans τ.1 sub)), ![j, τ.2.1, τ.2.2.1, τ.2.2.2])) := by
    refine ⟨?_, fun e he => ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun τ _ => ?_, (transList_pairwise κ j).imp fun {τ τ'} h => ?_⟩
      · rw [List.pairwise_map]
        refine (List.pairwise_lt_finRange 4).imp fun {u u'} h => ?_
        simp [ER, key_atom, Part.shape, KeyLt, EltLt, eltLt_irrefl, Fin.lt_def.1 h]
      · intro x hx y hy
        simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨u', rfl⟩ := hy
        have e1 : ∀ (σ : Rule × A × A × A) (v : Fin 4),
            key (Tag.atom κ (.trans σ.1 v)) ![j, σ.2.1, σ.2.2.1, σ.2.2.2] =
              [.inl 1, .inl κ.rk, .inr j, .inl 6] ++ (tkey σ ++ [.inl v.val]) := by
          intro σ v; simp [key_atom, Part.shape, tkey]
        show KeyLt _ _
        rw [e1, e1]
        exact keyLt_append (keyLt_append_prefix (by simp [tkey]) h)
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
      obtain ⟨τ, -, u, rfl⟩ := he
      exact ⟨_, rfl, rfl, le_rfl, le_rfl⟩
  unfold atomElems
  have h01 : [((Tag.atom κ .item), vec j), ((Tag.atom κ .src), vec j)].Pairwise ER ∧
      InBlock κ j 0 1 [((Tag.atom κ .item), vec j), ((Tag.atom κ .src), vec j)] :=
    pw_blocks (List.pairwise_singleton _ _) (List.pairwise_singleton _ _) (inBlock_single .item)
      (inBlock_single .src) (by simp [Part.head]) le_rfl le_rfl
  have s1 := pw_blocks h01.1 hI.1 h01.2 hI.2 (by omega) (by omega) le_rfl
  have s2 := pw_blocks s1.1 (List.pairwise_singleton _ _) s1.2 (inBlock_single .initClose)
    (by simp [Part.head]) (by omega) le_rfl
  have s3 := pw_blocks s2.1 hF.1 s2.2 hF.2 (by simp [Part.head]) (by simp [Part.head]) le_rfl
  have s4 := pw_blocks s3.1 (List.pairwise_singleton _ _) s3.2 (inBlock_single .finalClose)
    (by simp [Part.head]) (by simp [Part.head]) le_rfl
  have s5 := pw_blocks s4.1 hT.1 s4.2 hT.2 (by simp [Part.head]) (by simp [Part.head]) le_rfl
  have h78 : [((Tag.atom κ .transClose), vec j), ((Tag.atom κ .tgt), vec j)].Pairwise ER ∧
      InBlock κ j 7 8 [((Tag.atom κ .transClose), vec j), ((Tag.atom κ .tgt), vec j)] :=
    pw_blocks (List.pairwise_singleton _ _) (List.pairwise_singleton _ _)
      (inBlock_single .transClose) (inBlock_single .tgt) (by simp [Part.head]) le_rfl le_rfl
  have s6 := pw_blocks s5.1 h78.1 s5.2 h78.2 (by simp [Part.head]) (by simp [Part.head])
    (by simp [Part.head])
  exact s6.1

theorem posElems_pairwise : (posElems A).Pairwise ER := by
  unfold posElems
  have hS : (stagList.flatMap fun s => (okListS A s).map fun a => ((Tag.posS s), vec a)).Pairwise
      ER := by
    rw [List.pairwise_flatMap]
    refine ⟨fun s _ => ?_, stagList_pairwise.imp fun {s s'} h => ?_⟩
    · rw [List.pairwise_map]
      refine (okListS_pairwise s).imp fun {a a'} h => ?_
      simp [ER, key, Tag.shape, KeyLt, EltLt, eltLt_irrefl, vec, h]
    · intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨a', -, rfl⟩ := hy
      simp [ER, key, Tag.shape, KeyLt, EltLt, h]
  have hL : (ltagList.flatMap fun l => (okListL A l).map fun a => ((Tag.posL l), vec a)).Pairwise
      ER := by
    rw [List.pairwise_flatMap]
    refine ⟨fun l _ => ?_, ltagList_pairwise.imp fun {l l'} h => ?_⟩
    · rw [List.pairwise_map]
      refine (okListL_pairwise l).imp fun {a a'} h => ?_
      simp [ER, key, Tag.shape, KeyLt, EltLt, eltLt_irrefl, vec, h]
    · intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨a', -, rfl⟩ := hy
      simp [ER, key, Tag.shape, KeyLt, EltLt, h]
  have hV : ((List.finRange 4).map fun v => ((Tag.posV v), mins A)).Pairwise ER := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange 4).imp fun {v v'} h => ?_
    simp [ER, key, Tag.shape, KeyLt, EltLt, Fin.lt_def.1 h]
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hS, hL, ?_⟩, hV, ?_⟩
  · intro x hx y hy
    simp only [List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨s, -, a, -, rfl⟩ := hx
    obtain ⟨l, -, a', -, rfl⟩ := hy
    simp [ER, key, Tag.shape, KeyLt, EltLt]
  · intro x hx y hy
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨v, -, rfl⟩ := hy
    rcases hx with ⟨s, -, a, -, rfl⟩ | ⟨l, -, a, -, rfl⟩ <;>
      simp [ER, key, Tag.shape, KeyLt, EltLt]

theorem atoms_pairwise : ((atomList A).flatMap (atomElems A)).Pairwise ER := by
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => atomElems_pairwise a, atomList_pairwise.imp fun {a b} h => ?_⟩
  intro x hx y hy
  obtain ⟨pt, h1, h2, -⟩ := mem_atomElems hx
  obtain ⟨pt', h1', h2', -⟩ := mem_atomElems hy
  obtain ⟨t, x⟩ := x
  obtain ⟨t', y⟩ := y
  simp only at h1 h1' h2 h2'
  subst h1 h1'
  simp only [ER, key_atom, KeyLt, EltLt, h2, h2']
  rcases h with h | ⟨h, h'⟩
  · exact Or.inr ⟨trivial, Or.inl h⟩
  · exact Or.inr ⟨trivial, Or.inr ⟨by rw [h], Or.inl h'⟩⟩

theorem head_of_mem_atoms {e : Tag × (Fin 4 → A)} (he : e ∈ (atomList A).flatMap (atomElems A)) :
    e.1.head = 1 := by
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 he
  obtain ⟨pt, h1, -⟩ := mem_atomElems ha
  rw [h1]; rfl

theorem head_of_mem_pos {e : Tag × (Fin 4 → A)} (he : e ∈ posElems A) : e.1.head = 4 := by
  simp only [posElems, List.mem_append, List.mem_flatMap, List.mem_map] at he
  rcases he with (⟨s, -, a, -, rfl⟩ | ⟨l, -, a, -, rfl⟩) | ⟨v, -, rfl⟩ <;> rfl

/-- **The elements of the list are in increasing order.** -/
theorem lst0_pairwise : (lst0 A).Pairwise ER := by
  unfold lst0
  have hh : ∀ (e e' : Tag × (Fin 4 → A)), e.1.head < e'.1.head → ER e e' :=
    fun e e' h => er_head h
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨List.pairwise_append.2
    ⟨List.pairwise_singleton _ _, atoms_pairwise, ?_⟩, ?_, ?_⟩, posElems_pairwise, ?_⟩
  · intro x hx y hy
    simp only [List.mem_singleton] at hx
    subst hx
    exact hh _ _ (by rw [head_of_mem_atoms hy]; simp [Tag.head])
  · simp only [List.pairwise_pair]
    exact hh _ _ (by simp [Tag.head])
  · intro x hx y hy
    simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff,
      or_false] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | rfl <;> exact hh _ _ (by simp [Tag.head])
    · rcases hy with rfl | rfl <;> exact hh _ _ (by rw [head_of_mem_atoms hx]; simp [Tag.head])
  · intro x hx y hy
    apply hh
    rw [head_of_mem_pos hy]
    simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.mem_nil_iff,
      or_false] at hx
    rcases hx with (rfl | hx) | (rfl | rfl)
    · simp [Tag.head]
    · rw [head_of_mem_atoms hx]; omega
    · simp [Tag.head]
    · simp [Tag.head]

end Proof
