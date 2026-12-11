import Spec

/-!
# The tree view of a well-formed structure

On a finite well-formed `Spec.L`-structure, every element `u` has a list of children
`kids u` (in sibling order), a label `lab u`, and represents the tree `T u`. Positions are
followed by `nodeOf u w`.
-/

open FirstOrder Language Structure Spec Problem

open Classical

noncomputable section

namespace LTT

variable {A : Type} [L.Structure A]

/-- `y` is `u` or a descendant of `u`. -/
def InT (u y : A) : Prop := u = y ∨ Anc u y

/-- `r` is a root of the forest. -/
def IsRoot (r : A) : Prop := ∀ z, ¬Anc z r

/-- `c` has no left sibling. -/
def First (c : A) : Prop := ∀ e, ¬Sib e c

/-- `d` is the next sibling of `c`. -/
def Next (c d : A) : Prop := Sib c d ∧ ∀ e, ¬(Sib c e ∧ Sib e d)

/-- `x` and `y` carry the same bits. -/
def LabEq (x y : A) : Prop := ∀ q, Bit x q ↔ Bit y q

section WFBasic

variable (hW : WF A)
include hW

theorem anc_irrefl (x : A) : ¬Anc x x := (hW.2.2.2.1 x x x).1
theorem anc_trans {x y z : A} : Anc x y → Anc y z → Anc x z := (hW.2.2.2.1 x y z).2.1
theorem anc_comp {x y z : A} : Anc x z → Anc y z → x = y ∨ Anc x y ∨ Anc y x :=
  (hW.2.2.2.1 x y z).2.2
theorem sib_irrefl (x : A) : ¬Sib x x := (hW.2.2.2.2.1 x x x).1
theorem sib_trans {x y z : A} : Sib x y → Sib y z → Sib x z := (hW.2.2.2.2.1 x y z).2.1
theorem sib_parent {x y : A} : Sib x y → ∃ w, Child w x ∧ Child w y :=
  (hW.2.2.2.2.1 x y x).2.2.1
theorem sib_total {z x y : A} : Child z x → Child z y → x = y ∨ Sib x y ∨ Sib y x :=
  (hW.2.2.2.2.1 x y z).2.2.2

theorem parent_unique {u u' c : A} (h : Child u c) (h' : Child u' c) : u = u' := by
  rcases anc_comp hW h.1 h'.1 with e | a | a
  · exact e
  · exact absurd ⟨a, h'.1⟩ (h.2 u')
  · exact absurd ⟨a, h.1⟩ (h'.2 u)

theorem inT_trans {x y z : A} : InT x y → InT y z → InT x z := by
  rintro (rfl | h1) (rfl | h2)
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (anc_trans hW h1 h2)

theorem inT_of_root {u r y : A} (hu : IsRoot u) (h1 : InT u y) (h2 : InT r y) : InT u r := by
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · exact Or.inl rfl
    · exact absurd h2 (hu r)
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · rcases anc_comp hW h1 h2 with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr h
      · exact absurd h (hu r)

theorem root_unique {r r' y : A} (hr : IsRoot r) (hr' : IsRoot r') (h : InT r y)
    (h' : InT r' y) : r = r' := by
  rcases inT_of_root hW hr h h' with e | a
  · exact e
  · exact absurd a (hr' r)

theorem inT_antisymm {x y : A} (h1 : InT x y) (h2 : InT y x) : x = y := by
  rcases h1 with rfl | h1
  · rfl
  rcases h2 with rfl | h2
  · rfl
  exact absurd (anc_trans hW h1 h2) (anc_irrefl hW x)

end WFBasic

/-! ### Descendants, children lists, labels -/

variable [Fintype A]

/-- The number of proper descendants. -/
def desc (u : A) : ℕ := (Finset.univ.filter fun z => Anc u z).card

theorem desc_lt (hW : WF A) {u w : A} (h : Anc u w) : desc w < desc u := by
  unfold desc
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨w, ?_, ?_⟩
    · simpa using h
    · simpa using anc_irrefl hW w
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact anc_trans hW h hz

/-- The number of left siblings of `w` among the children of `u`. -/
def key (u w : A) : ℕ := (Finset.univ.filter fun w' => Child u w' ∧ Sib w' w).card

/-- The children of `u`, in sibling order. -/
def kids (u : A) : List A :=
  ((Finset.univ.filter fun w => Child u w).toList).mergeSort
    fun a b => decide (key u a ≤ key u b)

theorem key_lt (hW : WF A) {u a b : A} (ha : Child u a) (hab : Sib a b) :
    key u a < key u b := by
  unfold key
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, hab⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      exact fun _ => sib_irrefl hW a
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, sib_trans hW hw.2 hab⟩

theorem mem_kids (u w : A) : w ∈ kids u ↔ Child u w := by
  have hperm := List.mergeSort_perm ((Finset.univ.filter fun w => Child u w).toList)
    fun a b => decide (key u a ≤ key u b)
  rw [kids, hperm.mem_iff, Finset.mem_toList]
  simp

theorem kids_nodup (u : A) : (kids u).Nodup := by
  have hperm := List.mergeSort_perm ((Finset.univ.filter fun w => Child u w).toList)
    fun a b => decide (key u a ≤ key u b)
  exact hperm.nodup_iff.mpr (Finset.nodup_toList _)

theorem kids_pairwise (hW : WF A) (u : A) : (kids u).Pairwise Sib := by
  have h1 := List.pairwise_mergeSort (le := fun a b => decide (key u a ≤ key u b))
    (fun a b c => by simp only [decide_eq_true_eq]; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((Finset.univ.filter fun w => Child u w).toList)
  refine (h1.and (kids_nodup u)).imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨hle, hne⟩ := hab
  rcases sib_total hW ((mem_kids u a).mp ha) ((mem_kids u b).mp hb) with h | h | h
  · exact absurd h hne
  · exact h
  · have := key_lt hW ((mem_kids u b).mp hb) h
    simp only [decide_eq_true_eq] at hle
    omega

theorem childList_kids (hW : WF A) (u : A) : ChildList u (kids u) :=
  ⟨fun w => mem_kids u w, kids_pairwise hW u⟩

/-- The label of `u`, read from its bits. -/
def lab (u : A) : ℕ := bitsOf (fun k => ∃ q, Bit u q ∧ rank q = k) (Fintype.card A + 1)

theorem rank_le (q : A) : rank q ≤ Fintype.card A := by
  unfold rank
  rw [← Nat.card_eq_fintype_card]
  exact Finite.card_subtype_le _

theorem hasLabel_lab (u : A) : HasLabel u (lab u) := by
  intro k
  unfold lab
  rw [testBit_bitsOf]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨q, -, rfl⟩ := h
    have := rank_le q
    omega

theorem rank_eq_card (q : A) : rank q = (Finset.univ.filter fun q' => PosLt q' q).card := by
  unfold rank
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem rank_inj (hW : WF A) {q q' : A} (hq : IsPos q) (hq' : IsPos q') (h : rank q = rank q') :
    q = q' := by
  have hlt : ∀ a b : A, PosLt a b → rank a < rank b := by
    intro a b hab
    rw [rank_eq_card, rank_eq_card]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨a, ?_, ?_⟩
      · simpa using hab
      · simpa using (hW.2.2.1 a a a).1
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (hW.2.2.1 z a b).2.1 hz hab
  rcases (hW.2.2.1 q q' q).2.2 hq hq' with e | l | l
  · exact e
  · have := hlt _ _ l; omega
  · have := hlt _ _ l; omega

theorem labEq_iff (hW : WF A) (x y : A) : LabEq x y ↔ lab x = lab y := by
  constructor
  · intro h
    unfold lab
    congr 1
    funext k
    apply propext
    exact exists_congr fun q => and_congr_left fun _ => h q
  · intro h q
    have key : ∀ x y : A, lab x = lab y → Bit x q → Bit y q := by
      intro x y h hx
      have h1 := (hasLabel_lab x (rank q)).mpr ⟨q, hx, rfl⟩
      rw [h] at h1
      obtain ⟨q', hq', hr⟩ := (hasLabel_lab y (rank q)).mp h1
      have e := rank_inj hW ((hW.2.1 y q').2.2.1 hq').2 ((hW.2.1 x q).2.2.1 hx).2 hr
      rw [← e]
      exact hq'
    exact ⟨key x y h, key y x h.symm⟩

/-! ### The represented trees -/

theorem exists_repr (hW : WF A) : ∀ n (u : A), desc u < n → ∃ t, Repr u t
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, u, h => by
    have IH : ∀ c ∈ kids u, ∃ t, Repr c t := fun c hc =>
      exists_repr hW n c (by have := desc_lt hW ((mem_kids u c).mp hc).1; omega)
    refine ⟨.node (lab u) ((kids u).attach.map fun c => Classical.choose (IH c.1 c.2)), ?_⟩
    rw [repr_node]
    refine ⟨hasLabel_lab u, kids u, childList_kids hW u, ?_⟩
    rw [reprList_iff]
    refine ⟨by simp, fun j h1 h2 => ?_⟩
    simp only [List.getElem_map, List.getElem_attach]
    exact Classical.choose_spec (IH _ (List.getElem_mem h1))

/-- The tree represented at `u`. -/
def T (u : A) : OTree ℕ := if h : ∃ t, Repr u t then Classical.choose h else .node 0 []

theorem repr_T (hW : WF A) (u : A) : Repr u (T u) := by
  have h : ∃ t, Repr u t := exists_repr hW (desc u + 1) u (Nat.lt_succ_self _)
  rw [T, dif_pos h]
  exact Classical.choose_spec h

theorem T_eq_of_repr (hW : WF A) {u : A} {t : OTree ℕ} (h : Repr u t) : T u = t :=
  repr_unique hW.2.2.2.2.1 _ u _ (repr_T hW u) h

theorem T_eq (hW : WF A) (u : A) : T u = .node (lab u) ((kids u).map T) := by
  apply T_eq_of_repr hW
  rw [repr_node]
  refine ⟨hasLabel_lab u, kids u, childList_kids hW u, ?_⟩
  rw [reprList_iff]
  refine ⟨by simp, fun j h1 h2 => ?_⟩
  simp only [List.getElem_map]
  exact repr_T hW _

/-- Following a position from `u`. -/
def nodeOf : A → List ℕ → Option A
  | u, [] => some u
  | u, i :: w => ((kids u)[i]?).bind fun c => nodeOf c w

@[simp] theorem nodeOf_nil (u : A) : nodeOf u [] = some u := rfl

theorem nodeOf_cons (u : A) (i : ℕ) (w : List ℕ) :
    nodeOf u (i :: w) = ((kids u)[i]?).bind fun c => nodeOf c w := rfl

theorem subtree_T (hW : WF A) : ∀ (w : List ℕ) (u : A),
    (T u).subtree? w = (nodeOf u w).map T
  | [], u => rfl
  | i :: w, u => by
    rw [T_eq hW u, nodeOf_cons, OTree.subtree?, List.getElem?_map]
    cases h : (kids u)[i]? with
    | none => rfl
    | some c => simp only [Option.map_some, Option.bind_some]; exact subtree_T hW w c

theorem nodeOf_append : ∀ (w w' : List ℕ) (u : A),
    nodeOf u (w ++ w') = (nodeOf u w).bind fun x => nodeOf x w'
  | [], w', u => rfl
  | i :: w, w', u => by
    rw [List.cons_append, nodeOf_cons, nodeOf_cons]
    cases (kids u)[i]? with
    | none => rfl
    | some c => exact nodeOf_append w w' c

theorem child_of_getElem? {u c : A} {i : ℕ} (h : (kids u)[i]? = some c) : Child u c :=
  (mem_kids u c).mp (List.mem_of_getElem? h)

theorem nodeOf_inT (hW : WF A) : ∀ (w : List ℕ) (u x : A), nodeOf u w = some x → InT u x
  | [], u, x, h => by simp at h; exact Or.inl h
  | i :: w, u, x, h => by
    rw [nodeOf_cons] at h
    cases hc : (kids u)[i]? with
    | none => rw [hc] at h; simp at h
    | some c =>
      rw [hc, Option.bind_some] at h
      exact inT_trans hW (Or.inr (child_of_getElem? hc).1) (nodeOf_inT hW w c x h)

theorem nodeOf_anc (hW : WF A) (u x : A) (i : ℕ) (w : List ℕ) (h : nodeOf u (i :: w) = some x) :
    Anc u x := by
  rw [nodeOf_cons] at h
  cases hc : (kids u)[i]? with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc, Option.bind_some] at h
    rcases nodeOf_inT hW w c x h with rfl | h2
    · exact (child_of_getElem? hc).1
    · exact anc_trans hW (child_of_getElem? hc).1 h2

/-- A proper descendant lies below a child. -/
theorem exists_child_of_anc (hW : WF A) {u y : A} (h : Anc u y) :
    ∃ c, Child u c ∧ InT c y := by
  let S := Finset.univ.filter fun z => Anc u z ∧ InT z y
  have hne : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, Or.inl rfl⟩⟩
  obtain ⟨c, hcS, hmax⟩ := S.exists_max_image desc hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hcS hmax
  refine ⟨c, ⟨hcS.1, fun w hw => ?_⟩, hcS.2⟩
  have h1 := hmax w ⟨hw.1, inT_trans hW (Or.inr hw.2) hcS.2⟩
  have h2 := desc_lt hW hw.2
  omega

theorem inT_nodeOf (hW : WF A) : ∀ n (u y : A), desc u < n → InT u y → ∃ w, nodeOf u w = some y
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, u, y, hn, h => by
    rcases h with rfl | h
    · exact ⟨[], rfl⟩
    obtain ⟨c, hc, hcy⟩ := exists_child_of_anc hW h
    obtain ⟨w, hw⟩ := inT_nodeOf hW n c y (by have := desc_lt hW hc.1; omega) hcy
    obtain ⟨i, hi⟩ := List.getElem_of_mem ((mem_kids u c).mpr hc)
    refine ⟨i :: w, ?_⟩
    rw [nodeOf_cons, List.getElem?_eq_getElem hi.1, hi.2]
    exact hw

theorem inT_iff_nodeOf (hW : WF A) (u y : A) : InT u y ↔ ∃ w, nodeOf u w = some y :=
  ⟨inT_nodeOf hW _ u y (Nat.lt_succ_self _), fun ⟨w, hw⟩ => nodeOf_inT hW w u y hw⟩

theorem getElem_kids_inj {u c : A} {i j : ℕ} (hi : (kids u)[i]? = some c)
    (hj : (kids u)[j]? = some c) : i = j := by
  have hn := kids_nodup u
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  exact (List.Nodup.getElem_inj_iff hn).mp (hi2.trans hj2.symm)

theorem nodeOf_inj (hW : WF A) : ∀ (w w' : List ℕ) (u x : A),
    nodeOf u w = some x → nodeOf u w' = some x → w = w'
  | [], [], _, _, _, _ => rfl
  | [], i :: w', u, x, h, h' => by
    simp at h; subst h
    exact absurd (nodeOf_anc hW _ _ i w' h') (anc_irrefl hW _)
  | i :: w, [], u, x, h, h' => by
    simp at h'; subst h'
    exact absurd (nodeOf_anc hW _ _ i w h) (anc_irrefl hW _)
  | i :: w, j :: w', u, x, h, h' => by
    rw [nodeOf_cons] at h h'
    cases hc : (kids u)[i]? with
    | none => rw [hc] at h; simp at h
    | some c =>
      cases hd : (kids u)[j]? with
      | none => rw [hd] at h'; simp at h'
      | some d =>
        rw [hc, Option.bind_some] at h
        rw [hd, Option.bind_some] at h'
        have hcd : c = d := by
          have h1 := nodeOf_inT hW w c x h
          have h2 := nodeOf_inT hW w' d x h'
          have hcc := child_of_getElem? hc
          have hdd := child_of_getElem? hd
          have key : ∀ {c d : A}, Child u c → Child u d → InT c x → InT d x → c = d ∨ Anc c d ∨
              Anc d c := by
            intro c d _ _ h1 h2
            rcases h1 with rfl | h1
            · rcases h2 with rfl | h2
              · exact Or.inl rfl
              · exact Or.inr (Or.inr h2)
            · rcases h2 with rfl | h2
              · exact Or.inr (Or.inl h1)
              · exact anc_comp hW h1 h2
          rcases key hcc hdd h1 h2 with e | a | a
          · exact e
          · exact absurd ⟨hcc.1, a⟩ (hdd.2 c)
          · exact absurd ⟨hdd.1, a⟩ (hcc.2 d)
        subst hcd
        rw [getElem_kids_inj hc hd, nodeOf_inj hW w w' c x h h']

/-! ### Sibling indices -/

theorem sib_kids_iff (hW : WF A) {u : A} {i k : ℕ} (hi : i < (kids u).length)
    (hk : k < (kids u).length) : Sib (kids u)[i] (kids u)[k] ↔ i < k := by
  have hp := kids_pairwise hW u
  rw [List.pairwise_iff_getElem] at hp
  constructor
  · intro h
    rcases lt_trichotomy i k with l | rfl | g
    · exact l
    · exact absurd h (sib_irrefl hW _)
    · exact absurd (sib_trans hW h (hp k i hk hi g)) (sib_irrefl hW _)
  · exact hp i k hi hk

theorem sib_common (hW : WF A) {c d : A} (h : Sib c d) :
    ∃ u i k, ∃ (hi : i < (kids u).length) (hk : k < (kids u).length),
      (kids u)[i] = c ∧ (kids u)[k] = d ∧ i < k := by
  obtain ⟨u, hc, hd⟩ := sib_parent hW h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_kids u c).mpr hc)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((mem_kids u d).mpr hd)
  exact ⟨u, i, k, hi, hk, rfl, rfl, (sib_kids_iff hW hi hk).mp h⟩

/-- The index of a node among its siblings (`0` for roots and non-nodes). -/
def sibIdx (c : A) : ℕ := if h : ∃ u, Child u c then (kids (Classical.choose h)).idxOf c else 0

theorem sibIdx_eq (hW : WF A) {u c : A} {i : ℕ} (h : (kids u)[i]? = some c) : sibIdx c = i := by
  have hc := child_of_getElem? h
  have hex : ∃ u, Child u c := ⟨u, hc⟩
  rw [sibIdx, dif_pos hex, parent_unique hW (Classical.choose_spec hex) hc]
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact (kids_nodup u).idxOf_getElem i hi

theorem sibIdx_of_noparent {c : A} (h : ∀ u, ¬Child u c) : sibIdx c = 0 := by
  rw [sibIdx, dif_neg (fun ⟨u, hu⟩ => h u hu)]

theorem exists_getElem_of_child {u c : A} (h : Child u c) : ∃ i : ℕ, (kids u)[i]? = some c := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((mem_kids u c).mpr h)
  refine ⟨i, ?_⟩
  rw [List.getElem?_eq_some_iff]
  exact ⟨hi, e⟩

theorem first_iff (hW : WF A) (c : A) : First c ↔ sibIdx c = 0 := by
  by_cases hp : ∃ u, Child u c
  · obtain ⟨u, hu⟩ := hp
    obtain ⟨i, hi⟩ := exists_getElem_of_child hu
    rw [sibIdx_eq hW hi]
    rw [List.getElem?_eq_some_iff] at hi
    obtain ⟨hi1, rfl⟩ := hi
    constructor
    · intro h
      by_contra hne
      exact h (kids u)[0] ((sib_kids_iff hW (by omega) hi1).mpr (by omega))
    · rintro rfl e he
      obtain ⟨u', i', k', hi', hk', rfl, hk2, hlt⟩ := sib_common hW he
      have hc1 : Child u' (kids u)[0] := hk2 ▸ (mem_kids u' _).mp (List.getElem_mem hk')
      have hpu : u' = u := parent_unique hW hc1 ((mem_kids u _).mp (List.getElem_mem hi1))
      subst hpu
      have := (List.Nodup.getElem_inj_iff (kids_nodup u')).mp hk2
      omega
  · push_neg at hp
    rw [sibIdx_of_noparent hp]
    refine ⟨fun _ => rfl, fun _ e he => ?_⟩
    obtain ⟨w, -, hw⟩ := sib_parent hW he
    exact hp w hw

theorem next_iff (hW : WF A) (c d : A) :
    Next c d ↔ ∃ u i, (kids u)[i]? = some c ∧ (kids u)[i + 1]? = some d := by
  constructor
  · rintro ⟨hs, hb⟩
    obtain ⟨u, i, k, hi, hk, rfl, rfl, hlt⟩ := sib_common hW hs
    refine ⟨u, i, List.getElem?_eq_getElem hi, ?_⟩
    by_contra hne
    have hk1 : i + 1 < k := by
      rcases Nat.lt_or_ge (i + 1) k with h | h
      · exact h
      · have : k = i + 1 := by omega
        subst this
        exact absurd (List.getElem?_eq_getElem hk) hne
    exact hb (kids u)[i + 1] ⟨(sib_kids_iff hW hi (by omega)).mpr (by omega),
      (sib_kids_iff hW (by omega) hk).mpr hk1⟩
  · rintro ⟨u, i, hc, hd⟩
    rw [List.getElem?_eq_some_iff] at hc hd
    obtain ⟨hi, rfl⟩ := hc
    obtain ⟨hi1, rfl⟩ := hd
    refine ⟨(sib_kids_iff hW hi hi1).mpr (by omega), fun e ⟨h1, h2⟩ => ?_⟩
    obtain ⟨u', i', k', hi', hk', h3, h4, hlt⟩ := sib_common hW h1
    have hc1 : Child u' (kids u)[i] := h3 ▸ (mem_kids u' _).mp (List.getElem_mem hi')
    have hpu : u' = u := parent_unique hW hc1 ((mem_kids u _).mp (List.getElem_mem hi))
    subst hpu
    have e1 := (List.Nodup.getElem_inj_iff (kids_nodup u')).mp h3
    subst e1
    subst h4
    have := (sib_kids_iff hW hk' hi1).mp h2
    omega

theorem sibIdx_next (hW : WF A) {c d : A} (h : Next c d) : sibIdx d = sibIdx c + 1 := by
  obtain ⟨u, i, hc, hd⟩ := (next_iff hW c d).mp h
  rw [sibIdx_eq hW hc, sibIdx_eq hW hd]

theorem exists_prev (hW : WF A) {d : A} {n : ℕ} (h : sibIdx d = n + 1) :
    ∃ c, Next c d ∧ sibIdx c = n := by
  by_cases hp : ∃ u, Child u d
  · obtain ⟨u, hu⟩ := hp
    obtain ⟨i, hi⟩ := exists_getElem_of_child hu
    rw [sibIdx_eq hW hi] at h
    subst h
    have hlen : n < (kids u).length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    refine ⟨(kids u)[n], (next_iff hW _ _).mpr ⟨u, n, List.getElem?_eq_getElem hlen, hi⟩,
      sibIdx_eq hW (List.getElem?_eq_getElem hlen)⟩
  · push_neg at hp
    rw [sibIdx_of_noparent hp] at h
    omega

/-- The four clauses on a guessed sibling-index relation. -/
def IdxOK (Idx : A → A → Prop) : Prop :=
  (∀ c d, Idx c d → (First c ↔ First d)) ∧
  (∀ c d c0, Idx c d → Next c0 c → ∃ d0, Next d0 d ∧ Idx c0 d0) ∧
  (∀ c d, First c → First d → Idx c d) ∧
  (∀ c d c' d', Idx c d → Next c c' → Next d d' → Idx c' d')

theorem idxOK_sibIdx (hW : WF A) : IdxOK (fun c d : A => sibIdx c = sibIdx d) := by
  refine ⟨fun c d h => ?_, fun c d c0 h hn => ?_, fun c d hc hd => ?_,
    fun c d c' d' h h1 h2 => ?_⟩
  · rw [first_iff hW, first_iff hW, h]
  · have h1 := sibIdx_next hW hn
    obtain ⟨d0, hd0, hd0i⟩ := exists_prev hW (h.symm.trans h1)
    exact ⟨d0, hd0, hd0i.symm⟩
  · show sibIdx c = sibIdx d
    rw [(first_iff hW c).mp hc, (first_iff hW d).mp hd]
  · show sibIdx c' = sibIdx d'
    rw [sibIdx_next hW h1, sibIdx_next hW h2, h]

theorem idxOK_iff (hW : WF A) {Idx : A → A → Prop} (h : IdxOK Idx) (c d : A) :
    Idx c d ↔ sibIdx c = sibIdx d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · intro hcd
    induction hn : sibIdx c generalizing c d with
    | zero =>
      rw [← first_iff hW] at hn
      exact ((first_iff hW d).mp ((h1 c d hcd).mp hn)).symm
    | succ n ih =>
      obtain ⟨c0, hc0, hc0i⟩ := exists_prev hW hn
      obtain ⟨d0, hd0, hd⟩ := h2 c d c0 hcd hc0
      rw [sibIdx_next hW hd0, ← ih c0 d0 hd hc0i]
  · intro hcd
    induction hn : sibIdx c generalizing c d with
    | zero =>
      exact h3 c d ((first_iff hW c).mpr hn) ((first_iff hW d).mpr (hcd ▸ hn))
    | succ n ih =>
      obtain ⟨c0, hc0, hc0i⟩ := exists_prev hW hn
      obtain ⟨d0, hd0, hd0i⟩ := exists_prev hW (hcd ▸ hn)
      exact h4 c0 d0 c d (ih c0 d0 (hc0i.trans hd0i.symm) hc0i) hc0 hd0

/-- Children correspondence, as checked first-order with the index relation. -/
def CC (Idx R : A → A → Prop) (x y : A) : Prop :=
  (∀ c, Child x c → ∃ d, Child y d ∧ Idx c d) ∧
  (∀ d, Child y d → ∃ c, Child x c ∧ Idx c d) ∧
  (∀ c d, Child x c → Child y d → Idx c d → R c d)

theorem cc_iff (hW : WF A) {Idx : A → A → Prop} (hI : IdxOK Idx) (R : A → A → Prop) (x y : A) :
    CC Idx R x y ↔ List.Forall₂ R (kids x) (kids y) := by
  have hidx : ∀ {u : A} {i : ℕ} (hi : i < (kids u).length), sibIdx (kids u)[i] = i :=
    fun hi => sibIdx_eq hW (List.getElem?_eq_getElem hi)
  rw [List.forall₂_iff_get]
  simp only [List.get_eq_getElem]
  constructor
  · rintro ⟨ha, hb, hc⟩
    have hle : ∀ {x y : A}, (∀ c, Child x c → ∃ d, Child y d ∧ Idx c d) →
        (kids x).length ≤ (kids y).length := by
      intro x y h
      by_contra hlt
      push_neg at hlt
      obtain ⟨d, hd, hcd⟩ := h _ ((mem_kids x _).mp
        (List.getElem_mem (show (kids y).length < (kids x).length from hlt)))
      rw [idxOK_iff hW hI, hidx] at hcd
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((mem_kids y d).mpr hd)
      rw [hidx] at hcd
      omega
    have hle' : (kids y).length ≤ (kids x).length := by
      by_contra hlt
      push_neg at hlt
      obtain ⟨c, hc', hcd⟩ := hb _ ((mem_kids y _).mp
        (List.getElem_mem (show (kids x).length < (kids y).length from hlt)))
      rw [idxOK_iff hW hI, hidx] at hcd
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((mem_kids x c).mpr hc')
      rw [hidx] at hcd
      omega
    refine ⟨le_antisymm (hle ha) hle', fun i h1 h2 => hc _ _ ((mem_kids x _).mp
      (List.getElem_mem h1)) ((mem_kids y _).mp (List.getElem_mem h2)) ?_⟩
    rw [idxOK_iff hW hI, hidx, hidx]
  · rintro ⟨hlen, hR⟩
    refine ⟨fun c hc => ?_, fun d hd => ?_, fun c d hc hd hcd => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_kids x c).mpr hc)
      refine ⟨(kids y)[i]'(hlen ▸ hi), (mem_kids y _).mp (List.getElem_mem _), ?_⟩
      rw [idxOK_iff hW hI, hidx, hidx]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_kids y d).mpr hd)
      refine ⟨(kids x)[i]'(hlen.symm ▸ hi), (mem_kids x _).mp (List.getElem_mem _), ?_⟩
      rw [idxOK_iff hW hI, hidx, hidx]
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((mem_kids x c).mpr hc)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((mem_kids y d).mpr hd)
      rw [idxOK_iff hW hI, hidx, hidx] at hcd
      subst hcd
      exact hR i hi hk

end LTT
