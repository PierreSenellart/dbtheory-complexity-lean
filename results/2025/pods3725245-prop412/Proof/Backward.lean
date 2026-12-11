import Proof.Gadget
import Proof.Walks

/-! # From a contingency set to a vertex cover -/

namespace PropProof

open Problem (Letter)
open Classical

/-- Disjoint sets each meeting `S` are at most as many as the elements of `S`. -/
theorem encard_le_of_hits {ι α : Type} (I : Set ι) (H : ι → Set α) (S : Set α)
    (hhit : ∀ i ∈ I, ∃ f ∈ S, f ∈ H i)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, ∀ f, f ∈ H i → f ∈ H j → i = j) :
    I.encard ≤ S.encard := by
  by_cases hα : Nonempty α
  swap
  · have : I = ∅ := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hi
      obtain ⟨f, _, _⟩ := hhit i hi
      exact hα ⟨f⟩
    simp [this]
  choose! σ hσS hσH using hhit
  refine Set.encard_le_encard_of_injOn (f := σ) (fun i hi => hσS i hi) ?_
  intro i hi j hj h
  exact hdisj i hi j hj (σ i) (hσH i hi) (h ▸ hσH j hj)

/-- Facts whose tags are in `L` and whose head tuple is `tup`. -/
def Hk {A : Type} (L : List (Tag × Letter × Tag)) (tup : Fin 2 → A) :
    Set (Spec.Edge (Node A)) :=
  {f | (f.1.1, f.2.1, f.2.2.1) ∈ L ∧ f.2.2.2 = tup}

/-- Four pairwise disjoint matches of a gadget avoiding its endpoint facts. -/
def P4 : Fin 4 → List (Tag × Letter × Tag) :=
  ![[(.n5, .a, .n4), (.n4, .x, .n1), (.n1, .b, .n2)],
    [(.n8, .c, .n7), (.n7, .x, .n1), (.n1, .d, .n3)],
    [(.n14, .c, .n12), (.n12, .x, .n9), (.n9, .d, .n10)],
    [(.n13, .a, .n12), (.n12, .x, .n15), (.n15, .b, .n16)]]

/-- Five pairwise disjoint matches of a gadget, the endpoint facts removed
(first four). -/
def P5 : Fin 4 → List (Tag × Letter × Tag) :=
  ![[(.t, .x, .n1), (.n1, .b, .n2)],
    [(.n6, .c, .n4), (.n4, .x, .n1), (.n1, .d, .n3)],
    [(.n8, .c, .n7), (.n7, .x, .n9), (.n9, .d, .n10)],
    [(.n13, .a, .n12), (.n12, .x, .n9), (.n9, .b, .n11)]]

/-- The fifth of the five disjoint matches. -/
def P5l : List (Tag × Letter × Tag) := [(.t, .x, .n15), (.n15, .b, .n16)]

set_option maxRecDepth 100000 in
theorem P4_disj : ∀ i j : Fin 4, i ≠ j → ∀ k ∈ P4 i, k ∉ P4 j := by decide
set_option maxRecDepth 100000 in
theorem P5_disj : ∀ i j : Fin 4, i ≠ j → ∀ k ∈ P5 i, k ∉ P5 j := by decide
set_option maxRecDepth 100000 in
theorem P5l_disj : ∀ i : Fin 4, ∀ k ∈ P5 i, k ∉ P5l := by decide
theorem P4_vtx : ∀ i : Fin 4, ((Tag.s, Letter.a, Tag.t) : Tag × Letter × Tag) ∉ P4 i := by
  decide
theorem P5_vtx : ∀ i : Fin 4, ((Tag.s, Letter.a, Tag.t) : Tag × Letter × Tag) ∉ P5 i := by
  decide

theorem tup_inj {A : Type} {u v u' v' : A} (h : (![u, v] : Fin 2 → A) = ![u', v']) :
    u = u' ∧ v = v' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

section

variable {A : Type} (Adj : A → A → Prop) (Mk : A → Prop) (S : Set (Spec.Edge (Node A)))

theorem hit (hno : ¬ Spec.HasLWalk (Dset Adj \ S)) (f1 f2 f3 : Spec.Edge (Node A))
    (h1 : f1 ∈ Dset Adj) (h2 : f2 ∈ Dset Adj) (h3 : f3 ∈ Dset Adj)
    (c12 : f1.2.2 = f2.1) (c23 : f2.2.2 = f3.1)
    (hl : (f1.2.1 = .a ∧ f2.2.1 = .x ∧ f3.2.1 = .b) ∨
        (f1.2.1 = .c ∧ f2.2.1 = .x ∧ f3.2.1 = .d)) :
    f1 ∈ S ∨ f2 ∈ S ∨ f3 ∈ S := by
  by_contra hc
  push Not at hc
  exact hno ((hasLWalk_iff _).mpr ⟨f1, f2, f3, ⟨h1, hc.1⟩, ⟨h2, hc.2.1⟩, ⟨h3, hc.2.2⟩,
    c12, c23, hl⟩)

/-- A walk inside one gadget copy is hit by `S`. -/
theorem hit_g (hno : ¬ Spec.HasLWalk (Dset Adj \ S)) (u v : A) (hE : E Adj u v)
    (τ1 τ2 τ3 : Tag × Letter × Tag)
    (g1 : gEdge τ1.1 τ1.2.1 τ1.2.2 = true) (g2 : gEdge τ2.1 τ2.2.1 τ2.2.2 = true)
    (g3 : gEdge τ3.1 τ3.2.1 τ3.2.2 = true)
    (c12 : τ1.2.2 = τ2.1) (c23 : τ2.2.2 = τ3.1)
    (hl : (τ1.2.1 = .a ∧ τ2.2.1 = .x ∧ τ3.2.1 = .b) ∨
        (τ1.2.1 = .c ∧ τ2.2.1 = .x ∧ τ3.2.1 = .d)) (Lst : List (Tag × Letter × Tag))
    (m1 : τ1 ∈ Lst) (m2 : τ2 ∈ Lst) (m3 : τ3 ∈ Lst) :
    ∃ f ∈ S, f ∈ Hk Lst ![u, v] := by
  have hD : ∀ τ : Tag × Letter × Tag, gEdge τ.1 τ.2.1 τ.2.2 = true → gf τ u v ∈ Dset Adj := by
    intro τ hτ
    simp [Dset, Fct, gf, hτ, hE]
  have hm : ∀ τ ∈ Lst, gf τ u v ∈ Hk Lst ![u, v] := fun τ hτ => ⟨hτ, rfl⟩
  rcases hit Adj S hno (gf τ1 u v) (gf τ2 u v) (gf τ3 u v) (hD _ g1) (hD _ g2) (hD _ g3)
    (by simp [gf, c12]) (by simp [gf, c23]) hl with h | h | h
  · exact ⟨_, h, hm _ m1⟩
  · exact ⟨_, h, hm _ m2⟩
  · exact ⟨_, h, hm _ m3⟩

/-- The endpoint facts of the edge `(u, v)` both survive. -/
def Bd (u v : A) : Prop := vfact u ∉ S ∧ vfact v ∉ S

/-- The index set of the packing. -/
def Idx : Set (A ⊕ ((A × A) × Fin 4) ⊕ (A × A)) :=
  Sum.inl '' {v | vfact v ∈ S} ∪
    Sum.inr '' (Sum.inl '' EF Adj ∪ Sum.inr '' {e | E Adj e.1 e.2 ∧ Bd S e.1 e.2})

/-- The sets of the packing. -/
noncomputable def Hs : A ⊕ ((A × A) × Fin 4) ⊕ (A × A) → Set (Spec.Edge (Node A))
  | .inl v => Hk [(.s, .a, .t)] ![v, v]
  | .inr (.inl ((u, v), i)) => Hk (if Bd S u v then P5 i else P4 i) ![u, v]
  | .inr (.inr (u, v)) => Hk P5l ![u, v]

theorem hits (hno : ¬ Spec.HasLWalk (Dset Adj \ S)) :
    ∀ i ∈ Idx Adj S, ∃ f ∈ S, f ∈ Hs S i := by
  rintro i ((⟨v, hv, rfl⟩) | ⟨_, (⟨⟨⟨u, v⟩, i⟩, hE, rfl⟩ | ⟨⟨u, v⟩, ⟨hE, hb⟩, rfl⟩), rfl⟩)
  · exact ⟨vfact v, hv, by simp [Hs, Hk, vfact]⟩
  · simp only [EF, Set.mem_ofPred_eq] at hE
    have hvu : vfact u ∈ Dset Adj := by simp [Dset, Fct, vfact]
    have hxin : (((Tag.t, ![u, u]), Letter.x, (Tag.n1, ![u, v])) : Spec.Edge (Node A)) ∈
        Dset Adj := by simp [Dset, Fct, hE]
    have hb12 : gf (.n1, .b, .n2) u v ∈ Dset Adj := by simp [Dset, Fct, gf, gEdge, hE]
    by_cases hb : Bd S u v
    · simp only [Hs, hb, ite_true]
      fin_cases i <;> simp only [P5, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · rcases hit Adj S hno _ _ _ hvu hxin hb12 rfl (by simp [gf]) (Or.inl ⟨rfl, rfl, rfl⟩)
          with h | h | h
        · exact absurd h hb.1
        · exact ⟨_, h, by simp [Hk]⟩
        · exact ⟨_, h, by simp [Hk, gf]⟩
      · exact hit_g Adj S hno u v hE (.n6, .c, .n4) (.n4, .x, .n1) (.n1, .d, .n3) rfl rfl rfl
          rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩) _ (by simp) (by simp) (by simp)
      · exact hit_g Adj S hno u v hE (.n8, .c, .n7) (.n7, .x, .n9) (.n9, .d, .n10) rfl rfl rfl
          rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩) _ (by simp) (by simp) (by simp)
      · exact hit_g Adj S hno u v hE (.n13, .a, .n12) (.n12, .x, .n9) (.n9, .b, .n11) rfl rfl
          rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩) _ (by simp) (by simp) (by simp)
    · simp only [Hs, hb, ite_false]
      fin_cases i <;> simp only [P4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact hit_g Adj S hno u v hE (.n5, .a, .n4) (.n4, .x, .n1) (.n1, .b, .n2) rfl rfl rfl
          rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩) _ (by simp) (by simp) (by simp)
      · exact hit_g Adj S hno u v hE (.n8, .c, .n7) (.n7, .x, .n1) (.n1, .d, .n3) rfl rfl rfl
          rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩) _ (by simp) (by simp) (by simp)
      · exact hit_g Adj S hno u v hE (.n14, .c, .n12) (.n12, .x, .n9) (.n9, .d, .n10) rfl rfl
          rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩) _ (by simp) (by simp) (by simp)
      · exact hit_g Adj S hno u v hE (.n13, .a, .n12) (.n12, .x, .n15) (.n15, .b, .n16) rfl rfl
          rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩) _ (by simp) (by simp) (by simp)
  · have hvv : vfact v ∈ Dset Adj := by simp [Dset, Fct, vfact]
    have hxout : (((Tag.t, ![v, v]), Letter.x, (Tag.n15, ![u, v])) : Spec.Edge (Node A)) ∈
        Dset Adj := by simp [Dset, Fct, hE]
    have hb15 : gf (.n15, .b, .n16) u v ∈ Dset Adj := by simp [Dset, Fct, gf, gEdge, hE]
    rcases hit Adj S hno _ _ _ hvv hxout hb15 rfl (by simp [gf]) (Or.inl ⟨rfl, rfl, rfl⟩)
      with h | h | h
    · exact absurd h hb.2
    · exact ⟨_, h, by simp [Hs, Hk, P5l]⟩
    · exact ⟨_, h, by simp [Hs, Hk, P5l, gf]⟩

theorem disj : ∀ i ∈ Idx Adj S, ∀ j ∈ Idx Adj S, ∀ f, f ∈ Hs S i → f ∈ Hs S j → i = j := by
  rintro i hi j hj ⟨⟨t1, p⟩, l, ⟨t2, q⟩⟩ h1 h2
  rcases i with v | ⟨⟨u, v⟩, i⟩ | ⟨u, v⟩ <;> rcases j with v' | ⟨⟨u', v'⟩, j⟩ | ⟨u', v'⟩ <;>
    simp only [Hs, Hk, Set.mem_ofPred_eq] at h1 h2 <;> obtain ⟨hk1, ht1⟩ := h1 <;>
    obtain ⟨hk2, ht2⟩ := h2 <;> rw [ht1] at ht2 <;> have ht := tup_inj ht2
  · rw [ht.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
    rw [hk1] at hk2
    split_ifs at hk2
    · exact absurd hk2 (P5_vtx j)
    · exact absurd hk2 (P4_vtx j)
  · simp [P5l] at hk1 hk2
    rw [hk1.1] at hk2
    simp at hk2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
    rw [hk2] at hk1
    split_ifs at hk1
    · exact absurd hk1 (P5_vtx i)
    · exact absurd hk1 (P4_vtx i)
  · obtain ⟨rfl, rfl⟩ := ht
    congr
    by_contra hij
    split_ifs at hk1 hk2
    · exact P5_disj i j hij _ hk1 hk2
    · exact P4_disj i j hij _ hk1 hk2
  · obtain ⟨rfl, rfl⟩ := ht
    exfalso
    have hb : Bd S u v := by
      simp only [Idx, Set.mem_union, Set.mem_image] at hj
      rcases hj with ⟨_, _, h⟩ | ⟨_, (⟨_, _, h⟩ | ⟨e, he, h⟩), h'⟩
      · cases h
      · cases h'; cases h
      · cases h'; cases h; exact he.2
    simp only [hb, ite_true] at hk1
    exact P5l_disj i _ hk1 hk2
  · simp [P5l] at hk1 hk2
    rw [hk2.1] at hk1
    simp at hk1
  · obtain ⟨rfl, rfl⟩ := ht
    exfalso
    have hb : Bd S u v := by
      simp only [Idx, Set.mem_union, Set.mem_image] at hi
      rcases hi with ⟨_, _, h⟩ | ⟨_, (⟨_, _, h⟩ | ⟨e, he, h⟩), h'⟩
      · cases h
      · cases h'; cases h
      · cases h'; cases h; exact he.2
    simp only [hb, ite_true] at hk2
    exact P5l_disj j _ hk2 hk1
  · obtain ⟨rfl, rfl⟩ := ht
    rfl

end

/-- A contingency set at most as large as the marked set of the encoding gives
a vertex cover at most as large as the marked set. -/
theorem backward {A : Type} [Finite A] (Adj : A → A → Prop) (Mk : A → Prop)
    (h : Spec.ResLe (Dset Adj) (Mset Adj Mk).encard) :
    ∃ C : A → Prop, (∀ x y, x ≠ y → Adj x y → C x ∨ C y) ∧
      {x | C x}.ncard ≤ {x | Mk x}.ncard := by
  obtain ⟨S, -, hno, hcard⟩ := h
  have hI : (Idx Adj S).encard ≤ S.encard :=
    encard_le_of_hits _ (Hs S) S (hits Adj S hno) (disj Adj S)
  rw [Idx, encard_sum_images, encard_sum_images] at hI
  rw [mset_encard] at hcard
  set Bad := {e : A × A | E Adj e.1 e.2 ∧ Bd S e.1 e.2} with hBad
  refine ⟨fun x => vfact x ∈ S ∨ ∃ y, E Adj x y ∧ Bd S x y, ?_, ?_⟩
  · intro x y hxy hadj
    by_cases hx : vfact x ∈ S
    · exact Or.inl (Or.inl hx)
    by_cases hy : vfact y ∈ S
    · exact Or.inr (Or.inl hy)
    exact Or.inl (Or.inr ⟨y, ⟨hxy, hadj⟩, hx, hy⟩)
  · have hsub : {x | vfact x ∈ S ∨ ∃ y, E Adj x y ∧ Bd S x y} ⊆
        {v | vfact v ∈ S} ∪ Prod.fst '' Bad := by
      rintro x (hx | ⟨y, hE, hb⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨(x, y), ⟨hE, hb⟩, rfl⟩
    have h1 := (Set.encard_le_encard hsub).trans
      ((Set.encard_union_le _ _).trans (add_le_add le_rfl (Set.encard_image_le _ _)))
    have hfin : (EF Adj).encard ≠ ⊤ := (Set.toFinite _).encard_lt_top.ne
    have h2 : {v | vfact v ∈ S}.encard + Bad.encard ≤ {x | Mk x}.encard := by
      rw [← ENat.add_le_add_iff_right hfin]
      calc {v | vfact v ∈ S}.encard + Bad.encard + (EF Adj).encard
          = {v | vfact v ∈ S}.encard + ((EF Adj).encard + Bad.encard) := by
            rw [add_assoc, add_comm Bad.encard]
        _ ≤ S.encard := hI
        _ ≤ _ := hcard
    have h3 := h1.trans h2
    rw [← (Set.toFinite {x | Mk x}).cast_ncard_eq,
      ← (Set.toFinite {x | vfact x ∈ S ∨ ∃ y, E Adj x y ∧ Bd S x y}).cast_ncard_eq] at h3
    exact_mod_cast h3

end PropProof
