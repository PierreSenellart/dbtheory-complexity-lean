import Proof.Embed
import Proof.Gadget
import Proof.Indep
import Proof.Matching
import Proof.Algebra

/-! The gadget instances built from a table, and their Shapley values. -/

namespace Proof

open Problem Finset Polynomial

variable (A : List (List Bool))

/-- The edges of the table, as a list. -/
def elist : List (ℕ × ℕ) :=
  (List.range A.length).flatMap fun i =>
    ((List.range A.length).filter fun j => entry A i j).map fun j => (i, j)

lemma mem_elist {e : ℕ × ℕ} : e ∈ elist A ↔ e ∈ edges A := by
  rw [mem_edges]
  simp only [elist, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩; exact ⟨hi, hj, hij⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨e.1, h1, e.2, ⟨h2, h3⟩, rfl⟩

lemma elist_nodup : (elist A).Nodup := by
  unfold elist
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_range).filter _).map (fun a b h => (Prod.mk.inj h).2), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro i i' _ _ hne
  rw [Function.onFun, List.disjoint_left]
  intro e he he'
  simp only [List.mem_map] at he he'
  obtain ⟨_, _, rfl⟩ := he
  obtain ⟨_, _, h⟩ := he'
  exact hne (Prod.mk.inj h).1.symm

lemma elist_toFinset : (elist A).toFinset = edges A := by
  ext e; simp [mem_elist]

lemma length_elist : (elist A).length = (edges A).card := by
  rw [← elist_toFinset, List.toFinset_card_of_nodup (elist_nodup A)]

/-- The number of copies of each vertex. -/
def reps : ℕ := (elist A).length + 1

/-- The values of the vertex copies. -/
def vcopies : List ℕ :=
  (List.range (2 * A.length)).flatMap fun v => (List.range (reps A)).map fun c => Nat.pair v c

/-- The incidence pairs. -/
def incid : List (ℕ × ℕ) :=
  (elist A).flatMap fun e => (List.range (reps A)).flatMap fun c =>
    [(Nat.pair e.1 c, Nat.pair e.1 e.2), (Nat.pair (A.length + e.2) c, Nat.pair e.1 e.2)]

/-- The bipartite structure of the `m`-th gadget instance. -/
def rst (m : ℕ) : RST where
  xs := vcopies A ++ (List.range (m + 1)).map fun k => Nat.pair (2 * A.length + k) 0
  ys := (elist A).map fun e => Nat.pair e.1 e.2
  yx := [Nat.pair A.length 0]
  es := incid A ++ (List.range (m + 1)).map fun k =>
    (Nat.pair (2 * A.length + k) 0, Nat.pair A.length 0)
  a0 := Nat.pair (2 * A.length) 0

lemma mem_vcopies {a : ℕ} :
    a ∈ vcopies A ↔ ∃ v < 2 * A.length, ∃ c < reps A, a = Nat.pair v c := by
  simp only [vcopies, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨v, hv, c, hc, rfl⟩; exact ⟨v, hv, c, hc, rfl⟩
  · rintro ⟨v, hv, c, hc, rfl⟩; exact ⟨v, hv, c, hc, rfl⟩

lemma mem_incid {e : ℕ × ℕ} :
    e ∈ incid A ↔ ∃ d ∈ edges A, ∃ c < reps A,
      (e = (Nat.pair d.1 c, Nat.pair d.1 d.2) ∨ e = (Nat.pair (A.length + d.2) c, Nat.pair d.1 d.2)) := by
  simp only [incid, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false,
    mem_elist]


section Facts

variable {Q : CQ} (W : Witness Q) (hQ : Q.SelfJoinFree)

lemma fact1_inj {a a' : ℕ} : fact W W.i1 a 0 = fact W W.i1 a' 0 ↔ a = a' :=
  ⟨fun h => fact_x_eq W W.x1 h, fun h => h ▸ rfl⟩

lemma fact3_inj {b b' : ℕ} : fact W W.i3 0 b = fact W W.i3 0 b' ↔ b = b' :=
  ⟨fun h => fact_y_eq W W.y3 h, fun h => h ▸ rfl⟩

include hQ in
lemma fact13_ne (a b a' b' : ℕ) : fact W W.i1 a b ≠ fact W W.i3 a' b' := by
  intro h
  exact i1_ne_i3 W (rel_inj hQ (by rw [← fact_rel W W.i1 a b, h]; rfl))

/-- The fact `f`. -/
def fF : Fact := fact W W.i1 (Nat.pair (2 * A.length) 0) 0

/-- The blockers. -/
def Gset (m : ℕ) : Finset Fact :=
  ((List.range m).map fun k => fact W W.i1 (Nat.pair (2 * A.length + (k + 1)) 0) 0).toFinset

/-- The facts of the vertex copies. -/
def Uset : Finset Fact := ((vcopies A).map fun a => fact W W.i1 a 0).toFinset

/-- The facts of the edges. -/
def Wset : Finset Fact := ((elist A).map fun e => fact W W.i3 0 (Nat.pair e.1 e.2)).toFinset

/-- Some vertex copy and its edge are both present. -/
def phi (C : Finset Fact) : Prop :=
  ∃ e ∈ incid A, fact W W.i1 e.1 0 ∈ C ∧ fact W W.i3 0 e.2 ∈ C

instance : DecidablePred (phi A W) := by unfold phi; infer_instance

lemma mem_Gset {m : ℕ} {u : Fact} :
    u ∈ Gset A W m ↔ ∃ k < m, u = fact W W.i1 (Nat.pair (2 * A.length + (k + 1)) 0) 0 := by
  simp only [Gset, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

lemma mem_Uset {u : Fact} : u ∈ Uset A W ↔ ∃ a ∈ vcopies A, u = fact W W.i1 a 0 := by
  simp only [Uset, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

lemma mem_Wset {u : Fact} :
    u ∈ Wset A W ↔ ∃ d ∈ edges A, u = fact W W.i3 0 (Nat.pair d.1 d.2) := by
  simp only [Wset, List.mem_toFinset, List.mem_map, mem_elist]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩

lemma pair_vcopy_ne {a k : ℕ} (ha : a ∈ vcopies A) : a ≠ Nat.pair (2 * A.length + k) 0 := by
  obtain ⟨v, hv, c, -, rfl⟩ := (mem_vcopies A).1 ha
  intro h
  have := (Nat.pair_eq_pair.1 h).1
  omega

lemma endo_eq (m : ℕ) :
    (endoList W (rst A m)).toFinset = insert (fF A W) (Gset A W m ∪ (Uset A W ∪ Wset A W)) := by
  ext u
  simp only [List.mem_toFinset, mem_endoList, mem_insert, mem_union, mem_Gset, mem_Uset,
    mem_Wset, rst, List.mem_append, List.mem_map, List.mem_range, fF]
  constructor
  · rintro (⟨a, ha | ⟨k, hk, rfl⟩, rfl⟩ | ⟨b, ⟨d, hd, rfl⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    · rcases k with _ | k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨d, (mem_elist A).1 hd, rfl⟩))
  · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact Or.inl ⟨_, Or.inr ⟨0, by omega, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨k + 1, by omega, rfl⟩, rfl⟩
    · exact Or.inl ⟨a, Or.inl ha, rfl⟩
    · exact Or.inr ⟨_, ⟨d, (mem_elist A).2 hd, rfl⟩, rfl⟩

include hQ in
lemma fF_not_mem (m : ℕ) : fF A W ∉ Gset A W m ∪ (Uset A W ∪ Wset A W) := by
  simp only [mem_union, mem_Gset, mem_Uset, mem_Wset, fF, fact1_inj, not_or]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, -, hk⟩
    have := (Nat.pair_eq_pair.1 hk).1; omega
  · rintro ⟨a, ha, h⟩
    exact pair_vcopy_ne A (k := 0) ha (by simpa using h.symm)
  · rintro ⟨d, -, h⟩
    exact fact13_ne W hQ _ _ _ _ h

include hQ in
lemma disjoint_GB (m : ℕ) : Disjoint (Gset A W m) (Uset A W ∪ Wset A W) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨k, -, rfl⟩ := (mem_Gset A W).1 hu
  rcases Finset.mem_union.1 hu' with h | h
  · obtain ⟨a, ha, he⟩ := (mem_Uset A W).1 h
    exact pair_vcopy_ne A ha ((fact1_inj W).1 he).symm
  · obtain ⟨d, -, he⟩ := (mem_Wset A W).1 h
    exact fact13_ne W hQ _ _ _ _ he

include hQ in
lemma disjoint_UW : Disjoint (Uset A W) (Wset A W) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨a, -, rfl⟩ := (mem_Uset A W).1 hu
  obtain ⟨d, -, he⟩ := (mem_Wset A W).1 hu'
  exact fact13_ne W hQ _ _ _ _ he


lemma mem_es_iff_cases {C : Finset Fact} (m : ℕ) (hC : C ⊆ (endoList W (rst A m)).toFinset.erase (fF A W)) :
    (∃ e ∈ (rst A m).es, fact W W.i1 e.1 0 ∈ C ∧ (fact W W.i3 0 e.2 ∈ C ∨ e.2 ∈ (rst A m).yx)) ↔
      (¬ Disjoint C (Gset A W m) ∨ phi A W (C ∩ (Uset A W ∪ Wset A W))) := by
  have hpairne : ∀ d ∈ edges A, Nat.pair d.1 d.2 ≠ Nat.pair A.length 0 := by
    intro d hd h
    have := ((mem_edges A).1 hd).1
    have := (Nat.pair_eq_pair.1 h).1; omega
  constructor
  · rintro ⟨e, he, h1, h3⟩
    simp only [rst, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with he | ⟨k, hk, rfl⟩
    · right
      obtain ⟨d, hd, c, hc, hed⟩ := (mem_incid A).1 he
      have hbe : e.2 = Nat.pair d.1 d.2 := by rcases hed with rfl | rfl <;> rfl
      have h3' : fact W W.i3 0 e.2 ∈ C := by
        rcases h3 with h3 | h3
        · exact h3
        · simp only [rst, List.mem_singleton] at h3
          exact absurd (hbe ▸ h3) (hpairne d hd)
      refine ⟨e, he, Finset.mem_inter.2 ⟨h1, ?_⟩, Finset.mem_inter.2 ⟨h3', ?_⟩⟩
      · refine Finset.mem_union_left _ ((mem_Uset A W).2 ⟨e.1, ?_, rfl⟩)
        rw [mem_vcopies]
        have := (mem_edges A).1 hd
        rcases hed with rfl | rfl
        · exact ⟨d.1, by omega, c, hc, rfl⟩
        · exact ⟨A.length + d.2, by omega, c, hc, rfl⟩
      · exact Finset.mem_union_right _ ((mem_Wset A W).2 ⟨d, hd, by rw [hbe]⟩)
    · left
      rcases k with _ | k
      · exact absurd h1 (fun h => by
          have := hC h
          simp [fF] at this)
      · rw [Finset.not_disjoint_iff]
        exact ⟨_, h1, (mem_Gset A W).2 ⟨k, by omega, rfl⟩⟩
  · rintro (hG | ⟨e, he, h1, h3⟩)
    · obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.1 hG
      obtain ⟨k, hk, rfl⟩ := (mem_Gset A W).1 hu'
      refine ⟨(Nat.pair (2 * A.length + (k + 1)) 0, Nat.pair A.length 0), ?_, hu, Or.inr ?_⟩
      · simp only [rst, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨k + 1, by omega, rfl⟩
      · simp [rst]
    · refine ⟨e, ?_, (Finset.mem_inter.1 h1).1, Or.inl (Finset.mem_inter.1 h3).1⟩
      simp only [rst, List.mem_append]
      exact Or.inl he

include hQ in
lemma hmarg (hS : Q.Safe) (α : AggFn) (m : ℕ) (C : Finset Fact)
    (hC : C ⊆ (endoList W (rst A m)).toFinset.erase (fF A W)) :
    aggQuery α Q (fun _ => 1) (insert (fF A W) C ∪ (exoList W (rst A m)).toFinset) -
        aggQuery α Q (fun _ => 1) (C ∪ (exoList W (rst A m)).toFinset) =
      if Disjoint C (Gset A W m) ∧ ¬ phi A W (C ∩ (Uset A W ∪ Wset A W)) then 1 else 0 := by
  have hC0 : C ⊆ (endoList W (rst A m)).toFinset := hC.trans (Finset.erase_subset _ _)
  have hfmem : fF A W ∈ (endoList W (rst A m)).toFinset := by
    rw [endo_eq]; exact Finset.mem_insert_self _ _
  have hC1 : insert (fF A W) C ⊆ (endoList W (rst A m)).toFinset :=
    Finset.insert_subset hfmem hC0
  rw [aggQuery_one, aggQuery_one]
  have hyes : (Q.eval (insert (fF A W) C ∪ (exoList W (rst A m)).toFinset)).Nonempty := by
    rw [eval_nonempty_iff W hQ hS _ _ hC1]
    refine ⟨(Nat.pair (2 * A.length) 0, Nat.pair A.length 0), ?_, Finset.mem_insert_self _ _,
      Or.inr (by simp [rst])⟩
    simp only [rst, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨0, by omega, by simp⟩
  have key := (eval_nonempty_iff W hQ hS _ _ hC0).trans (mem_es_iff_cases A W m hC)
  rw [if_pos hyes]
  by_cases h1 : Disjoint C (Gset A W m) <;> by_cases h2 : phi A W (C ∩ (Uset A W ∪ Wset A W)) <;>
    simp [h1, h2, key]


lemma card_Gset (m : ℕ) : (Gset A W m).card = m := by
  unfold Gset
  rw [List.toFinset_card_of_nodup]
  · simp
  · refine List.nodup_range.map fun k k' h => ?_
    have := (Nat.pair_eq_pair.1 ((fact1_inj W).1 h)).1
    omega

/-- The polynomial of the sets of players in `B` on which `φ` fails. -/
noncomputable def Jpoly : ℚ[X] :=
  ∑ C ∈ (Uset A W ∪ Wset A W).powerset,
    if phi A W C then 0 else (1 - X : ℚ[X]) ^ C.card * X ^ ((Uset A W ∪ Wset A W).card - C.card)

include hQ in
theorem shapley_rst (hS : Q.Safe) (α : AggFn) (m : ℕ) :
    shapley (aggQuery α Q (fun _ => 1)) (endoList W (rst A m)).toFinset
        (exoList W (rst A m)).toFinset (fF A W) = ilin (X ^ m * Jpoly A W) := by
  have hfmem : fF A W ∈ (endoList W (rst A m)).toFinset := by
    rw [endo_eq]; exact Finset.mem_insert_self _ _
  have hsplit : (endoList W (rst A m)).toFinset.erase (fF A W) =
      Gset A W m ∪ (Uset A W ∪ Wset A W) := by
    rw [endo_eq, Finset.erase_insert (fF_not_mem A W hQ m)]
  rw [shapley_gadget (Gset A W m) (Uset A W ∪ Wset A W) hfmem hsplit (disjoint_GB A W hQ m)
    (phi A W) (hmarg A W hQ hS α m)]
  unfold Jpoly
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Finset.mem_powerset] at hC
  have hle : C.card ≤ (Uset A W ∪ Wset A W).card := Finset.card_le_card hC
  rw [card_Gset]
  split_ifs with h
  · simp
  · rw [show (X : ℚ[X]) ^ m * ((1 - X) ^ C.card * X ^ ((Uset A W ∪ Wset A W).card - C.card)) =
        (1 - X) ^ C.card * X ^ ((Uset A W ∪ Wset A W).card + m - C.card) by
      rw [show (Uset A W ∪ Wset A W).card + m - C.card =
        ((Uset A W ∪ Wset A W).card - C.card) + m by omega, pow_add]; ring]
    rw [ilin_beta]
    rw [show C.card + ((Uset A W ∪ Wset A W).card + m - C.card) + 1 =
      (Uset A W ∪ Wset A W).card + m + 1 by omega]
    push_cast; ring


/-- Adjacency of a vertex-copy fact and an edge fact. -/
def adj (u w : Fact) : Prop := ∃ e ∈ incid A, u = fact W W.i1 e.1 0 ∧ w = fact W W.i3 0 e.2

instance : DecidableRel (adj A W) := by unfold adj; infer_instance

lemma edgeFact_inj : Function.Injective fun d : ℕ × ℕ => fact W W.i3 0 (Nat.pair d.1 d.2) := by
  intro d d' h
  have := Nat.pair_eq_pair.1 ((fact3_inj W).1 h)
  exact Prod.ext this.1 this.2

lemma Wset_eq : Wset A W = (edges A).image fun d => fact W W.i3 0 (Nat.pair d.1 d.2) := by
  ext u; simp [mem_Wset, eq_comm]

lemma card_N (F₀ : Finset (ℕ × ℕ)) (hF₀ : F₀ ⊆ edges A) :
    ((Uset A W).filter fun u => ∃ w ∈ F₀.image (fun d : ℕ × ℕ => fact W W.i3 0 (Nat.pair d.1 d.2)), adj A W u w).card =
      reps A * (cover A F₀).card := by
  have heq : (Uset A W).filter (fun u => ∃ w ∈ F₀.image (fun d : ℕ × ℕ => fact W W.i3 0 (Nat.pair d.1 d.2)), adj A W u w) =
      ((cover A F₀) ×ˢ range (reps A)).image fun p => fact W W.i1 (Nat.pair p.1 p.2) 0 := by
    ext u
    simp only [Finset.mem_filter, mem_Uset, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, w, ⟨d₀, hd₀, rfl⟩, e, he, hue, hwe⟩
      obtain ⟨v, hv, c, hc, rfl⟩ := (mem_vcopies A).1 ha
      obtain ⟨d, hd, c', hc', hed⟩ := (mem_incid A).1 he
      have he2 : e.2 = Nat.pair d.1 d.2 := by rcases hed with rfl | rfl <;> rfl
      have hdd : d₀ = d := by
        rw [he2] at hwe
        exact edgeFact_inj W hwe
      subst hdd
      have hu := (fact1_inj W).1 hue
      refine ⟨(v, c), ⟨?_, hc⟩, rfl⟩
      simp only [cover, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨d₀, hd₀, ?_⟩
      rcases hed with rfl | rfl
      · exact Or.inl (Nat.pair_eq_pair.1 hu).1
      · exact Or.inr (Nat.pair_eq_pair.1 hu).1
    · rintro ⟨⟨v, c⟩, ⟨hv, hc⟩, rfl⟩
      have hv2 := cover_subset A hF₀ hv
      simp only [cover, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hv
      obtain ⟨d, hd, hvd⟩ := hv
      refine ⟨⟨Nat.pair v c, (mem_vcopies A).2 ⟨v, by simpa using hv2, c, hc, rfl⟩, rfl⟩,
        _, ⟨d, hd, rfl⟩, (Nat.pair v c, Nat.pair d.1 d.2), ?_, rfl, rfl⟩
      rw [mem_incid]
      refine ⟨d, hF₀ hd, c, hc, ?_⟩
      rcases hvd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [heq, Finset.card_image_of_injective, Finset.card_product, Finset.card_range, mul_comm]
  intro p p' h
  have := Nat.pair_eq_pair.1 ((fact1_inj W).1 h)
  exact Prod.ext this.1 this.2

include hQ in
theorem Jpoly_eq : Jpoly A W = Ppoly A (reps A) := by
  unfold Jpoly
  rw [indep_poly (Uset A W) (Wset A W) (disjoint_UW A W hQ) (adj A W) (phi A W)]
  · rw [Wset_eq, Finset.powerset_image, Finset.sum_image, Ppoly]
    · refine Finset.sum_congr rfl fun F₀ hF₀ => ?_
      rw [Finset.mem_powerset] at hF₀
      rw [Finset.card_image_of_injective _ (edgeFact_inj W),
        Finset.card_image_of_injective _ (edgeFact_inj W), card_N A W F₀ hF₀]
    · intro F₁ _ F₂ _ h
      exact Finset.image_injective (edgeFact_inj W) h
  · intro S hS F hF
    unfold phi adj
    constructor
    · rintro ⟨e, he, h1, h3⟩
      refine ⟨_, ?_, _, ?_, e, he, rfl, rfl⟩
      · rcases Finset.mem_union.1 h1 with h | h
        · exact h
        · obtain ⟨d, -, hd⟩ := (mem_Wset A W).1 (hF h)
          exact absurd hd (fact13_ne W hQ _ _ _ _)
      · rcases Finset.mem_union.1 h3 with h | h
        · obtain ⟨a, -, ha⟩ := (mem_Uset A W).1 (hS h)
          exact absurd ha.symm (fact13_ne W hQ _ _ _ _)
        · exact h
    · rintro ⟨u, hu, w, hw, e, he, rfl, rfl⟩
      exact ⟨e, he, Finset.mem_union_left _ hu, Finset.mem_union_right _ hw⟩

end Facts

end Proof
