import Proof.Reduction
import Spec

/-!
# Explicit computation of the encoded instance

We describe the facts of the produced database by explicit lists of numbers (`factsNat`), and
the sorted list of facts (`sortedNat`) by filtering an enumeration of all triples below a bound.
-/

namespace Proof

open Problem Cslib.Complexity

section

variable {n : ℕ} {L : Set (List (Fin n))} (D : GadgetData L)

def pnum (g j i : ℕ) : ℕ := Nat.pair 2 (Nat.pair g (Nat.pair j i))
def mnum (g j i : ℕ) : ℕ := Nat.pair 3 (Nat.pair g (Nat.pair j i))
def qnum (g j i : ℕ) : ℕ := Nat.pair 4 (Nat.pair g (Nat.pair j i))

/-- The facts of one copy of a gadget, given `(g, j, src, dst)`. -/
def copyNat (P Q : List (Fin n)) (t : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range P.length).map (fun i => (pnum t.1 t.2.1 i, (P.getD i D.c).val,
      if i + 1 < P.length then pnum t.1 t.2.1 (i + 1) else Nat.pair 0 t.2.2.1)) ++
    (List.range D.μ.length).map (fun i =>
      (if i = 0 then Nat.pair 1 t.2.2.1 else mnum t.1 t.2.1 i, (D.μ.getD i D.c).val,
        if i + 1 < D.μ.length then mnum t.1 t.2.1 (i + 1) else Nat.pair 0 t.2.2.2)) ++
    (List.range Q.length).map (fun i =>
      (if i = 0 then Nat.pair 1 t.2.2.2 else qnum t.1 t.2.1 i, (Q.getD i D.c).val,
        qnum t.1 t.2.1 (i + 1)))

theorem copyList_eq (Λ : Layout) (g j : ℕ) :
    (copyList D Λ g j).map encF = copyNat D (Pw D Λ g) (Qw D Λ g) (g, j, Λ.src g, Λ.dst g) := by
  unfold copyList copyNat
  simp only [List.map_append, List.map_map]
  congr 1
  · congr 1
    · apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp, encF, factP, pN, if_pos hi, num, pnum]
      split_ifs <;> rfl
    · apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      simp only [Function.comp, encF, factM, mN, num, mnum, if_pos hi, Nat.add_one_ne_zero,
        if_false]
      split_ifs <;> rfl
  · apply List.map_congr_left
    intro i hi
    simp only [Function.comp, encF, factQ, qN, num, qnum, Nat.add_one_ne_zero, if_false]
    split_ifs <;> rfl

/-- The facts of the three gadgets of edge `i`, copy `j`. -/
def edgeNat (x : VertexCoverInstance) (i j : ℕ) : List (ℕ × ℕ × ℕ) :=
  copyNat D D.γ D.δ (3 * i, j, idx x (eu x i), aI x i) ++
    copyNat D D.α D.β (3 * i + 1, j, aI x i, bI x i) ++
      copyNat D D.γ D.δ (3 * i + 2, j, idx x (ev x i), bI x i)

def lightNat (x : VertexCoverInstance) : List (ℕ × ℕ × ℕ) :=
  (List.range (nW x)).map (fun w => (Nat.pair 0 w, D.c.val, Nat.pair 1 w))

def heavyNat (x : VertexCoverInstance) : List (ℕ × ℕ × ℕ) :=
  (List.range (mE x)).flatMap (fun i => (List.range (n0 x + mE x + 1)).flatMap
    (fun j => edgeNat D x i j))

def factsNat (x : VertexCoverInstance) : List (ℕ × ℕ × ℕ) := lightNat D x ++ heavyNat D x

theorem src0 (x : VertexCoverInstance) (i : ℕ) : (lay x).src (3 * i) = idx x (eu x i) := by
  simp [lay, show 3 * i % 3 = 0 by omega, show 3 * i / 3 = i by omega]
theorem dst0 (x : VertexCoverInstance) (i : ℕ) : (lay x).dst (3 * i) = aI x i := by
  simp [lay, show 3 * i % 3 = 0 by omega, show 3 * i / 3 = i by omega]
theorem kind0 (x : VertexCoverInstance) (i : ℕ) : (lay x).kind (3 * i) = false := by
  simp [lay, show 3 * i % 3 = 0 by omega]
theorem src1 (x : VertexCoverInstance) (i : ℕ) : (lay x).src (3 * i + 1) = aI x i := by
  simp [lay, show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega]
theorem dst1 (x : VertexCoverInstance) (i : ℕ) : (lay x).dst (3 * i + 1) = bI x i := by
  simp [lay, show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 1) / 3 = i by omega]
theorem kind1 (x : VertexCoverInstance) (i : ℕ) : (lay x).kind (3 * i + 1) = true := by
  simp [lay, show (3 * i + 1) % 3 = 1 by omega]
theorem src2 (x : VertexCoverInstance) (i : ℕ) : (lay x).src (3 * i + 2) = idx x (ev x i) := by
  simp [lay, show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega]
theorem dst2 (x : VertexCoverInstance) (i : ℕ) : (lay x).dst (3 * i + 2) = bI x i := by
  simp [lay, show (3 * i + 2) % 3 = 2 by omega, show (3 * i + 2) / 3 = i by omega]
theorem kind2 (x : VertexCoverInstance) (i : ℕ) : (lay x).kind (3 * i + 2) = false := by
  simp [lay, show (3 * i + 2) % 3 = 2 by omega]

theorem copy_eq_of_kind_false (Λ : Layout) (g j : ℕ) (h : Λ.kind g = false) :
    (copyList D Λ g j).map encF = copyNat D D.γ D.δ (g, j, Λ.src g, Λ.dst g) := by
  rw [copyList_eq]; simp [Pw, Qw, h]

theorem copy_eq_of_kind_true (Λ : Layout) (g j : ℕ) (h : Λ.kind g = true) :
    (copyList D Λ g j).map encF = copyNat D D.α D.β (g, j, Λ.src g, Λ.dst g) := by
  rw [copyList_eq]; simp [Pw, Qw, h]

theorem mem_factsNat (x : VertexCoverInstance) (y : ℕ × ℕ × ℕ) :
    y ∈ factsNat D x ↔ y ∈ (absList D (lay x) (nW x)).map encF := by
  have hmem : ∀ g j, y ∈ (copyList D (lay x) g j).map encF ↔
      ∃ F, InCopy D (lay x) g j F ∧ encF F = y := by
    intro g j
    simp only [List.mem_map, mem_copyList]
  simp only [List.mem_map, mem_absList]
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact ⟨light D w, Or.inl ⟨w, List.mem_range.mp hw, rfl⟩, rfl⟩
    · simp only [heavyNat, List.mem_flatMap, List.mem_range] at h
      obtain ⟨i, hi, j, hj, h⟩ := h
      have hN : j < (lay x).N := hj
      simp only [edgeNat, List.mem_append] at h
      rcases h with (h | h) | h
      · rw [← src0, ← dst0, ← copy_eq_of_kind_false D (lay x) _ j (kind0 x i), hmem] at h
        obtain ⟨F, hF, rfl⟩ := h
        exact ⟨F, Or.inr ⟨3 * i, by simp only [lay]; omega, j, hN, hF⟩, rfl⟩
      · rw [← src1, ← dst1, ← copy_eq_of_kind_true D (lay x) _ j (kind1 x i), hmem] at h
        obtain ⟨F, hF, rfl⟩ := h
        exact ⟨F, Or.inr ⟨3 * i + 1, by simp only [lay]; omega, j, hN, hF⟩, rfl⟩
      · rw [← src2, ← dst2, ← copy_eq_of_kind_false D (lay x) _ j (kind2 x i), hmem] at h
        obtain ⟨F, hF, rfl⟩ := h
        exact ⟨F, Or.inr ⟨3 * i + 2, by simp only [lay]; omega, j, hN, hF⟩, rfl⟩
  · rintro ⟨F, hF | ⟨g, hg, j, hj, hF⟩, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := hF
      exact List.mem_append_left _ (List.mem_map.mpr ⟨w, List.mem_range.mpr hw, rfl⟩)
    · apply List.mem_append_right
      have hg' : g / 3 < mE x := g_div hg
      simp only [heavyNat, List.mem_flatMap, List.mem_range]
      refine ⟨g / 3, hg', j, hj, ?_⟩
      have hy : encF F ∈ (copyList D (lay x) g j).map encF := (hmem g j).mpr ⟨F, hF, rfl⟩
      simp only [edgeNat, List.mem_append]
      have h3 : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
      rcases h3 with h3 | h3 | h3
      · have hg3 : g = 3 * (g / 3) := by omega
        rw [hg3, copy_eq_of_kind_false D (lay x) _ j (kind0 x _), src0, dst0] at hy
        exact Or.inl (Or.inl hy)
      · have hg3 : g = 3 * (g / 3) + 1 := by omega
        rw [hg3, copy_eq_of_kind_true D (lay x) _ j (kind1 x _), src1, dst1] at hy
        exact Or.inl (Or.inr hy)
      · have hg3 : g = 3 * (g / 3) + 2 := by omega
        rw [hg3, copy_eq_of_kind_false D (lay x) _ j (kind2 x _), src2, dst2] at hy
        exact Or.inr hy

/-! ### Bounds on node numbers -/

theorem pair_le_pair {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    Nat.pair a b ≤ Nat.pair a' b' := by
  have h1 : Nat.pair a b ≤ Nat.pair a' b := by
    rcases ha.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_left b h).le
    · exact le_rfl
  have h2 : Nat.pair a' b ≤ Nat.pair a' b' := by
    rcases hb.lt_or_eq with h | rfl
    · exact (Nat.pair_lt_pair_right a' h).le
    · exact le_rfl
  exact h1.trans h2

/-- A node with all its parameters at most `T`. -/
def NodeOK (T : ℕ) : Nd → Prop
  | Nd.s w => w ≤ T
  | Nd.t w => w ≤ T
  | Nd.p g j i => g ≤ T ∧ j ≤ T ∧ i ≤ T
  | Nd.m g j i => g ≤ T ∧ j ≤ T ∧ i ≤ T
  | Nd.q g j i => g ≤ T ∧ j ≤ T ∧ i ≤ T

theorem num_le {T : ℕ} {A : Nd} (h : NodeOK T A) :
    num A ≤ Nat.pair 4 (Nat.pair T (Nat.pair T T)) := by
  have hT : T ≤ Nat.pair T (Nat.pair T T) := Nat.left_le_pair _ _
  cases A with
  | s w => exact pair_le_pair (by norm_num) ((show w ≤ T from h).trans hT)
  | t w => exact pair_le_pair (by norm_num) ((show w ≤ T from h).trans hT)
  | p g j i =>
    obtain ⟨h1, h2, h3⟩ := h
    exact pair_le_pair (by norm_num) (pair_le_pair h1 (pair_le_pair h2 h3))
  | m g j i =>
    obtain ⟨h1, h2, h3⟩ := h
    exact pair_le_pair (by norm_num) (pair_le_pair h1 (pair_le_pair h2 h3))
  | q g j i =>
    obtain ⟨h1, h2, h3⟩ := h
    exact pair_le_pair (by norm_num) (pair_le_pair h1 (pair_le_pair h2 h3))

/-- The constant bounding word lengths. -/
def lenC : ℕ := D.α.length + D.β.length + D.γ.length + D.δ.length + D.μ.length + 1

/-- The parameter bound. -/
def bigT (x : VertexCoverInstance) : ℕ := nW x + 3 * mE x + (n0 x + mE x + 1) + lenC D

/-- The bound on node numbers. -/
def bd (x : VertexCoverInstance) : ℕ := Nat.pair 4 (Nat.pair (bigT D x) (Nat.pair (bigT D x) (bigT D x))) + 1

theorem Pw_len_le (Λ : Layout) (g : ℕ) : (Pw D Λ g).length < lenC D := by
  unfold Pw lenC; split_ifs <;> omega

theorem Qw_len_le (Λ : Layout) (g : ℕ) : (Qw D Λ g).length < lenC D := by
  unfold Qw lenC; split_ifs <;> omega

theorem absList_nodes {x : VertexCoverInstance} {F : Nd × Fin n × Nd}
    (hF : F ∈ absList D (lay x) (nW x)) :
    NodeOK (bigT D x) F.1 ∧ NodeOK (bigT D x) F.2.2 := by
  have hW : nW x ≤ bigT D x := by unfold bigT; omega
  have hG : 3 * mE x ≤ bigT D x := by unfold bigT; omega
  have hN : n0 x + mE x + 1 ≤ bigT D x := by unfold bigT; omega
  have hL : lenC D ≤ bigT D x := by unfold bigT; omega
  have hμL : D.μ.length < lenC D := by unfold lenC; omega
  rcases (mem_absList D (lay x)).mp hF with ⟨w, hw, rfl⟩ | ⟨g, hg, j, hj, hc⟩
  · exact ⟨show w ≤ bigT D x by omega, show w ≤ bigT D x by omega⟩
  · have hg' : g ≤ bigT D x := by simp only [lay] at hg; omega
    have hj' : j ≤ bigT D x := by simp only [lay] at hj; omega
    have hs := src_lt hg
    have hd := dst_lt hg
    have hPL := Pw_len_le D (lay x) g
    have hQL := Qw_len_le D (lay x) g
    rcases hc with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · simp only [factP, pN]
      constructor
      · rw [if_pos hi]; exact ⟨hg', hj', by omega⟩
      · split_ifs
        · exact ⟨hg', hj', by omega⟩
        · show (lay x).src g ≤ bigT D x; omega
    · simp only [factM, mN]
      constructor
      · split_ifs
        · show (lay x).src g ≤ bigT D x; omega
        · exact ⟨hg', hj', by omega⟩
      · rw [if_neg (Nat.succ_ne_zero i)]
        split_ifs
        · exact ⟨hg', hj', by omega⟩
        · show (lay x).dst g ≤ bigT D x; omega
    · simp only [factQ, qN]
      constructor
      · split_ifs
        · show (lay x).dst g ≤ bigT D x; omega
        · exact ⟨hg', hj', by omega⟩
      · rw [if_neg (Nat.succ_ne_zero i)]; exact ⟨hg', hj', by omega⟩

theorem factsNat_bound {x : VertexCoverInstance} {y : ℕ × ℕ × ℕ} (hy : y ∈ factsNat D x) :
    y.1 < bd D x ∧ y.2.1 < n ∧ y.2.2 < bd D x := by
  rw [mem_factsNat, List.mem_map] at hy
  obtain ⟨F, hF, rfl⟩ := hy
  obtain ⟨h1, h2⟩ := absList_nodes D hF
  exact ⟨Nat.lt_succ_of_le (num_le h1), F.2.1.isLt, Nat.lt_succ_of_le (num_le h2)⟩

/-! ### The sorted list -/

/-- All triples below the bound, in lexicographic order. -/
def allTriples (x : VertexCoverInstance) : List (ℕ × ℕ × ℕ) :=
  (List.range (bd D x)).flatMap (fun v => (List.range n).flatMap
    (fun a => (List.range (bd D x)).map (fun v' => (v, a, v'))))

def sortedNat (x : VertexCoverInstance) : List (ℕ × ℕ × ℕ) :=
  (allTriples D x).filter (fun y => decide (y ∈ factsNat D x))

theorem mem_allTriples {x : VertexCoverInstance} {y : ℕ × ℕ × ℕ} :
    y ∈ allTriples D x ↔ y.1 < bd D x ∧ y.2.1 < n ∧ y.2.2 < bd D x := by
  obtain ⟨v, a, v'⟩ := y
  simp [allTriples, List.mem_flatMap, List.mem_map, List.mem_range]

theorem mem_sortedNat {x : VertexCoverInstance} {y : ℕ × ℕ × ℕ} :
    y ∈ sortedNat D x ↔ y ∈ factsNat D x := by
  unfold sortedNat
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(mem_allTriples D).mpr (factsNat_bound D h), h⟩

theorem lt_lexKey {y z : ℕ × ℕ × ℕ} :
    Spec.lexKey y < Spec.lexKey z ↔
      y.1 < z.1 ∨ y.1 = z.1 ∧ (y.2.1 < z.2.1 ∨ y.2.1 = z.2.1 ∧ y.2.2 < z.2.2) := by
  show toLex (y.1, toLex y.2) < toLex (z.1, toLex z.2) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex]

theorem pairwise_allTriples (x : VertexCoverInstance) :
    ((allTriples D x).map Spec.lexKey).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  unfold allTriples
  rw [List.pairwise_flatMap]
  refine ⟨fun v _ => ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range).imp ?_
      intro b c hbc
      exact lt_lexKey.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, hbc⟩⟩)
    · refine (List.pairwise_lt_range).imp ?_
      intro b c hbc y hy z hz
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hz
      exact lt_lexKey.mpr (Or.inr ⟨rfl, Or.inl hbc⟩)
  · refine (List.pairwise_lt_range).imp ?_
    intro b c hbc y hy z hz
    simp only [List.mem_flatMap, List.mem_map] at hy hz
    obtain ⟨_, -, _, -, rfl⟩ := hy
    obtain ⟨_, -, _, -, rfl⟩ := hz
    exact lt_lexKey.mpr (Or.inl hbc)

theorem factList_of_sorted (l : List (ℕ × ℕ × ℕ)) (hl : (l.map Spec.lexKey).Pairwise (· < ·)) :
    Spec.factList l.toFinset = l := by
  have hnd : (l.map Spec.lexKey).Nodup := hl.imp ne_of_lt
  have hmap : l.toFinset.map Spec.lexKey = (l.map Spec.lexKey).toFinset := by
    ext z; simp
  unfold Spec.factList
  rw [hmap, (List.toFinset_sort _ hnd).mpr (hl.imp le_of_lt), List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro y _
  exact Spec.unLex_lexKey y

theorem factList_dbOf (x : VertexCoverInstance) :
    Spec.factList (dbOf D (lay x) (nW x)) = sortedNat D x := by
  have hdb : dbOf D (lay x) (nW x) = (sortedNat D x).toFinset := by
    ext y
    rw [List.mem_toFinset, mem_sortedNat, mem_factsNat]
    simp [dbOf]
  rw [hdb]
  apply factList_of_sorted
  exact (pairwise_allTriples D x).sublist ((List.filter_sublist).map _)

end

end Proof
