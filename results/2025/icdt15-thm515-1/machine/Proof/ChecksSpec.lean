import Proof.Checks

/-!
# Correctness of the Boolean checks
-/

namespace Memb

open Problem

theorem look_map_self {l : List ℕ} {h : ℕ → ℕ} {u : ℕ} (hu : u ∈ l) :
    look (l.map fun v => (v, h v)) u = h u := by
  unfold look
  induction l with
  | nil => simp at hu
  | cons v l ih =>
    by_cases huv : v = u
    · subst huv; simp
    · simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact absurd rfl huv
      · have : (v == u) = false := by simpa using huv
        simp only [List.map_cons, List.find?_cons, this] at ih ⊢
        exact ih hu

theorem mem_adomL {I : List Atom} {v : ℕ} : v ∈ adomL I ↔ ∃ f ∈ I, v ∈ f.2 := by
  simp [adomL]

theorem adom_toFinset (I : List Atom) : adom I.toFinset = (adomL I).toFinset := by
  ext v; simp [mem_adom, mem_adomL]

theorem isHomB_iff {I J : List Atom} {a b : List ℕ} {m : List (ℕ × ℕ)} :
    isHomB I a J b m = true ↔ IsHom I.toFinset a J.toFinset b (look m) := by
  simp [isHomB, IsHom]

theorem homTo_iff {I J : List Atom} {a b : List ℕ} :
    HomTo I.toFinset a J.toFinset b ↔ ∃ m, isHomB I a J b m = true ∧
      m.length = (adomL I ++ a).length ∧
      ∀ p ∈ m, p.1 ∈ adomL I ++ a ∧ p.2 ∈ adomL J ++ b := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨(adomL I ++ a).map fun u => (u, h u), ?_, by simp, ?_⟩
    · rw [isHomB_iff]
      refine hh.congr fun v hv => (look_map_self ?_).symm
      rcases hv with hv | hv
      · rw [adom_toFinset, List.mem_toFinset] at hv; exact List.mem_append_left _ hv
      · exact List.mem_append_right _ hv
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      refine ⟨hu, ?_⟩
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
        have := hh.1 f (List.mem_toFinset.2 hf)
        exact List.mem_append_left _ (mem_adomL.2 ⟨_, List.mem_toFinset.1 this,
          List.mem_map_of_mem huf⟩)
      · rw [← hh.2]; exact List.mem_append_right _ (List.mem_map_of_mem hu)
  · rintro ⟨m, hm, -⟩
    exact ⟨_, isHomB_iff.1 hm⟩

theorem notSurjB_iff {I : List Atom} {m : List (ℕ × ℕ)} :
    notSurjB I m = true ↔ ∃ v ∈ adom I.toFinset, ∀ u ∈ adom I.toFinset, look m u ≠ v := by
  simp [notSurjB, adom_toFinset]

theorem not_isCore_iff {I : List Atom} {a : List ℕ} :
    ¬ IsCore I.toFinset a ↔ ∃ m, isHomB I a I a m = true ∧ notSurjB I m = true ∧
      m.length = (adomL I ++ a).length ∧
      ∀ p ∈ m, p.1 ∈ adomL I ++ a ∧ p.2 ∈ adomL I ++ a := by
  constructor
  · intro hc
    simp only [IsCore, not_forall, not_exists, not_and] at hc
    obtain ⟨h, hh, v, hv, hns⟩ := hc
    obtain ⟨m, hm, hlen, hmem⟩ := homTo_iff.1 ⟨h, hh⟩
    refine ⟨(adomL I ++ a).map fun u => (u, h u), ?_, ?_, by simp, ?_⟩
    · rw [isHomB_iff]
      refine hh.congr fun v hv => (look_map_self ?_).symm
      rcases hv with hv | hv
      · rw [adom_toFinset, List.mem_toFinset] at hv; exact List.mem_append_left _ hv
      · exact List.mem_append_right _ hv
    · rw [notSurjB_iff]
      refine ⟨v, hv, fun u hu => ?_⟩
      have hu' : u ∈ adomL I ++ a := by
        rw [adom_toFinset, List.mem_toFinset] at hu
        exact List.mem_append_left _ hu
      rw [look_map_self hu']
      exact fun he => hns u hu he
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      refine ⟨hu, ?_⟩
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨f, hf, huf⟩ := mem_adomL.1 hu
        have := hh.1 f (List.mem_toFinset.2 hf)
        exact List.mem_append_left _ (mem_adomL.2 ⟨_, List.mem_toFinset.1 this,
          List.mem_map_of_mem huf⟩)
      · rw [← hh.2]; exact List.mem_append_right _ (List.mem_map_of_mem hu)
  · rintro ⟨m, hm, hs, -⟩ hc
    obtain ⟨v, hv, hns⟩ := notSurjB_iff.1 hs
    obtain ⟨u, hu, he⟩ := hc _ (isHomB_iff.1 hm) v hv
    exact hns u hu he

theorem atomOverB_iff {S : List ℕ} {f : Atom} : atomOverB S f = true ↔ AtomOver S f := by
  simp only [atomOverB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, AtomOver]
  constructor
  · rintro ⟨⟨r, i⟩, hp, rfl, rfl⟩
    have := List.mem_zipIdx hp
    simp only [zero_le, Nat.zero_add, true_and, Nat.sub_zero] at this
    exact ⟨this.1, this.2⟩
  · rintro ⟨h, he⟩
    refine ⟨(S[f.1], f.1), ?_, rfl, he.symm⟩
    rw [List.mem_iff_getElem]
    exact ⟨f.1, by simpa using h, by simp⟩

theorem wfCQB_iff {S : List ℕ} {a : List ℕ} {B : List Atom} :
    wfCQB S a B = true ↔ (CQ.mk a B).WellFormed S := by
  simp only [wfCQB, Bool.and_eq_true, List.all_eq_true, atomOverB_iff, List.any_eq_true,
    List.contains_iff_mem, decide_eq_true_eq, CQ.WellFormed, and_assoc]

theorem wfB_iff {x : Instance} : wfB x = true ↔ x.WellFormed := by
  simp only [wfB, Bool.and_eq_true, wfCQB_iff, List.all_eq_true, atomOverB_iff, beq_iff_eq,
    Instance.WellFormed, DataExample.WellFormed]

theorem symsL_iff {x : Instance} {R : ℕ} : R ∈ symsL x ↔ R ∈ x.symbols := by
  simp only [symsL, List.mem_append, List.mem_map, List.mem_flatMap, Instance.symbols,
    Set.mem_setOf_eq]

theorem dd_nodup (A : List Atom) : (dd A).Nodup := List.nodup_eraseDupsBy_eq A
theorem mem_dd {A : List Atom} {f : Atom} : f ∈ dd A ↔ f ∈ A := List.mem_eraseDupsBy_eq

theorem sdCard_eq (A B : List Atom) : sdCard A B = (symmDiff A.toFinset B.toFinset).card := by
  classical
  have h1 : ((dd A).filter fun f => !B.contains f).toFinset = A.toFinset \ B.toFinset := by
    ext f; simp [mem_dd]
  have h2 : ((dd B).filter fun f => !A.contains f).toFinset = B.toFinset \ A.toFinset := by
    ext f; simp [mem_dd]
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, ← h1, ← h2,
    List.toFinset_card_of_nodup ((dd_nodup A).filter _),
    List.toFinset_card_of_nodup ((dd_nodup B).filter _)]
  rfl

end Memb
