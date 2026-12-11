import Proof.Answers

/-! # The core equivalence: a `k`-set of answers of maximal volume is a satisfying choice -/

open Cslib.Logic.PL Cslib.Complexity

namespace Thm61

/-- If the union of `|S|` sets of size at most `r` has `r · |S|` elements, they are pairwise
disjoint. -/
theorem disjoint_of_card {α β : Type*} [DecidableEq α] [DecidableEq β] {S : Finset α}
    {B : α → Finset β} {r : ℕ} (hc : ∀ a ∈ S, (B a).card ≤ r)
    (h : r * S.card ≤ (S.biUnion B).card) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    Disjoint (B a) (B b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hsub : S.biUnion B ⊆ (S.erase b).biUnion B ∪ (B b).erase x := by
    intro y hy
    obtain ⟨c, hc, hy⟩ := Finset.mem_biUnion.1 hy
    by_cases hcb : c = b
    · subst hcb
      by_cases hyx : y = x
      · subst hyx
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, Finset.mem_erase.2 ⟨hab, ha⟩, hxa⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hyx, hy⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨c, Finset.mem_erase.2 ⟨hcb, hc⟩, hy⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((S.erase b).biUnion B) ((B b).erase x)
  have h3 : ((S.erase b).biUnion B).card ≤ (S.erase b).card * r :=
    Finset.card_biUnion_le_card_mul _ _ _ fun c hc' => hc c (Finset.mem_of_mem_erase hc')
  have h4 : ((B b).erase x).card = (B b).card - 1 := Finset.card_erase_of_mem hxb
  have h5 : (S.erase b).card = S.card - 1 := Finset.card_erase_of_mem hb
  have h6 := hc b hb
  have h7 : 1 ≤ (B b).card := Finset.card_pos.2 ⟨x, hxb⟩
  have h8 : 1 ≤ S.card := Finset.card_pos.2 ⟨b, hb⟩
  have h9 : (S.card - 1) * r + r = r * S.card := by
    rw [Nat.mul_comm r]; conv_rhs => rw [← Nat.sub_add_cancel h8]
    rw [Nat.add_mul, Nat.one_mul]
  rw [h5] at h3
  omega

variable {φ : CNF ℕ}

/-- Our conflicts are the edges of Karp's graph. -/
theorem conflict_of {o o' : Occ} (h : o.Conflict o') : Conf o o' := by
  rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · right
    simp [compl, h1, h2]

theorem core {β : Type} [DecidableEq β] (B : List ℕ → Finset β) (r : ℕ)
    (hcard : ∀ o ∈ occurrences φ, (B (tup (occurrences φ) o)).card = r)
    (hdisj : ∀ o ∈ occurrences φ, ∀ o' ∈ occurrences φ, o ≠ o' →
      (Disjoint (B (tup (occurrences φ) o)) (B (tup (occurrences φ) o')) ↔ ¬ Conf o o'))
    (_h3 : ∀ v, φ.vars.count v ≤ 3) :
    (∃ S : Finset (List ℕ), (S : Set (List ℕ)) ⊆ query.answers (facts φ).toFinset ∧
      S.card = φ.length ∧ r * φ.length ≤ (S.biUnion B).card) ↔ φ.Satisfiable := by
  classical
  rw [answers_eq]
  constructor
  · rintro ⟨S, hS, hcardS, hdiv⟩
    have hocc : ∀ a ∈ S, ∃ o ∈ occurrences φ, a = tup (occurrences φ) o := fun a ha => hS ha
    choose! oc hoc hoce using hocc
    have hdS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Conf (oc a) (oc b) := by
      intro a ha b hb hab
      have hne : oc a ≠ oc b := fun e => hab (by rw [hoce a ha, hoce b hb, e])
      rw [← hdisj _ (hoc a ha) _ (hoc b hb) hne, ← hoce a ha, ← hoce b hb]
      refine disjoint_of_card (r := r) (fun c hc => ?_) (hcardS ▸ hdiv) ha hb hab
      rw [hoce c hc, hcard _ (hoc c hc)]
    let V := S.image fun a => (oc a).vertex
    have hinj : Set.InjOn (fun a => (oc a).vertex) S := by
      intro a ha b hb h
      have := vertex_inj (hoc a ha) (hoc b hb) h
      rw [hoce a ha, hoce b hb, this]
    have hV : V.card = φ.length := by rw [Finset.card_image_of_injOn hinj, hcardS]
    have hSV : ∀ v ∈ V, v ∈ (SAT.toIndependentSet φ).graph.vertices := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      simp only [SAT.toIndependentSet, List.mem_map]
      exact ⟨oc a, hoc a ha, rfl⟩
    have hI : (SAT.toIndependentSet φ).graph.toSimpleGraph.IsIndepSet (V : Set ℕ) := by
      intro u hu v hv huv hadj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
      have hab : a ≠ b := fun e => huv (by rw [e])
      exact hdS a ha b hb hab (conflict_of
        ((SAT.adj_toIndependentSet_iff (hoc a ha) (hoc b hb)).1 hadj))
    obtain ⟨σ, hσ⟩ := SAT.exists_card_add_countUnsat_le hSV hI
    exact ⟨σ, CNF.countUnsat_eq_zero_iff.1 (by omega)⟩
  · rintro ⟨σ, hσ⟩
    have hcl (i : Fin φ.length) : ∃ j : Fin φ[i.val].length, σ φ[i.val][j].1 = φ[i.val][j].2 := by
      obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff _ _).1
        ((CNF.eval_eq_true_iff _ _).1 hσ _ (List.getElem_mem i.2))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      exact ⟨⟨j, hj⟩, hσl⟩
    choose J hJ using hcl
    let o : Fin φ.length → Occ := fun i => ⟨i.val, J i, φ[i.val][J i]⟩
    have ho (i) : o i ∈ occurrences φ := mem_occurrences.2 ⟨i.2, (J i).2, rfl⟩
    have hne (i i') (h : i ≠ i') : ¬ Conf (o i) (o i') := by
      rintro (h' | h')
      · exact h (Fin.ext h')
      · simp only [compl, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, o] at h'
        have e1 := hJ i
        have e2 := hJ i'
        rw [h'.1] at e1
        exact h'.2 (e1.symm.trans e2)
    have hoinj : Function.Injective o := fun i i' h => Fin.ext (congrArg Occurrence.clause h)
    have htinj : Function.Injective fun i => tup (occurrences φ) (o i) := by
      intro i i' h
      by_contra hii
      have hm : Nat.pair 0 (o i).clause ∈ tup (occurrences φ) (o i) := by simp [tup]
      exact tup_disjoint (ho i) (ho i') (fun e => hii (hoinj e)) (hne i i' hii) hm
        (by simpa only [h] using hm)
    refine ⟨Finset.univ.image fun i => tup (occurrences φ) (o i), ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      exact ⟨o i, ho i, rfl⟩
    · rw [Finset.card_image_of_injective _ htinj, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_biUnion]
      · rw [Finset.sum_image fun i _ i' _ h => htinj h]
        simp [hcard _ (ho _), Nat.mul_comm]
      · intro a ha b hb hab
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hb
        have hii : i ≠ i' := fun e => hab (by rw [e])
        exact (hdisj _ (ho i) _ (ho i') (fun e => hii (hoinj e))).2 (hne i i' hii)

end Thm61
