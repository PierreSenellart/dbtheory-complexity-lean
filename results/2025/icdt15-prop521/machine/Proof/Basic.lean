import Problem

/-!
# Basic semantic facts about `sdi-dist`

* `isYes_iff`: `sdi-dist(q, q') ≤ 1/k` iff `q` and `q'` agree on every instance over the
  schema with fewer than `k` facts.
* `agree_iff`: it suffices to test the images `h(q)` and `h(q')` of the two queries under
  assignments `h` (the smallest distinguishing instance is such an image).
-/

namespace Proof

open Problem

/-- The facts of the image of the body of `q` under `h`. -/
def factsOf (q : CQ) (h : ℕ → ℕ) : List Fact := q.body.map fun α => (α.rel, α.args.map h)

/-- The image instance `h(q)`. -/
def img (q : CQ) (h : ℕ → ℕ) : DB := (factsOf q h).toFinset

/-- The test for one assignment `h`: if `h(q)` has fewer than `k` facts, the tuple
`h(head q)` is an answer of `q'` on `h(q)`. -/
def Pgood (q q' : CQ) (k : ℕ) (h : ℕ → ℕ) : Prop :=
  (img q h).card < k → q.head.map h ∈ q'.eval (img q h)

theorem sdi_le_iff (q q' : CQ) (k : ℕ) :
    sdiDist q q' ≤ ((k : ℕ) : ENNReal)⁻¹ ↔
      ∀ I, DBOverSchema q q' I → I.card < k → q.eval I = q'.eval I := by
  classical
  unfold sdiDist
  split_ifs with h
  · rw [ENNReal.inv_le_inv, Nat.cast_le, Nat.le_find_iff]
    constructor
    · intro H I hI hc
      by_contra hne
      exact H I.card hc ⟨I, rfl, hI, hne⟩
    · rintro H m hm ⟨I, hIc, hI, hne⟩
      exact hne (H I hI (hIc ▸ hm))
  · simp only [zero_le, true_iff]
    intro I hI _
    by_contra hne
    exact h ⟨_, I, rfl, hI, hne⟩

theorem isYes_iff (x : Instance) :
    IsYes x ↔ WellFormed x.q x.q' ∧
      ∀ I, DBOverSchema x.q x.q' I → I.card < x.k → x.q.eval I = x.q'.eval I := by
  rw [IsYes, sdi_le_iff]

theorem mem_img {q : CQ} {h : ℕ → ℕ} {f : Fact} :
    f ∈ img q h ↔ ∃ α ∈ q.body, (α.rel, α.args.map h) = f := by
  simp [img, factsOf]

theorem img_subset_iff {q : CQ} {h : ℕ → ℕ} {I : DB} :
    img q h ⊆ I ↔ ∀ α ∈ q.body, (α.rel, α.args.map h) ∈ I := by
  constructor
  · intro H α hα
    exact H (mem_img.2 ⟨α, hα, rfl⟩)
  · intro H f hf
    obtain ⟨α, hα, rfl⟩ := mem_img.1 hf
    exact H α hα

theorem head_mem_eval_img (q : CQ) (h : ℕ → ℕ) : q.head.map h ∈ q.eval (img q h) :=
  ⟨h, img_subset_iff.1 subset_rfl, rfl⟩

theorem eval_mono {q : CQ} {I J : DB} (hIJ : I ⊆ J) : q.eval I ⊆ q.eval J := by
  rintro a ⟨h, hh, rfl⟩
  exact ⟨h, fun α hα => hIJ (hh α hα), rfl⟩

theorem dbOverSchema_img_left (q q' : CQ) (h : ℕ → ℕ) : DBOverSchema q q' (img q h) := by
  intro f hf
  obtain ⟨α, hα, rfl⟩ := mem_img.1 hf
  exact ⟨α, List.mem_append_left _ hα, rfl, by simp⟩

theorem dbOverSchema_img_right (q q' : CQ) (h : ℕ → ℕ) : DBOverSchema q q' (img q' h) := by
  intro f hf
  obtain ⟨α, hα, rfl⟩ := mem_img.1 hf
  exact ⟨α, List.mem_append_right _ hα, rfl, by simp⟩

/-- One inclusion from the image test. -/
theorem eval_subset_of_pgood {q q' : CQ} {k : ℕ} (H : ∀ h, Pgood q q' k h) {I : DB}
    (hI : I.card < k) : q.eval I ⊆ q'.eval I := by
  rintro a ⟨h, hh, rfl⟩
  have hsub : img q h ⊆ I := img_subset_iff.2 hh
  exact eval_mono hsub (H h (lt_of_le_of_lt (Finset.card_le_card hsub) hI))

theorem agree_iff (q q' : CQ) (k : ℕ) :
    (∀ I, DBOverSchema q q' I → I.card < k → q.eval I = q'.eval I) ↔
      (∀ h, Pgood q q' k h) ∧ (∀ h, Pgood q' q k h) := by
  constructor
  · intro H
    refine ⟨fun h hc => ?_, fun h hc => ?_⟩
    · rw [← H _ (dbOverSchema_img_left q q' h) hc]
      exact head_mem_eval_img q h
    · rw [H _ (dbOverSchema_img_right q q' h) hc]
      exact head_mem_eval_img q' h
  · rintro ⟨H1, H2⟩ I _ hI
    exact Set.Subset.antisymm (eval_subset_of_pgood H1 hI) (eval_subset_of_pgood H2 hI)

end Proof
