import Problem

/-!
# A concrete characterization of the yes-instances

`sdi-dist(q, q') ≤ 1/k` holds iff `q` and `q'` agree on all instances with fewer than `k`
facts, iff for every valuation `h` of the variables of `q'` whose image `h(q')` has fewer
than `k` facts, the tuple `h(head q')` is an answer of `q` on `h(q')` (and symmetrically).
This is the argument behind the proof of Proposition 5.21 (a smallest distinguishing
instance can be taken to be a homomorphic image of one of the queries).
-/

open Problem

namespace Proof

section Abstract

variable {X R D : Type}

/-- The condition attached to a valuation `h` of the variables of the right query: if its
image of the right body has fewer than `k` facts, then some valuation `g` of the left query
maps the left body into it and the left head to the image of the right head. -/
def P1 (bodyL bodyR : Set (R × List X)) (headL headR : List X) (k : ℕ) (h : X → D) : Prop :=
  ((fun β : R × List X => (β.1, β.2.map h)) '' bodyR).ncard < k →
    ∃ g : X → D, (∀ α ∈ bodyL, ∃ β ∈ bodyR, α.1 = β.1 ∧ α.2.map g = β.2.map h) ∧
      headL.map g = headR.map h

/-- The condition `P1` for every valuation into `D`. -/
def C1 (D : Type) (bodyL bodyR : Set (R × List X)) (headL headR : List X) (k : ℕ) : Prop :=
  ∀ h : X → D, P1 bodyL bodyR headL headR k h

end Abstract

/-- The body of a CQ, as a set of pairs (relation symbol, arguments). -/
def bodySet (q : CQ) : Set (ℕ × List ℕ) := {p | ∃ α ∈ q.body, p = (α.rel, α.args)}

/-- The image of the body of `q` under `h`, as a database. -/
def imgDB (q : CQ) (h : ℕ → ℕ) : DB := (q.body.map fun α => (α.rel, α.args.map h)).toFinset

theorem mem_imgDB {q : CQ} {h : ℕ → ℕ} {f : Fact} :
    f ∈ imgDB q h ↔ ∃ α ∈ q.body, (α.rel, α.args.map h) = f := by
  simp [imgDB]

theorem image_bodySet (q : CQ) (h : ℕ → ℕ) :
    (fun β : ℕ × List ℕ => (β.1, β.2.map h)) '' bodySet q = ↑(imgDB q h) := by
  ext f
  simp only [Set.mem_image, bodySet, Set.mem_ofPred_eq, Finset.mem_coe, mem_imgDB]
  constructor
  · rintro ⟨β, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨_, ⟨α, hα, rfl⟩, rfl⟩

theorem ncard_image_bodySet (q : CQ) (h : ℕ → ℕ) :
    ((fun β : ℕ × List ℕ => (β.1, β.2.map h)) '' bodySet q).ncard = (imgDB q h).card := by
  rw [image_bodySet, Set.ncard_coe_finset]

theorem imgDB_overSchema {q q' : CQ} (h : ℕ → ℕ) : DBOverSchema q q' (imgDB q' h) := by
  intro f hf
  obtain ⟨α, hα, rfl⟩ := mem_imgDB.1 hf
  exact ⟨α, by simp [atomsOf, hα], rfl, by simp⟩

theorem head_mem_eval_imgDB (q : CQ) (h : ℕ → ℕ) : q.head.map h ∈ q.eval (imgDB q h) :=
  ⟨h, fun α hα => mem_imgDB.2 ⟨α, hα, rfl⟩, rfl⟩

/-- One inclusion: answers of `q'` on small instances are answers of `q`. -/
theorem inc_iff (q q' : CQ) (k : ℕ) :
    (∀ I : DB, DBOverSchema q q' I → I.card < k → q'.eval I ⊆ q.eval I) ↔
      C1 ℕ (bodySet q) (bodySet q') q.head q'.head k := by
  constructor
  · intro H h hsmall
    rw [ncard_image_bodySet] at hsmall
    obtain ⟨g, hg, hhead⟩ := H _ (imgDB_overSchema h) hsmall (head_mem_eval_imgDB q' h)
    refine ⟨g, ?_, hhead⟩
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨β, hβ, hβeq⟩ := mem_imgDB.1 (hg α hα)
    simp only [Prod.mk.injEq] at hβeq
    exact ⟨_, ⟨β, hβ, rfl⟩, hβeq.1.symm, hβeq.2.symm⟩
  · intro H I _ hI a ⟨h, hh, ha⟩
    have hsub : imgDB q' h ⊆ I := by
      intro f hf
      obtain ⟨α, hα, rfl⟩ := mem_imgDB.1 hf
      exact hh α hα
    have hsmall : ((fun β : ℕ × List ℕ => (β.1, β.2.map h)) '' bodySet q').ncard < k := by
      rw [ncard_image_bodySet]
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hI
    obtain ⟨g, hg, hhead⟩ := H h hsmall
    refine ⟨g, fun α hα => ?_, hhead.trans ha⟩
    obtain ⟨_, ⟨β, hβ, rfl⟩, h1, h2⟩ := hg _ ⟨α, hα, rfl⟩
    have := hh β hβ
    simp only at h1 h2
    rw [h1, h2]
    exact this

theorem dbOverSchema_comm {q q' : CQ} {I : DB} : DBOverSchema q q' I ↔ DBOverSchema q' q I := by
  unfold DBOverSchema FactOverSchema atomsOf
  simp only [List.mem_append]
  constructor <;> intro H f hf <;> obtain ⟨α, hα, h1, h2⟩ := H f hf <;>
    exact ⟨α, hα.symm, h1, h2⟩

theorem sdiDist_le_iff (q q' : CQ) (k : ℕ) :
    sdiDist q q' ≤ ((k : ℕ) : ENNReal)⁻¹ ↔
      ∀ I : DB, DBOverSchema q q' I → I.card < k → q.eval I = q'.eval I := by
  classical
  have key : sdiDist q q' ≤ ((k : ℕ) : ENNReal)⁻¹ ↔
      ∀ I : DB, Distinguishes q q' I → k ≤ I.card := by
    unfold sdiDist
    split_ifs with h
    · rw [ENNReal.inv_le_inv, Nat.cast_le]
      constructor
      · intro hk I hI
        exact le_trans hk (Nat.find_min' h ⟨I, rfl, hI⟩)
      · intro H
        obtain ⟨I, hI, hD⟩ := Nat.find_spec h
        rw [← hI]
        exact H I hD
    · simp only [zero_le, true_iff]
      intro I hI
      exact absurd ⟨_, I, rfl, hI⟩ h
  rw [key]
  constructor
  · intro H I hS hI
    by_contra hne
    exact absurd (H I ⟨hS, hne⟩) (not_le.2 hI)
  · intro H I ⟨hS, hne⟩
    by_contra hlt
    exact hne (H I hS (not_le.1 hlt))

/-- **Concrete characterization of the yes-instances.** -/
theorem isYes_iff (x : Instance) :
    IsYes x ↔ WellFormed x.q x.q' ∧
      C1 ℕ (bodySet x.q) (bodySet x.q') x.q.head x.q'.head x.k ∧
      C1 ℕ (bodySet x.q') (bodySet x.q) x.q'.head x.q.head x.k := by
  unfold IsYes
  rw [sdiDist_le_iff, ← inc_iff, ← inc_iff]
  refine and_congr Iff.rfl ⟨fun H => ⟨fun I hS hI => (H I hS hI).symm.subset,
    fun I hS hI => (H I (dbOverSchema_comm.2 hS) hI).subset⟩, fun ⟨H1, H2⟩ I hS hI =>
      Set.Subset.antisymm (H2 I (dbOverSchema_comm.1 hS) hI) (H1 I hS hI)⟩

end Proof
