import Proof.Embed
import Proof.Agg
import Proof.Shapley

/-!
# Databases given by (atom, key) pairs
-/

open Finset

namespace Problem

/-- A player: an atom of the query with a key. -/
abbrev KP := Atom × (ℤ × ℤ)

section
variable (x y : ℕ)

/-- The fact of an (atom, key) pair. -/
def toFact (p : KP) : Fact := p.1.ground (asg x y p.2.1 p.2.2)

/-- The database of a set of (atom, key) pairs. -/
def DBof (S : Finset KP) : Finset Fact := S.image (toFact x y)

/-- The pairs are on atoms of the body, with normalized keys. -/
def NormalOn (Q : CQ) (S : Finset KP) : Prop :=
  ∀ p ∈ S, p.1 ∈ Q.body ∧ keyOf x y p.1 p.2.1 p.2.2 = p.2

end

variable {Q : CQ} {x y : ℕ}

theorem NormalOn.mono {S T : Finset KP} (h : NormalOn x y Q T) (hST : S ⊆ T) : NormalOn x y Q S :=
  fun p hp => h p (hST hp)

theorem NormalOn.union {S T : Finset KP} (hS : NormalOn x y Q S) (hT : NormalOn x y Q T) :
    NormalOn x y Q (S ∪ T) := by
  intro p hp
  rcases mem_union.1 hp with h | h
  · exact hS p h
  · exact hT p h

theorem toFact_injOn (hsj : Q.SelfJoinFree) (hxy : x ≠ y) {S : Finset KP} (hS : NormalOn x y Q S) :
    Set.InjOn (toFact x y) S := by
  intro p hp q hq h
  obtain ⟨hp1, hp2⟩ := hS p hp
  obtain ⟨hq1, hq2⟩ := hS q hq
  unfold toFact at h
  have hrel : p.1 = q.1 := hsj _ hp1 _ hq1 (by
    have := congrArg Prod.fst h; simpa [Atom.ground] using this)
  obtain ⟨a, k⟩ := p
  obtain ⟨b, l⟩ := q
  simp only at hrel
  subst hrel
  have : k = l := (ground_asg_eq_iff hxy hp2 hq2).1 h
  rw [this]

theorem DBof_eq_embedDB {S : Finset KP} (hS : NormalOn x y Q S) :
    DBof x y S = embedDB Q x y (fun a => (S.filter (·.1 = a)).image Prod.snd) := by
  ext f
  unfold DBof embedDB toFact
  simp only [mem_image, mem_biUnion, mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, (hS p hp).1, p.2, ⟨p, ⟨hp, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨a, _, k, ⟨p, ⟨hp, rfl⟩, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

theorem keysNormal_of {S : Finset KP} (hS : NormalOn x y Q S) :
    KeysNormal Q x y (fun a => (S.filter (·.1 = a)).image Prod.snd) := by
  intro a _ k hk
  simp only [mem_image, mem_filter] at hk
  obtain ⟨p, ⟨hp, rfl⟩, rfl⟩ := hk
  exact (hS p hp).2

theorem mem_answers_DBof (hQ : Q.Safe) (hsj : Q.SelfJoinFree) (hxy : x ≠ y) {S : Finset KP}
    (hS : NormalOn x y Q S) (t : Fin Q.head.length → ℤ) :
    t ∈ Q.answers (DBof x y S) ↔
      ∃ u v : ℤ, (∀ a ∈ Q.body, (a, keyOf x y a u v) ∈ S) ∧ Q.headImage (asg x y u v) = t := by
  rw [DBof_eq_embedDB hS, mem_answers_embedDB_iff hQ hsj hxy (keysNormal_of hS)]
  apply exists_congr; intro u; apply exists_congr; intro v
  apply and_congr_left'
  apply forall₂_congr
  intro a _
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, rfl⟩, h⟩
    rw [← h]; exact hp
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩

/-! ### Chosen atoms -/

section
variable (x y)

/-- The pairs of the non-chosen atoms, with the keys of the pairs of `M`. -/
def fullPart (Q : CQ) (Ch : Finset Atom) (M : Finset (ℤ × ℤ)) : Finset KP :=
  (Q.body.filter (· ∉ Ch)).biUnion fun a => M.image fun p => (a, keyOf x y a p.1 p.2)
end

theorem keyOf_keyOf (a : Atom) (u v : ℤ) :
    keyOf x y a (keyOf x y a u v).1 (keyOf x y a u v).2 = keyOf x y a u v := by
  unfold keyOf; split_ifs <;> simp_all

theorem normalOn_fullPart (Ch : Finset Atom) (M : Finset (ℤ × ℤ)) :
    NormalOn x y Q (fullPart x y Q Ch M) := by
  intro p hp
  unfold fullPart at hp
  simp only [mem_biUnion, mem_filter, mem_image] at hp
  obtain ⟨a, ⟨ha, _⟩, q, _, rfl⟩ := hp
  exact ⟨ha, keyOf_keyOf a q.1 q.2⟩

theorem keyOf_both {a : Atom} (hx : x ∈ a.vars) (hy : y ∈ a.vars) (u v : ℤ) :
    keyOf x y a u v = (u, v) := by simp [keyOf, hx, hy]

/-- With the non-chosen atoms full for `M` and some non-chosen atom containing both
distinguished variables, the homomorphism condition is membership in `M` plus the conditions of
the chosen atoms. -/
theorem cond_iff {Ch : Finset Atom} {M : Finset (ℤ × ℤ)}
    (hXY : ∃ a ∈ Q.body, a ∉ Ch ∧ x ∈ a.vars ∧ y ∈ a.vars) {T : Finset KP}
    (hT : ∀ p ∈ T, p.1 ∈ Ch) (u v : ℤ) :
    (∀ a ∈ Q.body, (a, keyOf x y a u v) ∈ fullPart x y Q Ch M ∪ T) ↔
      (u, v) ∈ M ∧ ∀ a ∈ Ch, a ∈ Q.body → (a, keyOf x y a u v) ∈ T := by
  constructor
  · intro h
    refine ⟨?_, fun a ha hab => ?_⟩
    · obtain ⟨a₀, ha₀, hCh, hx, hy⟩ := hXY
      have := h a₀ ha₀
      rcases mem_union.1 this with h1 | h1
      · unfold fullPart at h1
        simp only [mem_biUnion, mem_filter, mem_image] at h1
        obtain ⟨b, _, q, hq, hbq⟩ := h1
        have hb : b = a₀ := (Prod.mk.inj hbq).1
        subst hb
        have := (Prod.mk.inj hbq).2
        rw [keyOf_both hx hy, keyOf_both hx hy] at this
        rw [← this]; exact hq
      · exact absurd (hT _ h1) hCh
    · rcases mem_union.1 (h a hab) with h1 | h1
      · unfold fullPart at h1
        simp only [mem_biUnion, mem_filter, mem_image] at h1
        obtain ⟨b, ⟨_, hbCh⟩, q, _, hbq⟩ := h1
        rw [(Prod.mk.inj hbq).1] at hbCh
        exact absurd ha hbCh
      · exact h1
  · rintro ⟨hM, hCh⟩ a ha
    by_cases haCh : a ∈ Ch
    · exact mem_union_right _ (hCh a haCh ha)
    · apply mem_union_left
      unfold fullPart
      simp only [mem_biUnion, mem_filter, mem_image]
      exact ⟨a, ⟨ha, haCh⟩, (u, v), hM, rfl⟩

end Problem
