import Proof.Defs
import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.AdjacentTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

namespace Proof

open Problem Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

instance : Fintype Letter :=
  ⟨{.a, .b, .c, .d, .e, .f}, fun x => by cases x <;> simp⟩

theorem gN_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => gN p.1 p.2) (encPair encNat encNat) encNat := by
  unfold gN
  fun_prop

theorem fact_polyTime {γ : Type} {encIn : γ ↪ List Bool} {v w : γ → ℕ} {x : γ → Letter}
    (hv : ComputableInPolyTime v encIn encNat) (hx : ComputableInPolyTime x encIn Spec.encLetter)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => ((v a, x a, w a) : Fact)) encIn Spec.encFact :=
  prod hv (prod hx hw)

theorem gadget_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => gadget p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) (encList Spec.encFact) := by
  have hj : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1)
      (encPair encNat (encPair encNat encNat)) encNat := fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1)
      (encPair encNat (encPair encNat encNat)) encNat := (snd _ _).fst'
  have hv : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := (snd _ _).snd'
  have hg : ∀ i : ℕ, ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => gN p.1 i)
      (encPair encNat (encPair encNat encNat)) encNat := fun i =>
    gN_polyTime.comp (hj.prod (const i))
  have ht : ∀ {f : ℕ × ℕ × ℕ → ℕ}, ComputableInPolyTime f
      (encPair encNat (encPair encNat encNat)) encNat →
      ComputableInPolyTime (fun p => tN (f p)) (encPair encNat (encPair encNat encNat)) encNat :=
    fun h => by unfold tN; fun_prop
  have hl : ∀ y : Letter, ComputableInPolyTime (fun _ : ℕ × ℕ × ℕ => y)
      (encPair encNat (encPair encNat encNat)) Spec.encLetter := fun y => const y
  unfold gadget
  refine cons' (fact_polyTime (ht hu) (hl _) (hg 1)) ?_
  refine cons' (fact_polyTime (hg 1) (hl _) (hg 2)) ?_
  refine cons' (fact_polyTime (hg 2) (hl _) (hg 3)) ?_
  refine cons' (fact_polyTime (hg 1) (hl _) (hg 4)) ?_
  refine cons' (fact_polyTime (hg 4) (hl _) (hg 5)) ?_
  refine cons' (fact_polyTime (hg 6) (hl _) (hg 7)) ?_
  refine cons' (fact_polyTime (hg 7) (hl _) (hg 8)) ?_
  refine cons' (fact_polyTime (hg 8) (hl _) (hg 4)) ?_
  refine cons' (fact_polyTime (hg 8) (hl _) (hg 9)) ?_
  refine cons' (fact_polyTime (hg 9) (hl _) (hg 10)) ?_
  refine cons' (fact_polyTime (ht hv) (hl _) (hg 11)) ?_
  refine cons' (fact_polyTime (hg 11) (hl _) (hg 9)) ?_
  exact const []

theorem isGoodEdge_polyTime :
    ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => isGoodEdge p.1 p.2)
      (encPair encGraph (encPair encNat encNat)) encBool := by
  unfold isGoodEdge encGraph
  fun_prop

theorem goodEdges_polyTime :
    ComputableInPolyTime goodEdges encGraph (encList (encPair encNat encNat)) := by
  have := isGoodEdge_polyTime
  fun_prop [goodEdges]

theorem vFact_polyTime : ComputableInPolyTime vFact encNat Spec.encFact := by
  unfold vFact sN tN
  exact fact_polyTime (by fun_prop) (const _) (by fun_prop)

theorem rawFacts_polyTime :
    ComputableInPolyTime rawFacts encGraph (encList Spec.encFact) := by
  unfold rawFacts
  refine listAppend' ?_ ?_
  · exact mapWithInput (f := fun _ u => vFact u) (by fun_prop) (vFact_polyTime.comp (snd _ _))
  · refine flatMapWithInput (f := fun _ p => gadget p.2 p.1.1 p.1.2)
      ((zipIdx _).comp goodEdges_polyTime) ?_
    have hq : ComputableInPolyTime (fun q : Graph × ((ℕ × ℕ) × ℕ) => q.2)
        (encPair encGraph (encPair (encPair encNat encNat) encUnary))
        (encPair (encPair encNat encNat) encUnary) := snd _ _
    have hg : ComputableInPolyTime
        (fun q : Graph × ((ℕ × ℕ) × ℕ) => ((q.2.2, q.2.1.1, q.2.1.2) : ℕ × ℕ × ℕ))
        (encPair encGraph (encPair (encPair encNat encNat) encUnary))
        (encPair encNat (encPair encNat encNat)) :=
      prod (unary_to_binary.comp hq.snd') (prod hq.fst'.fst' hq.fst'.snd')
    have := gadget_polyTime.comp hg
    exact this

theorem factKey_polyTime : ComputableInPolyTime Spec.factKey Spec.encFact encNat := by
  have hl : ComputableInPolyTime Spec.letterIdx Spec.encLetter encNat := of_finite _
  have h : ComputableInPolyTime
      (fun t : Fact => Nat.pair t.1 (Nat.pair (Spec.letterIdx t.2.1) t.2.2))
      (encPair encNat (encPair Spec.encLetter encNat)) encNat :=
    binary_pair' (fst _ _) (binary_pair' (hl.comp ((snd _ _).fst')) ((snd _ _).snd'))
  exact h

/-- The facts of the encoding, without repetitions. -/
def dedupFacts (G : Graph) : List Fact := (rawFacts G).eraseDupsBy (fun a b => decide (a = b))

/-- The sorted keys of the facts. -/
def sortedKeys (G : Graph) : List ℕ :=
  (Cslib.AdjacentSortTrace.compute ((dedupFacts G).map Spec.factKey)).sortedKeys

/-- The facts listed in increasing key order. -/
def sortedFacts (G : Graph) : List Fact :=
  (sortedKeys G).flatMap (fun k => (dedupFacts G).filter (fun t => decide (Spec.factKey t = k)))

theorem dedupFacts_polyTime :
    ComputableInPolyTime dedupFacts encGraph (encList Spec.encFact) := by
  unfold dedupFacts
  exact eraseDupsByWithInput (r := fun _ a b => decide (a = b)) rawFacts_polyTime
    (decide_eq' (fst _ _).snd' (snd _ _))

theorem sortedKeys_polyTime :
    ComputableInPolyTime sortedKeys encGraph (encList encNat) := by
  have hk : ComputableInPolyTime (fun G => (dedupFacts G).map Spec.factKey) encGraph
      (encList encNat) :=
    mapWithInput (f := fun _ t => Spec.factKey t) dedupFacts_polyTime
      (factKey_polyTime.comp (snd _ _))
  have hc := Cslib.AdjacentSortTrace.encResult_sortedKeys_polyTime
    (Cslib.AdjacentSortTrace.computableInPolyTime_compute.comp hk)
  exact hc

theorem sortedFacts_polyTime :
    ComputableInPolyTime sortedFacts encGraph (encList Spec.encFact) := by
  unfold sortedFacts
  refine flatMapWithInput (f := fun G k => (dedupFacts G).filter
    (fun t => decide (Spec.factKey t = k))) sortedKeys_polyTime ?_
  have := filterWithInput (list := fun q : Graph × ℕ => dedupFacts q.1)
    (test := fun q t => decide (Spec.factKey t = q.2)) (dedupFacts_polyTime.comp (fst _ _))
    (decide_eq' (factKey_polyTime.comp (snd _ _)) ((fst _ _).snd'))
  exact this

theorem threshold_polyTime :
    ComputableInPolyTime (fun x : VertexCoverInstance => x.k + 2 * (goodEdges x.graph).length)
      encVertexCoverInstance encNat := by
  have hl : ComputableInPolyTime (fun x : VertexCoverInstance => (goodEdges x.graph).length)
      encVertexCoverInstance encUnary := by
    have := goodEdges_polyTime
    fun_prop
  have hl' := unary_to_binary.comp hl
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  have := binary_add' hk (binary_mul' (const 2) hl')
  exact this

theorem guard_polyTime : ComputableInPolyTime guard encVertexCoverInstance encBool := by
  have hl : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary := by fun_prop
  have hl' := unary_to_binary.comp hl
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat := by fun_prop
  have := binary_le' hk hl'
  unfold guard
  simp_rw [← Graph.length_distinctVertices]
  exact this

theorem sortedFacts_eq (G : Graph) : sortedFacts G = Spec.dbList (db G) := by
  set L := dedupFacts G with hL
  have hLnd : L.Nodup := List.nodup_eraseDupsBy_eq _
  have hmemL : ∀ t, t ∈ L ↔ t ∈ rawFacts G := fun t => List.mem_eraseDupsBy_eq
  have hsk : sortedKeys G = (L.map Spec.factKey).insertionSort (· ≤ ·) :=
    (Cslib.AdjacentSortTrace.components_compute _).1
  have hperm : (sortedKeys G).Perm (L.map Spec.factKey) := by
    rw [hsk]; exact List.perm_insertionSort _ _
  have hsknd : (sortedKeys G).Nodup :=
    hperm.nodup_iff.2 (hLnd.map Spec.factKey_injective)
  have hsksort : (sortedKeys G).Pairwise (· ≤ ·) := by
    rw [hsk]; exact List.pairwise_insertionSort _ _
  have hmem : ∀ t, t ∈ sortedFacts G ↔ t ∈ L := by
    intro t
    simp only [sortedFacts, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨k, _, ht, _⟩; exact ht
    · intro ht
      refine ⟨Spec.factKey t, hperm.mem_iff.2 (List.mem_map_of_mem ht), ht, rfl⟩
  have hnd : (sortedFacts G).Nodup := by
    rw [sortedFacts, List.nodup_flatMap]
    refine ⟨fun k _ => hLnd.filter _, ?_⟩
    refine hsknd.imp fun {k₁ k₂} hne => ?_
    intro t ht₁ ht₂
    simp only [List.mem_filter, decide_eq_true_eq] at ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)
  have hsorted : (sortedFacts G).Pairwise Spec.FactLE := by
    rw [sortedFacts, List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall (by simp))
      intro a b ha hb _
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      show Spec.factKey a ≤ Spec.factKey b
      rw [ha.2, hb.2]
    · refine hsksort.imp fun {k₁ k₂} hle => ?_
      intro a ha b hb
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      show Spec.factKey a ≤ Spec.factKey b
      rw [ha.2, hb.2]; exact hle
  have hdb : db G = L.toFinset := by
    ext t; simp [db, hmemL]
  rw [hdb, Spec.dbList]
  refine List.Perm.eq_of_pairwise (le := Spec.FactLE) ?_ hsorted
    (Finset.pairwise_sort _ _) ?_
  · intro a b _ _ h₁ h₂
    exact Spec.factKey_injective (le_antisymm h₁ h₂)
  · refine List.perm_of_nodup_nodup_toFinset_eq hnd (Finset.sort_nodup _ _) ?_
    rw [Finset.sort_toFinset]
    ext t; simp [hmem]

theorem target_polyTime : ComputableInPolyTime target encVertexCoverInstance Spec.enc := by
  have hs : ComputableInPolyTime (fun x : VertexCoverInstance => sortedFacts x.graph)
      encVertexCoverInstance (encList Spec.encFact) := by
    have := sortedFacts_polyTime
    fun_prop
  refine (prod hs threshold_polyTime).of_enc_eq fun x => ?_
  rw [Spec.enc_apply]
  simp only [target, encPair_apply, sortedFacts_eq]
  rfl

end Proof
