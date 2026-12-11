import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-!
# Canonical listing of a finite set of facts, in polynomial time

`canon l` erases duplicates and sorts by insertion; it is the listing `Spec.sortedFacts` of
`l.toFinset` used by `Spec.encFactSet`.
-/

namespace Proof

open Problem Turing.MultiTapeTM

/-- One insertion step. -/
def insertF (acc : List Fact) (x : Fact) : List Fact := acc.orderedInsert (· ≤ ·) x

/-- Insertion sort, as a left fold. -/
def sortF (l : List Fact) : List Fact := l.foldl insertF []

/-- Erase duplicates, then sort. -/
def canon (l : List Fact) : List Fact := sortF (l.eraseDupsBy fun a b => decide (a = b))

theorem sortF_sorted_perm (l : List Fact) :
    (sortF l).Pairwise (· ≤ ·) ∧ (sortF l).Perm l := by
  unfold sortF
  suffices h : ∀ acc : List Fact, acc.Pairwise (· ≤ ·) →
      (l.foldl insertF acc).Pairwise (· ≤ ·) ∧ (l.foldl insertF acc).Perm (acc ++ l) by
    simpa using h [] List.Pairwise.nil
  induction l with
  | nil => intro acc h; simpa using h
  | cons x l ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    have hs : (insertF acc x).Pairwise (· ≤ ·) := List.Pairwise.orderedInsert _ _ hacc
    obtain ⟨h1, h2⟩ := ih (insertF acc x) hs
    refine ⟨h1, h2.trans ?_⟩
    have := List.perm_orderedInsert (· ≤ ·) x acc
    exact (this.append_right l).trans List.perm_middle.symm

theorem canon_eq (l : List Fact) : canon l = Spec.sortedFacts l.toFinset := by
  have hnd : (l.eraseDupsBy fun a b => decide (a = b)).Nodup := List.nodup_eraseDupsBy_eq l
  have hmem : ∀ x, x ∈ l.eraseDupsBy (fun a b => decide (a = b)) ↔ x ∈ l :=
    fun x => List.mem_eraseDupsBy_eq
  obtain ⟨hs, hp⟩ := sortF_sorted_perm (l.eraseDupsBy fun a b => decide (a = b))
  have hs' := Finset.pairwise_sort l.toFinset (· ≤ ·)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hs hs' (hp.trans ?_)
  unfold Spec.sortedFacts
  rw [List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup _ _)]
  intro x
  rw [hmem, Finset.mem_sort, List.mem_toFinset]

theorem encList_canon (l : List Fact) :
    encList Spec.encFact (canon l) = Spec.encFactSet l.toFinset := by
  rw [canon_eq]; rfl

theorem length_encList_eq {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a => (frame (e a)).length).sum := by
  change (l.flatMap (frame ∘ e)).length = _
  rw [List.length_flatMap]; rfl

theorem length_encList_perm {α : Type} (e : α ↪ List Bool) {l l' : List α} (h : l.Perm l') :
    (encList e l).length = (encList e l').length := by
  rw [length_encList_eq, length_encList_eq]; exact (h.map _).sum_eq

namespace ComputableInPolyTime

open Turing.MultiTapeTM.ComputableInPolyTime

theorem factLe : ComputableInPolyTime (fun p : Fact × Fact => decide (p.1 ≤ p.2))
    (encPair Spec.encFact Spec.encFact) encBool := by
  have h := bits_lex_le.comp ((encoding_comp (fst Spec.encFact Spec.encFact)).prod
    (encoding_comp (snd Spec.encFact Spec.encFact)))
  refine h.of_enc_eq fun p => ?_
  rfl

theorem insertF : ComputableInPolyTime (fun p : List Fact × Fact => Proof.insertF p.1 p.2)
    (encPair (encList Spec.encFact) Spec.encFact) (encList Spec.encFact) := by
  have hp : ComputableInPolyTime
      (fun q : (List Fact × Fact) × Fact => !decide (q.1.2 ≤ q.2))
      (encPair (encPair (encList Spec.encFact) Spec.encFact) Spec.encFact) encBool :=
    bool_not.comp (factLe.comp ((fst _ _).snd'.prod (snd _ _)))
  have ht := takeWhileWithInput (pred := fun (p : List Fact × Fact) b => !decide (p.2 ≤ b))
    (fst _ _) hp
  have hd := dropWhileWithInput (pred := fun (p : List Fact × Fact) b => !decide (p.2 ≤ b))
    (fst _ _) hp
  have h := listAppend' ht (cons' (snd _ _) hd)
  refine h.of_enc_eq fun p => ?_
  simp only [Proof.insertF, List.orderedInsert_eq_take_drop, _root_.decide_not]

theorem sortF : ComputableInPolyTime Proof.sortF (encList Spec.encFact) (encList Spec.encFact) := by
  have hfold := foldlWithInput_of_bounded_growth (encIn := encList Spec.encFact)
    (encA := Spec.encFact) (encB := encList Spec.encFact) (list := fun l => l)
    (init := fun _ => []) (step := fun _ acc x => Proof.insertF acc x)
    (const _) ⟨id', insertF.comp ((fst _ _).snd'.prod (snd _ _)), inferInstance, inferInstance⟩
    (growth := fun l => 2 * (encList Spec.encFact l).length + 1)
    ⟨((PolyBounded.const 2).mul (PolyBounded.self)).add (.const 1),
      fun l acc x hx => by
        have := SizedListEncoding.length_elem_le (encA := Spec.encFact)
          (encL := encList Spec.encFact) _ x hx
        have hperm := List.perm_orderedInsert (· ≤ ·) x acc
        have hlen : (encList Spec.encFact (Proof.insertF acc x)).length =
            (encList Spec.encFact acc).length + (frame (Spec.encFact x)).length := by
          rw [show Proof.insertF acc x = List.orderedInsert (· ≤ ·) x acc from rfl,
            length_encList_perm _ hperm, length_encList_eq, length_encList_eq]
          simp [Nat.add_comm]
        rw [hlen, length_frame]
        omega⟩
  exact hfold

theorem canon : ComputableInPolyTime Proof.canon (encList Spec.encFact) (encList Spec.encFact) :=
  sortF.comp (eraseDupsByWithInput id' (decide_eq' (fst _ _).snd' (snd _ _)))

end ComputableInPolyTime

end Proof
