import Proof.Count
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant

/-!
# Polynomial-time certificates for the reduction

* `Reduction.inst_polyTime`: the instance `(q_n, n, D_A)` is computed from the table `A` in
  polynomial time, under `Spec.enc`. The database is written as the lexicographically sorted
  list of its fact codes, which is computed by insertion sort (`sortCodes`).
* `Reduction.post_polyTime`: the recovery map is polynomial-time.
-/

open Turing.MultiTapeTM Problem Reduction Cslib.Complexity

namespace Reduction

/-- A certificate transfers between two functions with the same encoded values. -/
theorem cipt_transfer {α β β' : Type} {f : α → β} {g : α → β'} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encOut' : β' ↪ List Bool}
    (h : ∀ a, encOut (f a) = encOut' (g a)) (hg : ComputableInPolyTime g encIn encOut') :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun a => by rw [h a]; exact htm a⟩

theorem two_mul_polyTime {γ : Type} {encIn : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => 2 * i x) encIn encNat :=
  ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hi

theorem two_mul_add_one_polyTime {γ : Type} {encIn : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => 2 * i x + 1) encIn encNat :=
  ComputableInPolyTime.binary_add' (two_mul_polyTime hi) (ComputableInPolyTime.const 1)

theorem atom_polyTime {γ : Type} {encIn : γ ↪ List Bool} {r : γ → ℕ} {l : γ → List Term}
    (hr : ComputableInPolyTime r encIn encNat)
    (hl : ComputableInPolyTime l encIn (encList Spec.encTerm)) :
    ComputableInPolyTime (fun x => (⟨r x, l x⟩ : Atom)) encIn Spec.encAtom :=
  cipt_transfer (encOut' := encPair encNat (encList Spec.encTerm)) (g := fun x => (r x, l x))
    (fun _ => rfl) (hr.prod hl)

theorem const_polyTime {γ : Type} {encIn : γ ↪ List Bool} {c : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => Term.const (c x)) encIn Spec.encTerm :=
  cipt_transfer (encOut' := encSum encNat encNat) (g := fun x => (Sum.inr (c x) : ℕ ⊕ ℕ))
    (fun _ => rfl) ((ComputableInPolyTime.sumInr encNat encNat).comp hc)

theorem var_polyTime {γ : Type} {encIn : γ ↪ List Bool} {c : γ → ℕ}
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => Term.var (c x)) encIn Spec.encTerm :=
  cipt_transfer (encOut' := encSum encNat encNat) (g := fun x => (Sum.inl (c x) : ℕ ⊕ ℕ))
    (fun _ => rfl) ((ComputableInPolyTime.sumInl encNat encNat).comp hc)

theorem rowAtom_polyTime {γ : Type} {encIn : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => rowAtom (i x)) encIn Spec.encAtom :=
  atom_polyTime (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.cons' (const_polyTime (two_mul_polyTime hi))
      (ComputableInPolyTime.cons' (var_polyTime (two_mul_polyTime hi))
        (ComputableInPolyTime.const [])))

theorem colAtom_polyTime {γ : Type} {encIn : γ ↪ List Bool} {i : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime (fun x => colAtom (i x)) encIn Spec.encAtom :=
  atom_polyTime (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.cons' (var_polyTime (two_mul_add_one_polyTime hi))
      (ComputableInPolyTime.cons' (const_polyTime (two_mul_add_one_polyTime hi))
        (ComputableInPolyTime.const [])))

theorem query_polyTime :
    ComputableInPolyTime (fun A : List (List Bool) => query A.length) encBoolTable Spec.encCQ := by
  have hr : ComputableInPolyTime (fun A : List (List Bool) => List.range A.length) encBoolTable
      (encList encUnary) := by fun_prop
  have h1 := ComputableInPolyTime.mapWithInput (f := fun (_ : List (List Bool)) i => rowAtom i) hr
    (rowAtom_polyTime (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  have h2 := ComputableInPolyTime.mapWithInput (f := fun (_ : List (List Bool)) i => colAtom i) hr
    (colAtom_polyTime (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.listAppend' h1 h2

theorem edgeCode_polyTime {γ : Type} {encIn : γ ↪ List Bool} {i j : γ → ℕ}
    (hi : ComputableInPolyTime i encIn encNat) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => Spec.encFact (edge (i x) (j x))) encIn encBits := by
  have : ComputableInPolyTime (fun x => edge (i x) (j x)) encIn Spec.encFact :=
    cipt_transfer (encOut' := encPair encNat (encList encNat))
      (g := fun x => ((0 : ℕ), [2 * i x, 2 * j x + 1])) (fun _ => rfl)
      ((ComputableInPolyTime.const 0).prod
        (ComputableInPolyTime.cons' (two_mul_polyTime hi)
          (ComputableInPolyTime.cons' (two_mul_add_one_polyTime hj)
            (ComputableInPolyTime.const []))))
  exact ComputableInPolyTime.encoding_comp this

theorem entry_polyTime :
    ComputableInPolyTime (fun p : (List (List Bool) × ℕ) × ℕ => entry p.1.1 p.1.2 p.2)
      (encPair (encPair encBoolTable encUnary) encUnary) encBool := by
  unfold entry
  fun_prop


/-- The codes of the facts of `D_A`, in the order of `factList`. -/
def codes (A : List (List Bool)) : List (List Bool) :=
  (List.range A.length).flatMap fun i =>
    ((List.range A.length).filter fun j => entry A i j).map fun j => Spec.encFact (edge i j)

theorem codes_polyTime : ComputableInPolyTime codes encBoolTable (encList encBits) := by
  have hr : ComputableInPolyTime (fun A : List (List Bool) => List.range A.length) encBoolTable
      (encList encUnary) := by fun_prop
  have hr' : ComputableInPolyTime (fun p : List (List Bool) × ℕ => List.range p.1.length)
      (encPair encBoolTable encUnary) (encList encUnary) :=
    hr.comp (ComputableInPolyTime.fst _ _)
  have hf := ComputableInPolyTime.filterWithInput (test := fun p j => entry p.1 p.2 j) hr'
    entry_polyTime
  have hm := ComputableInPolyTime.mapWithInput (f := fun p j => Spec.encFact (edge p.2 j)) hf
    (edgeCode_polyTime
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.flatMapWithInput hr hm

/-- One step of insertion sort. -/
def insertCode (acc : List (List Bool)) (c : List Bool) : List (List Bool) :=
  acc.orderedInsert (· ≤ ·) c

/-- Insertion sort of bit strings in lexicographic order. -/
def sortCodes (l : List (List Bool)) : List (List Bool) := l.foldl insertCode []

theorem insertCode_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insertCode p.1 p.2)
      (encPair (encList encBits) encBits) (encList encBits) := by
  have hk : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1)
      (encPair (encList encBits) encBits) (encList encBits) := ComputableInPolyTime.fst _ _
  have ha : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.2)
      (encPair (encList encBits) encBits) encBits := ComputableInPolyTime.snd _ _
  have hp : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool => !decide (q.1.2 ≤ q.2))
      (encPair (encPair (encList encBits) encBits) encBits) encBool := by
    have := ComputableInPolyTime.bits_lex_le.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd (encPair (encList encBits) encBits) encBits))
    fun_prop
  have ht := ComputableInPolyTime.takeWhileWithInput
    (pred := fun p b => !decide (p.2 ≤ b)) hk hp
  have hd := ComputableInPolyTime.dropWhileWithInput
    (pred := fun p b => !decide (p.2 ≤ b)) hk hp
  convert ComputableInPolyTime.listAppend' ht (ComputableInPolyTime.cons' ha hd) using 1
  funext p
  rw [insertCode, List.orderedInsert_eq_take_drop]
  simp only [decide_not]


theorem length_encList_perm {l l' : List (List Bool)} (h : l.Perm l') :
    (encList encBits l).length = (encList encBits l').length := by
  rw [Spec.length_encList, Spec.length_encList]
  exact (h.map _).sum_eq

theorem length_encList_sublist' {l l' : List (List Bool)} (h : l.Sublist l') :
    (encList encBits l).length ≤ (encList encBits l').length := by
  rw [Spec.length_encList, Spec.length_encList]
  exact (h.map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem sortCodes_polyTime :
    ComputableInPolyTime (fun A => sortCodes (codes A)) encBoolTable (encList encBits) := by
  unfold sortCodes
  exact (ComputableInPolyTime.foldl_spec codes_polyTime (ComputableInPolyTime.const [])
    insertCode_polyTime (fun _ consumed state => state.Perm consumed)
    (fun _ => List.Perm.refl _)
    (fun _ consumed state value _ hs =>
      ((List.perm_orderedInsert _ value state).trans (List.perm_cons value |>.mpr hs)).trans
        (List.perm_append_singleton value consumed).symm)
    codes_polyTime.polyBounded_length
    (fun x consumed state hp hs => by
      rw [length_encList_perm hs]
      exact length_encList_sublist' hp.sublist)).1

theorem pairwise_sortCodes (l : List (List Bool)) : (sortCodes l).Pairwise (· ≤ ·) := by
  unfold sortCodes
  suffices ∀ acc : List (List Bool), acc.Pairwise (· ≤ ·) →
      (l.foldl insertCode acc).Pairwise (· ≤ ·) from this [] List.Pairwise.nil
  induction l with
  | nil => intro acc h; exact h
  | cons a l ih => intro acc h; exact ih _ (h.orderedInsert a acc)

theorem perm_sortCodes (l : List (List Bool)) : (sortCodes l).Perm l := by
  unfold sortCodes
  suffices ∀ acc : List (List Bool), (l.foldl insertCode acc).Perm (acc ++ l) by
    simpa using this []
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    refine (ih _).trans ?_
    refine ((List.perm_orderedInsert _ a acc).append_right l).trans ?_
    simpa using (List.perm_middle (a := a) (l₁ := acc) (l₂ := l)).symm


theorem codes_eq (A : List (List Bool)) : codes A = (factList A).map Spec.encFact := by
  simp [codes, factList, List.map_flatMap, List.map_map, Function.comp_def]

theorem nodup_factList (A : List (List Bool)) : (factList A).Nodup := by
  unfold factList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map fun j j' h => (edge_inj h).2
  · refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hii' => ?_
    rw [Function.onFun, List.disjoint_iff_ne]
    intro f hf f' hf' hff'
    simp only [List.mem_map] at hf hf'
    obtain ⟨j, _, rfl⟩ := hf
    obtain ⟨j', _, rfl⟩ := hf'
    exact hii' (edge_inj hff').1

theorem factCodes_db (A : List (List Bool)) : Spec.factCodes (db A) = sortCodes (codes A) := by
  have hval : (db A).val = ↑(factList A) := by
    rw [db, List.toFinset_val, (nodup_factList A).dedup]
  rw [Spec.factCodes, hval, Multiset.map_coe, ← codes_eq]
  refine List.Perm.eq_of_pairwise (le := fun a b : List Bool => a ≤ b)
    (fun _ _ _ _ h h' => le_antisymm h h') (Multiset.pairwise_sort _ _)
    (pairwise_sortCodes _) ?_
  have := Multiset.coe_eq_coe.mp
    ((Multiset.sort_eq (↑(codes A) : Multiset (List Bool)) (· ≤ ·)).trans rfl)
  exact this.trans (perm_sortCodes _).symm

theorem inst_polyTime : ComputableInPolyTime inst encBoolTable Spec.enc := by
  refine cipt_transfer (encOut' := encPair Spec.encCQ (encPair encNat (encList encBits)))
    (g := fun A => (query A.length, A.length, sortCodes (codes A))) (fun A => ?_)
    (query_polyTime.prod ((by fun_prop :  ComputableInPolyTime (fun A : List (List Bool) =>
      A.length) encBoolTable encNat).prod sortCodes_polyTime))
  simp only [Spec.enc, encOfEquiv_apply, Spec.instanceEquiv, inst, Equiv.coe_fn_mk, encPair_apply]
  rw [← factCodes_db]
  rfl

theorem post_polyTime : ComputableInPolyTime post (encPair encBoolTable encNat) encNat := by
  unfold post
  fun_prop

end Reduction
