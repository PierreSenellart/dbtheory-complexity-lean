import Proof.PolyDB
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-!
# Polynomial time: the encoded database

The code `Spec.encMS` of a finite set of facts is the framed list of the codes of its facts in
increasing lexicographic order. It is computed from a list of facts by sorting the codes with
insertion (`sortB`), dropping repetitions.
-/

namespace Proof

open Turing.MultiTapeTM Cslib.Complexity Problem

/-- A machine computing `g` with output encoding `encOut'` computes `f` with output encoding
`encOut` when the codes agree. -/
theorem cipt_congr_out {α β β' : Type} {f : α → β} {g : α → β'} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encOut' : β' ↪ List Bool} (h : ∀ a, encOut (f a) = encOut' (g a))
    (hg : ComputableInPolyTime g encIn encOut') : ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, State, hfin, tm, fun a => by rw [h a]; exact htm a⟩

/-- Insert a word into a strictly increasing list of words, omitting duplicates. -/
def insB (m : List (List Bool)) (v : List Bool) : List (List Bool) :=
  m.filter (fun u => !decide (v ≤ u)) ++ [v] ++ m.filter (fun u => !decide (u ≤ v))

/-- Sort a list of words increasingly, omitting duplicates. -/
def sortB (l : List (List Bool)) : List (List Bool) := l.foldl insB []

lemma mem_insB {m : List (List Bool)} {v u : List Bool} : u ∈ insB m v ↔ u ∈ m ∨ u = v := by
  simp only [insB, List.mem_append, List.mem_filter, List.mem_singleton, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]
  constructor
  · rintro ((⟨h, -⟩ | h) | ⟨h, -⟩) <;> tauto
  · rintro (h | rfl)
    · rcases lt_trichotomy u v with h' | rfl | h'
      · exact Or.inl (Or.inl ⟨h, h'⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨h, h'⟩
    · exact Or.inl (Or.inr rfl)

lemma pairwise_insB {m : List (List Bool)} (hm : m.Pairwise (· < ·)) (v : List Bool) :
    (insB m v).Pairwise (· < ·) := by
  unfold insB
  rw [List.pairwise_append, List.pairwise_append]
  simp only [List.pairwise_singleton, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le, List.mem_singleton, List.mem_append]
  refine ⟨⟨hm.filter _, trivial, ?_⟩, hm.filter _, ?_⟩
  · rintro a ⟨-, ha⟩ b rfl; exact ha
  · rintro a (⟨-, ha⟩ | rfl) b ⟨-, hb⟩
    · exact ha.trans hb
    · exact hb

lemma sortB_props : ∀ (l acc : List (List Bool)), acc.Pairwise (· < ·) →
    (l.foldl insB acc).Pairwise (· < ·) ∧ ∀ u, u ∈ l.foldl insB acc ↔ u ∈ acc ∨ u ∈ l
  | [], acc, h => ⟨h, fun u => by simp⟩
  | v :: l, acc, h => by
    obtain ⟨h1, h2⟩ := sortB_props l (insB acc v) (pairwise_insB h v)
    refine ⟨h1, fun u => ?_⟩
    rw [List.foldl_cons, h2, mem_insB, List.mem_cons]
    tauto

lemma pairwise_sortB (l : List (List Bool)) : (sortB l).Pairwise (· < ·) :=
  (sortB_props l [] List.Pairwise.nil).1

lemma mem_sortB {l : List (List Bool)} {u : List Bool} : u ∈ sortB l ↔ u ∈ l := by
  rw [sortB, (sortB_props l [] List.Pairwise.nil).2]; simp

lemma nodup_sortB (l : List (List Bool)) : (sortB l).Nodup :=
  (pairwise_sortB l).imp ne_of_lt

/-- The codes of the facts of a list. -/
def codesOf (l : List Fact) : List (List Bool) := l.map fun f => Spec.encFact f

theorem sortB_codesOf (l : List Fact) : sortB (codesOf l) = Spec.codeList l.toFinset := by
  classical
  apply List.Perm.eq_of_sortedLE (pairwise_sortB _).sortedLT.sortedLE
    (Finset.sortedLT_sort _).sortedLE
  apply List.perm_of_nodup_nodup_toFinset_eq (nodup_sortB _) (Finset.sort_nodup _ _)
  ext x
  simp only [List.mem_toFinset, mem_sortB, Finset.mem_sort, Finset.mem_map, codesOf,
    List.mem_map]

lemma encMS_eq (l : List Fact) :
    Spec.encMS l.toFinset = encList encBits (sortB (codesOf l)) := by
  rw [sortB_codesOf]; rfl

/-! ### Polynomial time -/

theorem pt_insB : ComputableInPolyTime (fun p : List (List Bool) × List Bool => insB p.1 p.2)
    (encPair (encList encBits) encBits) (encList encBits) := by
  have hlex := ComputableInPolyTime.bits_lex_le
  have h1 : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool => !decide (q.1.2 ≤ q.2))
      (encPair (encPair (encList encBits) encBits) encBits) encBool := by
    have := hlex.comp (((ComputableInPolyTime.snd (encList encBits) encBits).comp
      (ComputableInPolyTime.fst (encPair (encList encBits) encBits) encBits)).prod
      (ComputableInPolyTime.snd (encPair (encList encBits) encBits) encBits))
    fun_prop
  have h2 : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool => !decide (q.2 ≤ q.1.2))
      (encPair (encPair (encList encBits) encBits) encBits) encBool := by
    have := hlex.comp ((ComputableInPolyTime.snd (encPair (encList encBits) encBits) encBits).prod
      ((ComputableInPolyTime.snd (encList encBits) encBits).comp
        (ComputableInPolyTime.fst (encPair (encList encBits) encBits) encBits)))
    fun_prop
  unfold insB
  have hf1 := ComputableInPolyTime.filterWithInput (encA := encBits)
    (test := fun (p : List (List Bool) × List Bool) u => !decide (p.2 ≤ u))
    (ComputableInPolyTime.fst _ _) h1
  have hf2 := ComputableInPolyTime.filterWithInput (encA := encBits)
    (test := fun (p : List (List Bool) × List Bool) u => !decide (u ≤ p.2))
    (ComputableInPolyTime.fst _ _) h2
  fun_prop

theorem pt_sortB : ComputableInPolyTime sortB (encList encBits) (encList encBits) := by
  let eM := encList encBits
  refine ComputableInPolyTime.foldl' (encA := encBits) (encL := eM) (encB := eM)
    (list := fun x => x) (init := fun _ => []) (step := insB)
    ComputableInPolyTime.id' (ComputableInPolyTime.const []) pt_insB
    (B := fun l => (eM l).length * (2 * (eM l).length + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))) ?_
  intro l i _
  have hsub : ∀ w ∈ (List.take i l).foldl insB [], w ∈ l := fun w hw =>
    List.mem_of_mem_take (mem_sortB.1 hw)
  have hlen : ((List.take i l).foldl insB []).length ≤ l.length := by
    classical
    change (sortB (List.take i l)).length ≤ l.length
    rw [← List.toFinset_card_of_nodup (nodup_sortB (List.take i l))]
    calc _ ≤ l.toFinset.card := Finset.card_le_card fun w hw =>
          List.mem_toFinset.2 (List.mem_of_mem_take (mem_sortB.1 (List.mem_toFinset.1 hw)))
      _ ≤ l.length := List.toFinset_card_le l
  have hlen' : l.length ≤ (eM l).length :=
    SizedListEncoding.length_le (encA := encBits) (encL := eM) l
  refine (length_encList_le encBits _ (b := (eM l).length) fun w hw => ?_).trans
    (Nat.mul_le_mul_right _ (hlen.trans hlen'))
  have hw' := hsub w hw
  have : (encBits w).length ≤ (encList encBits [w]).length := by
    simp [encList, encBits, length_frame]; omega
  exact this.trans (length_encList_sublist encBits (List.singleton_sublist.2 hw'))

theorem pt_codesOf : ComputableInPolyTime codesOf (encList Spec.encFact) (encList encBits) := by
  unfold codesOf
  have : ComputableInPolyTime (fun p : List Fact × Fact => Spec.encFact p.2)
      (encPair (encList Spec.encFact) Spec.encFact) encBits :=
    (ComputableInPolyTime.of_eq (encIn := Spec.encFact) (encOut := encBits)
      (f := fun f => Spec.encFact f) fun _ => rfl).comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.mapWithInput (f := fun _ f => Spec.encFact f)
    ComputableInPolyTime.id' this

/-- **The database of a table is computable in polynomial time.** -/
theorem polytime_db (c d : ℕ) (αs βs γs : List ℕ) :
    ComputableInPolyTime (fun A => (dbList c d αs βs γs A).toFinset) encBoolTable Spec.encMS :=
  cipt_congr_out (g := fun A => sortB (codesOf (dbList c d αs βs γs A)))
    (fun A => encMS_eq _)
    (pt_sortB.comp (pt_codesOf.comp (pt_dbList c d αs βs γs)))

end Proof
