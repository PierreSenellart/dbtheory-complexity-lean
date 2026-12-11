import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-!
# Polynomial-time computation of the canonical encoding of a finite set

`Spec.encFinset e s` writes the codes of the elements of `s` sorted lexicographically. From a list
of elements, insertion sort with deduplication computes it in polynomial time.
-/

namespace PF

open Turing Turing.MultiTapeTM

/-- Changing the output encoding when the encoded outputs agree. -/
theorem recode {α β γ : Type} {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool}
    {encOut' : β ↪ List Bool} {f : α → β} {g : α → γ}
    (h : ComputableInPolyTime g encIn encOut) (he : ∀ a, encOut' (f a) = encOut (g a)) :
    ComputableInPolyTime f encIn encOut' := by
  obtain ⟨t, s, ht, hs, k, St, hfin, tm, htm⟩ := h
  exact ⟨t, s, ht, hs, k, St, hfin, tm, fun a => by rw [he a]; exact htm a⟩

/-- Insert a word into a strictly sorted list of words. -/
def ins (acc : List (List Bool)) (w : List Bool) : List (List Bool) :=
  if w ∈ acc then acc
  else acc.filter (fun v => decide (v ≤ w)) ++ w :: acc.filter (fun v => !decide (v ≤ w))

/-- Insertion sort with deduplication. -/
def sortWords (ws : List (List Bool)) : List (List Bool) := ws.foldl ins []

theorem ins_spec (acc : List (List Bool)) (w : List Bool) (h : acc.Pairwise (· < ·)) :
    (ins acc w).Pairwise (· < ·) ∧ ∀ v, v ∈ ins acc w ↔ v ∈ acc ∨ v = w := by
  unfold ins
  split_ifs with hw
  · exact ⟨h, fun v => ⟨Or.inl, fun h' => h'.elim id (fun e => e ▸ hw)⟩⟩
  · refine ⟨?_, fun v => ?_⟩
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨h.filter _, ⟨fun b hb => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
      · simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hb
        exact hb.2
      · simp only [List.mem_filter, decide_eq_true_eq] at ha
        have hlt : a < w := lt_of_le_of_ne ha.2 (fun e => hw (e ▸ ha.1))
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hlt
        · simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hb
          exact lt_trans hlt hb.2
    · simp only [List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (⟨h1, -⟩ | rfl | ⟨h1, -⟩)
        · exact Or.inl h1
        · exact Or.inr rfl
        · exact Or.inl h1
      · rintro (h1 | rfl)
        · by_cases hv : v ≤ w
          · exact Or.inl ⟨h1, hv⟩
          · exact Or.inr (Or.inr ⟨h1, hv⟩)
        · exact Or.inr (Or.inl rfl)

theorem foldl_ins_spec : ∀ (ws acc : List (List Bool)), acc.Pairwise (· < ·) →
    (ws.foldl ins acc).Pairwise (· < ·) ∧ ∀ v, v ∈ ws.foldl ins acc ↔ v ∈ acc ∨ v ∈ ws
  | [], acc, h => ⟨h, fun v => by simp⟩
  | w :: ws, acc, h => by
    obtain ⟨h1, h2⟩ := ins_spec acc w h
    obtain ⟨h3, h4⟩ := foldl_ins_spec ws (ins acc w) h1
    refine ⟨h3, fun v => ?_⟩
    rw [List.foldl_cons, h4, h2]
    simp only [List.mem_cons]
    tauto

theorem sortWords_eq (ws : List (List Bool)) :
    sortWords ws = ws.toFinset.sort (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := foldl_ins_spec ws [] List.Pairwise.nil
  have hs : (sortWords ws).Pairwise (· < ·) := h1
  have hnd : (sortWords ws).Nodup := hs.imp (fun h => ne_of_lt h)
  have hperm : (sortWords ws).Perm (ws.toFinset.sort (· ≤ ·)) := by
    apply (List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup _ _)).2
    intro v
    rw [Finset.mem_sort, List.mem_toFinset]
    unfold sortWords
    rw [h2]; simp
  exact List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hs.imp (fun h => le_of_lt h))
    (Finset.pairwise_sort _ _) hperm

theorem length_encList_ins (acc : List (List Bool)) (w : List Bool) :
    (encList encBits (ins acc w)).length ≤ (encList encBits acc).length + (2 * w.length + 1) := by
  unfold ins
  split_ifs
  · omega
  · have hp : (acc.filter (fun v => decide (v ≤ w)) ++ acc.filter (fun v => !decide (v ≤ w))).Perm
        acc := List.filter_append_perm _ _
    have h2 := (hp.map (fun a => 2 * (encBits a).length + 1)).sum_eq
    rw [length_encList, length_encList]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h2 ⊢
    simp only [encBits_apply] at h2 ⊢
    omega

theorem ins_polytime : ComputableInPolyTime (fun p : List (List Bool) × List Bool => ins p.1 p.2)
    (encPair (encList encBits) encBits) (encList encBits) := by
  have hmem : ComputableInPolyTime (fun p : List (List Bool) × List Bool => decide (p.2 ∈ p.1))
      (encPair (encList encBits) encBits) encBool :=
    ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hle : ComputableInPolyTime
      (fun q : (List (List Bool) × List Bool) × List Bool => decide (q.2 ≤ q.1.2))
      (encPair (encPair (encList encBits) encBits) encBits) encBool :=
    ComputableInPolyTime.bits_lex_le.comp ((ComputableInPolyTime.snd _ _).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hf1 := ComputableInPolyTime.filterWithInput
    (test := fun (p : List (List Bool) × List Bool) v => decide (v ≤ p.2))
    (ComputableInPolyTime.fst _ _) hle
  have hf2 := ComputableInPolyTime.filterWithInput
    (test := fun (p : List (List Bool) × List Bool) v => !decide (v ≤ p.2))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.bool_not.comp hle)
  have happ := ComputableInPolyTime.listAppend' hf1
    (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _) hf2)
  have h := ComputableInPolyTime.ite' hmem (ComputableInPolyTime.fst _ _) happ
  convert h using 2 with p
  simp only [ins, decide_eq_true_eq]

theorem sortWords_polytime {γ : Type} {encIn : γ ↪ List Bool} {ws : γ → List (List Bool)}
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun x => sortWords (ws x)) encIn (encList encBits) := by
  have hb := hws.polyBounded_length
  unfold sortWords
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (par := fun x => x)
    (step := fun _ acc w => ins acc w) ComputableInPolyTime.id' hws (ComputableInPolyTime.const [])
    (ins_polytime.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _) |>.prod
      (ComputableInPolyTime.snd _ _))) (growth := fun x => 2 * (encList encBits (ws x)).length + 1)
    ?_ ?_
  · exact ((PolyBounded.const 2).mul hb).add (PolyBounded.const 1)
  · intro x acc w hw
    refine (length_encList_ins acc w).trans ?_
    have : w.length ≤ (encList encBits (ws x)).length := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (encBits a).length + 1) hw)
      rw [length_encList]; simp only [encBits_apply] at this ⊢; omega
    omega

theorem encList_map_encBits {α : Type} (e : α ↪ List Bool) (l : List α) :
    encList encBits (l.map e) = encList e l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, encList_cons, encList_cons, ih, encBits_apply]

/-- **The canonical encoding of the finite set of the elements of a list** is computable in
polynomial time from the list. -/
theorem toFinset_polytime {α γ : Type} [DecidableEq α] (e : α ↪ List Bool)
    {encIn : γ ↪ List Bool} {l : γ → List α} (hl : ComputableInPolyTime l encIn (encList e)) :
    ComputableInPolyTime (fun x => (l x).toFinset) encIn (Spec.encFinset e) := by
  have hmap : ComputableInPolyTime (fun x => (l x).map e) encIn (encList encBits) :=
    (ComputableInPolyTime.of_eq (fun l => encList_map_encBits e l) :
      ComputableInPolyTime (fun l : List α => l.map e) (encList e) (encList encBits)).comp hl
  refine recode (sortWords_polytime hmap) fun x => ?_
  rw [sortWords_eq]
  change encList encBits (((l x).toFinset.map e).sort (· ≤ ·)) = _
  congr 2
  ext w
  simp

end PF
