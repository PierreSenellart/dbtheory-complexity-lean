import Proof.Enc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! # Sorting and deduplicating bit strings in polynomial time -/

namespace Proof
open Turing.MultiTapeTM ComputableInPolyTime

/-- Insert `v` into a strictly increasing list, omitting duplicates. -/
def insB (m : List (List Bool)) (v : List Bool) : List (List Bool) :=
  m.filter (fun u => !decide (v ≤ u)) ++ [v] ++ m.filter (fun u => !decide (u ≤ v))

def sortB (vs : List (List Bool)) : List (List Bool) := vs.foldl insB []

theorem mem_insB {m : List (List Bool)} {v u : List Bool} : u ∈ insB m v ↔ u ∈ m ∨ u = v := by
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

theorem pairwise_insB {m : List (List Bool)} (hm : m.Pairwise (· < ·)) (v : List Bool) :
    (insB m v).Pairwise (· < ·) := by
  simp only [insB]
  rw [List.pairwise_append, List.pairwise_append]
  simp only [List.mem_filter, List.mem_singleton, Bool.not_eq_true', decide_eq_false_iff_not,
    not_le, List.pairwise_singleton, List.mem_append]
  refine ⟨⟨hm.filter _, trivial, fun a ha b hb => hb ▸ ha.2⟩, hm.filter _, ?_⟩
  rintro a (⟨-, ha⟩ | rfl) b ⟨-, hb⟩
  · exact ha.trans hb
  · exact hb

theorem sortB_spec (vs : List (List Bool)) :
    (sortB vs).Pairwise (· < ·) ∧ ∀ u, u ∈ sortB vs ↔ u ∈ vs := by
  suffices h : ∀ acc : List (List Bool), acc.Pairwise (· < ·) →
      (vs.foldl insB acc).Pairwise (· < ·) ∧ ∀ u, u ∈ vs.foldl insB acc ↔ u ∈ acc ∨ u ∈ vs by
    obtain ⟨h1, h2⟩ := h [] List.Pairwise.nil
    exact ⟨h1, fun u => by rw [sortB]; simpa using h2 u⟩
  induction vs with
  | nil => intro acc hacc; simp [hacc]
  | cons v vs ih =>
    intro acc hacc
    obtain ⟨h1, h2⟩ := ih (insB acc v) (pairwise_insB hacc v)
    refine ⟨h1, fun u => ?_⟩
    rw [List.foldl_cons, h2, mem_insB]
    simp only [List.mem_cons]
    tauto

theorem length_sortB_le (vs : List (List Bool)) : (sortB vs).length ≤ vs.length := by
  obtain ⟨h1, h2⟩ := sortB_spec vs
  rw [← List.toFinset_card_of_nodup (h1.imp ne_of_lt)]
  calc (sortB vs).toFinset.card = vs.toFinset.card := by
        congr 1; ext u; simp [h2]
    _ ≤ vs.length := List.toFinset_card_le vs

@[fun_prop]
theorem lex_le_comp {γ : Type} {enc : γ ↪ List Bool} {f g : γ → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) enc encBool :=
  ComputableInPolyTime.bits_lex_le.comp (hf.prod hg)

theorem insB_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => insB p.1 p.2)
      (encPair (encList encBits) encBits) (encList encBits) := by
  unfold insB; fun_prop

theorem sortB_polyTime : ComputableInPolyTime sortB (encList encBits) (encList encBits) := by
  let eL := encList encBits
  exact foldl' (encA := encBits) (encL := eL) (encB := eL)
    (list := fun x => x) (init := fun _ => []) (step := insB)
    id' (const []) insB_polyTime
    (B := fun vs => (eL vs).length * (2 * (eL vs).length + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1)))
    (fun vs i _ => by
      change (eL (sortB (vs.take i))).length ≤ _
      have hmem : ∀ u ∈ sortB (vs.take i), (encBits u).length ≤ (eL vs).length := by
        intro u hu
        have hu' := ((sortB_spec _).2 u).1 hu
        have := List.mem_of_mem_take hu'
        exact SizedListEncoding.length_elem_le (encA := encBits) (encL := eL) vs u this
      have h1 := length_encList_le encBits (sortB (vs.take i)) hmem
      have h2 : (sortB (vs.take i)).length ≤ (eL vs).length :=
        (length_sortB_le _).trans ((List.length_take_le' i vs).trans
          (SizedListEncoding.length_le (encA := encBits) (encL := eL) vs))
      exact h1.trans (Nat.mul_le_mul_right _ h2))

end Proof

namespace Proof
open Turing.MultiTapeTM ComputableInPolyTime

theorem sortB_eq_sortedCodes {α β : Type} [DecidableEq α] (e : α ↪ List Bool)
    (e' : β ↪ List Bool) (g : β → α) (hg : ∀ b, e (g b) = e' b) (L : List β) :
    sortB (L.map e') = Spec.sortedCodes e (L.map g).toFinset := by
  apply List.SortedLT.eq_of_mem_iff ((sortB_spec _).1.sortedLT) (Finset.sortedLT_sort _)
  intro u
  rw [(sortB_spec _).2, Finset.mem_sort]
  simp [hg]

theorem toFinset_polyTime {α β : Type} [DecidableEq α] (e : α ↪ List Bool)
    (e' : β ↪ List Bool) (g : β → α) (hg : ∀ b, e (g b) = e' b) :
    ComputableInPolyTime (fun L : List β => (L.map g).toFinset) (encList e') (Spec.encFinset e) := by
  have h1 : ComputableInPolyTime (fun L : List β => L.map e') (encList e') (encList encBits) :=
    of_eq fun L => (encList_eq_encList_bits_map e' L).symm
  refine (sortB_polyTime.comp h1).of_enc_eq fun L => ?_
  change encList encBits (Spec.sortedCodes e _) = _
  rw [← sortB_eq_sortedCodes e e' g hg]
  rfl

end Proof
