import Proof.Hardness
import Proof.PolyCheck
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex

/-!
# The reduction from 3-colourability runs in polynomial time

The encoding of a query lists the codewords of its atoms in lexicographic order, so the
reduction sorts them, by insertion without repetitions.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Problem

local notation "ET" => Spec.encTerm
local notation "EA" => Spec.encAtom

/-! ### Sorting codewords -/

/-- Insert a word into a strictly increasing list of words, unless it is already there. -/
def insW (acc : List (List Bool)) (x : List Bool) : List (List Bool) :=
  if x ∈ acc then acc
  else acc.filter (fun y => !decide (x ≤ y)) ++ x :: acc.filter (fun y => !decide (y ≤ x))

/-- Sort a list of words, removing repetitions. -/
def sortW (L : List (List Bool)) : List (List Bool) := L.foldl insW []

theorem mem_insW {acc : List (List Bool)} {x y : List Bool} : y ∈ insW acc x ↔ y ∈ acc ∨ y = x := by
  unfold insW
  split_ifs with hx
  · constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact hx
  · simp only [List.mem_append, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_le, List.mem_cons]
    constructor
    · rintro (⟨h, -⟩ | rfl | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr rfl
      · exact Or.inl h
    · rintro (h | rfl)
      · have hne : y ≠ x := fun e => hx (e ▸ h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
      · exact Or.inr (Or.inl rfl)

theorem insW_pairwise {acc : List (List Bool)} (h : acc.Pairwise (· < ·)) (x : List Bool) :
    (insW acc x).Pairwise (· < ·) := by
  unfold insW
  split_ifs with hx
  · exact h
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨h.filter _, ⟨fun b hb => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
    · simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, not_le] at hb
      exact hb.2
    · simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, not_le] at ha
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha.2
      · simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not, not_le] at hb
        exact ha.2.trans hb.2

theorem foldl_insW_spec : ∀ (L acc : List (List Bool)), acc.Pairwise (· < ·) →
    (L.foldl insW acc).Pairwise (· < ·) ∧ ∀ y, y ∈ L.foldl insW acc ↔ y ∈ acc ∨ y ∈ L
  | [], acc, h => ⟨h, fun y => by simp⟩
  | x :: L, acc, h => by
    obtain ⟨h1, h2⟩ := foldl_insW_spec L (insW acc x) (insW_pairwise h x)
    refine ⟨h1, fun y => ?_⟩
    rw [List.foldl_cons, h2, mem_insW, List.mem_cons]
    tauto

theorem sortW_eq (L : List (List Bool)) : sortW L = L.toFinset.sort (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := foldl_insW_spec L [] List.Pairwise.nil
  apply List.SortedLT.eq_of_mem_iff (List.Pairwise.sortedLT h1) (Finset.sortedLT_sort _)
  intro a
  rw [h2, Finset.mem_sort, List.mem_toFinset]
  simp

theorem atomWords_toFinset (L : List Atom) :
    Spec.atomWords L.toFinset = sortW (L.map Spec.encAtom) := by
  rw [sortW_eq, Spec.atomWords]
  congr 1
  ext w
  simp [Finset.mem_map, List.mem_toFinset]

theorem pt_lexLe {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → List Bool}
    (ha : ComputableInPolyTime a encIn encBits) (hb : ComputableInPolyTime b encIn encBits) :
    ComputableInPolyTime (fun z => decide (a z ≤ b z)) encIn encBool := by
  have h := ComputableInPolyTime.comp ComputableInPolyTime.bits_lex_le
    (ComputableInPolyTime.prod ha hb)
  exact h

attribute [fun_prop] pt_lexLe

theorem pt_insW : ComputableInPolyTime (fun p : List (List Bool) × List Bool => insW p.1 p.2)
    (encPair (encList encBits) encBits) (encList encBits) := by
  unfold insW
  fun_prop

theorem sum_filter_two {α : Type} (f : α → ℕ) (p q : α → Bool)
    (h : ∀ y, ¬ (p y = true ∧ q y = true)) : ∀ l : List α,
    ((l.filter p).map f).sum + ((l.filter q).map f).sum ≤ (l.map f).sum
  | [] => by simp
  | y :: l => by
    have ih := sum_filter_two f p q h l
    cases hp : p y <;> cases hq : q y
    · simp [List.filter_cons, hp, hq]; omega
    · simp [List.filter_cons, hp, hq]; omega
    · simp [List.filter_cons, hp, hq]; omega
    · exact absurd ⟨hp, hq⟩ (h y)

theorem length_insW_le (acc : List (List Bool)) (x : List Bool) :
    (encList encBits (insW acc x)).length ≤ (encList encBits acc).length + (2 * x.length + 1) := by
  unfold insW
  split_ifs with hx
  · omega
  · have := sum_filter_two (fun w : List Bool => 2 * (encBits w).length + 1)
      (fun y => !decide (x ≤ y)) (fun y => !decide (y ≤ x)) (by
        intro y ⟨h1, h2⟩
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le] at h1 h2
        exact lt_asymm h1 h2) acc
    rw [Spec.length_encList, Spec.length_encList, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    simp only [encBits, Function.Embedding.refl_apply] at this ⊢
    omega

theorem pt_sortW : ComputableInPolyTime sortW (encList encBits) (encList encBits) := by
  have hstep : ComputableInPolyTime
      (fun p : (List (List Bool) × List (List Bool)) × List Bool => insW p.1.2 p.2)
      (encPair (encPair (encList encBits) (encList encBits)) encBits) (encList encBits) := by
    have hg : ComputableInPolyTime
        (fun p : (List (List Bool) × List (List Bool)) × List Bool => (p.1.2, p.2))
        (encPair (encPair (encList encBits) (encList encBits)) encBits)
        (encPair (encList encBits) encBits) := by fun_prop
    have := ComputableInPolyTime.comp pt_insW hg
    exact this
  have h := ComputableInPolyTime.foldlWithInput_of_bounded_growth (encIn := encList encBits)
    (encA := encBits) (encL := encList encBits) (encB := encList encBits)
    (list := fun L => L) (init := fun _ => []) (step := fun _ acc x => insW acc x)
    (ComputableInPolyTime.const _)
    ⟨ComputableInPolyTime.id', hstep, inferInstance, inferInstance⟩
    (growth := fun L => 2 * (encList encBits L).length + 1)
    ⟨PolyBounded.of_forall_le 3 1 fun L => by simp only [pow_one]; omega, fun L acc x hx => by
      have h1 := length_insW_le acc x
      have h2 : x.length ≤ (encList encBits L).length := by
        have := length_le_encList encBits hx
        simpa [encBits] using this
      omega⟩
  exact h

/-! ### The reduction -/

theorem vv_eq (v : ℕ) : vv v = renT 1 (Term.var v) := rfl

theorem pt_var : ComputableInPolyTime Term.var encNat ET := by
  have h := ComputableInPolyTime.bitsAppend (encIn := encNat) (left := fun _ => [false])
    (right := fun v => encNat v) (ComputableInPolyTime.const _)
    (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits) fun _ => rfl)
  exact h.of_enc_eq fun v => rfl

@[fun_prop] theorem pt_var' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => Term.var (f x)) encIn ET := by
  have h := ComputableInPolyTime.comp pt_var hf
  exact h

@[fun_prop] theorem pt_encAtom {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Atom}
    (hf : ComputableInPolyTime f encIn EA) :
    ComputableInPolyTime (fun x => Spec.encAtom (f x)) encIn encBits := by
  have h := ComputableInPolyTime.comp
    (ComputableInPolyTime.of_eq (encIn := EA) (encOut := encBits) (f := fun a => Spec.encAtom a)
      fun _ => rfl) hf
  exact h

theorem pt_posList : ComputableInPolyTime posList encGraph (encList EA) := by
  unfold posList goodEdges
  simp only [vv_eq]
  fun_prop

theorem enc_redQ (G : Graph) : Spec.enc (redQ G) =
    encPair (encList encBits) (encList encBits)
      (sortW ((posList G).map Spec.encAtom), [Spec.encAtom nAtom]) := by
  show encPair Spec.encAtoms Spec.encAtoms ((posList G).toFinset, {nAtom}) = _
  simp only [encPair_apply]
  congr 1
  · show frame (encList encBits (Spec.atomWords _)) = _
    rw [atomWords_toFinset]
  · show encList encBits (Spec.atomWords {nAtom}) = _
    simp [Spec.atomWords, Finset.map_singleton, Finset.sort_singleton]

theorem pt_redQ : ComputableInPolyTime redQ encGraph Spec.enc := by
  have h : ComputableInPolyTime
      (fun G => (sortW ((posList G).map Spec.encAtom), [Spec.encAtom nAtom]))
      encGraph (encPair (encList encBits) (encList encBits)) := by
    have h1 := ComputableInPolyTime.comp pt_sortW
      (ComputableInPolyTime.mapWithInput (f := fun _ a => Spec.encAtom a) pt_posList
        (pt_encAtom (ComputableInPolyTime.snd _ _)))
    exact ComputableInPolyTime.prod h1 (ComputableInPolyTime.const _)
  exact h.of_enc_eq fun G => enc_redQ G

/-- **NP-hardness** for the bound `k = 1`. -/
theorem isYes_one_npHard : NPHard Spec.enc {i | IsYes 1 i} :=
  ThreeColoring_npHard.trans ⟨redQ, pt_redQ, fun G => (redQ_isYes_iff G).symm⟩

end Problem
