import Proof.Sort
import Proof.Classifier
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic

/-!
# Membership in NP

The certificate is the counterfactual explanation `ȳ` itself. The verifier checks well-formedness,
the distance bound, and that `x̄` and `ȳ` are classified differently, deciding the classifier
through the counting criterion `Proof.classifiesPositive_iff`.
-/

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof

/-- Hamming distance, as a count. -/
def ham (u v : List Bool) : ℕ := (List.zip u v).countP fun p => p.1 != p.2

theorem ham_eq (u v : List Bool) : ham u v = Problem.hamming u v := by
  unfold ham Problem.hamming
  rw [List.countP_eq_length_filter]
  congr 2

theorem ham_polyTime :
    ComputableInPolyTime (fun q : List Bool × List Bool => ham q.1 q.2)
      (encPair encBits encBits) encUnary := by
  have hzip : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.zip p.2)
      (encPair encBits encBits) (encList (encPair encBool encBool)) :=
    (ComputableInPolyTime.zip encBool encBool).comp
      ((ComputableInPolyTime.bitsToList.comp (.fst _ _)).prod
        (ComputableInPolyTime.bitsToList.comp (.snd _ _)))
  exact ComputableInPolyTime.countPWithInput (test := fun _ (q : Bool × Bool) => q.1 != q.2) hzip
    ((ComputableInPolyTime.of_finite fun q : Bool × Bool => q.1 != q.2).comp (.snd _ _))

@[fun_prop]
theorem ham_polyTime' {α : Type} {enc : α ↪ List Bool} {f g : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (hg : ComputableInPolyTime g enc encBits) :
    ComputableInPolyTime (fun a => ham (f a) (g a)) enc encUnary :=
  ham_polyTime.comp (hf.prod hg)

/-- Executable version of the counting criterion. -/
def clsB (p : ℕ) (P Q : List (List Bool)) (z : List Bool) : Bool :=
  (List.range (z.length + 1)).any fun r =>
    decide (p + 1 ≤ P.countP (fun v => decide (ham z v ≤ r))) &&
    decide ((Q.filter (fun v => !(decide (v ∈ P)))).countP (fun v => decide (ham z v < r)) ≤ p)

/-- Executable well-formedness test. -/
def wfB (k : ℕ) (I : Problem.Instance) : Bool :=
  decide (0 < I.x.length) &&
  ((Spec.sortedVectors I.Splus ++ Spec.sortedVectors I.Sminus).all
    fun v => decide (v.length = I.x.length)) &&
  decide (k ≤ (Spec.sortedVectors I.Splus).length +
    ((Spec.sortedVectors I.Sminus).filter
      (fun v => !(decide (v ∈ Spec.sortedVectors I.Splus)))).length) &&
  decide (0 < I.ellDen) && decide (0 < I.ellNum)

/-- The check of a candidate counterfactual explanation. -/
def check (k : ℕ) (a : Problem.Instance × List Bool) : Bool :=
  wfB k a.1 && decide (a.2.length = a.1.x.length) &&
  decide (ham a.1.x a.2 * a.1.ellDen ≤ a.1.ellNum) &&
  (clsB (k / 2) (Spec.sortedVectors a.1.Splus) (Spec.sortedVectors a.1.Sminus) a.1.x !=
   clsB (k / 2) (Spec.sortedVectors a.1.Splus) (Spec.sortedVectors a.1.Sminus) a.2)

theorem check_polyTime (k : ℕ) :
    ComputableInPolyTime (check k) (encPair Spec.enc encBits) encBool := by
  unfold check wfB clsB
  fun_prop

/-! ### Correctness of the check -/

theorem countP_sortedVectors (s : Finset (List Bool)) (f : List Bool → Bool) :
    (Spec.sortedVectors s).countP f = (s.filter fun v => f v = true).card := by
  rw [List.countP_eq_length_filter, Spec.sortedVectors,
    ← List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _)]
  congr 1
  ext v
  simp

theorem length_sortedVectors (s : Finset (List Bool)) : (Spec.sortedVectors s).length = s.card :=
  Finset.length_sort _

theorem mem_sortedVectors {s : Finset (List Bool)} {v : List Bool} :
    v ∈ Spec.sortedVectors s ↔ v ∈ s :=
  Finset.mem_sort _

theorem countP_filter_sortedVectors (Sp Sm : Finset (List Bool)) (f : List Bool → Bool) :
    ((Spec.sortedVectors Sm).filter (fun v => !(decide (v ∈ Spec.sortedVectors Sp)))).countP f =
      ((Sm \ Sp).filter fun v => f v = true).card := by
  rw [List.countP_filter, countP_sortedVectors]
  congr 1
  ext v
  simp [mem_sortedVectors]
  tauto

theorem clsB_iff (p : ℕ) (Sp Sm : Finset (List Bool)) (z : List Bool) :
    clsB p (Spec.sortedVectors Sp) (Spec.sortedVectors Sm) z = true ↔
      ∃ r, p + 1 ≤ (Sp.filter fun v => Problem.hamming z v ≤ r).card ∧
        ((Sm \ Sp).filter fun v => Problem.hamming z v < r).card ≤ p := by
  simp only [clsB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    countP_sortedVectors, countP_filter_sortedVectors, ham_eq]
  constructor
  · rintro ⟨r, -, h⟩; exact ⟨r, h⟩
  · rintro ⟨r, h1, h2⟩
    by_cases hr : r ≤ z.length
    · exact ⟨r, by omega, h1, h2⟩
    · refine ⟨z.length, by omega, ?_, ?_⟩
      · refine h1.trans (Finset.card_le_card fun v hv => ?_)
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hamming_le_length z v⟩
      · refine le_trans (Finset.card_le_card fun v hv => ?_) h2
        rw [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, by omega⟩

theorem wfB_iff (k : ℕ) (I : Problem.Instance) : wfB k I = true ↔ Problem.WellFormed k I := by
  have hcard : (Spec.sortedVectors I.Splus).length +
      ((Spec.sortedVectors I.Sminus).filter
        (fun v => !(decide (v ∈ Spec.sortedVectors I.Splus)))).length =
      (I.Splus ∪ I.Sminus).card := by
    have h2 : ((Spec.sortedVectors I.Sminus).filter
        (fun v => !(decide (v ∈ Spec.sortedVectors I.Splus)))).length =
        (I.Sminus \ I.Splus).card := by
      rw [← List.countP_eq_length_filter, countP_sortedVectors]
      congr 1
      ext v
      simp [mem_sortedVectors]
    rw [h2, length_sortedVectors, Finset.union_comm, ← Finset.card_sdiff_add_card]
    omega
  simp only [wfB]
  rw [hcard]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_append,
    mem_sortedVectors, Problem.WellFormed, Finset.mem_union]
  tauto

theorem odd_eq (k : ℕ) (hk : Odd k) : k = 2 * (k / 2) + 1 := by
  obtain ⟨m, rfl⟩ := hk; omega

theorem check_iff (q : Problem.Param) (I : Problem.Instance) (y : List Bool) :
    check q.1 (I, y) = true ↔ Problem.WellFormed q.1 I ∧ y.length = I.x.length ∧
      ¬ (Problem.classifiesPositive q.1 I.Splus I.Sminus I.x ↔
        Problem.classifiesPositive q.1 I.Splus I.Sminus y) ∧
      Problem.hamming I.x y * I.ellDen ≤ I.ellNum := by
  obtain ⟨k, hk⟩ := q
  obtain ⟨p, rfl⟩ := hk
  have hp : (2 * p + 1) / 2 = p := by omega
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, wfB_iff, ham_eq, bne_iff_ne, ne_eq, hp]
  constructor
  · rintro ⟨⟨⟨hwf, hlen⟩, hd⟩, hcls⟩
    refine ⟨hwf, hlen, ?_, hd⟩
    have hc := hwf.2.2.1
    rw [classifiesPositive_iff _ _ _ _ hc, classifiesPositive_iff _ _ _ _ hc,
      ← clsB_iff, ← clsB_iff]
    intro h
    exact hcls (Bool.eq_iff_iff.2 h)
  · rintro ⟨hwf, hlen, hcls, hd⟩
    refine ⟨⟨⟨hwf, hlen⟩, hd⟩, ?_⟩
    have hc := hwf.2.2.1
    rw [classifiesPositive_iff _ _ _ _ hc, classifiesPositive_iff _ _ _ _ hc,
      ← clsB_iff, ← clsB_iff] at hcls
    intro h
    exact hcls (Bool.eq_iff_iff.1 h)

theorem x_length_le_enc (I : Problem.Instance) : I.x.length ≤ (Spec.enc I).length := by
  rw [Spec.length_enc]; omega

theorem mem_NP (q : Problem.Param) : {i | Problem.IsYes q i} ∈ NP Spec.enc := by
  refine mem_NP_of_check (p := Polynomial.X) Decoder.bits (check_polyTime q.1) ?_ ?_
  · intro I y h
    obtain ⟨hwf, hlen, hcls, hd⟩ := (check_iff q I y).1 h
    exact ⟨hwf, y, hlen, hcls, hd⟩
  · rintro I ⟨hwf, y, hlen, hcls, hd⟩
    refine ⟨y, (check_iff q I y).2 ⟨hwf, hlen, hcls, hd⟩, ?_⟩
    simp only [encBits_apply, Polynomial.eval_X, hlen]
    exact x_length_le_enc I

end Proof
