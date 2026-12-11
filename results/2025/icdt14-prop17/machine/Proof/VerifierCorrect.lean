import Proof.Verifier

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof.Ver

theorem lookup_aux {α : Type} (l : List α) (x k : ℕ) (d : α) :
    (((l.zipIdx k).filter fun q => decide (q.2 = x)).map Prod.fst).headD d =
      if k ≤ x then l.getD (x - k) d else d := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [List.zipIdx_cons, List.filter_cons]
    by_cases hk : k = x
    · subst hk; simp
    · simp only [hk, decide_false, Bool.false_eq_true, ite_false, ih]
      by_cases hkx : k < x
      · simp only [show k + 1 ≤ x by omega, show k ≤ x by omega, ite_true]
        obtain ⟨j, hj⟩ : ∃ j, x - k = j + 1 := ⟨x - k - 1, by omega⟩
        rw [hj, show x - (k + 1) = j by omega]
        simp
      · simp only [show ¬ k + 1 ≤ x by omega, show ¬ k ≤ x by omega, ite_false]

theorem lookup_eq {α : Type} (l : List α) (x : ℕ) (d : α) : lookup l x d = l.getD x d := by
  show (((l.zipIdx 0).filter fun q => decide (q.2 = x)).map Prod.fst).headD d = _
  rw [lookup_aux]; simp

theorem wfB_iff (I : Problem.Instance) : wfB I = true ↔ Problem.WellFormed I := by
  simp [wfB, Problem.WellFormed, List.all_eq_true, and_assoc]

theorem metricB_iff (I : Problem.Instance) (h : I.dist.length = I.numPoints) :
    metricB I = true ↔ Problem.IsMetric I := by
  simp only [metricB, Problem.IsMetric, Problem.δ, h, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc, decide_eq_decide]

theorem mem_zipIdx' {l : List ℕ} {a i : ℕ} : (a, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    simp only [List.getElem_zipIdx, Prod.mk.injEq, zero_add] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨by simpa using hj, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨i, by simpa using h, by simp⟩

theorem profile_iff (p : List ℕ) (q : ℕ) (f : ℕ → ℕ) :
    (p.length = q ∧ ∀ e ∈ p.zipIdx, e.1 = f e.2) ↔ p = (List.range q).map f := by
  constructor
  · rintro ⟨hl, he⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have := he (p[i], i) (mem_zipIdx'.mpr ⟨h1, rfl⟩)
    simpa using this
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rintro ⟨a, i⟩ hm
    obtain ⟨h, rfl⟩ := mem_zipIdx'.mp hm
    simp

theorem satB_iff (I : Problem.Instance) (D : Problem.Database)
    (h : I.constraint.length = I.numPoints) :
    satB I D = true ↔ Problem.Satisfies I D := by
  simp only [satB, Problem.Satisfies, Problem.profile, Problem.Γ, h, List.all_eq_true,
    List.mem_range, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, ub_eq]
  refine forall₂_congr fun v _ => ?_
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    have := (profile_iff p I.numAttrs (fun j => D.count (j, v))).mp ⟨h1, fun e he => of_decide_eq_true (h2 e he)⟩
    exact this ▸ hp
  · intro hp
    refine ⟨_, hp, ((profile_iff _ I.numAttrs (fun j => D.count (j, v))).mpr rfl).1,
      fun e he => decide_eq_true (((profile_iff _ I.numAttrs (fun j => D.count (j, v))).mpr rfl).2 e he)⟩

theorem repB_iff (I : Problem.Instance) (E : Problem.Database) :
    repB I E = true ↔ List.Forall₂
    (fun c e => e.1 = c.1 ∧ e.2 < I.numPoints ∧ Problem.δ I c.2 e.2 ≤ I.threshold) I.cells E := by
  rw [List.forall₂_iff_zip]
  simp only [repB, ltB, lookup_eq, Problem.δ, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Prod.forall, and_assoc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun a b c d hm => h2 a b c d hm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, fun a b c d hm => h2 a b c d hm⟩

theorem check_iff (I : Problem.Instance) (E : Problem.Database) :
    check (I, E) = true ↔ Problem.WellFormed I ∧ Problem.IsMetric I ∧ 0 < I.threshold ∧
      ¬ Problem.Satisfies I I.cells ∧ Problem.IsBoundedRepair I E := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hw, hm⟩, ht⟩, hs⟩, hr⟩, hs'⟩
    have hw' := (wfB_iff I).mp hw
    refine ⟨hw', (metricB_iff I hw'.1).mp hm, ht, ?_, (repB_iff I E).mp hr,
      (satB_iff I E hw'.2.2.1).mp hs'⟩
    rw [← satB_iff I _ hw'.2.2.1, hs]; simp
  · rintro ⟨hw, hm, ht, hs, hr, hs'⟩
    refine ⟨⟨⟨⟨⟨(wfB_iff I).mpr hw, (metricB_iff I hw.1).mpr hm⟩, ht⟩, ?_⟩, (repB_iff I E).mpr hr⟩,
      (satB_iff I E hw.2.2.1).mpr hs'⟩
    rw [← Bool.not_eq_true, satB_iff I _ hw.2.2.1]; exact hs

end Proof.Ver
