import Proof.Recover
import Proof.Framework

/-!
# Polynomial-time builders: common parts
-/

open Turing.MultiTapeTM Finset Cslib.Complexity

namespace Problem

/-- The edges of a table, as a list. -/
def edgeList (A : List (List Bool)) : List (ℕ × ℕ) :=
  (List.range A.length).flatMap fun i =>
    ((List.range A.length).filter fun j => entry A i j).map fun j => (i, j)

theorem mem_edgeList {A : List (List Bool)} {e : ℕ × ℕ} : e ∈ edgeList A ↔ e ∈ edges A := by
  rw [mem_edges]
  unfold edgeList
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, he⟩, rfl⟩
    exact ⟨hi, hj, he⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e.1, h1, e.2, ⟨h2, h3⟩, rfl⟩

theorem edgeList_toFinset (A : List (List Bool)) : (edgeList A).toFinset = edges A := by
  ext e; rw [List.mem_toFinset, mem_edgeList]

theorem edgeList_nodup (A : List (List Bool)) : (edgeList A).Nodup := by
  unfold edgeList
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    apply List.Nodup.map (fun a b h => (Prod.mk.inj h).2)
    exact (List.nodup_range).filter _
  · apply List.nodup_range.pairwise_of_forall_ne
    intro i _ j _ hij
    rw [Function.onFun, List.disjoint_left]
    intro e he he'
    simp only [List.mem_map] at he he'
    obtain ⟨_, _, rfl⟩ := he
    obtain ⟨_, _, h⟩ := he'
    exact hij (Prod.mk.inj h).1.symm

theorem length_edgeList (A : List (List Bool)) : (edgeList A).length = (edges A).card := by
  rw [← edgeList_toFinset, List.toFinset_card_of_nodup (edgeList_nodup A)]

theorem entry_poly : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => entry p.1 p.2.1 p.2.2)
    (encPair encBoolTable (encPair encUnary encUnary)) encBool := by
  unfold entry
  have h1 : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => p.1.getD p.2.1 [])
      (encPair encBoolTable (encPair encUnary encUnary)) (encList encBool) :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) []
  exact ComputableInPolyTime.listGetDWithInput h1
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)) false

theorem edgeList_poly : ComputableInPolyTime edgeList encBoolTable (encList (encPair encUnary encUnary)) := by
  unfold edgeList
  have := entry_poly
  polytime


theorem term_eval_poly (x y : ℕ) (t : Term) :
    ComputableInPolyTime (fun uv : ℤ × ℤ => Term.eval (asg x y uv.1 uv.2) t)
      (encPair encIntBin encIntBin) encIntBin := by
  cases t with
  | const c => simp only [Term.eval]; polytime
  | var z =>
    simp only [Term.eval, asg]
    by_cases hx : z = x
    · simp only [hx, ite_true]; polytime
    · by_cases hy : z = y
      · simp only [hx, hy, ite_true, ite_false]; polytime
      · simp only [hx, hy, ite_false]; polytime

theorem toFact_poly (x y : ℕ) (a : Atom) :
    ComputableInPolyTime (fun uv : ℤ × ℤ => toFact x y (a, uv))
      (encPair encIntBin encIntBin) Spec.encFact := by
  unfold toFact Atom.ground
  have h := ComputableInPolyTime.mapConst (encIn := encPair encIntBin encIntBin) (encB := encIntBin)
    a.args (f := fun uv t => Term.eval (asg x y uv.1 uv.2) t) (fun t _ => term_eval_poly x y t)
  exact (ComputableInPolyTime.const a.rel).prod h

theorem keyOf_poly (x y : ℕ) (a : Atom) :
    ComputableInPolyTime (fun uv : ℤ × ℤ => keyOf x y a uv.1 uv.2)
      (encPair encIntBin encIntBin) (encPair encIntBin encIntBin) := by
  unfold keyOf
  by_cases hx : x ∈ a.vars <;> by_cases hy : y ∈ a.vars <;> simp only [hx, hy, ite_true, ite_false] <;>
    polytime

theorem toFact_key_poly (x y : ℕ) (a : Atom) :
    ComputableInPolyTime (fun uv : ℤ × ℤ => toFact x y (a, keyOf x y a uv.1 uv.2))
      (encPair encIntBin encIntBin) Spec.encFact :=
  (toFact_poly x y a).comp (keyOf_poly x y a)

/-- The facts of the non-chosen atoms, as a list. -/
noncomputable def fullPartL (x y : ℕ) (Q : CQ) (Ch : Finset Atom) (M : List (ℤ × ℤ)) : List Fact :=
  (Q.body.toList.filter (· ∉ Ch)).flatMap fun a => M.map fun pr => toFact x y (a, keyOf x y a pr.1 pr.2)

theorem fullPartL_toFinset (x y : ℕ) (Q : CQ) (Ch : Finset Atom) (M : List (ℤ × ℤ)) :
    (fullPartL x y Q Ch M).toFinset = DBof x y (fullPart x y Q Ch M.toFinset) := by
  ext f
  unfold fullPartL DBof fullPart
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filter, Finset.mem_toList,
    List.mem_map, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨ha, hCh⟩, pr, hpr, rfl⟩
    exact ⟨_, ⟨a, ⟨ha, hCh⟩, pr, hpr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ⟨ha, hCh⟩, pr, hpr, rfl⟩, rfl⟩
    exact ⟨a, ⟨ha, hCh⟩, pr, hpr, rfl⟩

theorem fullPartL_poly {γ : Type} {encIn : γ ↪ List Bool} (x y : ℕ) (Q : CQ) (Ch : Finset Atom)
    {M : γ → List (ℤ × ℤ)} (hM : ComputableInPolyTime M encIn (encList (encPair encIntBin encIntBin))) :
    ComputableInPolyTime (fun g => fullPartL x y Q Ch (M g)) encIn (encList Spec.encFact) := by
  unfold fullPartL
  apply ComputableInPolyTime.flatMapConst
  intro a _
  exact ComputableInPolyTime.mapWithInput hM ((toFact_key_poly x y a).comp (ComputableInPolyTime.snd _ _))

end Problem
