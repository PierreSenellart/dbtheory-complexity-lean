import Proof.NPCheckPoly
import Proof.Tuples

/-! # Common lemmas for the correctness of the NP verifier -/

open Problem

namespace Proof

variable (Q : Query)

/-- The sorted encoded facts of a database. -/
def sortedWords (D : Database) : List (List Bool) := (D.map Spec.encFact).sort (· ≤ ·)

/-- The raw view of an instance. -/
def rawView (I : Instance) : Raw := (sortedWords I.D, sortedWords I.Dr, I.θ, I.τ)

theorem encRaw_rawView (I : Instance) : encRaw (rawView I) = Spec.enc I := rfl

theorem mem_sortedWords {D : Database} {wd : List Bool} :
    wd ∈ sortedWords D ↔ ∃ f ∈ D, Spec.encFact f = wd := by
  simp [sortedWords]

theorem encFact_mem_sortedWords {D : Database} {f : Fact} :
    Spec.encFact f ∈ sortedWords D ↔ f ∈ D := by
  rw [mem_sortedWords]
  exact ⟨fun ⟨f', hf', h⟩ => Spec.encFact.injective h ▸ hf', fun h => ⟨f, h, rfl⟩⟩

theorem length_sortedWords (D : Database) : (sortedWords D).length = D.card := by
  simp [sortedWords]

theorem toFinset_map_pair (X : List ℕ) (g : ℕ → ℕ) :
    (X.map (fun v => (v, g v))).toFinset = graphOf X.toFinset g := by
  ext p; simp [graphOf]

theorem toFinset_Xs (j : Q.Atom) : (Xs Q j).toFinset = Q.atomVars j := by
  simp [Xs]

theorem mem_Xs {j : Q.Atom} {v : ℕ} : v ∈ Xs Q j ↔ v ∈ Q.atomVars j := by
  simp [Xs]

theorem mem_VL {v : ℕ} : v ∈ VL Q ↔ v ∈ Q.vars := by
  simp [VL]

theorem nodup_VL : (VL Q).Nodup := Finset.sort_nodup _ _

theorem factWord_map (i : ℕ) (X : List ℕ) (g : ℕ → ℕ) :
    factWord i (X.map (fun v => (v, g v))) = Spec.encFact (i, graphOf X.toFinset g) := by
  rw [← encFact_toFinset, toFinset_map_pair]

theorem mem_atomPairs {jX : ℕ × List ℕ} :
    jX ∈ atomPairs Q ↔ ∃ j : Q.Atom, jX = (j.val, Xs Q j) := by
  simp [atomPairs, eq_comm]

theorem getD_map_idxOf {X : List ℕ} {v : ℕ} (hv : v ∈ X) (g : ℕ → ℕ) :
    (X.map g).getD (X.idxOf v) 0 = g v := by
  have hlt : X.idxOf v < X.length := List.idxOf_lt_length_iff.2 hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp [List.getElem_idxOf hlt]

/-- The values of the assignment listed in `w` (along `VL Q`). -/
def gw (w : List ℕ) (v : ℕ) : ℕ := w.getD ((VL Q).idxOf v) 0

/-- The assignment listed in `w`. -/
def asg (w : List ℕ) : Finset (ℕ × ℕ) := graphOf Q.vars (gw Q w)

theorem needed_eq (w : List ℕ) :
    needed Q w = (List.finRange Q.atoms.length).map
      (fun j => Spec.encFact (j.val, graphOf (Q.atomVars j) (gw Q w))) := by
  simp only [needed, atomPairs, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply]
  rw [show (fun v => (v, w.getD ((VL Q).idxOf v) 0)) = fun v => (v, gw Q w v) from rfl,
    factWord_map, toFinset_Xs]

theorem encFact_restrict_mem_needed (w : List ℕ) (j : Q.Atom) :
    Spec.encFact (j.val, restrict (asg Q w) (Q.atomVars j)) ∈ needed Q w := by
  rw [needed_eq, asg, restrict_graphOf _ (atomVars_subset_vars j)]
  exact List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩

theorem mem_needed {w : List ℕ} {wd : List Bool} :
    wd ∈ needed Q w ↔ ∃ j : Q.Atom, wd = Spec.encFact (j.val, restrict (asg Q w) (Q.atomVars j)) := by
  rw [needed_eq]
  simp only [List.mem_map, List.mem_finRange, true_and, asg]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, by rw [restrict_graphOf _ (atomVars_subset_vars j)]⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, by rw [restrict_graphOf _ (atomVars_subset_vars j)]⟩

theorem isSatisfyingAssignment_asg (w : List ℕ) {D : Database}
    (h : ∀ j : Q.Atom, ((j : ℕ), restrict (asg Q w) (Q.atomVars j)) ∈ D) :
    IsSatisfyingAssignment Q D (asg Q w) :=
  ⟨isTupleOver_graphOf _ _, h⟩

theorem asg_injOn {w w' : List ℕ} (hw : w.length = (VL Q).length)
    (hw' : w'.length = (VL Q).length) (h : asg Q w = asg Q w') : w = w' := by
  refine List.ext_getElem (hw.trans hw'.symm) fun i hi hi' => ?_
  have hiV : i < (VL Q).length := hw ▸ hi
  set v := (VL Q)[i]
  have hv : v ∈ Q.vars := (mem_VL Q).1 (List.getElem_mem hiV)
  have := apply_eq_of_graphOf_eq h hv
  simp only [gw] at this
  rw [(nodup_VL Q).idxOf_getElem i hiV] at this
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this

theorem isFactFor_of_wfWord {f : Fact} {vals : List ℕ}
    (h : wfWord Q (Spec.encFact f) vals = true) : IsFactFor Q f := by
  simp only [wfWord, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨jX, hjX, heq⟩ := h
  obtain ⟨j, rfl⟩ := (mem_atomPairs Q).1 hjX
  simp only [tupOf] at heq
  rw [show (fun v => (v, vals.getD ((Xs Q j).idxOf v) 0)) =
      fun v => (v, (fun v => vals.getD ((Xs Q j).idxOf v) 0) v) from rfl,
    factWord_map, toFinset_Xs] at heq
  have := Spec.encFact.injective heq
  subst this
  exact ⟨j.2, isTupleOver_graphOf _ _⟩

end Proof
