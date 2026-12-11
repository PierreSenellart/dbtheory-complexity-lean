import Proof.Rename
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Finite representations of assignments

An assignment is represented by the list `hl` of its values on the variable occurrences `vs`
of a query (`look vs hl`). The answer of `q'` witnessing `Pgood` is represented by a list of
indices into `vs` (`gOf`), checked by `chk`.
-/

namespace Proof

open Problem

/-- The assignment represented by the list of values `hl` on the list of variables `vs`. -/
def look (vs hl : List ℕ) (v : ℕ) : ℕ := hl.getD (vs.idxOf v) 0

theorem look_map (vs : List ℕ) (f : ℕ → ℕ) {v : ℕ} (hv : v ∈ vs) :
    look vs (vs.map f) v = f v := by
  have hlt := List.idxOf_lt_length_iff.2 hv
  rw [look, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
    List.getElem_idxOf hlt]

/-- The image test for every assignment follows from the test for the assignments with small
values given by lists. -/
theorem forall_pgood_of_small {q q' : CQ} {k : ℕ}
    (H : ∀ hl : List ℕ, hl.length = (vars q).length → (∀ v ∈ hl, v < (vars q).length) →
      Pgood q q' k (look (vars q) hl)) :
    ∀ h, Pgood q q' k h := by
  intro h
  obtain ⟨σ, hσ, hsmall⟩ := exists_small (vars q) h
  rw [← pgood_rename hσ]
  have := H ((vars q).map (σ ∘ h)) (by simp) (by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact hsmall u hu)
  exact (pgood_congr fun v hv => look_map _ _ hv).1 this

/-- The assignment of the variables of `q'` described by indices `jl` into `vs`: the variable
at position `i` of `vs'` gets the value of `h` on `vs[jl[i]]`. -/
def gOf (vs vs' : List ℕ) (h : ℕ → ℕ) (jl : List ℕ) (v : ℕ) : ℕ :=
  h (vs.getD (jl.getD (vs'.idxOf v) 0) 0)

/-- The check of the witness `jl` that `h(head q)` is an answer of `q'` on `h(q)`. -/
def chk (q q' : CQ) (h : ℕ → ℕ) (jl : List ℕ) : Bool :=
  q'.body.all (fun α => decide ((α.rel, α.args.map (gOf (vars q) (vars q') h jl)) ∈ factsOf q h))
    && decide (q'.head.map (gOf (vars q) (vars q') h jl) = q.head.map h)

theorem chk_sound {q q' : CQ} {h : ℕ → ℕ} {jl : List ℕ} (hc : chk q q' h jl = true) :
    q.head.map h ∈ q'.eval (img q h) := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  refine ⟨gOf (vars q) (vars q') h jl, fun α hα => ?_, hc.2⟩
  exact List.mem_toFinset.2 (hc.1 α hα)

theorem mem_vars_iff {q : CQ} {v : ℕ} :
    v ∈ vars q ↔ v ∈ q.head ∨ ∃ α ∈ q.body, v ∈ α.args := by
  simp [vars, List.mem_flatMap]

theorem chk_complete {q q' : CQ} {h : ℕ → ℕ} (hm : q.head.map h ∈ q'.eval (img q h)) :
    ∃ jl, chk q q' h jl = true ∧ jl.length = (vars q').length ∧
      ∀ j ∈ jl, j ≤ (vars q).length := by
  obtain ⟨g, hg, hhead⟩ := hm
  have hval : ∀ v ∈ vars q', g v ∈ (vars q).map h := by
    intro v hv
    rcases mem_vars_iff.1 hv with hv | ⟨α, hα, hv⟩
    · have : g v ∈ q.head.map h := hhead ▸ List.mem_map_of_mem hv
      obtain ⟨u, hu, hu'⟩ := List.mem_map.1 this
      exact List.mem_map.2 ⟨u, mem_vars_of_head hu, hu'⟩
    · obtain ⟨β, hβ, hβe⟩ := mem_img.1 (hg α hα)
      simp only [Prod.mk.injEq] at hβe
      have : g v ∈ β.args.map h := hβe.2 ▸ List.mem_map_of_mem hv
      obtain ⟨u, hu, hu'⟩ := List.mem_map.1 this
      exact List.mem_map.2 ⟨u, mem_vars_of_atom hβ hu, hu'⟩
  let jl := (vars q').map fun v => ((vars q).map h).idxOf (g v)
  have hg' : ∀ v ∈ vars q', gOf (vars q) (vars q') h jl v = g v := by
    intro v hv
    have h1 : jl.getD ((vars q').idxOf v) 0 = ((vars q).map h).idxOf (g v) := by
      have := look_map (vars q') (fun v => ((vars q).map h).idxOf (g v)) hv
      exact this
    have hlt := List.idxOf_lt_length_iff.2 (hval v hv)
    rw [gOf, h1, List.getD_eq_getElem _ _ (by simpa using hlt)]
    have := List.getElem_idxOf hlt
    rw [List.getElem_map] at this
    exact this
  refine ⟨jl, ?_, by simp [jl], ?_⟩
  · simp only [chk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro α hα
      rw [List.map_congr_left fun v hv => hg' v (mem_vars_of_atom hα hv)]
      exact List.mem_toFinset.1 (hg α hα)
    · rw [List.map_congr_left fun v hv => hg' v (mem_vars_of_head hv)]
      exact hhead
  · intro j hj
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hj
    simpa using List.idxOf_le_length (a := g v) (l := (vars q).map h)

/-- The number of facts of `h(q)`, computed by erasing duplicates. -/
def cardF (q : CQ) (h : ℕ → ℕ) : ℕ :=
  ((factsOf q h).eraseDupsBy fun a b => decide (a = b)).length

theorem cardF_eq (q : CQ) (h : ℕ → ℕ) : cardF q h = (img q h).card := by
  have he : img q h = ((factsOf q h).eraseDupsBy fun a b => decide (a = b)).toFinset := by
    ext f
    simp [img, List.mem_eraseDupsBy_eq]
  rw [he, List.toFinset_card_of_nodup (List.nodup_eraseDupsBy_eq _), cardF]

end Proof
