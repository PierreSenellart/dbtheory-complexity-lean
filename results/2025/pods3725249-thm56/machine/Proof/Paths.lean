import Proof.WalkFacts

/-!
# Labelled paths

`pathFacts ls vtx` is the path through the vertices `vtx 0, vtx 1, …, vtx |ls|` whose `i`-th fact
is labelled `ls[i]`. When `vtx` is injective on `0, …, |ls|`, it is a simple walk.
-/

namespace Proof

open Problem

/-- The path with labels `ls` through the vertices `vtx 0, …, vtx |ls|`. -/
def pathFacts (ls : List ℕ) (vtx : ℕ → ℕ) : List Fact :=
  (List.range ls.length).map fun i => (ls.getD i 0, vtx i, vtx (i + 1))

lemma mem_pathFacts {ls : List ℕ} {vtx : ℕ → ℕ} {g : Fact} :
    g ∈ pathFacts ls vtx ↔ ∃ i < ls.length, g = (ls.getD i 0, vtx i, vtx (i + 1)) := by
  simp only [pathFacts, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma length_pathFacts (ls : List ℕ) (vtx : ℕ → ℕ) : (pathFacts ls vtx).length = ls.length := by
  simp [pathFacts]

lemma rel_pathFacts (ls : List ℕ) (vtx : ℕ → ℕ) : (pathFacts ls vtx).map Fact.rel = ls := by
  apply List.ext_getElem (by simp [pathFacts])
  intro i h1 h2
  simp [pathFacts, Fact.rel, List.getD_eq_getElem?_getD, h2]

lemma isWalk_range (g : ℕ → Fact) (vtx : ℕ → ℕ) (hs : ∀ i, (g i).src = vtx i)
    (ht : ∀ i, (g i).tgt = vtx (i + 1)) : ∀ m, IsWalk (vtx 0) ((List.range m).map g) (vtx m)
  | 0 => by simp [IsWalk]
  | m + 1 => by
    rw [List.range_succ, List.map_append, isWalk_append]
    exact ⟨vtx m, isWalk_range g vtx hs ht m, by simp [IsWalk, hs, ht]⟩

theorem sw_pathFacts {ls : List ℕ} {vtx : ℕ → ℕ} (hls : ls ≠ [])
    (hinj : ∀ i j, i ≤ ls.length → j ≤ ls.length → vtx i = vtx j → i = j) :
    SW (vtx 0) (pathFacts ls vtx) (vtx ls.length) := by
  refine ⟨isWalk_range _ vtx (fun _ => rfl) (fun _ => rfl) _, by simpa [pathFacts] using hls,
    ?_, ?_⟩
  · simp only [pathFacts, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    simp only [List.mem_range] at hi hj
    exact hinj i j (by omega) (by omega) h
  · simp only [pathFacts, List.map_map]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    simp only [List.mem_range] at hi hj
    have := hinj (i + 1) (j + 1) (by omega) (by omega) h
    omega

/-- Labels of a walk. -/
def lab (fs : List Fact) : List ℕ := fs.map Fact.rel

lemma lab_flatten (ws : List (List Fact)) : lab ws.flatten = (ws.map lab).flatten := by
  simp [lab, List.map_flatten]; rfl

end Proof
