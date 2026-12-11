import Proof.Interp

/-!
# The positions of the interpreted structure, in order

The keys of the positions, listed family by family, block by block (blocks in
lexicographic order of their parameters), segment by segment, and within a run in the
order of its elements.
-/

namespace Red

open FirstOrder Language Structure DescriptiveComplexity
open Spec (Letter)

variable {A : Type} [LinearOrder A]

/-- The keys: family, parameters, segment, third coordinate, lexicographically. -/
abbrev K (A : Type) := Lex (ℕ × Lex (A × Lex (A × Lex (ℕ × A))))

/-- A key. -/
def mk (m : ℕ) (a b : A) (j : ℕ) (w : A) : K A := toLex (m, toLex (a, toLex (b, toLex (j, w))))

theorem mk_lt_mk (m : ℕ) (a b : A) (j : ℕ) (w : A) (m' : ℕ) (a' b' : A) (j' : ℕ) (w' : A) :
    mk m a b j w < mk m' a' b' j' w' ↔
      m < m' ∨ m = m' ∧ (a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (j < j' ∨ j = j' ∧ w < w'))) := by
  simp [mk, Prod.Lex.lt_iff]

theorem mk_inj {m : ℕ} {a b : A} {j : ℕ} {w : A} {m' : ℕ} {a' b' : A} {j' : ℕ} {w' : A}
    (h : mk m a b j w = mk m' a' b' j' w') : m = m' ∧ a = a' ∧ b = b' ∧ j = j' ∧ w = w' := by
  simp only [mk, toLex_inj, Prod.mk.injEq] at h
  exact h

/-- The letter of a key. -/
def letterK (k : K A) : Letter :=
  segLetter ((tmpl (ofLex k).1).getD (ofLex (ofLex (ofLex k).2).2).2.1 (.lit .one))

theorem letterK_mk (m : ℕ) (a b : A) (j : ℕ) (w : A) :
    letterK (mk m a b j w) = segLetter ((tmpl m).getD j (.lit .one)) := rfl

variable (V : List A)

/-- The keys of the positions of a segment. -/
def segK (m : ℕ) (ab : A × A) (j : ℕ) (sg : Seg) : List (K A) :=
  match sg with
  | .lit _ => [mk m ab.1 ab.2 j ab.1]
  | .run c => (V.filter (fun w => decide (w < if c then ab.2 else ab.1))).map
      (fun w => mk m ab.1 ab.2 j w)

/-- The letters of a segment. -/
def segL (ab : A × A) (sg : Seg) : List Letter :=
  match sg with
  | .lit ℓ => [ℓ]
  | .run c => (V.filter (fun w => decide (w < if c then ab.2 else ab.1))).map (fun _ => .one)

/-- The keys of a block. -/
def blockK (m : ℕ) (ab : A × A) : List (K A) :=
  (List.range (tmpl m).length).flatMap (fun j => segK V m ab j ((tmpl m).getD j (.lit .one)))

/-- The keys of a family. -/
def famK (ps : ℕ → List (A × A)) (m : ℕ) : List (K A) := (ps m).flatMap (blockK V m)

/-- All the keys. -/
def allK (ps : ℕ → List (A × A)) : List (K A) := (List.range 6).flatMap (famK V ps)

/-- The word. -/
def wordL (ps : ℕ → List (A × A)) : List Letter :=
  (List.range 6).flatMap (fun m => (ps m).flatMap (fun ab => (tmpl m).flatMap (segL V ab)))

section Mem

variable (hV : ∀ a, a ∈ V)
include hV

theorem mem_segK (m : ℕ) (ab : A × A) (j : ℕ) (sg : Seg) (k : K A) :
    k ∈ segK V m ab j sg ↔ ∃ w, SegP sg ab.1 ab.2 w ∧ k = mk m ab.1 ab.2 j w := by
  cases sg with
  | lit ℓ => simp [segK, SegP]
  | run c => simp [segK, SegP, hV, eq_comm]

theorem mem_blockK (m : ℕ) (ab : A × A) (k : K A) :
    k ∈ blockK V m ab ↔ ∃ j < (tmpl m).length, ∃ w,
      SegP ((tmpl m).getD j (.lit .one)) ab.1 ab.2 w ∧ k = mk m ab.1 ab.2 j w := by
  simp only [blockK, List.mem_flatMap, List.mem_range, mem_segK V hV]

theorem mem_allK (ps : ℕ → List (A × A)) (k : K A) :
    k ∈ allK V ps ↔ ∃ m < 6, ∃ ab ∈ ps m, ∃ j < (tmpl m).length, ∃ w,
      SegP ((tmpl m).getD j (.lit .one)) ab.1 ab.2 w ∧ k = mk m ab.1 ab.2 j w := by
  simp only [allK, famK, List.mem_flatMap, List.mem_range, mem_blockK V hV]

end Mem

section Sorted

variable (hV : ∀ a, a ∈ V) (hVs : V.Pairwise (· < ·))
include hV hVs

theorem sorted_segK (m : ℕ) (ab : A × A) (j : ℕ) (sg : Seg) :
    (segK V m ab j sg).Pairwise (· < ·) := by
  cases sg with
  | lit ℓ => simp [segK]
  | run c =>
    simp only [segK]
    rw [List.pairwise_map]
    refine (hVs.filter _).imp ?_
    intro w w' h
    rw [mk_lt_mk]
    simp [h]

theorem sorted_blockK (m : ℕ) (ab : A × A) : (blockK V m ab).Pairwise (· < ·) := by
  rw [blockK, List.pairwise_flatMap]
  refine ⟨fun j _ => sorted_segK V hV hVs _ _ _ _, ?_⟩
  refine (List.pairwise_lt_range).imp ?_
  intro j j' h x hx y hy
  obtain ⟨w, -, rfl⟩ := (mem_segK V hV _ _ _ _ _).mp hx
  obtain ⟨w', -, rfl⟩ := (mem_segK V hV _ _ _ _ _).mp hy
  rw [mk_lt_mk]
  simp [h]

theorem sorted_famK (ps : ℕ → List (A × A))
    (hps : (ps m).Pairwise (fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2)) :
    (famK V ps m).Pairwise (· < ·) := by
  rw [famK, List.pairwise_flatMap]
  refine ⟨fun ab _ => sorted_blockK V hV hVs _ _, ?_⟩
  refine hps.imp ?_
  intro ab ab' h x hx y hy
  obtain ⟨j, -, w, -, rfl⟩ := (mem_blockK V hV _ _ _).mp hx
  obtain ⟨j', -, w', -, rfl⟩ := (mem_blockK V hV _ _ _).mp hy
  rw [mk_lt_mk]
  rcases h with h | ⟨h1, h2⟩
  · simp [h]
  · simp [h1, h2]

theorem sorted_allK (ps : ℕ → List (A × A))
    (hps : ∀ m, (ps m).Pairwise (fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2)) :
    (allK V ps).Pairwise (· < ·) := by
  rw [allK, List.pairwise_flatMap]
  refine ⟨fun m _ => sorted_famK V hV hVs ps (hps m), ?_⟩
  refine (List.pairwise_lt_range).imp ?_
  intro m m' h x hx y hy
  obtain ⟨ab, -, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨j, -, w, -, rfl⟩ := (mem_blockK V hV _ _ _).mp hx
  obtain ⟨ab', -, hy⟩ := List.mem_flatMap.mp hy
  obtain ⟨j', -, w', -, rfl⟩ := (mem_blockK V hV _ _ _).mp hy
  rw [mk_lt_mk]
  simp [h]

end Sorted

theorem flatMap_range_getD {β γ : Type} (l : List β) (d : β) (g : β → List γ) :
    (List.range l.length).flatMap (fun j => g (l.getD j d)) = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [← ih]

theorem map_letterK (ps : ℕ → List (A × A)) : (allK V ps).map letterK = wordL V ps := by
  simp only [allK, famK, blockK, wordL, List.map_flatMap]
  congr 1; funext m
  congr 1; funext ab
  rw [← flatMap_range_getD (tmpl m) (.lit .one)]
  congr 1; funext j
  generalize hsg : (tmpl m).getD j (.lit .one) = sg
  cases sg with
  | lit ℓ => simp only [segK, segL, List.map_cons, List.map_nil, letterK_mk, hsg, segLetter]
  | run c => simp only [segK, segL, List.map_map, Function.comp_def, letterK_mk, hsg, segLetter]

end Red
