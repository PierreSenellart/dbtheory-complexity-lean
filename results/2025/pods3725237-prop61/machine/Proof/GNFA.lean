import Proof.Errors

/-! # The automata of vertical errors -/

namespace Proof

open Problem

/-- The letters other than `#`. -/
def nonSep : List ℕ := [0, 1, 2, 4]

theorem mem_nonSep (x : Fin 5) : x.val ∈ nonSep ↔ x ≠ sep := by
  fin_cases x <;> decide

theorem mem_loopThen_sep (x : List (Fin 5)) :
    x ∈ (loopThen nonSep 3).lang 5 ↔ ∃ X, sep ∉ X ∧ x = X ++ [sep] := by
  rw [mem_loopThen_lang]
  constructor
  · rintro ⟨u, c, rfl, hu, hc⟩
    refine ⟨u, fun h => (mem_nonSep sep).1 (hu sep h) rfl, ?_⟩
    rw [show c = sep from Fin.ext hc]
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, sep, rfl, fun y hy => (mem_nonSep y).2 (fun h => hX (h ▸ hy)), rfl⟩

theorem mem_loopThen_bar (x : List (Fin 5)) :
    x ∈ (loopThen nonSep 2).lang 5 ↔ ∃ Y, sep ∉ Y ∧ x = Y ++ [bar] := by
  rw [mem_loopThen_lang]
  constructor
  · rintro ⟨u, c, rfl, hu, hc⟩
    refine ⟨u, fun h => (mem_nonSep sep).1 (hu sep h) rfl, ?_⟩
    rw [show c = bar from Fin.ext hc]
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y, bar, rfl, fun y hy => (mem_nonSep y).2 (fun h => hY (h ▸ hy)), rfl⟩

theorem nil_not_mem_loopThen (S : List ℕ) (a : ℕ) : [] ∉ (loopThen S a).lang 5 := by
  rw [mem_loopThen_lang]; simp

theorem mem_chain_code (c : List Bool) (bc : List (Option Bool)) (x : List (Fin 5)) :
    x ∈ (chain (bpat (c.map some ++ bc))).lang 5 ↔ ∃ a, Matches a bc ∧ x = (c ++ a).map bitL := by
  rw [mem_chain_lang, forall₂_bpat]
  simp only [matches_append, matches_some]
  constructor
  · rintro ⟨a, ⟨a1, a2, rfl, rfl, h⟩, rfl⟩; exact ⟨a2, h, rfl⟩
  · rintro ⟨a, h, rfl⟩; exact ⟨c ++ a, ⟨c, a, rfl, rfl, h⟩, rfl⟩

namespace Sys

variable (S : Sys) (N : ℕ)

/-- Vertical errors whose middle cells agree on bit `j`. -/
def G (j : ℕ) : Set (List (Fin 5)) :=
  {x | ∃ l a1 m a2 r a3 X Y m' a4, a1.length = N ∧ a2.length = N ∧ a3.length = N ∧
    a4.length = N ∧ a2[j]? = a4[j]? ∧ sep ∉ X ∧ sep ∉ Y ∧ S.okVert l m r m' = false ∧
    x = S.cellW l a1 ++ S.cellW m a2 ++ S.cellW r a3 ++ X ++ [sep] ++ Y ++ S.cellW m' a4}

/-- Quadruples of tiles violating the vertical constraint. -/
noncomputable def badQuads : List (S.T × S.T × S.T × S.T) :=
  (S.allT.flatMap fun l => S.allT.flatMap fun m => S.allT.flatMap fun r => S.allT.map fun m' =>
    (l, m, r, m')).filter fun q => S.okVert q.1 q.2.1 q.2.2.1 q.2.2.2 = false

/-- The codes of the bad quadruples. -/
noncomputable def badQuadCodes : List (List Bool × List Bool × List Bool × List Bool) :=
  S.badQuads.map fun q => (S.code q.1, S.code q.2.1, S.code q.2.2.1, S.code q.2.2.2)

/-- The automaton for one quadruple of codes and one value of bit `j`. -/
def gPiece (N j : ℕ) (q : List Bool × List Bool × List Bool × List Bool) (b : Bool) : NFAData :=
  concat (cellNFA [q.1] (anyA N)) (concat (cellNFA [q.2.1] (bitj N j b))
    (concat (cellNFA [q.2.2.1] (anyA N)) (concat (loopThen nonSep 3)
      (concat (loopThen nonSep 2) (chain (bpat (q.2.2.2.map some ++ bitj N j b)))))))

/-- The automaton of `G j`. -/
noncomputable def GNFA (j : ℕ) : NFAData :=
  union (S.badQuadCodes.flatMap fun q => [false, true].map fun b => gPiece N j q b)

theorem mem_cellNFA_single (t : S.T) (bc : List (Option Bool)) (x : List (Fin 5)) :
    x ∈ (cellNFA [S.code t] bc).lang 5 ↔ ∃ a, Matches a bc ∧ x = S.cellW t a := by
  have := S.mem_cellNFA_codes [t] bc x
  simp only [codes, List.map_cons, List.map_nil, List.mem_singleton, exists_eq_left] at this
  exact this

theorem mem_gPiece (j : ℕ) (hj : j < N) (l m r m' : S.T) (b : Bool) (x : List (Fin 5)) :
    x ∈ (gPiece N j (S.code l, S.code m, S.code r, S.code m') b).lang 5 ↔
      ∃ a1 a2 a3 X Y a4, a1.length = N ∧ a2.length = N ∧ a2[j]? = some b ∧ a3.length = N ∧
        a4.length = N ∧ a4[j]? = some b ∧ sep ∉ X ∧ sep ∉ Y ∧
        x = S.cellW l a1 ++ S.cellW m a2 ++ S.cellW r a3 ++ X ++ [sep] ++ Y ++ S.cellW m' a4 := by
  simp only [gPiece]
  rw [mem_concat_lang _ _ (nil_not_mem_cellNFA _ _)]
  simp only [mem_concat_lang _ _ (nil_not_mem_cellNFA _ _),
    mem_concat_lang _ _ (nil_not_mem_loopThen _ _), mem_cellNFA_single, mem_loopThen_sep,
    mem_loopThen_bar, mem_chain_code, matches_anyA, matches_bitj _ _ _ _ hj]
  constructor
  · rintro ⟨_, _, rfl, ⟨a1, h1, rfl⟩, _, _, rfl, ⟨a2, ⟨h2, h2'⟩, rfl⟩, _, _, rfl, ⟨a3, h3, rfl⟩,
      _, _, rfl, ⟨X, hX, rfl⟩, _, _, rfl, ⟨Y, hY, rfl⟩, ⟨a4, ⟨h4, h4'⟩, rfl⟩⟩
    refine ⟨a1, a2, a3, X, Y, a4, h1, h2, h2', h3, h4, h4', hX, hY, ?_⟩
    simp [cellW]
  · rintro ⟨a1, a2, a3, X, Y, a4, h1, h2, h2', h3, h4, h4', hX, hY, rfl⟩
    refine ⟨_, _, ?_, ⟨a1, h1, rfl⟩, _, _, rfl, ⟨a2, ⟨h2, h2'⟩, rfl⟩, _, _, rfl, ⟨a3, h3, rfl⟩,
      _, _, rfl, ⟨X, hX, rfl⟩, _, _, rfl, ⟨Y, hY, rfl⟩, ⟨a4, ⟨h4, h4'⟩, rfl⟩⟩
    simp [cellW]

theorem mem_GNFA (j : ℕ) (hj : j < N) (x : List (Fin 5)) :
    x ∈ (S.GNFA N j).lang 5 ↔ x ∈ S.G N j := by
  rw [GNFA, mem_union_lang]
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    badQuadCodes, badQuads, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨l, m, r, m'⟩, ⟨-, hbad⟩, rfl⟩, b, -, rfl⟩, hx⟩
    obtain ⟨a1, a2, a3, X, Y, a4, h1, h2, h2', h3, h4, h4', hX, hY, rfl⟩ :=
      (S.mem_gPiece N j hj l m r m' b x).1 hx
    exact ⟨l, a1, m, a2, r, a3, X, Y, m', a4, h1, h2, h3, h4, by rw [h2', h4'], hX, hY,
      by simpa using hbad, rfl⟩
  · rintro ⟨l, a1, m, a2, r, a3, X, Y, m', a4, h1, h2, h3, h4, h24, hX, hY, hbad, rfl⟩
    have hb : ∃ b, a2[j]? = some b := ⟨a2[j]'(by omega), by simp [List.getElem?_eq_getElem, *]⟩
    obtain ⟨b, hb⟩ := hb
    refine ⟨_, ⟨_, ⟨(l, m, r, m'), ⟨?_, by simpa using hbad⟩, rfl⟩, b, by cases b <;> simp, rfl⟩,
      (S.mem_gPiece N j hj l m r m' b _).2
        ⟨a1, a2, a3, X, Y, a4, h1, h2, hb, h3, h4, h24 ▸ hb, hX, hY, rfl⟩⟩
    simp [mem_allT]

/-- The intersection of the `G j` is `Gall`. -/
theorem forall_G_iff (hN : 1 ≤ N) (x : List (Fin 5)) :
    (∀ j < N, x ∈ S.G N j) ↔ x ∈ S.Gall N := by
  constructor
  · intro h
    obtain ⟨l, a1, m, a2, r, a3, X, Y, m', a4, h1, h2, h3, h4, -, hX, hY, hbad, hx⟩ := h 0 hN
    have heq : a2 = a4 := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < N
      · obtain ⟨l', b1, m'', b2, r', b3, X', Y', m''', b4, g1, g2, g3, g4, g24, -, -, -, hx'⟩ :=
          h j hj
        rw [hx] at hx'
        -- the first three cells and the last one are determined by their lengths
        have hc := fun (t : S.T) (a : List Bool) => S.length_cellW t a
        simp only [List.append_assoc] at hx'
        have e1 := List.append_inj hx' (by rw [hc, hc, h1, g1])
        obtain ⟨-, -⟩ := S.cellW_inj e1.1
        have e2 := List.append_inj e1.2 (by rw [hc, hc, h2, g2])
        obtain ⟨rfl, rfl⟩ := S.cellW_inj e2.1
        have e3 := List.append_inj e2.2 (by rw [hc, hc, h3, g3])
        have e4 : (X ++ [sep] ++ Y) ++ S.cellW m' a4 = (X' ++ [sep] ++ Y') ++ S.cellW m''' b4 := by
          simpa only [List.append_assoc] using e3.2
        have e5 := List.append_inj' e4 (by rw [hc, hc, h4, g4])
        obtain ⟨rfl, rfl⟩ := S.cellW_inj e5.2
        exact g24
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    subst heq
    exact ⟨l, a1, m, a2, r, a3, X, Y, m', h1, h2, h3, hX, hY, hbad, hx⟩
  · rintro ⟨l, a1, m, a2, r, a3, X, Y, m', h1, h2, h3, hX, hY, hbad, rfl⟩ j _
    exact ⟨l, a1, m, a2, r, a3, X, Y, m', a2, h1, h2, h3, h2, rfl, hX, hY, hbad, rfl⟩

end Sys

end Proof
