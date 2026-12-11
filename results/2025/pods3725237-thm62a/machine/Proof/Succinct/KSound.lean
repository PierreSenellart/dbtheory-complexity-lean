import Proof.Succinct.Sound3

/-!
# The pattern `K`, and the soundness of the encoding
-/

namespace Proof

namespace Sys

variable {S : Sys}

open Sym

/-- The pattern of the explicit cells, from the `k`-th one on. -/
def initPatFrom (S : Sys) (L : List (List S.C)) (k : ℕ) : S.Pat :=
  (L.zipIdx k).flatMap fun s =>
    (S.bitsOf (S.a0 + s.2)).map (fun l => ([l], [])) ++
      [(s.1.map .cell, if s.2 + 1 = S.initSets.length then S.c0bitsL else [])]

theorem initPat_eq : S.initPat = initPatFrom S S.initSets 0 := rfl

theorem pmatch_initPatFrom_iff (L : List (List S.C)) (k : ℕ) (hL : L ≠ [])
    (hk : k + L.length = S.initSets.length) (v : List (Sym S.C)) :
    PMatch (initPatFrom S L k) v ↔
      ∃ D Y, D.length = L.length ∧ (∀ i (h : i < D.length) (h' : i < L.length), D[i] ∈ L[i]) ∧
        (∀ y ∈ Y, y ∈ S.c0bitsL) ∧ v = S.blockFrom D (S.a0 + k) ++ Y := by
  induction L generalizing k v with
  | nil => exact absurd rfl hL
  | cons Ds L ih =>
    simp only [initPatFrom, List.zipIdx_cons, List.flatMap_cons] at ih ⊢
    rw [List.append_assoc, pmatch_append_iff]
    rw [show (S.bitsOf (S.a0 + k)).map (fun l => (([l] : List (Sym S.C)), ([] : List (Sym S.C))))
      = (S.bitsOf (S.a0 + k)).map (fun l => ([l], [])) from rfl]
    simp only [pmatch_singletons_iff, List.singleton_append]
    rcases L with _ | ⟨Ds', L⟩
    · -- the last explicit cell
      have hk' : k + 1 = S.initSets.length := by simpa using hk
      simp only [List.zipIdx_nil, List.flatMap_nil, if_pos hk', pmatch_cons_iff, pmatch_nil_iff,
        List.mem_map]
      constructor
      · rintro ⟨w1, w2, rfl, rfl, _, u, v', rfl, ⟨d, hd, rfl⟩, hu, rfl⟩
        refine ⟨[d], u, rfl, ?_, hu, by simp [blockFrom]⟩
        intro i h _
        simp only [List.length_singleton, Nat.lt_one_iff] at h
        subst h; simpa using hd
      · rintro ⟨D, Y, hD, hDL, hY, rfl⟩
        obtain ⟨d, rfl⟩ : ∃ d, D = [d] := by
          rcases D with _ | ⟨d, _ | ⟨_, _⟩⟩ <;> simp at hD; exact ⟨d, rfl⟩
        refine ⟨S.bitsOf (S.a0 + k), Sym.cell d :: Y, by simp [blockFrom], rfl, Sym.cell d, Y, [],
          by simp, ⟨d, by simpa using hDL 0 (by simp) (by simp), rfl⟩, hY, rfl⟩
    · have hk' : ¬ k + 1 = S.initSets.length := by simp at hk; omega
      simp only [if_neg hk', pmatch_cons_iff, gap_nil_iff, List.mem_map]
      have ih' := ih (k + 1) (by simp) (by simp at hk ⊢; omega)
      constructor
      · rintro ⟨w1, w2, rfl, rfl, _, u, v', rfl, ⟨d, hd, rfl⟩, rfl, hv'⟩
        obtain ⟨D, Y, hD, hDL, hY, rfl⟩ := (ih' v').1 hv'
        refine ⟨d :: D, Y, by simp [hD], ?_, hY, ?_⟩
        · intro i h h'
          cases i with
          | zero => simpa using hd
          | succ i => simpa using hDL i (by simpa using h) (by simpa using h')
        · simp [blockFrom, Nat.add_assoc]
      · rintro ⟨D, Y, hD, hDL, hY, rfl⟩
        obtain ⟨d, D, rfl⟩ : ∃ d D', D = d :: D' := by
          rcases D with _ | ⟨d, D⟩
          · simp at hD
          · exact ⟨d, D, rfl⟩
        refine ⟨S.bitsOf (S.a0 + k), Sym.cell d :: (S.blockFrom D (S.a0 + k + 1) ++ Y),
          by simp [blockFrom], rfl, Sym.cell d, [], S.blockFrom D (S.a0 + k + 1) ++ Y, by simp,
          ⟨d, ?_, rfl⟩, rfl, ?_⟩
        · have h0 := hDL 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0; exact h0
        rw [ih']
        refine ⟨D, Y, by simpa using hD, ?_, hY, by simp [Nat.add_assoc]⟩
        intro i h h'
        have h1 := hDL (i + 1) (by simpa using h) (by simpa using h')
        simp only [List.getElem_cons_succ] at h1; exact h1

theorem pmatch_initPat_iff (hL : S.initSets ≠ []) (v : List (Sym S.C)) :
    PMatch S.initPat v ↔
      ∃ D Y, D.length = S.initSets.length ∧
        (∀ i (h : i < D.length) (h' : i < S.initSets.length), D[i] ∈ S.initSets[i]) ∧
        (∀ y ∈ Y, y ∈ S.c0bitsL) ∧ v = S.blockFrom D S.a0 ++ Y := by
  rw [initPat_eq, pmatch_initPatFrom_iff _ 0 hL (by simp)]
  simp

theorem mem_blockFrom' {cs : List S.C} {a : ℕ} {x : Sym S.C} (h : x ∈ S.blockFrom cs a) :
    x ∈ S.bitsL ∨ ∃ c ∈ cs, x = .cell c := by
  induction cs generalizing a with
  | nil => simp [blockFrom] at h
  | cons c cs ih =>
    simp only [blockFrom, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact Or.inl (S.bitsOf_subset_bitsL a x h)
    · exact Or.inr ⟨c, by simp, rfl⟩
    · rcases ih h with h | ⟨c', hc', rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', by simp [hc'], rfl⟩

theorem mem_midL_of_blockFrom {r : List S.C} {a : ℕ} (hr : ∀ c ∈ r, c ∈ S.cells) {x : Sym S.C}
    (hx : x ∈ S.blockFrom r a) : x ∈ S.midL := by
  simp only [midL, List.mem_append, List.mem_singleton]
  rcases S.mem_blockFrom' hx with h | ⟨c, hc', rfl⟩
  · exact Or.inl (Or.inr h)
  · exact Or.inr (S.mem_cellsL.2 ⟨c, hr c hc', rfl⟩)

/-- The end of the word of a table. -/
theorem blockFrom_after_eq (b : List S.C) (bs : List (List S.C)) (hb : ∀ r ∈ b :: bs, r ≠ [])
    (hc : ∀ r ∈ b :: bs, ∀ c ∈ r, c ∈ S.cells) :
    ∃ M, S.blockFrom b 0 ++ S.after bs =
      M ++ [.cell (((b :: bs).getLast (by simp)).getLast (hb _ (List.getLast_mem _))), .stop] ∧
      ∀ x ∈ M, x ∈ S.midL := by
  induction bs generalizing b with
  | nil =>
    have hb0 := hb b (by simp)
    refine ⟨S.blockFrom b.dropLast 0 ++ S.bitsOf b.dropLast.length, ?_, ?_⟩
    · conv_lhs => rw [← List.dropLast_append_getLast hb0]
      simp [blockFrom_append, blockFrom, after]
    · intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact S.mem_midL_of_blockFrom (fun c hc' => hc b (by simp) c (List.mem_of_mem_dropLast hc')) hx
      · simp only [midL, List.mem_append, List.mem_singleton]
        exact Or.inl (Or.inr (S.bitsOf_subset_bitsL _ x hx))
  | cons b2 bs ih =>
    obtain ⟨M, hM, hMm⟩ := ih b2 (fun r hr => hb r (by simp_all)) (fun r hr => hc r (by simp_all))
    refine ⟨S.blockFrom b 0 ++ .sep :: M, ?_, ?_⟩
    · simp only [after, List.getLast_cons_cons] at hM ⊢
      rw [hM]; simp
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact S.mem_midL_of_blockFrom (hc b (by simp)) hx
      · simp [midL]
      · exact hMm x hx

end Sys

end Proof
