import Proof.CompEquiv3

/-!
# The computed reduction is correct
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Chain together class equivalences for lists built by appending. -/
macro "rel_tac" : tactic => `(tactic| (
  repeat' (first
    | refine List.rel_append ?_ ?_
    | refine forall₂_replicate ?_ _
    | refine List.Forall₂.cons ?_ ?_
    | exact List.Forall₂.nil
    | exact ce_bits | exact ce_cont | exact ce_bit _ | exact ce_start | exact ce_delim
    | exact ce_nonContent | exact ce_nonBit | exact ce_bitOrStart | exact ce_hdr
    | exact ce_inner | exact ce_content _ | exact ce_false | exact ce_pX | exact ce_pY)))

section Specs

variable (M : MultiTapeTM k Bool Q) (x : List Bool) (N : ℕ)

local notation "n" => x.length

theorem rel_fS1 : ChainRel n (fS1 (k := k) (Q := Q)) (fS1C (k := k) (Q := Q) x) := by
  unfold fS1 fS1C; exact chainRel_fixed (by rel_tac)

theorem rel_fS2 (i : ℕ) : ChainRel n (fS2 (k := k) (Q := Q) i) (fS2C (k := k) (Q := Q) x i) := by
  unfold fS2 fS2C; exact chainRel_fixed (by rel_tac)

theorem rel_fS3 : ChainRel n (fS3 (k := k) (Q := Q) N) (fS3C (k := k) N) := by
  unfold fS3 fS3C; exact chainRel_fixed (by rel_tac)

theorem rel_fC1 (i : ℕ) : ChainRel n (fC1 (k := k) (Q := Q) i) (fC1C (k := k) (Q := Q) x i) := by
  unfold fC1 fC1C; exact chainRel_fixed (by rel_tac)

theorem rel_fC2 (i : ℕ) : ChainRel n (fC2 (k := k) (Q := Q) N i) (fC2C (k := k) (Q := Q) x N i) := by
  unfold fC2 fC2C; exact chainRel_fixed (by rel_tac)

theorem rel_fOv : ChainRel n (fOv (k := k) (Q := Q) N) (fOvC (k := k) N) := by
  unfold fOv fOvC; exact chainRel_fixed (by rel_tac)

theorem rel_fIncA (i j : ℕ) : ChainRel n (fIncA (k := k) (Q := Q) N i j) (fIncAC (k := k) N i j) := by
  unfold fIncA fIncAC; exact chainRel_fixed (by rel_tac)

theorem rel_fIncB (i : ℕ) : ChainRel n (fIncB (k := k) (Q := Q) N i) (fIncBC (k := k) N i) := by
  unfold fIncB fIncBC; exact chainRel_fixed (by rel_tac)

theorem rel_fIncC (i j : ℕ) (β : Bool) :
    ChainRel n (fIncC (k := k) (Q := Q) N i j β) (fIncCC (k := k) N i j β) := by
  unfold fIncC fIncCC; exact chainRel_fixed (by rel_tac)

theorem rel_fRead (i : Fin k) (σ : Option Bool) :
    ChainRel n (fRead (Q := Q) i σ) (fReadC (k := k) (Q := Q) x i σ) :=
  ⟨ce_false, .cons ⟨ce_readC i σ, ce_inner⟩ (.cons ⟨ce_readH i σ, ce_false⟩ .nil)⟩

theorem rel_fHdr (core : HdrCore k Q) {ip : ℕ} (hip : ip < n + 2) :
    ChainRel n (fHdr M x (Hdr.ofCore core ip)) (fHdrC M x core ip) :=
  ⟨ce_false, .cons ⟨ce_hdrExact (Hdr.ofCore core ip) hip, ce_inner⟩
    (.cons ⟨ce_badHdr M x core hip, ce_false⟩ .nil)⟩

theorem rel_gSteps (j : ℕ) (β : Bool) (L : Option (Content k)) (cv : Content k)
    (R : Option (Content k)) (core : HdrCore k Q) {ip : ℕ} (hip : ip < n + 2) :
    ChainRel n (gSteps M x N j β L cv R (Hdr.ofCore core ip)) (gStepsC M x N j β L cv R core ip) := by
  refine ⟨ce_false, ?_⟩
  unfold gSteps gStepsC
  refine List.rel_append (List.rel_append (List.rel_append (List.rel_append
    (List.rel_append ?_ ?_) ?_) ?_) ?_) ?_
  · cases L <;> simp only [leftS, leftC] <;> exact forall₂_fixed (by rel_tac)
  · exact .cons ⟨ce_content cv, ce_false⟩ .nil
  · exact forall₂_fixed (by rel_tac)
  · cases R
    · exact .cons ⟨ce_hdrExact (Hdr.ofCore core ip) hip, ce_inner⟩ .nil
    · exact .cons ⟨ce_content _, ce_inner⟩ (.cons ⟨ce_hdrExact (Hdr.ofCore core ip) hip, ce_inner⟩ .nil)
  · exact .cons ⟨ce_badUpd M x core ip L cv R, ce_false⟩ .nil
  · exact forall₂_fixed (by rel_tac)

theorem rel_fSpecs : List.Forall₂ (ChainRel n) (fSpecs M x N) (fChainsC M x N) := by
  unfold fSpecs fChainsC
  refine List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append
    (List.rel_append (List.rel_append (List.rel_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact .cons (rel_fS1 x) (.cons (rel_fS3 x N) (.cons (rel_fOv x N) .nil))
  · exact forall₂_map_map _ (fun i _ => rel_fS2 x i)
  · exact forall₂_map_map _ (fun i _ => rel_fC1 x i)
  · exact forall₂_map_map _ (fun i _ => rel_fC2 x N i)
  · exact forall₂_map_map _ (fun i _ => rel_fIncB x N i)
  · exact forall₂_flatMap _ (fun i _ => forall₂_map_map _ (fun j _ => rel_fIncA x N i j))
  · refine forall₂_flatMap _ (fun i _ => forall₂_flatMap _ (fun j _ => ?_))
    split_ifs
    · exact .cons (rel_fIncC x N i j false) (.cons (rel_fIncC x N i j true) .nil)
    · exact .nil
  · exact forall₂_flatMap _ (fun i _ => .cons (rel_fRead x i none)
      (.cons (rel_fRead x i (some false)) (.cons (rel_fRead x i (some true)) .nil)))
  · rw [allHdrs, List.map_flatMap]
    refine forall₂_flatMap _ (fun ip hip => ?_)
    rw [List.map_map]
    exact forall₂_map_map _ (fun core _ => rel_fHdr M x core (List.mem_range.mp hip))

theorem rel_gSpecs (j : ℕ) : List.Forall₂ (ChainRel n) (gSpecs M x N j) (gChainsC M x N j) := by
  unfold gSpecs gChainsC
  refine forall₂_flatMap _ (fun β _ => forall₂_flatMap _ (fun L _ => forall₂_flatMap _
    (fun cv _ => forall₂_flatMap _ (fun R _ => ?_))))
  rw [allHdrs, List.map_flatMap]
  refine forall₂_flatMap _ (fun ip hip => ?_)
  rw [List.map_map]
  exact forall₂_map_map _ (fun core _ => rel_gSteps M x N j β L cv R core (List.mem_range.mp hip))

end Specs

/-! ## Languages -/

theorem union_lang_iff {n W : ℕ} {specs : List (List (Pred k Q × Pred k Q))} {chs : List Chain}
    (h : List.Forall₂ (ChainRel n) specs chs) (hW : ∀ st ∈ specs, st.length < W) (u : List ℕ) :
    u ∈ (union W (specs.map (schain n pFalse))).language ↔ u ∈ (PolyC.unionC W chs).language := by
  rw [PolyC.unionC_eq, mem_union_language, mem_union_language]
  · constructor
    · rintro ⟨_, hch, hl⟩
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hch
      obtain ⟨ch, hch', hr⟩ := forall₂_exists_right h st hst
      exact ⟨ch, hch', (hr.lang u).mp hl⟩
    · rintro ⟨ch, hch, hl⟩
      obtain ⟨st, hst, hr⟩ := forall₂_exists_left h ch hch
      exact ⟨_, List.mem_map.mpr ⟨st, hst, rfl⟩, (hr.lang u).mpr hl⟩
  · intro ch hch
    obtain ⟨st, hst, hr⟩ := forall₂_exists_left h ch hch
    rw [hr.len]; exact hW st hst
  · intro ch hch
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hch
    rw [len_schain]; exact hW st hst

theorem unionC_overAlphabet {n W : ℕ} {specs : List (List (Pred k Q × Pred k Q))} {chs : List Chain}
    (h : List.Forall₂ (ChainRel n) specs chs) : (PolyC.unionC W chs).OverAlphabet (n₀ k Q n) := by
  rw [PolyC.unionC_eq]
  refine union_overAlphabet (fun ch hch => ?_)
  obtain ⟨st, -, hr⟩ := forall₂_exists_left h ch hch
  exact hr.letters

theorem factorContained_congr {K K' : Problem.NFAData} {Ls Ls' : List Problem.NFAData}
    (hK : ∀ u, u ∈ K.language ↔ u ∈ K'.language)
    (hL : List.Forall₂ (fun L L' => ∀ u, u ∈ Problem.NFAData.language L ↔ u ∈ L'.language) Ls Ls') :
    PartA.FactorContained K Ls ↔ PartA.FactorContained K' Ls' := by
  have hall : ∀ u, (∀ L ∈ Ls, u ∈ L.language) ↔ (∀ L ∈ Ls', u ∈ L.language) := by
    intro u
    constructor
    · intro h L' hL'
      obtain ⟨L, hL1, hr⟩ := forall₂_exists_left hL L' hL'
      exact (hr u).mp (h L hL1)
    · intro h L hL1
      obtain ⟨L', hL', hr⟩ := forall₂_exists_right hL L hL1
      exact (hr u).mpr (h L' hL')
  unfold PartA.FactorContained
  constructor
  · intro h w hw
    obtain ⟨p, u, s, he, hu⟩ := h w ((hK w).mpr hw)
    exact ⟨p, u, s, he, (hall u).mp hu⟩
  · intro h w hw
    obtain ⟨p, u, s, he, hu⟩ := h w ((hK w).mp hw)
    exact ⟨p, u, s, he, (hall u).mpr hu⟩

section Final

variable (M : MultiTapeTM k Bool Q) (x : List Bool) {N : ℕ}

/-- **Correctness of the computed reduction.** -/
theorem isYes_reduceC_iff (hN : 0 < N) (q : Problem.Param) :
    Problem.IsYes q (reduceC M x N) ↔ PartA.FactorContained (autK M x N) (autLs M x N) := by
  have hKrel : List.Forall₂ (ChainRel x.length) [kSteps M N] [kChainC M x N] :=
    .cons (rel_kSteps M x N) .nil
  have hKlang : ∀ u, u ∈ (autK M x N).language ↔
      u ∈ (PolyC.unionC (stride N) [kChainC M x N]).language := by
    intro u
    have := union_lang_iff hKrel (W := stride N) (fun st hst => by
      simp only [List.mem_singleton] at hst; subst hst
      have := length_kSteps M hN; unfold stride; omega) u
    simpa [autK] using this
  have hLrel : ∀ j < N, List.Forall₂ (ChainRel x.length) (gSpecs M x N j ++ fSpecs M x N)
      (gChainsC M x N j ++ fChainsC M x N) :=
    fun j _ => List.rel_append (rel_gSpecs M x N j) (rel_fSpecs M x N)
  have hLlang : List.Forall₂ (fun L L' => ∀ u, u ∈ Problem.NFAData.language L ↔ u ∈ L'.language)
      (autLs M x N) ((List.range N).map fun j =>
        PolyC.unionC (stride N) (gChainsC M x N j ++ fChainsC M x N)) := by
    unfold autLs
    refine forall₂_map_map _ (fun j hj => fun u => ?_)
    have hj' := List.mem_range.mp hj
    have := union_lang_iff (hLrel j hj') (W := stride N) (fun st hst => by
      rcases List.mem_append.mp hst with h | h
      · have := length_gSpecs M x hj' h; unfold stride; omega
      · have := length_fSpecs M x h; unfold stride; omega) u
    simpa [autL] using this
  have H := hyp M x hN
  have Hc : PartA.Hyp (alpha k Q x) (PolyC.unionC (stride N) [kChainC M x N])
      ((List.range N).map fun j =>
        PolyC.unionC (stride N) (gChainsC M x N j ++ fChainsC M x N)) := by
    refine ⟨unionC_overAlphabet hKrel, ?_, fun h => H.nil_not_mem ((hKlang []).mpr h), ?_⟩
    · intro L hL
      simp only [List.mem_map, List.mem_range] at hL
      obtain ⟨j, hj, rfl⟩ := hL
      exact unionC_overAlphabet (hLrel j hj)
    · obtain ⟨w₀, hw₀, hw₀L⟩ := H.witness
      refine ⟨w₀, hw₀, fun L' hL' => ?_⟩
      obtain ⟨L, hL, hr⟩ := forall₂_exists_left hLlang L' hL'
      exact (hr w₀).mp (hw₀L L hL)
  unfold reduceC
  rw [PartA.isYes_inst_iff Hc q]
  exact (factorContained_congr hKlang hLlang).symm

end Final

end PartB
