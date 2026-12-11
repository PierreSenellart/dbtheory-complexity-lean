import Proof.Core

/-!
# Vertex covers and contingency sets of the encoding

The graph `Ed` (on a finite type, `m` edges) has a vertex cover of size at
most `k` iff the encoding `E Ed` has a contingency set of size at most
`k + 3m` (Propositions 4.2 and 4.11 of the full version, specialised to the
gadget of Figure 15, whose condensed hypergraph of matches is an odd path of
length 7).
-/

open Spec Problem

namespace Proof

variable {A : Type} [Fintype A] [DecidableEq A] (Ed : A → A → Prop) [DecidableRel Ed]

/-- The edges of the graph. -/
def edges : Finset (A × A) := Finset.univ.filter fun p => Ed p.1 p.2

/-- Who a fact belongs to: `none` for vertex facts (and junk), `some (x, y)`
for the facts of the gadget copy of the edge `(x, y)`. -/
def own (f : Fct A) : Option (A × A) :=
  if f.2.2.1 = Tg.t then none else some (f.2.2.2.1, f.2.2.2.2)

theorem four_le {α : Type} [DecidableEq α] {S : Finset α} {a b c d : α} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset α) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  exact hcard ▸ Finset.card_le_card hsub

theorem three_le {α : Type} [DecidableEq α] {S : Finset α} {a b c : α} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ S.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  exact hcard ▸ Finset.card_le_card hsub

/-- From a vertex cover to a contingency set. -/
theorem res_of_cover (k : ℕ) (VC : Set A) (hcov : ∀ x y, Ed x y → x ∈ VC ∨ y ∈ VC)
    (hk : VC.ncard ≤ k) :
    ∃ F ⊆ E Ed, F.ncard ≤ k + 3 * (edges Ed).card ∧ ¬ Sat (E Ed \ F) := by
  classical
  let V : Finset A := Finset.univ.filter (· ∈ VC)
  have hV : V.card = VC.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [V]
  let gs : A × A → Finset (Fct A) := fun p =>
    if p.1 ∈ VC then {g4 p.1 p.2, g8 p.1 p.2, g10 p.1 p.2}
    else {g1 p.1 p.2, g5 p.1 p.2, g7 p.1 p.2}
  let C : Finset (Fct A) := V.image vf ∪ (edges Ed).biUnion gs
  have memV : ∀ u, u ∈ VC → vf u ∈ C := fun u hu =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, by simp [V, hu], rfl⟩)
  have memG : ∀ x y, Ed x y → ∀ f ∈ gs (x, y), f ∈ C := fun x y hxy f hf =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x, y), by simp [edges, hxy], hf⟩)
  refine ⟨↑C, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_union.mp hf with h | h
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h
      exact vf_mem Ed u
    · obtain ⟨⟨x, y⟩, hp, hf⟩ := Finset.mem_biUnion.mp h
      have hxy : Ed x y := by simpa [edges] using hp
      simp only [gs] at hf
      split_ifs at hf
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        exacts [g4_mem hxy, g8_mem hxy, g10_mem hxy]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        exacts [g1_mem hxy, g5_mem hxy, g7_mem hxy]
  · rw [Set.ncard_coe_finset]
    calc C.card ≤ (V.image vf).card + ((edges Ed).biUnion gs).card := Finset.card_union_le _ _
      _ ≤ V.card + ∑ p ∈ edges Ed, (gs p).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le
      _ ≤ V.card + ∑ _p ∈ edges Ed, 3 := by
          gcongr with p
          simp only [gs]
          split_ifs
          · exact Finset.card_le_three
          · exact Finset.card_le_three
      _ ≤ k + 3 * (edges Ed).card := by
          rw [Finset.sum_const, smul_eq_mul]
          omega
  · intro hs
    obtain ⟨x, y, hxy, hm⟩ := sat_cases Set.sdiff_subset hs
    have nC : ∀ f, f ∈ E Ed \ ↑C → f ∉ C := fun f hf => hf.2
    have hG : ∀ f ∈ gs (x, y), f ∉ C → False := fun f hf hn => hn (memG x y hxy f hf)
    by_cases hx : x ∈ VC
    · have hgs : gs (x, y) = {g4 x y, g8 x y, g10 x y} := by simp [gs, hx]
      rw [hgs] at hG
      rcases hm with ⟨h1, -⟩ | ⟨-, -, -, h4⟩ | ⟨-, -, -, h4⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ |
        ⟨h1, -⟩
      · exact nC _ h1 (memV x hx)
      · exact hG _ (by simp) (nC _ h4)
      · exact hG _ (by simp) (nC _ h4)
      · exact hG _ (by simp) (nC _ h2)
      · exact hG _ (by simp) (nC _ h2)
      · exact hG _ (by simp) (nC _ h1)
      · exact hG _ (by simp) (nC _ h1)
    · have hy : y ∈ VC := (hcov x y hxy).resolve_left hx
      have hgs : gs (x, y) = {g1 x y, g5 x y, g7 x y} := by simp [gs, hx]
      rw [hgs] at hG
      rcases hm with ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩ |
        ⟨-, h1⟩
      · exact hG _ (by simp) (nC _ h1)
      · exact nC _ h1 (memV y hy)
      all_goals exact hG _ (by simp) (nC _ h1)

omit [Fintype A] [DecidableEq A] [DecidableRel Ed] in
/-- A contingency set meets every match of every copy. -/
theorem hit {F : Set (Fct A)} (hns : ¬ Sat (E Ed \ F)) {x y : A} (hxy : Ed x y) :
    (vf x ∈ F ∨ g1 x y ∈ F ∨ g2 x y ∈ F ∨ g3 x y ∈ F) ∧
    (vf y ∈ F ∨ g11 x y ∈ F ∨ g12 x y ∈ F ∨ g10 x y ∈ F) ∧
    (g6 x y ∈ F ∨ g7 x y ∈ F ∨ g9 x y ∈ F ∨ g10 x y ∈ F) ∧
    (g1 x y ∈ F ∨ g4 x y ∈ F) ∧
    (g7 x y ∈ F ∨ g8 x y ∈ F) ∧
    (g4 x y ∈ F ∨ g5 x y ∈ F) ∧
    (g8 x y ∈ F ∨ g5 x y ∈ F) := by
  have m : ∀ f, f ∈ E Ed → f ∉ F → f ∈ E Ed \ F := fun f h1 h2 => ⟨h1, h2⟩
  have v := vf_mem Ed
  have := g1_mem hxy; have := g2_mem hxy; have := g3_mem hxy; have := g4_mem hxy
  have := g5_mem hxy; have := g6_mem hxy; have := g7_mem hxy; have := g8_mem hxy
  have := g9_mem hxy; have := g10_mem hxy; have := g11_mem hxy; have := g12_mem hxy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> by_contra hc <;> simp only [not_or] at hc <;> apply hns
  · exact sat_of_matches (x := x) (y := y) (Or.inl ⟨m _ (v x) hc.1, m _ ‹_› hc.2.1,
      m _ ‹_› hc.2.2.1, m _ ‹_› hc.2.2.2⟩)
  · exact sat_of_matches (x := x) (y := y) (Or.inr (Or.inl ⟨m _ (v y) hc.1, m _ ‹_› hc.2.1,
      m _ ‹_› hc.2.2.1, m _ ‹_› hc.2.2.2⟩))
  · exact sat_of_matches (x := x) (y := y) (Or.inr (Or.inr (Or.inl ⟨m _ ‹_› hc.1,
      m _ ‹_› hc.2.1, m _ ‹_› hc.2.2.1, m _ ‹_› hc.2.2.2⟩)))
  · exact sat_of_matches (x := x) (y := y)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨m _ ‹_› hc.1, m _ ‹_› hc.2⟩))))
  · exact sat_of_matches (x := x) (y := y)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m _ ‹_› hc.1, m _ ‹_› hc.2⟩)))))
  · exact sat_of_matches (x := x) (y := y)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m _ ‹_› hc.1, m _ ‹_› hc.2⟩))))))
  · exact sat_of_matches (x := x) (y := y)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m _ ‹_› hc.1, m _ ‹_› hc.2⟩))))))

/-- From a contingency set to a vertex cover. -/
theorem cover_of_res (k : ℕ) (F : Set (Fct A)) (_hFE : F ⊆ E Ed)
    (hF : F.ncard ≤ k + 3 * (edges Ed).card) (hns : ¬ Sat (E Ed \ F)) :
    ∃ VC : Set A, (∀ x y, Ed x y → x ∈ VC ∨ y ∈ VC) ∧ VC.ncard ≤ k := by
  classical
  let C : Finset (Fct A) := Finset.univ.filter (· ∈ F)
  have hC : C.card = F.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [C]
  let Cv : Finset A := Finset.univ.filter fun u => vf u ∈ F
  let Bad : Finset (A × A) := (edges Ed).filter fun p => vf p.1 ∉ F ∧ vf p.2 ∉ F
  refine ⟨↑(Cv ∪ Bad.image Prod.fst), ?_, ?_⟩
  · intro x y hxy
    by_cases hx : vf x ∈ F
    · exact Or.inl (by simp [Cv, hx])
    by_cases hy : vf y ∈ F
    · exact Or.inr (by simp [Cv, hy])
    refine Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)))
    simp [Bad, edges, hxy, hx, hy]
  · rw [Set.ncard_coe_finset]
    -- the key inequality
    have key : Cv.card + (3 * (edges Ed).card + Bad.card) ≤ C.card := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := C) (fun f => own f = none)
      have h1 : Cv.card ≤ (C.filter fun f => own f = none).card := by
        refine Finset.card_le_card_of_injOn vf ?_ ?_
        · intro u hu
          have hu' : vf u ∈ F := by simpa [Cv] using hu
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩, by simp [own, vf]⟩)
        · intro u _ v _ h
          simpa [vf] using h
      let T : A × A → Finset (Fct A) := fun p => C.filter fun f => own f = some p
      have h2 : ∑ p ∈ edges Ed, (T p).card ≤ (C.filter fun f => ¬ own f = none).card := by
        rw [← Finset.card_biUnion]
        · apply Finset.card_le_card
          intro f hf
          obtain ⟨p, -, hf⟩ := Finset.mem_biUnion.mp hf
          simp only [T, Finset.mem_filter] at hf
          simp [hf.1, hf.2]
        · intro p _ q _ hpq
          simp only [Function.onFun, T]
          rw [Finset.disjoint_left]
          intro f hfp hfq
          simp only [Finset.mem_filter] at hfp hfq
          exact hpq (Option.some_injective _ (hfp.2.symm.trans hfq.2))
      have h3 : ∀ p ∈ edges Ed,
          3 + (if vf p.1 ∉ F ∧ vf p.2 ∉ F then 1 else 0) ≤ (T p).card := by
        rintro ⟨x, y⟩ hp
        have hxy : Ed x y := by simpa [edges] using hp
        obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hit Ed hns hxy
        have mT : ∀ f, f ∈ F → own f = some (x, y) → f ∈ T (x, y) := fun f hf ho => by
          simp [T, C, hf, ho]
        dsimp only
        split_ifs with hbad
        · rcases H1.resolve_left hbad.1 with h1 | h1 | h1 <;>
          rcases H2.resolve_left hbad.2 with h2 | h2 | h2 <;>
          rcases H5 with h5 | h5 <;> rcases H6 with h6 | h6 <;>
          exact four_le (mT _ h1 (by simp [own, g1, g2, g3]))
            (mT _ h2 (by simp [own, g10, g11, g12]))
            (mT _ h5 (by simp [own, g7, g8])) (mT _ h6 (by simp [own, g4, g5]))
            (by simp [g1, g2, g3, g10, g11, g12]) (by simp [g1, g2, g3, g7, g8])
            (by simp [g1, g2, g3, g4, g5]) (by simp [g10, g11, g12, g7, g8])
            (by simp [g10, g11, g12, g4, g5]) (by simp [g7, g8, g4, g5])
        · rcases H4 with h4 | h4 <;> rcases H7 with h7 | h7 <;>
          rcases H3 with h3 | h3 | h3 | h3 <;>
          exact three_le (mT _ h4 (by simp [own, g1, g4]))
            (mT _ h7 (by simp [own, g8, g5]))
            (mT _ h3 (by simp [own, g6, g7, g9, g10]))
            (by simp [g1, g4, g8, g5]) (by simp [g1, g4, g6, g7, g9, g10])
            (by simp [g8, g5, g6, g7, g9, g10])
      have h4 : ∑ p ∈ edges Ed, (3 + (if vf p.1 ∉ F ∧ vf p.2 ∉ F then 1 else 0)) =
          3 * (edges Ed).card + Bad.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole,
          Nat.cast_id, mul_comm]
      have h5 := Finset.sum_le_sum h3
      omega
    calc (Cv ∪ Bad.image Prod.fst).card ≤ Cv.card + (Bad.image Prod.fst).card :=
          Finset.card_union_le _ _
      _ ≤ Cv.card + Bad.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ k := by omega

/-- The core equivalence. -/
theorem cover_iff_res (k : ℕ) :
    (∃ VC : Set A, (∀ x y, Ed x y → x ∈ VC ∨ y ∈ VC) ∧ VC.ncard ≤ k) ↔
      ∃ F ⊆ E Ed, F.ncard ≤ k + 3 * (edges Ed).card ∧ ¬ Sat (E Ed \ F) :=
  ⟨fun ⟨VC, hcov, hk⟩ => res_of_cover Ed k VC hcov hk,
    fun ⟨F, hFE, hF, hns⟩ => cover_of_res Ed k F hFE hF hns⟩

end Proof
