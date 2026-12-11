import Proof.Member
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# DP-hardness, for one negative example

Reduction from pairs `(G, H)` with `G` 3-colorable and `H` not 3-colorable (DP-complete as the
product of an NP-complete and a coNP-complete problem). With `K₃` the triangle on `0, 1, 2`, an
`E`-copy `G_E` of `G` (vertex `v ↦ 2v+3`) and an `F`-copy `H_F` of `H` (vertex `v ↦ 2v+4`):

* `q() :− K₃_E, H_F`, `q'() :− G_E, K₃_E, H_F`,
* one negative example `K₃_E ∪ K₃_F`, no positive example.

Then `q' ⊆ q` always, `q ⊆ q'` iff `G` is 3-colorable, and (when `G` is 3-colorable) `q'` fits the
negative example iff `H` is not 3-colorable.
-/

namespace Proof

open Problem Turing.MultiTapeTM Cslib.Complexity

/-- The edges of `G` that matter for colorability. -/
def goodE (G : Graph) : List (ℕ × ℕ) :=
  G.edges.filter fun e => decide (e.1 ≠ e.2) && decide (e.1 ∈ G.vertices) &&
    decide (e.2 ∈ G.vertices)

def gAtoms (G : Graph) : List Atom := (goodE G).map fun e => (0, [2 * e.1 + 3, 2 * e.2 + 3])

def hAtoms (H : Graph) : List Atom := (goodE H).map fun e => (1, [2 * e.1 + 4, 2 * e.2 + 4])

/-- The triangle with relation name `r`. -/
def k3 (r : ℕ) : List Atom := [(r, [0, 1]), (r, [1, 0]), (r, [0, 2]), (r, [2, 0]), (r, [1, 2]),
  (r, [2, 1])]

def Nex : DataExample := ((k3 0 ++ k3 1).toFinset, [])

def E0 : Examples := ⟨∅, {Nex}⟩

/-- The reduction, as a tuple. -/
def red' (p : Graph × Graph) : (List ℕ × List Atom) × (Examples × (List ℕ × List Atom)) :=
  (([], k3 0 ++ hAtoms p.2), (E0, ([], gAtoms p.1 ++ k3 0 ++ hAtoms p.2)))

def mkInst (y : (List ℕ × List Atom) × (Examples × (List ℕ × List Atom))) : Instance :=
  ⟨⟨y.1.1, y.1.2⟩, y.2.1, ⟨y.2.2.1, y.2.2.2⟩⟩

def red (p : Graph × Graph) : Instance := mkInst (red' p)

theorem mkInst_polytime : ComputableInPolyTime mkInst
    (encPair encRQ (encPair Spec.encExamples encRQ)) Spec.enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem goodE_polytime : ComputableInPolyTime goodE encGraph (encList (encPair encNat encNat)) := by
  unfold goodE
  fun_prop

theorem gAtoms_polytime : ComputableInPolyTime gAtoms encGraph (encList encRF) := by
  have := goodE_polytime
  unfold gAtoms
  fun_prop

theorem hAtoms_polytime : ComputableInPolyTime hAtoms encGraph (encList encRF) := by
  have := goodE_polytime
  unfold hAtoms
  fun_prop

theorem red_polytime : ComputableInPolyTime red (encPair encGraph encGraph) Spec.enc := by
  have h1 := gAtoms_polytime
  have h2 := hAtoms_polytime
  have : ComputableInPolyTime red' (encPair encGraph encGraph)
      (encPair encRQ (encPair Spec.encExamples encRQ)) := by
    unfold red'
    fun_prop
  exact mkInst_polytime.comp this

/-! ### Correctness -/

theorem mem_k3 {r r' a b : ℕ} : ((r', [a, b]) : Atom) ∈ k3 r ↔ r' = r ∧ a < 3 ∧ b < 3 ∧ a ≠ b := by
  constructor
  · intro h
    simp only [k3, List.mem_cons, Prod.mk.injEq, List.cons.injEq, and_true, List.not_mem_nil,
      or_false] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · rintro ⟨rfl, ha, hb, hab⟩
    interval_cases a <;> interval_cases b <;> simp_all [k3]

theorem mem_goodE {G : Graph} {e : ℕ × ℕ} :
    e ∈ goodE G ↔ e ∈ G.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp [goodE, and_assoc]

theorem col_iff (G : Graph) :
    G ∈ ThreeColoring ↔ ∃ c : ℕ → ℕ, ∀ e ∈ goodE G, c e.1 < 3 ∧ c e.2 < 3 ∧ c e.1 ≠ c e.2 := by
  rw [mem_KColoring_iff]
  constructor
  · rintro ⟨c, hc, hadj⟩
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨hE, hne, h1, h2⟩ := mem_goodE.1 he
    refine ⟨hc _ h1, hc _ h2, hadj _ h1 _ h2 ?_⟩
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
    exact ⟨hne, Or.inl hE⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun v => if c v < 3 then c v else 0, fun v _ => by dsimp only; split_ifs <;> omega, ?_⟩
    intro u hu v hv huv
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
    obtain ⟨hne, h | h⟩ := huv
    · obtain ⟨h1, h2, h3⟩ := hc (u, v) (mem_goodE.2 ⟨h, hne, hu, hv⟩)
      simp only at h1 h2 h3
      simp [h1, h2, h3]
    · obtain ⟨h1, h2, h3⟩ := hc (v, u) (mem_goodE.2 ⟨h, Ne.symm hne, hv, hu⟩)
      simp only at h1 h2 h3
      simp [h1, h2, Ne.symm h3]

/-- The homomorphism built from colorings. -/
def colMap (cG cH : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 3 then n else if n % 2 = 1 then cG ((n - 3) / 2) else cH ((n - 4) / 2)

theorem colMap_small (cG cH : ℕ → ℕ) {n : ℕ} (h : n < 3) : colMap cG cH n = n := by
  simp [colMap, h]

theorem colMap_g (cG cH : ℕ → ℕ) (u : ℕ) : colMap cG cH (2 * u + 3) = cG u := by
  have h1 : ¬ (2 * u + 3 < 3) := by omega
  have h2 : (2 * u + 3) % 2 = 1 := by omega
  simp [colMap, h1, h2]

theorem colMap_h (cG cH : ℕ → ℕ) (u : ℕ) : colMap cG cH (2 * u + 4) = cH u := by
  have h1 : ¬ (2 * u + 4 < 3) := by omega
  simp [colMap, h1]

theorem mem_k3_cases {r : ℕ} {α : Atom} (h : α ∈ k3 r) :
    α.1 = r ∧ ∃ a b, α.2 = [a, b] ∧ a < 3 ∧ b < 3 := by
  simp only [k3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem k3_map {r : ℕ} {α : Atom} (h : α ∈ k3 r) (f : ℕ → ℕ) (hf : ∀ n < 3, f n = n) :
    (α.1, α.2.map f) = α := by
  obtain ⟨-, a, b, hab, ha, hb⟩ := mem_k3_cases h
  rw [hab]
  simp [hf a ha, hf b hb]
  rw [← hab]

theorem contained_q_q' (p : Graph × Graph) :
    Contained (red p).q (red p).q' ↔ p.1 ∈ ThreeColoring := by
  rw [contained_iff, col_iff]
  change (∃ h, HomL (gAtoms p.1 ++ k3 0 ++ hAtoms p.2) [] (k3 0 ++ hAtoms p.2) [] h) ↔ _
  constructor
  · rintro ⟨h, hb, -⟩
    refine ⟨fun v => h (2 * v + 3), fun e he => ?_⟩
    have := hb _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨e, he, rfl⟩)))
    simp only [List.map_cons, List.map_nil] at this
    rcases List.mem_append.1 this with h1 | h1
    · exact (mem_k3.1 h1).2
    · obtain ⟨e', -, he'⟩ := List.mem_map.1 h1
      simp at he'
  · rintro ⟨c, hc⟩
    refine ⟨colMap c (fun u => 2 * u + 4), fun α hα => ?_, rfl⟩
    rcases List.mem_append.1 hα with hα | hα
    · rcases List.mem_append.1 hα with hα | hα
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hα
        apply List.mem_append_left
        simp only [List.map_cons, List.map_nil, colMap_g]
        exact mem_k3.2 ⟨rfl, hc e he⟩
      · rw [k3_map hα _ fun n hn => colMap_small _ _ hn]
        exact List.mem_append_left _ hα
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hα
      apply List.mem_append_right
      simp only [List.map_cons, List.map_nil, colMap_h]
      exact List.mem_map.2 ⟨e, he, rfl⟩

theorem contained_q'_q (p : Graph × Graph) : Contained (red p).q' (red p).q := by
  rw [contained_iff]
  refine ⟨id, fun α hα => ?_, rfl⟩
  change α ∈ k3 0 ++ hAtoms p.2 at hα
  change (α.1, α.2.map id) ∈ gAtoms p.1 ++ k3 0 ++ hAtoms p.2
  rw [List.map_id]
  rcases List.mem_append.1 hα with h | h
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ h

theorem eval_N (p : Graph × Graph) :
    ([] : List ℕ) ∈ (red p).q'.eval Nex.1 ↔ p.1 ∈ ThreeColoring ∧ p.2 ∈ ThreeColoring := by
  rw [col_iff, col_iff]
  change (∃ h : ℕ → ℕ, (∀ α ∈ gAtoms p.1 ++ k3 0 ++ hAtoms p.2,
    (α.1, α.2.map h) ∈ (k3 0 ++ k3 1).toFinset) ∧ ([] : List ℕ).map h = []) ↔ _
  simp only [List.mem_toFinset, List.map_nil, and_true]
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨⟨fun v => h (2 * v + 3), fun e he => ?_⟩, ⟨fun v => h (2 * v + 4), fun e he => ?_⟩⟩
    · have := hb _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨e, he, rfl⟩)))
      simp only [List.map_cons, List.map_nil] at this
      rcases List.mem_append.1 this with h1 | h1
      · exact (mem_k3.1 h1).2
      · simp [mem_k3] at h1
    · have := hb _ (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))
      simp only [List.map_cons, List.map_nil] at this
      rcases List.mem_append.1 this with h1 | h1
      · simp [mem_k3] at h1
      · exact (mem_k3.1 h1).2
  · rintro ⟨⟨cG, hG⟩, ⟨cH, hH⟩⟩
    refine ⟨colMap cG cH, fun α hα => ?_⟩
    rcases List.mem_append.1 hα with hα | hα
    · rcases List.mem_append.1 hα with hα | hα
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hα
        apply List.mem_append_left
        simp only [List.map_cons, List.map_nil, colMap_g]
        exact mem_k3.2 ⟨rfl, hG e he⟩
      · rw [k3_map hα _ fun n hn => colMap_small _ _ hn]
        exact List.mem_append_left _ hα
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hα
      apply List.mem_append_right
      simp only [List.map_cons, List.map_nil, colMap_h]
      exact mem_k3.2 ⟨rfl, hH e he⟩

theorem codLE_equiv {q q1 q2 : CQ} (h1 : Contained q q1) (h2 : Contained q1 q) : CodLE q q1 q2 := by
  intro x hx
  exfalso
  rcases Set.mem_symmDiff.1 hx with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hb (h1 _ ha)
  · exact hb (h2 _ ha)

theorem body_shape (p : Graph × Graph) :
    ∀ α ∈ (red p).q'.body, (α.1 = 0 ∨ α.1 = 1) ∧ α.2.length = 2 := by
  intro α hα
  change α ∈ gAtoms p.1 ++ k3 0 ++ hAtoms p.2 at hα
  rcases List.mem_append.1 hα with hα | hα
  · rcases List.mem_append.1 hα with hα | hα
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hα
      simp
    · obtain ⟨h1, a, b, h2, -⟩ := mem_k3_cases hα
      simp [h1, h2]
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hα
    simp

theorem red_iff (p : Graph × Graph) :
    (p.1 ∈ ThreeColoring ∧ p.2 ∉ ThreeColoring) ↔ IsYes 1 (red p) := by
  constructor
  · rintro ⟨hG, hH⟩
    have hWF : WellFormed (red p) := by
      refine ⟨fun x hx => by simp [red, red', mkInst] at hx, fun x hx => by
        simp [red, red', mkInst] at hx, rfl, fun e he => ?_⟩
      have : e = Nex := by simpa [red, red', mkInst, E0] using he
      subst this
      simp [Nex, red, red', mkInst, CQ.arity]
    refine ⟨hWF, by simp [Instance.numExamples, red, red', mkInst, E0], ⟨hWF.2.1, rfl, ?_⟩,
      ⟨⟨fun e he => by simp [red, red', mkInst, E0] at he, fun e he h => ?_⟩,
        (contained_q_q' p).2 hG⟩, ?_⟩
    · rintro s ⟨α, hα, rfl⟩
      obtain ⟨h1, h2⟩ := body_shape p α hα
      right
      refine ⟨Nex, by simp [red, red', mkInst, E0], (α.1, [0, 1]), ?_, ?_⟩
      · change (α.1, [0, 1]) ∈ (k3 0 ++ k3 1).toFinset
        rw [List.mem_toFinset]
        rcases h1 with h1 | h1 <;> rw [h1] <;> simp [k3]
      · simp [relSym, h2]
    · have : e = Nex := by simpa [red, red', mkInst, E0] using he
      subst this
      exact hH ((eval_N p).1 h).2
    · rintro ⟨q'', -, -, hlt⟩
      exact hlt.2 (codLE_equiv ((contained_q_q' p).2 hG) (contained_q'_q p))
  · rintro ⟨-, -, -, ⟨⟨-, hneg⟩, hcont⟩, -⟩
    have hG := (contained_q_q' p).1 hcont
    exact ⟨hG, fun hH => hneg Nex (by simp [red, red', mkInst, E0]) ((eval_N p).2 ⟨hG, hH⟩)⟩

theorem isYes_dpHard : DPHard Spec.enc {i | IsYes 1 i} :=
  PolyTimeHard.trans
    (NPComplete.dpComplete_prod ThreeColoring_npComplete ThreeColoring_npComplete.compl).2
    ⟨red, red_polytime, fun p => by
      simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact red_iff p⟩

end Proof
