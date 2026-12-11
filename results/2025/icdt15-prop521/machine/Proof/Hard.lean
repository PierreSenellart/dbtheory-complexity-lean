import Proof.Basic
import Spec
import CslibFrontier.Computability.Complexity.Problems.Coloring
import CslibFrontier.Tactic.PolyTime

/-!
# NP-hardness: reduction from 3-colorability

A graph `G` is sent to the Boolean CQs `q = K₃ ∧ G` (the edges of `G` on variables shifted
by `3`, away from the variables `0, 1, 2` of the triangle) and `q' = K₃`, with `k = 7`.
`q ⊆ q'` always holds, and `q' ⊆ q` holds iff `G` maps homomorphically to `K₃`, that is, iff
`G` is 3-colorable. If `G` is not 3-colorable, the triangle instance (6 facts) distinguishes
`q` and `q'`, so `sdi-dist(q, q') ≥ 1/6 > 1/7`; otherwise `q ≡ q'` and `sdi-dist(q, q') = 0`.
This is the paper's argument (`k > max(|q|, |q'|)` reduces the test to equivalence, which is
NP-hard), with the bound `k = 7` supplied by the triangle instance.
-/

namespace Proof

open Problem Cslib.Complexity

/-- The atoms of the triangle `K₃` on the variables `0, 1, 2`. -/
def k3Atoms : List Atom :=
  [⟨0, [0, 1]⟩, ⟨0, [1, 0]⟩, ⟨0, [0, 2]⟩, ⟨0, [2, 0]⟩, ⟨0, [1, 2]⟩, ⟨0, [2, 1]⟩]

/-- The edges of `G` that matter for its colorings: no self-loops, both ends declared. -/
def goodEdge (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ≠ e.2) && G.vertices.contains e.1 && G.vertices.contains e.2

/-- The atom of an edge, on variables shifted by `3`. -/
def edgeAtom (e : ℕ × ℕ) : Atom := ⟨0, [e.1 + 3, e.2 + 3]⟩

/-- The reduction. -/
def reduce (G : Graph) : Instance :=
  ⟨⟨[], k3Atoms ++ (G.edges.filter (goodEdge G)).map edgeAtom⟩, ⟨[], k3Atoms⟩, 7⟩

/-- The triangle instance. -/
def triangle : DB := (k3Atoms.map fun α => (α.rel, α.args)).toFinset

theorem k3_mem {a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a ≠ b) :
    (⟨0, [a, b]⟩ : Atom) ∈ k3Atoms := by
  interval_cases a <;> interval_cases b <;> simp_all [k3Atoms]

theorem mem_triangle {a b : ℕ} (h : ((0 : ℕ), [a, b]) ∈ triangle) : a < 3 ∧ b < 3 ∧ a ≠ b := by
  simp only [triangle, k3Atoms, List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
    Prod.mk.injEq, List.cons.injEq, List.not_mem_nil, or_false, and_true, true_and] at h
  omega

theorem card_triangle : triangle.card = 6 := by decide

theorem k3_args {α : Atom} (hα : α ∈ k3Atoms) : α.rel = 0 ∧ α.args.length = 2 ∧
    ∀ v ∈ α.args, v < 3 := by
  simp only [k3Atoms, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem mem_edgeAtoms {G : Graph} {α : Atom} :
    α ∈ (G.edges.filter (goodEdge G)).map edgeAtom ↔
      ∃ e ∈ G.edges, goodEdge G e = true ∧ edgeAtom e = α := by
  simp only [List.mem_map, List.mem_filter, and_assoc]

theorem wellFormed_reduce (G : Graph) : WellFormed (reduce G).q (reduce G).q' := by
  have hatoms : ∀ α ∈ atomsOf (reduce G).q (reduce G).q', α.rel = 0 ∧ α.args.length = 2 := by
    intro α hα
    simp only [atomsOf, reduce, List.mem_append] at hα
    rcases hα with (hα | hα) | hα
    · exact ⟨(k3_args hα).1, (k3_args hα).2.1⟩
    · obtain ⟨e, -, -, rfl⟩ := mem_edgeAtoms.1 hα
      simp [edgeAtom]
    · exact ⟨(k3_args hα).1, (k3_args hα).2.1⟩
  refine ⟨fun α hα β hβ _ => ?_, fun x hx => ?_, fun x hx => ?_, rfl⟩
  · rw [(hatoms α hα).2, (hatoms β hβ).2]
  · simp [reduce] at hx
  · simp [reduce] at hx

theorem eval_bool {q : CQ} (hq : q.head = []) {I : DB} :
    q.eval I = {a | a = [] ∧ ∃ h : ℕ → ℕ, ∀ α ∈ q.body, (α.rel, α.args.map h) ∈ I} := by
  ext a
  simp only [CQ.eval, hq, List.map_nil, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨rfl, h, hh⟩
  · rintro ⟨rfl, h, hh⟩
    exact ⟨h, hh, rfl⟩

theorem reduce_correct (G : Graph) : G ∈ ThreeColoring ↔ IsYes (reduce G) := by
  rw [isYes_iff]
  constructor
  · intro hG
    obtain ⟨c, hc, hadj⟩ := mem_KColoring_iff.1 hG
    refine ⟨wellFormed_reduce G, fun I _ _ => ?_⟩
    rw [eval_bool rfl, eval_bool rfl]
    ext a
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun ⟨h, hh⟩ => ⟨h, fun α hα => hh α ?_⟩, fun ⟨h, hh⟩ => ?_⟩
    · exact List.mem_append_left _ hα
    refine ⟨fun v => if v < 3 then h v else h (c (v - 3)), fun α hα => ?_⟩
    simp only [reduce, List.mem_append] at hα
    rcases hα with hα | hα
    · have hargs := (k3_args hα).2.2
      rw [List.map_congr_left fun v hv => if_pos (hargs v hv)]
      exact hh α hα
    · obtain ⟨e, he, hgood, rfl⟩ := mem_edgeAtoms.1 hα
      simp only [goodEdge, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hgood
      obtain ⟨⟨hne, h1⟩, h2⟩ := hgood
      have hcne : c e.1 ≠ c e.2 :=
        hadj _ h1 _ h2 (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl he⟩)
      have := hh _ (k3_mem (hc _ h1) (hc _ h2) hcne)
      simpa [edgeAtom] using this
  · rintro ⟨-, H⟩
    have hover : DBOverSchema (reduce G).q (reduce G).q' triangle := by
      intro f hf
      simp only [triangle, List.mem_toFinset, List.mem_map] at hf
      obtain ⟨α, hα, rfl⟩ := hf
      exact ⟨α, List.mem_append_right _ hα, rfl, rfl⟩
    have heq := H triangle hover (by rw [card_triangle]; simp [reduce])
    have hmem : ([] : List ℕ) ∈ (reduce G).q'.eval triangle := by
      rw [eval_bool rfl]
      refine ⟨rfl, id, fun α hα => ?_⟩
      simp only [List.map_id]
      exact List.mem_toFinset.2 (List.mem_map_of_mem hα)
    rw [← heq, eval_bool rfl] at hmem
    obtain ⟨-, h, hh⟩ := hmem
    have hedge : ∀ e ∈ G.edges, goodEdge G e = true →
        h (e.1 + 3) < 3 ∧ h (e.2 + 3) < 3 ∧ h (e.1 + 3) ≠ h (e.2 + 3) := by
      intro e he hgood
      have := hh (edgeAtom e) (List.mem_append_right _ (mem_edgeAtoms.2 ⟨e, he, hgood, rfl⟩))
      exact mem_triangle (by simpa [edgeAtom] using this)
    refine mem_KColoring_iff.2 ⟨fun v => if h (v + 3) < 3 then h (v + 3) else 0,
      fun v _ => by dsimp only; split_ifs <;> omega, fun u hu v hv huv => ?_⟩
    obtain ⟨hne, he | he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
    · have := hedge (u, v) he (by simp [goodEdge, hne, hu, hv])
      simp only at this
      simp only [this, if_true]
      exact this.2.2
    · have := hedge (v, u) he (by simp [goodEdge, Ne.symm hne, hu, hv])
      simp only at this
      simp only [this, if_true]
      exact fun h' => this.2.2 h'.symm

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime Spec

theorem polyTime_add3 : ComputableInPolyTime (fun n : ℕ => n + 3) encNat encNat := by
  fun_prop

theorem polyTime_edgeAtom : ComputableInPolyTime edgeAtom (encPair encNat encNat) encAtom :=
  encAtom_mk_polyTime (const 0)
    (cons' (polyTime_add3.comp (fst _ _)) (cons' (polyTime_add3.comp (snd _ _)) (const [])))

theorem polyTime_goodEdge : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => goodEdge p.1 p.2)
    (encPair encGraph (encPair encNat encNat)) encBool := by
  unfold goodEdge
  fun_prop

theorem polyTime_edgeAtoms :
    ComputableInPolyTime (fun G : Graph => (G.edges.filter (goodEdge G)).map edgeAtom)
      encGraph (encList encAtom) := by
  have h1 : ComputableInPolyTime (fun G : Graph => G.edges.filter (goodEdge G)) encGraph
      (encList (encPair encNat encNat)) := filterWithInput (by fun_prop) polyTime_goodEdge
  exact mapWith (polyTime_edgeAtom.comp (snd _ _)) (const ()) h1 (encP := encUnit)

theorem polyTime_reduce : ComputableInPolyTime reduce encGraph Spec.enc := by
  unfold reduce
  exact encInstance_mk_polyTime
    (encCQ_mk_polyTime (const []) (listAppend' (const _) polyTime_edgeAtoms))
    (encCQ_mk_polyTime (const []) (const _)) (const 7)

end PolyTime

/-- **NP-hardness** of testing `sdi-dist(q, q') ≤ 1/k`. -/
theorem npHard : NPHard Spec.enc {i | IsYes i} :=
  ThreeColoring_npHard.trans ⟨reduce, polyTime_reduce, fun G => reduce_correct G⟩

end Proof
