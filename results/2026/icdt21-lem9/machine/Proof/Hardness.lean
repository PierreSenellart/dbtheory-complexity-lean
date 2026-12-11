import Proof.Poly
import CslibFrontier.Computability.Complexity.Problems.Coloring

open Turing.MultiTapeTM Cslib.Complexity

namespace Proof
open Problem Spec

/-- The triangle on the constants `0, 1, 2`, both directions. -/
def K3 : List Atom :=
  [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)].map
    (fun p => ofPair (0, [ofSum (.inl p.1), ofSum (.inl p.2)]))

/-- Edges of the induced simple graph that are kept by the reduction. -/
def keepEdge (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ≠ e.2) && decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices)

/-- The negated conjunction of the reduction. -/
def edgeAtoms (G : Graph) : List Atom :=
  ofPair (0, [ofSum (.inl 0), ofSum (.inl 1)]) ::
    (G.edges.filter (keepEdge G)).map (fun e => ofPair (0, [ofSum (.inr e.1), ofSum (.inr e.2)]))

/-- The reduction from 3-colorability to unsatisfiability. -/
def red (G : Graph) : Instance :=
  ofFields ([(0, 2)], [], K3, [], [], [edgeAtoms G])

theorem keepEdge_poly : ComputableInPolyTime (fun x : Graph × (ℕ × ℕ) => keepEdge x.1 x.2)
    (encPair encGraph (encPair encNat encNat)) encBool := by
  unfold keepEdge; fun_prop

theorem edgeAtoms_poly : ComputableInPolyTime edgeAtoms encGraph (encList encAtom) := by
  unfold edgeAtoms
  have h1 : ComputableInPolyTime (fun G : Graph => G.edges.filter (keepEdge G)) encGraph
      (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) keepEdge_poly
  fun_prop

theorem red_poly : ComputableInPolyTime red encGraph enc := by
  unfold red
  have h := edgeAtoms_poly
  refine ofFields_poly.comp ?_
  refine (ComputableInPolyTime.const _).prod ((ComputableInPolyTime.const _).prod
    ((ComputableInPolyTime.const _).prod ((ComputableInPolyTime.const _).prod
    ((ComputableInPolyTime.const _).prod ?_))))
  fun_prop

end Proof

namespace Proof
open Problem Spec

@[simp] theorem ofSum_inl (c : ℕ) : ofSum (.inl c) = .const c := rfl
@[simp] theorem ofSum_inr (v : ℕ) : ofSum (.inr v) = .var v := rfl
@[simp] theorem ofPair_mk (p : ℕ) (l : List Term) : ofPair (p, l) = ⟨p, l⟩ := rfl

theorem red_schema (G : Graph) : (red G).schema = [(0, 2)] := rfl
theorem red_answer (G : Graph) : (red G).answer = [] := rfl
theorem red_posAtoms (G : Graph) : (red G).posAtoms = K3 := rfl
theorem red_eqs (G : Graph) : (red G).eqs = [] := rfl
theorem red_neqs (G : Graph) : (red G).neqs = [] := rfl
theorem red_negConj (G : Graph) : (red G).negConj = [edgeAtoms G] := rfl

theorem mem_K3 {a : Atom} : a ∈ K3 ↔
    ∃ x y : ℕ, x < 3 ∧ y < 3 ∧ x ≠ y ∧ a = ⟨0, [.const x, .const y]⟩ := by
  simp only [K3, List.map_cons, List.map_nil, List.mem_cons, ofSum_inl, ofPair_mk,
    List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h | h | h | h) <;> exact ⟨_, _, by omega, by omega, by omega, h⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    interval_cases x <;> interval_cases y <;> simp_all

theorem mem_edgeAtoms {G : Graph} {a : Atom} : a ∈ edgeAtoms G ↔
    a = ⟨0, [.const 0, .const 1]⟩ ∨
      ∃ e ∈ G.edges, keepEdge G e = true ∧ a = ⟨0, [.var e.1, .var e.2]⟩ := by
  simp only [edgeAtoms, List.mem_cons, List.mem_map, List.mem_filter, ofSum_inl, ofSum_inr,
    ofPair_mk]
  constructor
  · rintro (h | ⟨e, ⟨he, hk⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hk, rfl⟩
  · rintro (h | ⟨e, he, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, ⟨he, hk⟩, rfl⟩

theorem red_posVar (G : Graph) (v : ℕ) : ¬ (red G).PosVar v := by
  rintro (⟨a, ha, hv⟩ | ⟨e, he, _⟩)
  · rw [red_posAtoms, mem_K3] at ha
    obtain ⟨x, y, -, -, -, rfl⟩ := ha
    simp at hv
  · simp [red_eqs] at he

theorem red_wf (G : Graph) : (red G).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [red_schema]
  · simp [red_schema]
  · intro a ha
    rw [red_posAtoms, mem_K3] at ha
    obtain ⟨x, y, -, -, -, rfl⟩ := ha
    simp [Atom.OverSchema, red_schema]
  · intro B hB a ha
    rw [red_negConj, List.mem_singleton] at hB
    subst hB
    rcases mem_edgeAtoms.1 ha with rfl | ⟨e, -, -, rfl⟩ <;> simp [Atom.OverSchema, red_schema]
  · simp [red_posAtoms, K3]
  · simp [red_answer]
  · simp [red_neqs]
  · simp [red_negConj, edgeAtoms]

/-- The facts of the triangle. -/
def K3D : Finset Fact := (K3.map (Atom.eval id)).toFinset

theorem mem_K3D {f : Fact} : f ∈ K3D ↔ ∃ x y : ℕ, x < 3 ∧ y < 3 ∧ x ≠ y ∧ f = ⟨0, [x, y]⟩ := by
  simp only [K3D, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨x, y, hx, hy, hxy, rfl⟩ := mem_K3.1 ha
    exact ⟨x, y, hx, hy, hxy, rfl⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨_, mem_K3.2 ⟨x, y, hx, hy, hxy, rfl⟩, rfl⟩

theorem red_correct (G : Graph) : G ∈ ThreeColoring ↔ red G ∈ {i | IsYes i}ᶜ := by
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · intro hG ⟨_, D, _, c, h, _, hpos, _, _, hneg⟩
    obtain ⟨col, hcol, hadj⟩ := mem_KColoring_iff.1 hG
    have hK : ∀ x y : ℕ, x < 3 → y < 3 → x ≠ y → (⟨0, [x, y]⟩ : Fact) ∈ D := by
      intro x y hx hy hxy
      have := hpos _ (by rw [red_posAtoms]; exact mem_K3.2 ⟨x, y, hx, hy, hxy, rfl⟩)
      simpa [Atom.eval, Term.eval] using this
    refine hneg (edgeAtoms G) (by simp [red_negConj]) ⟨col, fun v hv => (red_posVar G v hv).elim,
      fun a ha => ?_⟩
    rcases mem_edgeAtoms.1 ha with rfl | ⟨e, he, hk, rfl⟩
    · simpa [Atom.eval, Term.eval] using hK 0 1 (by omega) (by omega) (by omega)
    · simp only [keepEdge, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨⟨hne, h1⟩, h2⟩ := hk
      have hA : G.toSimpleGraph.Adj e.1 e.2 := Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl he⟩
      simpa [Atom.eval, Term.eval] using
        hK _ _ (hcol _ h1) (hcol _ h2) (hadj _ h1 _ h2 hA)
  · intro hY
    by_contra hG
    apply hY
    refine ⟨red_wf G, K3D, ⟨⟨_, mem_K3D.2 ⟨0, 1, by omega, by omega, by omega, rfl⟩⟩, ?_⟩,
      [], id, by simp [red_answer], ?_, by simp [red_eqs], by simp [red_neqs], ?_⟩
    · intro f hf
      obtain ⟨x, y, -, -, -, rfl⟩ := mem_K3D.1 hf
      simp [red_schema]
    · intro a ha
      rw [red_posAtoms] at ha
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩)
    · intro B hB ⟨g, _, hg⟩
      rw [red_negConj, List.mem_singleton] at hB
      subst hB
      apply hG
      refine mem_KColoring_iff.2 ⟨fun v => if g v < 3 then g v else 0, fun v _ => by
          show (if g v < 3 then g v else 0) < 3
          split_ifs <;> omega, fun u hu v hv huv => ?_⟩
      obtain ⟨hne, he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
      rcases he with he | he
      · have := hg _ (mem_edgeAtoms.2 (Or.inr ⟨(u, v), he, by simp [keepEdge, hne, hu, hv], rfl⟩))
        obtain ⟨x, y, hx, hy, hxy, h⟩ := mem_K3D.1 this
        simp only [Atom.eval, Term.eval, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [hx, hy, ite_true]; exact hxy
      · have := hg _ (mem_edgeAtoms.2 (Or.inr ⟨(v, u), he,
          by simp [keepEdge, Ne.symm hne, hu, hv], rfl⟩))
        obtain ⟨x, y, hx, hy, hxy, h⟩ := mem_K3D.1 this
        simp only [Atom.eval, Term.eval, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [hx, hy, ite_true]; exact Ne.symm hxy

theorem reducible : PolyTimeReducible encGraph enc ThreeColoring {i | IsYes i}ᶜ :=
  ⟨red, red_poly, red_correct⟩

theorem npHard : NPHard enc {i | IsYes i}ᶜ := ThreeColoring_npHard.trans reducible

end Proof
