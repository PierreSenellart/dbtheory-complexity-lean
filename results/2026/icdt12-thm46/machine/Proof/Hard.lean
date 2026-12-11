import Proof.Member
import CslibFrontier.Computability.Complexity.Problems.Coloring

/-!
# NP-hardness of `MA^PJ_bound` (Theorem 4.6 (1), lower bound)

The paper: "The NP-hardness result follows from NP-hardness of `Eval^PJ` and the reduction given
in Proposition 3.3" (`⟨Q, I, a⟩ ↦ ⟨Q, I, a, 0⟩`). We compose the two: `Eval^PJ` is NP-hard by the
classical reduction from 3-colorability, which maps a graph to the Boolean PJ query with one
binary atom `F(x_u, x_v)` per edge `{u, v}` and to the database of the triangle `K₃` (the facts
`F(i, j)`, `i ≠ j < 3`), and the bound is `0`. The schema is `Σ = [1, 2]` (a unary symbol `0`
and a binary symbol `1`). Self-loops and edges with an undeclared endpoint, which the library's
`ThreeColoring` ignores, are dropped (this also keeps every atom free of repeated variables).
-/

open Turing.MultiTapeTM Cslib.Complexity Problem

namespace MAProof

/-- The schema with a unary relation symbol `0` and a binary relation symbol `1`. -/
def sig₀ : Param := ⟨[1, 2], by simp, by simp⟩

/-- The edges kept by the reduction: no self-loops, both endpoints declared. -/
def edgeOk (G : Graph) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ≠ e.2) && G.vertices.contains e.1 && G.vertices.contains e.2

/-- The triangle `K₃` as a database over the binary symbol `1`. -/
def k3 : List Fact :=
  [(1, [0, 1]), (1, [0, 2]), (1, [1, 0]), (1, [1, 2]), (1, [2, 0]), (1, [2, 1])]

/-- The reduction from 3-colorability. -/
def red (G : Graph) : Instance :=
  { query := { head := [], body := (G.edges.filter (edgeOk G)).map fun e => (1, [e.1, e.2]) },
    db := k3, tuple := [], bound := 0 }

theorem red_poly : ComputableInPolyTime red encGraph Spec.enc := by
  unfold red edgeOk Spec.enc
  apply Spec.encInstance_mk_polyTime
  · apply Spec.encQuery_mk_polyTime
    · fun_prop
    · unfold Spec.encFact
      fun_prop
  · unfold Spec.encFact
    fun_prop
  · fun_prop
  · fun_prop

theorem mem_k3 (a b : ℕ) : ((1, [a, b]) : Fact) ∈ k3 ↔ a < 3 ∧ b < 3 ∧ a ≠ b := by
  simp only [k3, List.mem_cons, Prod.mk.injEq, List.cons.injEq, and_true, true_and,
    List.not_mem_nil, or_false]
  omega

theorem mem_body {G : Graph} {α : Atom} :
    α ∈ (red G).query.body ↔ ∃ e ∈ G.edges, edgeOk G e = true ∧ (1, [e.1, e.2]) = α := by
  simp [red, List.mem_filter, and_assoc]

theorem edgeOk_iff {G : Graph} {e : ℕ × ℕ} :
    edgeOk G e = true ↔ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  simp [edgeOk, and_assoc]

theorem red_wf (G : Graph) : IsPJ sig₀ (red G).query ∧ IsDatabase sig₀ (red G).db ∧
    (red G).tuple.length = (red G).query.head.length := by
  refine ⟨⟨fun α hα => ?_, by simp [red], by simp [red]⟩, ?_, by simp [red]⟩
  · obtain ⟨e, -, he, rfl⟩ := mem_body.1 hα
    have hne := (edgeOk_iff.1 he).1
    exact ⟨⟨by simp [sig₀], by simp [sig₀]⟩, by simpa using hne⟩
  · intro f hf
    simp only [red, k3, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [sig₀], by simp [sig₀]⟩

theorem red_correct (G : Graph) : G ∈ ThreeColoring ↔ red G ∈ {i | IsYes sig₀ i} := by
  change G ∈ KColoring 3 ↔ IsYes sig₀ (red G)
  rw [isYes_iff, mem_KColoring_iff]
  simp only [red_wf G, true_and]
  have hnew : ∀ g : ℕ → ℕ, (newFacts (red G) g).toFinset.card ≤ (red G).bound ↔
      ∀ e ∈ G.edges, edgeOk G e = true → ((1, [g e.1, g e.2]) : Fact) ∈ k3 := by
    intro g
    simp only [show (red G).bound = 0 from rfl, Nat.le_zero, Finset.card_eq_zero,
      List.toFinset_eq_empty_iff, List.eq_nil_iff_forall_not_mem, mem_newFacts, not_and,
      not_not]
    constructor
    · intro h e he hok
      exact h _ ⟨_, mem_body.2 ⟨e, he, hok, rfl⟩, rfl⟩
    · rintro h f ⟨α, hα, rfl⟩
      obtain ⟨e, he, hok, rfl⟩ := mem_body.1 hα
      exact h e he hok
  simp only [hnew, show (red G).query.head = [] from rfl, show (red G).tuple = [] from rfl,
    List.map_nil, true_and, mem_k3]
  constructor
  · rintro ⟨c, hc, hadj⟩
    refine ⟨c, fun e he hok => ?_⟩
    obtain ⟨hne, h1, h2⟩ := edgeOk_iff.1 hok
    refine ⟨hc _ h1, hc _ h2, hadj _ h1 _ h2 ?_⟩
    exact Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨hne, Or.inl he⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun v => if g v < 3 then g v else 0, fun v _ => by dsimp only; split_ifs <;> omega,
      fun u hu v hv huv => ?_⟩
    obtain ⟨hne, he | he⟩ := Cslib.Complexity.Graph.toSimpleGraph_adj.1 huv
    · obtain ⟨h1, h2, h3⟩ := hg (u, v) he (edgeOk_iff.2 ⟨hne, hu, hv⟩)
      simp only at h1 h2 h3
      simp only [h1, h2, ite_true]
      exact h3
    · obtain ⟨h1, h2, h3⟩ := hg (v, u) he (edgeOk_iff.2 ⟨hne.symm, hv, hu⟩)
      simp only at h1 h2 h3
      simp only [h1, h2, ite_true]
      exact h3.symm

theorem npHard : NPHard Spec.enc {i | IsYes sig₀ i} :=
  ThreeColoring_npHard.trans ⟨red, red_poly, red_correct⟩

end MAProof
