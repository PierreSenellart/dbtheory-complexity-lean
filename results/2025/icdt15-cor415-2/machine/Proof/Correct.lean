import Proof.Reduction

/-!
# Correctness of the reduction from SAT–UNSAT

`Proof.reduce (φ, ψ)` is the instance `(q, E, q)` where `q` is the Boolean CQ whose body consists
of the edges of the 3-coloring gadget graph of `φ` over relation `0` and of `ψ` over relation `1`,
`E⁺` is a single example with `K₃` over relation `0` and the complete relation over relation `1`,
and `E⁻` is a single example with the roles swapped. Then `q` holds on `E⁺` iff `φ` is satisfiable
and on `E⁻` iff `ψ` is satisfiable. Following the paper, `q` is a ⪯^cod-specialization for
`(q, E)` exactly when `q` fits `E`.
-/

namespace Proof

open Problem Cslib.Complexity Cslib.Logic.PL Cslib.Complexity.SAT

/-! ### The gadget graph has no self-loops (re-proved; the library's lemma is private) -/

theorem ne_of_mem_coloringEdges' {φ : CNF ℕ} {e : ℕ × ℕ} (he : e ∈ coloringEdges φ) :
    e.1 ≠ e.2 := by
  simp only [coloringEdges, clauseEdges, stageEdges, variableEdges, List.mem_append,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (he | ⟨x, -, he⟩) | ⟨⟨cl, i⟩, -, he | ⟨⟨l, j⟩, -, he⟩⟩
  · rcases he with rfl | rfl | rfl <;> simp [paletteVertex]
  · rcases he with rfl | rfl | rfl <;> simp [paletteVertex, literalVertex, Nat.pair_eq_pair]
  · rcases he with rfl | rfl | rfl | rfl <;> simp [paletteVertex, gadgetVertex, Nat.pair_eq_pair]
  · rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [gadgetVertex, literalVertex, Nat.pair_eq_pair]

/-! ### Homomorphisms into `K₃` -/

/-- An assignment mapping every gadget edge of `φ` to an edge of `K₃` (and, harmlessly, the
gadget edges of `ψ` into `{0, 1, 2}`) exists iff `φ` is satisfiable. -/
theorem exists_hom_iff_sat (φ ψ : CNF ℕ) :
    (∃ h : ℕ → ℕ, (∀ e ∈ coloringEdges φ, h e.1 ≠ h e.2 ∧ h e.1 < 3 ∧ h e.2 < 3) ∧
      ∀ e ∈ coloringEdges ψ, h e.1 < 3 ∧ h e.2 < 3) ↔ φ ∈ SAT := by
  rw [← toThreeColoring_mem_iff, mem_KColoring_iff]
  have hV : ∀ v, v ∈ (toThreeColoring φ).vertices ↔
      ∃ e ∈ coloringEdges φ, v = e.1 ∨ v = e.2 := by
    intro v
    simp only [toThreeColoring, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h, hφ, -⟩
    refine ⟨h, fun v hv => ?_, fun u _ v _ huv => ?_⟩
    · obtain ⟨e, he, rfl | rfl⟩ := (hV v).1 hv
      · exact (hφ e he).2.1
      · exact (hφ e he).2.2
    · rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      rcases huv.2 with h' | h'
      · exact (hφ _ h').1
      · exact fun hc => (hφ _ h').1 hc.symm
  · rintro ⟨c, hlt, hadj⟩
    classical
    refine ⟨fun v => if v ∈ (toThreeColoring φ).vertices then c v else 0, fun e he => ?_,
      fun e _ => ?_⟩
    · have h1 : e.1 ∈ (toThreeColoring φ).vertices := (hV _).2 ⟨e, he, Or.inl rfl⟩
      have h2 : e.2 ∈ (toThreeColoring φ).vertices := (hV _).2 ⟨e, he, Or.inr rfl⟩
      simp only [h1, h2, ite_true]
      refine ⟨hadj _ h1 _ h2 ?_, hlt _ h1, hlt _ h2⟩
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
      exact ⟨ne_of_mem_coloringEdges' he, Or.inl he⟩
    · constructor <;> dsimp only <;> split_ifs with h <;> first | exact hlt _ h | omega

/-! ### Evaluating the query on the two examples -/

theorem mem_k3Facts {r r' a b : ℕ} :
    (⟨r', [a, b]⟩ : Atom) ∈ k3Facts r ↔ r' = r ∧ a ≠ b ∧ a < 3 ∧ b < 3 := by
  simp only [k3Facts, List.mem_cons, Atom.mk.injEq, List.cons.injEq, List.not_mem_nil,
    or_false, and_true]
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
  · rintro ⟨rfl, hab, ha, hb⟩
    simp only [true_and]
    omega

theorem mem_fullFacts {r r' a b : ℕ} :
    (⟨r', [a, b]⟩ : Atom) ∈ fullFacts r ↔ r' = r ∧ a < 3 ∧ b < 3 := by
  simp only [fullFacts, List.mem_append, mem_k3Facts, List.mem_cons, Atom.mk.injEq,
    List.cons.injEq, List.not_mem_nil, or_false, and_true]
  constructor
  · rintro ((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, -, ha, hb⟩) <;> simp_all
  · rintro ⟨rfl, ha, hb⟩
    simp only [true_and]
    omega

theorem holds_iff {φ ψ : CNF ℕ} {F : List Atom} {P : ℕ → ℕ → ℕ → Prop}
    (hF : ∀ r a b, (⟨r, [a, b]⟩ : Atom) ∈ F ↔ P r a b) :
    CQ.Holds ⟨[], gadgetAtoms 0 φ ++ gadgetAtoms 1 ψ⟩ ⟨F, []⟩ ↔
      ∃ h : ℕ → ℕ, (∀ e ∈ coloringEdges φ, P 0 (h e.1) (h e.2)) ∧
        ∀ e ∈ coloringEdges ψ, P 1 (h e.1) (h e.2) := by
  unfold CQ.Holds
  simp only [gadgetAtoms, edgeAtom, List.mem_append, List.mem_map, List.map_nil, and_true]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, fun e he => ?_, fun e he => ?_⟩
    · have := hh _ (Or.inl ⟨e, he, rfl⟩)
      simpa [hF] using this
    · have := hh _ (Or.inr ⟨e, he, rfl⟩)
      simpa [hF] using this
  · rintro ⟨h, h1, h2⟩
    refine ⟨h, ?_⟩
    rintro α (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · simpa [hF] using h1 e he
    · simpa [hF] using h2 e he

theorem holds_posEx (p : CNF ℕ × CNF ℕ) : (theQuery p).Holds posEx ↔ p.1 ∈ SAT := by
  rw [← exists_hom_iff_sat p.1 p.2]
  refine (holds_iff (P := fun r a b => (r = 0 ∧ a ≠ b ∧ a < 3 ∧ b < 3) ∨ (r = 1 ∧ a < 3 ∧ b < 3))
    fun r a b => ?_).trans ?_
  · simp only [List.mem_append, mem_k3Facts, mem_fullFacts]
  · simp

theorem holds_negEx (p : CNF ℕ × CNF ℕ) : (theQuery p).Holds negEx ↔ p.2 ∈ SAT := by
  rw [← exists_hom_iff_sat p.2 p.1]
  refine (holds_iff (P := fun r a b => (r = 0 ∧ a < 3 ∧ b < 3) ∨ (r = 1 ∧ a ≠ b ∧ a < 3 ∧ b < 3))
    fun r a b => ?_).trans ?_
  · simp only [List.mem_append, mem_k3Facts, mem_fullFacts]
  · simp only [true_and, zero_ne_one, false_and, or_false, one_ne_zero, false_or]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, h2, h1⟩

/-! ### A query is a ⪯^cod-specialization of itself iff it fits (paper, proof of Cor. 4.16(2)) -/

theorem isCodSpecialization_self_iff {S : Schema} {k : ℕ} {q : CQ} {pos neg : List DataExample}
    (hq : q.InL S k) : IsCodSpecialization S k q pos neg q ↔ Fits pos neg q := by
  constructor
  · exact fun h => h.1.2.1
  · intro hf
    refine ⟨⟨hq, hf, fun _ _ _ h => h⟩, ?_⟩
    rintro ⟨q'', -, -, hnot⟩
    exact hnot fun e _ _ hx => absurd hx (by simp [Xor])

/-! ### The reduction is correct -/

theorem facts_length_two : ∀ f ∈ posEx.facts ++ negEx.facts, f.args.length = 2 := by
  decide

theorem symbol_eq_two {p : CNF ℕ × CNF ℕ} {s : ℕ × ℕ} (hs : s ∈ (reduce p).schema) :
    s.2 = 2 := by
  rcases hs with ⟨α, hα, rfl⟩ | ⟨e, he, f, hf, rfl⟩
  · simp only [reduce, theQuery, gadgetAtoms, edgeAtom, List.mem_append, List.mem_map] at hα
    rcases hα with ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩ <;> rfl
  · simp only [reduce, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl
    · exact facts_length_two f (List.mem_append_left _ hf)
    · exact facts_length_two f (List.mem_append_right _ hf)

theorem isYes_reduce_iff (p : CNF ℕ × CNF ℕ) : IsYes (2 : ℕ) (reduce p) ↔ p ∈ SATUNSAT := by
  have hInL : (theQuery p).InL (reduce p).schema 0 :=
    ⟨fun x hx => by simp [theQuery] at hx, rfl, fun α hα => Or.inl ⟨α, hα, rfl⟩⟩
  have hWF : (reduce p).WellFormed := by
    refine ⟨fun s hs t ht _ => by rw [symbol_eq_two hs, symbol_eq_two ht], hInL.1, hInL.1, rfl,
      ?_⟩
    intro e he
    simp only [reduce, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> rfl
  simp only [IsYes, SATUNSAT, Set.mem_prod, mem_UNSAT, ← mem_SAT]
  rw [show (reduce p).query = theQuery p from rfl, show (reduce p).candidate = theQuery p from rfl,
    show (theQuery p).answer.length = 0 from rfl, isCodSpecialization_self_iff hInL]
  simp only [Fits, reduce, List.mem_cons, List.not_mem_nil, or_false, forall_eq, holds_posEx,
    holds_negEx, List.length_singleton]
  exact ⟨fun h => h.2.2, fun h => ⟨hWF, le_refl _, h⟩⟩

end Proof
