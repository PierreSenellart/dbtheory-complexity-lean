import Proof.Graph
import DescriptiveComplexity.Problems.CliqueFamily.CountingAll

/-!
# The reduction from counting independent sets

The paper reduces #PP2CNF (the number of models of `⋀ (X_i ∨ Y_j)`) to #ADORNMENTS. Here
the source is the number of independent sets of a graph, i.e., of models of the monotone
2-CNF `⋀_{a – b} (x_a ∨ x_b)` (a set is independent iff its complement is a vertex cover),
which the library proves one-call `#P`-hard. The program is the paper's, with the third rule
`p_ab(t) ← x_a(t), x_b(t)` of an edge replaced by one rule pair `s_a(t) ← x_a(t)`,
`s_a(t) ← z(t)` per vertex, so that isolated vertices are counted too and the reduction is
parsimonious: the adornments of `q` are exactly `q(t) ← z(t), x_a(t) (a ∈ U)` for the vertex
covers `U`.
-/

namespace Red

open FirstOrder Language Structure DescriptiveComplexity
open Spec (Letter)

variable {A : Type} [Language.graph.Structure A] [LinearOrder A] [Fintype A]

/-- The key of a position of the interpreted structure. -/
def key (x : interp.MapRel A) : K A := mk x.1.1.1.1 (x.1.2 0) (x.1.2 1) x.1.1.2.1 (x.1.2 2)

theorem key_inj : Function.Injective (key (A := A)) := by
  rintro ⟨⟨⟨m, j⟩, w⟩, hx⟩ ⟨⟨⟨m', j'⟩, w'⟩, hy⟩ h
  obtain ⟨h1, h2, h3, h4, h5⟩ := mk_inj h
  apply Subtype.ext
  simp only at h1 h2 h3 h4 h5 ⊢
  refine Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h4)) ?_
  funext i
  fin_cases i
  · exact h2
  · exact h3
  · exact h5

theorem slt_iff (x y : interp.MapRel A) : Spec.SLt x y ↔ key x < key y := by
  show (ltTagF x.1.1 y.1.1).Realize (fun p => (![x, y] p.1).1.2 p.2) ↔ _
  rw [realize_ltTagF, key, key, mk_lt_mk]
  rfl

theorem exists_seg (x : interp.MapRel A) : ∃ sg, (tmpl x.1.1.1.1)[x.1.1.2.1]? = some sg ∧
    Phi x.1.1.1.1 (x.1.2 0) (x.1.2 1) ∧ SegP sg (x.1.2 0) (x.1.2 1) (x.1.2 2) :=
  (realize_domF _ _).mp x.2

theorem slet_iff (ℓ : Letter) (x : interp.MapRel A) : Spec.SLet ℓ x ↔ letterK (key x) = ℓ := by
  show (letF ℓ x.1.1).Realize (fun p => (![x] p.1).1.2 p.2) ↔ _
  rw [realize_letF, key, letterK_mk]
  obtain ⟨sg, hsg, -, -⟩ := exists_seg x
  rw [hsg, List.getD_eq_getElem?_getD, hsg]
  simp

theorem key_mem (a0 : A) (h0 : ∀ c, a0 ≤ c) (x : interp.MapRel A) :
    key x ∈ allK (verts A) (ps a0) := by
  rw [mem_allK _ mem_verts]
  obtain ⟨sg, hsg, hphi, hseg⟩ := exists_seg x
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hsg
  refine ⟨_, x.1.1.1.2, (x.1.2 0, x.1.2 1), (mem_ps a0 h0 _ _ _).mpr hphi, _, hj, x.1.2 2, ?_,
    rfl⟩
  rw [List.getD_eq_getElem?_getD, hsg]
  exact hseg

theorem key_surj (a0 : A) (h0 : ∀ c, a0 ≤ c) (k : K A) (hk : k ∈ allK (verts A) (ps a0)) :
    ∃ x : interp.MapRel A, key x = k := by
  obtain ⟨m, hm, ab, hab, j, hj, w, hseg, rfl⟩ := (mem_allK _ mem_verts _ _).mp hk
  have hj' : j < 40 := lt_of_lt_of_le hj (tmpl_length m)
  refine ⟨⟨((⟨m, hm⟩, ⟨j, hj'⟩), ![ab.1, ab.2, w]), ?_⟩, rfl⟩
  show (domF (⟨m, hm⟩, ⟨j, hj'⟩)).Realize ![ab.1, ab.2, w]
  rw [realize_domF]
  refine ⟨(tmpl m).getD j (.lit .one), ?_, (mem_ps a0 h0 _ _ _).mp hab, hseg⟩
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem?_eq_getElem hj

theorem iso_inst (a0 : A) (h0 : ∀ c, a0 ≤ c) :
    Nonempty (Spec.encoding.Univ (inst A) ≃[Spec.L] interp.MapRel A) :=
  Spec.iso_of_keys key key_inj (allK (verts A) (ps a0))
    (sorted_allK _ mem_verts verts_sorted _ (ps_sorted a0)) (key_mem a0 h0) (key_surj a0 h0)
    letterK slt_iff slet_iff (inst A) (by rw [map_letterK, word_inst a0])

theorem covers_iff (U : Finset A) : Problem.Covers (edges A) U ↔
    ∀ a b : A, a ≠ b → RelMap Language.adj ![a, b] → a ∈ U ∨ b ∈ U := by
  constructor
  · intro h a b hab hadj
    exact h (a, b) ((mem_edges _).mpr ⟨hab, hadj⟩)
  · intro h e he
    obtain ⟨h1, h2⟩ := (mem_edges e).mp he
    exact h _ _ h1 h2

theorem count_inst [Nonempty A] :
    Problem.count (inst A) = SharpAllIndependentSets A := by
  classical
  have hV0 : verts A ≠ [] := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact List.ne_nil_of_mem (mem_verts a)
  rw [inst, Problem.count_prog _ _ (names_good _ mem_verts verts_nodup) mem_verts hV0,
    sharpAllIndependentSets_apply, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun U => ⟨fun a => a ∉ U.1, fun x y hx hy hxy hadj => by
        rcases (covers_iff U.1).mp U.2 x y hxy hadj with h | h
        · exact hx h
        · exact hy h⟩
      invFun := fun S => ⟨Finset.univ.filter (fun a => ¬ S.1 a), (covers_iff _).mpr
        fun a b hab hadj => by
          by_contra hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, not_or] at hc
          exact S.2 a b hc.1 hc.2 hab hadj⟩
      left_inv := fun U => by
        apply Subtype.ext
        ext a
        simp
      right_inv := fun S => by
        apply Subtype.ext
        funext a
        simp }

end Red

open FirstOrder Language DescriptiveComplexity Red in
/-- **Counting the independent sets of a graph reduces to #ADORNMENTS**, parsimoniously. -/
noncomputable def sharpAllIndependentSets_oneCall_adornments :
    SharpAllIndependentSets ≤ᶜ[≤] Spec.problem.restrict Spec.wfSentence where
  Tag := Tag
  dim := 3
  toRelInterpretation := interp
  dom_nonempty := fun A _ _ _ _ => by
    have : Fintype A := Fintype.ofFinite A
    let a0 := (Finset.univ : Finset A).min' Finset.univ_nonempty
    refine ⟨((0 : Fin 6), (0 : Fin 40)), ![a0, a0, a0], ?_⟩
    show (domF ((0 : Fin 6), (0 : Fin 40))).Realize ![a0, a0, a0]
    rw [realize_domF]
    exact ⟨.lit .one, rfl, ⟨fun c => Finset.min'_le _ _ (Finset.mem_univ c), rfl⟩, rfl⟩
  post := .oracle
  correct := fun A _ _ _ _ => by
    have : Fintype A := Fintype.ofFinite A
    let a0 := (Finset.univ : Finset A).min' Finset.univ_nonempty
    have h0 : ∀ c, a0 ≤ c := fun c => Finset.min'_le _ _ (Finset.mem_univ c)
    obtain ⟨e⟩ := iso_inst a0 h0
    change SharpAllIndependentSets A = (Spec.problem.restrict Spec.wfSentence) (interp.MapRel A)
    rw [Spec.restrict_eq_count _ e, count_inst]
