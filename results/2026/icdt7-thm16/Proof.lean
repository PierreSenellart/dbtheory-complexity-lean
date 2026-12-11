import Spec
import Proof.Final

/-!
# Theorem 16: `EXP⟨r, e_md⟩` is `#P`-hard under one-call reductions

The paper's proof subtracts the expectations of two matrices `M₁`, `M₂` (two oracle calls).
Here a single matrix is used, built from a graph by a first-order interpretation
(`Thm16.interp`): one clause row `C_e` per edge, a zero row after each clause row, a row `T`,
and as many zero rows again; the columns are the vertices and `3n²` fresh columns, which the
clause rows and (for `r_Sum`, `r_Lex`) the row `T` contain. When the fresh part of the weight
vector is zero, the maximum displacement is `2ℓ+1` if the vertex part is not a vertex cover, and
`ℓ` (`r_Sum`, `r_Lex`) or `0` (`r^asc_Max`, `r^dsc_Max`) otherwise (`Thm16.effect0`); when it is
nonzero, the displacement does not depend on it (`Thm16.effect_congr`). The answer of the
oracle, modulo `2^{3n²} - 1`, is therefore the first sum, from which the number of vertex covers
is read (`Thm16.recover`).
-/

namespace Thm16

open FirstOrder Language Structure DescriptiveComplexity

/-- The number of vertices. -/
noncomputable def nT : PolyTerm Language.graph := PolyTerm.univ
/-- The number of edges. -/
noncomputable def eT : PolyTerm Language.graph := PolyTerm.count edgeDom
/-- The number of fresh columns. -/
noncomputable def kT : PolyTerm Language.graph := .mul (.num 3) (.mul .univ .univ)

/-- The post-processing term. -/
noncomputable def post (q : Problem.Param) : PostTerm Language.graph :=
  .sub (.pow2 nT)
    (.div (.sub (.mod .oracle (.sub (.pow2 kT) (.poly (.num 1))))
        (.mul (.poly (if tFull q = true then eT else .num 0)) (.pow2 nT)))
      (.poly (if tFull q = true then .add eT (.num 1) else .add (.mul (.num 2) eT) (.num 1))))

section

variable {A : Type} [Language.graph.Structure A] [LinearOrder A]

theorem eval_eT : eT.eval A = nE A := by
  change Nat.card ((PolyTerm.cardInterp edgeDom).MapRel A) = Nat.card (Edge A)
  refine Nat.card_congr
    { toFun := fun x => ⟨toLex (x.1.2 0, x.1.2 1), (realize_edgeDom _).mp x.2⟩
      invFun := fun e => ⟨((), ![e.hi, e.lo]), (realize_edgeDom _).mpr e.2⟩
      left_inv := fun x => by
        obtain ⟨⟨u, w⟩, h⟩ := x
        apply Subtype.ext
        simp only [Edge.hi, Edge.lo, ofLex_toLex]
        rw [vec_eta]
      right_inv := fun e => rfl }

theorem eval_post (q : Problem.Param) (c : ℕ) : (post q).eval A c =
    2 ^ Nat.card A - (c % (2 ^ (3 * Nat.card A * Nat.card A) - 1) -
      (if tFull q = true then nE A else 0) * 2 ^ Nat.card A) /
        (if tFull q = true then nE A + 1 else 2 * nE A + 1) := by
  simp only [post, PostTerm.eval, nT, kT, PolyTerm.eval, PolyTerm.eval_univ]
  split_ifs <;> simp [PolyTerm.eval, eval_eT, mul_assoc]

end

/-- **The one-call reduction from counting vertex covers.** -/
noncomputable def red (q : Problem.Param) : OneCallReduction SharpAllVertexCovers (Spec.problem q) where
  Tag := Tg
  dim := 2
  toRelInterpretation := interp q
  dom_nonempty := fun A _ _ _ _ => ⟨Tg.t, (tRow (q := q) (A := A)).1.2, (tRow (q := q) (A := A)).2⟩
  post := post q
  correct := fun A _ _ _ _ => by
    change _ = (post q).eval A (Spec.countOf q ((interp q).MapRel A))
    have : Finite (B q A) := instFiniteB
    unfold Spec.countOf
    rw [dif_pos this]
    letI : Fintype (B q A) := Fintype.ofFinite _
    obtain ⟨E1, hE1⟩ := countFin_eq (q := q) (A := A)
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin,
      ← mul_assoc] at hE1
    rw [eval_post, ← nVC_eq]
    exact recover q _ E1 hE1

end Thm16

open DescriptiveComplexity in
theorem main : MainStatement := fun q =>
  CountingClass.OneCallHard.of_oneCall
    ((Thm16.red q).restrict (Spec.wfSentence q) fun _ _ _ _ _ =>
      (Spec.realize_wfSentence q _).mpr Thm16.wf)
    sharpAllVertexCovers_sharpP_oneCallComplete.oneCallHard
