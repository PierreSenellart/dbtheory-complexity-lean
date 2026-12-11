import Proof.Common
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

namespace ProofAux

/-! ## Facts as values with the encoding `Spec.encFact` -/

theorem fact_mk {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ} {args : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat) (ha : ComputableInPolyTime args encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (⟨p x, args x⟩ : Problem.Fact)) encIn Spec.encFact :=
  of_enc_eq (hp.prod ha) (fun _ => rfl)

theorem fact_pred : ComputableInPolyTime (fun f : Problem.Fact => f.pred) Spec.encFact encNat :=
  (fst encNat (encList encNat)).comp
    (of_eq (encOut := encPair encNat (encList encNat)) (f := fun f : Problem.Fact => (f.pred, f.args))
      fun _ => rfl)

theorem fact_args :
    ComputableInPolyTime (fun f : Problem.Fact => f.args) Spec.encFact (encList encNat) :=
  (snd encNat (encList encNat)).comp
    (of_eq (encOut := encPair encNat (encList encNat)) (f := fun f : Problem.Fact => (f.pred, f.args))
      fun _ => rfl)

theorem entry_mk {γ : Type} {encIn : γ ↪ List Bool} {f : γ → Problem.Fact} {k : γ → ℕ}
    (hf : ComputableInPolyTime f encIn Spec.encFact) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => (f x, k x)) encIn Spec.encEntry :=
  of_enc_eq (hf.prod hk) (fun _ => rfl)

/-! ## The linear Datalog query of Lemma 5.4

Predicates: `Path = 0`, `MarkedE = 1`, `E = 2`, `N = 3`, `First = 4`.
Variables: `x = 0`, `y = 1`, `z = 2`, and `3, 4, 5` for the anonymous positions. -/

open Problem

def σ1 : Rule := ⟨⟨0, [1]⟩, [⟨2, [0, 1, 3, 4, 5]⟩, ⟨0, [0]⟩, ⟨3, [0]⟩]⟩
def σ2 : Rule := ⟨⟨0, [1]⟩, [⟨2, [0, 1, 3, 4, 2]⟩, ⟨1, [2]⟩, ⟨3, [0]⟩]⟩
def σ3 : Rule := ⟨⟨1, [1]⟩, [⟨2, [3, 4, 0, 1, 5]⟩, ⟨1, [0]⟩]⟩
def σ4 : Rule := ⟨⟨1, [1]⟩, [⟨2, [3, 4, 0, 1, 5]⟩, ⟨2, [3, 4, 0, 1, 5]⟩, ⟨1, [0]⟩]⟩
def σ5 : Rule := ⟨⟨1, [0]⟩, [⟨4, [0]⟩]⟩

def hamProg : List Rule := [σ1, σ2, σ3, σ4, σ5]

def hamAr (p : ℕ) : ℕ := if p = 2 then 5 else 1

def hamQ : Param where
  program := hamProg
  ar := hamAr
  answer := 0
  rules_wellFormed := by
    intro σ hσ
    simp only [hamProg, List.mem_cons, List.not_mem_nil, or_false] at hσ
    unfold Rule.WellFormed
    rcases hσ with rfl | rfl | rfl | rfl | rfl <;> decide
  arity_consistent := by decide
  answer_intensional := by unfold IsIntensional; decide
  linear := by unfold IsLinear; decide

/-! ## The instance built from a graph -/

def firstF : Fact := ⟨4, [1]⟩

def nodeF (v : ℕ) : Fact := ⟨3, [v]⟩

def edgeF (m u v i : ℕ) : Fact := ⟨2, [u, v, i + 1, i + 2, m + 1]⟩

def edgeFacts (G : Graph) : List Fact :=
  G.edges.zipIdx.map fun p => edgeF G.edges.length p.1.1 p.1.2 p.2

def nodeFacts (G : Graph) : List Fact := G.vertices.map nodeF

def dbList (G : Graph) : List Fact := firstF :: (nodeFacts G ++ edgeFacts G)

def bagList (G : Graph) : List (Fact × ℕ) :=
  (firstF, 1) :: ((nodeFacts G).map (fun f => (f, 1)) ++ (edgeFacts G).map (fun f => (f, 2)))

def red (G : Graph) : Instance :=
  ⟨(dbList G).toFinset, [G.vertices.headD 0], (bagList G).toFinset⟩

theorem edgeFacts_polyTime : ComputableInPolyTime edgeFacts encGraph (encList Spec.encFact) := by
  unfold edgeFacts edgeF
  apply mapWithInput (encA := encPair (encPair encNat encNat) encUnary)
    ((zipIdx _).comp (encGraph_edges_polyTime id'))
  apply fact_mk (const 2)
  have hi : ComputableInPolyTime (fun p : Graph × ((ℕ × ℕ) × ℕ) => p.2.2)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat :=
    unary_to_binary.comp (snd _ _).snd'
  have hm : ComputableInPolyTime (fun p : Graph × ((ℕ × ℕ) × ℕ) => p.1.edges.length)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat :=
    unary_to_binary.comp ((length_list _).comp (encGraph_edges_polyTime (fst _ _)))
  apply cons' (snd _ _).fst'.fst'
  apply cons' (snd _ _).fst'.snd'
  apply cons' (binary_add' hi (const 1))
  apply cons' (binary_add' hi (const 2))
  apply cons' (binary_add' hm (const 1))
  exact const []

theorem nodeFacts_polyTime : ComputableInPolyTime nodeFacts encGraph (encList Spec.encFact) := by
  unfold nodeFacts nodeF
  apply mapWithInput (encGraph_vertices_polyTime id')
  exact fact_mk (const 3) (cons' (snd _ _) (const []))

theorem dbList_polyTime : ComputableInPolyTime dbList encGraph (encList Spec.encFact) := by
  unfold dbList
  exact cons' (const _) (listAppend' nodeFacts_polyTime edgeFacts_polyTime)

theorem bagList_polyTime : ComputableInPolyTime bagList encGraph (encList Spec.encEntry) := by
  unfold bagList
  apply cons' (const _)
  apply listAppend'
  · exact mapWithInput nodeFacts_polyTime (entry_mk (snd _ _) (const 1))
  · exact mapWithInput edgeFacts_polyTime (entry_mk (snd _ _) (const 2))

theorem red_polyTime : ComputableInPolyTime red encGraph Spec.enc := by
  have h : ComputableInPolyTime
      (fun G => (sortDistinct Spec.encFact firstF (dbList G),
        ([G.vertices.headD 0], sortDistinct Spec.encEntry (firstF, 1) (bagList G))))
      encGraph (encPair (encList Spec.encFact) (encPair (encList encNat) (encList Spec.encEntry))) := by
    apply ComputableInPolyTime.prod (sortDistinct_polyTime _ _ dbList_polyTime)
    apply ComputableInPolyTime.prod _ (sortDistinct_polyTime _ _ bagList_polyTime)
    exact cons' (listHeadDWithInput (encGraph_vertices_polyTime id') (const 0)) (const [])
  refine of_enc_eq h fun G => ?_
  simp only [sortDistinct_eq]
  rfl

end ProofAux
