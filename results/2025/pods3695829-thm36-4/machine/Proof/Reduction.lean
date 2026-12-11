import Proof.Sort
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Directed

/-! # The query and the reduction of Lemma 5.4 (from directed Hamiltonian cycle) -/

namespace Proof.Hard
open Problem Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! Predicates: `Path = 0`, `E = 1`, `N = 2`, `MarkedE = 3`, `First = 4`.
Variables: `x = 0`, `y = 1`, and `2, 3, 4, 5` for the other positions. -/

/-- `σ₁ : Path(y) :– E(x, y; _, _; _), Path(x), N(x)`. -/
def σ1 : Rule := ⟨⟨0, [1]⟩, [⟨1, [0, 1, 2, 3, 4]⟩, ⟨0, [0]⟩, ⟨2, [0]⟩]⟩
/-- `σ₂ : Path(y) :– E(x, y; _, _; z), MarkedE(z), N(x)`. -/
def σ2 : Rule := ⟨⟨0, [1]⟩, [⟨1, [0, 1, 2, 3, 5]⟩, ⟨3, [5]⟩, ⟨2, [0]⟩]⟩
/-- `σ₃ : MarkedE(y) :– E(_, _; x, y; _), MarkedE(x)`. -/
def σ3 : Rule := ⟨⟨3, [1]⟩, [⟨1, [2, 3, 0, 1, 4]⟩, ⟨3, [0]⟩]⟩
/-- `σ₄ : MarkedE(y) :– E(_, _; x, y; _), E(_, _; x, y; _), MarkedE(x)`. -/
def σ4 : Rule := ⟨⟨3, [1]⟩, [⟨1, [2, 3, 0, 1, 4]⟩, ⟨1, [2, 3, 0, 1, 4]⟩, ⟨3, [0]⟩]⟩
/-- `σ₅ : MarkedE(x) :– First(x)`. -/
def σ5 : Rule := ⟨⟨3, [0]⟩, [⟨4, [0]⟩]⟩

def prog : Program := ⟨[σ1, σ2, σ3, σ4, σ5]⟩

def query : Query := ⟨prog, 0⟩

theorem query_wf : query.WellFormed := by
  refine ⟨⟨?_, ?_⟩, ⟨σ1, by simp [query, prog], rfl⟩⟩
  · unfold Program.ArityConsistent; decide
  · unfold Program.RuleWF; decide

theorem prog_linear : prog.IsLinear := by
  unfold Program.IsLinear; decide

def param (c : Case) : Param where
  case := c
  query := query
  wf := query_wf
  inClass := by
    cases c
    · trivial
    · exact prog_linear

/-! ### The reduction -/

def eFact (m : ℕ) (p : (ℕ × ℕ) × ℕ) : RFact := (1, [p.1.1, p.1.2, p.2 + 1, p.2 + 2, m + 1])

def dbRaw (G : Graph) : List RFact :=
  (4, [1]) :: ((G.vertices.map fun v => (2, [v])) ++ G.edges.zipIdx.map (eFact G.edges.length))

def bagRaw (G : Graph) : List (RFact × ℕ) :=
  ((4, [1]), 1) :: ((G.vertices.map fun v => ((2, [v]), 1)) ++
    G.edges.zipIdx.map fun p => (eFact G.edges.length p, 2))

def ofRawPair (p : RFact × ℕ) : Fact × ℕ := (ofRaw p.1, p.2)

def vstar (G : Graph) : ℕ := G.vertices.headD 0

def reduce (G : Graph) : Instance :=
  ⟨((dbRaw G).map ofRaw).toFinset, [vstar G], ((bagRaw G).map ofRawPair).toFinset⟩

set_option maxHeartbeats 4000000 in
theorem eFact_polyTime : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => eFact p.1 p.2)
    (encPair encNat (encPair (encPair encNat encNat) encUnary)) encRF := by
  unfold eFact
  have hi : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.2.2)
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) encNat :=
    unary_to_binary.comp ((snd _ _).comp (snd _ _))
  have h1 : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.2.2 + 1)
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) encNat :=
    binary_add' hi (const 1)
  have h2 : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.2.2 + 2)
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) encNat :=
    binary_add' hi (const 2)
  have h3 : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.1 + 1)
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) encNat :=
    binary_add' (fst _ _) (const 1)
  have ha : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.2.1.1)
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) encNat :=
    (fst _ _).comp ((fst _ _).comp (snd _ _))
  have hb : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => p.2.1.2)
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) encNat :=
    (snd _ _).comp ((fst _ _).comp (snd _ _))
  have l5 : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => [p.1 + 1])
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) (encList encNat) :=
    (cons encNat).comp (h3.prod (const []))
  have l4 : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => [p.2.2 + 2, p.1 + 1])
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) (encList encNat) :=
    (cons encNat).comp (h2.prod l5)
  have l3 : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) => [p.2.2 + 1, p.2.2 + 2, p.1 + 1])
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) (encList encNat) :=
    (cons encNat).comp (h1.prod l4)
  have l2 : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) =>
      [p.2.1.2, p.2.2 + 1, p.2.2 + 2, p.1 + 1])
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) (encList encNat) :=
    (cons encNat).comp (hb.prod l3)
  have hl : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) =>
      [p.2.1.1, p.2.1.2, p.2.2 + 1, p.2.2 + 2, p.1 + 1])
      (encPair encNat (encPair (encPair encNat encNat) encUnary)) (encList encNat) :=
    (cons encNat).comp (ha.prod l2)
  exact (const 1).prod hl

theorem dbRaw_polyTime : ComputableInPolyTime dbRaw encGraph (encList encRF) := by
  unfold dbRaw
  have := eFact_polyTime
  fun_prop

theorem bagRaw_polyTime : ComputableInPolyTime bagRaw encGraph (encList (encPair encRF encNat)) := by
  unfold bagRaw
  have := eFact_polyTime
  fun_prop

theorem vstar_polyTime : ComputableInPolyTime (fun G => [vstar G]) encGraph (encList encNat) := by
  unfold vstar
  fun_prop

theorem reduce_polyTime : ComputableInPolyTime reduce encGraph Spec.enc := by
  have h1 := (toFinset_polyTime Spec.encFact encRF ofRaw (fun _ => rfl)).comp dbRaw_polyTime
  have h3 := (toFinset_polyTime (encPair Spec.encFact encNat) (encPair encRF encNat) ofRawPair
    (fun _ => rfl)).comp bagRaw_polyTime
  exact (h1.prod (vstar_polyTime.prod h3)).of_enc_eq fun G => rfl

end Proof.Hard
