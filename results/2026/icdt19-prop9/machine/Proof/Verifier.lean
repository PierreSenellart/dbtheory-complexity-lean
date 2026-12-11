import Spec
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# A polynomial-time verifier for MinNodeMaxFlow

The certificate is an integral flow (a list of natural numbers, one per edge) together with an
`s`–`t` cut (a list of nodes) whose capacity equals the value of the flow, which certifies that
the flow is maximum.
-/

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace MNMF

/-- Default edge used for out-of-range lookups. -/
abbrev dflt : Problem.Edge := (0, 0, none)

/-- Integral inflow at `v` of the flow `fl` (one entry per edge). -/
def inF (I : Problem.Instance) (fl : List ℕ) (v : ℕ) : ℕ :=
  (((List.range I.edges.length).filter (fun i => (I.edges.getD i dflt).2.1 = v)).map
    (fun i => fl.getD i 0)).sum

/-- Integral outflow at `v` of the flow `fl`. -/
def outF (I : Problem.Instance) (fl : List ℕ) (v : ℕ) : ℕ :=
  (((List.range I.edges.length).filter (fun i => (I.edges.getD i dflt).1 = v)).map
    (fun i => fl.getD i 0)).sum

/-- Whether an edge leaves the set `S`. -/
def crossing (S : List ℕ) (e : Problem.Edge) : Bool := decide (e.1 ∈ S) && !decide (e.2.1 ∈ S)

/-- Total finite capacity of the edges leaving `S`. -/
def cutCap (I : Problem.Instance) (S : List ℕ) : ℕ :=
  ((I.edges.filter (fun e => decide (e.1 ∈ S) && !decide (e.2.1 ∈ S))).map
    (fun e => e.2.2.getD 0)).sum

/-- The amount `x` respects the capacity of `e`. -/
def capOk (e : Problem.Edge) (x : ℕ) : Bool := decide (x ≤ e.2.2.getD x)

/-- `List.range` with binary entries. -/
def rangeB (n : ℕ) : List ℕ := List.range n

abbrev encE : Problem.Edge ↪ List Bool := encPair encNat (encPair encNat (encOption encNat))
abbrev encW : List ℕ × List ℕ ↪ List Bool := encPair (encList encNat) (encList encNat)
abbrev E3 : Problem.Instance × (List ℕ × List ℕ) ↪ List Bool := encPair Spec.enc encW

section Certificates

attribute [local fun_prop] Spec.enc_numNodes_polyTime Spec.enc_mk_polyTime
  Spec.enc_source_polyTime Spec.enc_sink_polyTime Spec.enc_κ_polyTime

@[local fun_prop] theorem enc_edges_polyTime' {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Problem.Instance} (h : ComputableInPolyTime g encIn Spec.enc) :
    ComputableInPolyTime (fun c => (g c).edges) encIn (encList encE) :=
  Spec.enc_edges_polyTime h

@[local fun_prop] theorem enc_numNodes_polyTime_bin {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Problem.Instance} (h : ComputableInPolyTime g encIn Spec.enc) :
    ComputableInPolyTime (fun c => (g c).numNodes) encIn encNat :=
  unary_to_binary.comp (Spec.enc_numNodes_polyTime h)

@[local fun_prop] theorem rangeB_polyTime {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (h : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun c => rangeB (n c)) encIn (encList encNat) := by
  have : ComputableInPolyTime (fun c => (List.range (n c)).map (fun v => v)) encIn
      (encList encNat) := by
    fun_prop
  simpa [rangeB] using this

@[local fun_prop] theorem capOk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {e : γ → Problem.Edge} {x : γ → ℕ}
    (he : ComputableInPolyTime e encIn encE) (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun c => capOk (e c) (x c)) encIn encBool := by
  have : ComputableInPolyTime (fun q : Problem.Edge × ℕ => capOk q.1 q.2) (encPair encE encNat)
      encBool := by
    unfold capOk; fun_prop
  exact this.comp (he.prod hx)

def c1 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  decide (p.1.source < p.1.numNodes) && decide (p.1.sink < p.1.numNodes) &&
    decide (p.1.source ≠ p.1.sink)
def c2 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  p.1.edges.all (fun e => decide (e.1 < p.1.numNodes))
def c3 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  p.1.edges.all (fun e => decide (e.2.1 < p.1.numNodes))
def c4 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  decide (p.2.1.length = p.1.edges.length)
def c5 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  (List.range p.1.edges.length).all (fun i => capOk (p.1.edges.getD i dflt) (p.2.1.getD i 0))
def c6 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  (rangeB p.1.numNodes).all (fun v => decide (v = p.1.source) || decide (v = p.1.sink) ||
    decide (inF p.1 p.2.1 v = outF p.1 p.2.1 v))
def c7 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  decide (p.1.source ∈ p.2.2) && !decide (p.1.sink ∈ p.2.2)
def c8 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  p.1.edges.all (fun e => !(decide (e.1 ∈ p.2.2) && !decide (e.2.1 ∈ p.2.2)) || e.2.2.isSome)
def c9 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  decide (outF p.1 p.2.1 p.1.source = inF p.1 p.2.1 p.1.source + cutCap p.1 p.2.2)
def c10 (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  decide (((rangeB p.1.numNodes).filter (fun v => decide (0 < inF p.1 p.2.1 v) &&
    decide (0 < outF p.1 p.2.1 v))).length ≤ p.1.κ)

set_option maxHeartbeats 1000000 in
theorem c1_pt : ComputableInPolyTime c1 E3 encBool := by unfold c1; fun_prop
set_option maxHeartbeats 1000000 in
theorem c2_pt : ComputableInPolyTime c2 E3 encBool := by unfold c2; fun_prop
set_option maxHeartbeats 1000000 in
theorem c3_pt : ComputableInPolyTime c3 E3 encBool := by unfold c3; fun_prop
set_option maxHeartbeats 1000000 in
theorem c4_pt : ComputableInPolyTime c4 E3 encBool := by unfold c4; fun_prop
set_option maxHeartbeats 1000000 in
theorem c5_pt : ComputableInPolyTime c5 E3 encBool := by unfold c5; fun_prop
set_option maxHeartbeats 1000000 in
theorem c6_pt : ComputableInPolyTime c6 E3 encBool := by unfold c6 inF outF; fun_prop
set_option maxHeartbeats 1000000 in
theorem c7_pt : ComputableInPolyTime c7 E3 encBool := by unfold c7; fun_prop
set_option maxHeartbeats 1000000 in
theorem c8_pt : ComputableInPolyTime c8 E3 encBool := by unfold c8; fun_prop
set_option maxHeartbeats 1000000 in
theorem c9_pt : ComputableInPolyTime c9 E3 encBool := by unfold c9 inF outF cutCap; fun_prop
set_option maxHeartbeats 1000000 in
theorem c10_pt : ComputableInPolyTime c10 E3 encBool := by unfold c10 inF outF; fun_prop

/-- The check of a certificate. -/
def check (p : Problem.Instance × (List ℕ × List ℕ)) : Bool :=
  c1 p && c2 p && c3 p && c4 p && c5 p && c6 p && c7 p && c8 p && c9 p && c10 p

theorem check_pt : ComputableInPolyTime check E3 encBool := by
  unfold check
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and'
    (bool_and' (bool_and' c1_pt c2_pt) c3_pt) c4_pt) c5_pt) c6_pt) c7_pt) c8_pt) c9_pt) c10_pt

end Certificates

/-- Decoder of certificates. -/
def decW : Decoder encW := Decoder.nat.list.pair Decoder.nat.list

end MNMF
