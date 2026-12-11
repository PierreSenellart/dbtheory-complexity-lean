import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Classes.DP

open Turing.MultiTapeTM Cslib.Complexity

namespace Hard

/-- Tagging: `tg e v = 4 v + e`. -/
def tg (e v : ℕ) : ℕ := 4 * v + e

theorem tg_pt : ComputableInPolyTime (fun p : ℕ × ℕ => tg p.1 p.2) (encPair encNat encNat) encNat := by
  unfold tg; fun_prop

@[fun_prop] theorem tg_pt' {γ : Type} {enc : γ ↪ List Bool} {e v : γ → ℕ}
    (he : ComputableInPolyTime e enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => tg (e x) (v x)) enc encNat := tg_pt.comp (he.prod hv)

/-- The rigid target structure of a graph. -/
def tFacts (G : Graph) (E W e : ℕ) : List Problem.Fact :=
  G.vertices.map (fun v => (W, [tg e v])) ++ G.vertices.map (fun v => (tg e (v+1), [tg e v])) ++
  G.vertices.flatMap (fun u => (G.vertices.filter (fun v => G.adjBool u v)).map
    (fun v => (E, [tg e u, tg e v])))

/-- The `k`-clique source structure. -/
def sFacts (k E W e : ℕ) : List Problem.Fact :=
  (List.range k).map (fun i => (W, [tg e i])) ++
  (List.range k).flatMap (fun i => ((List.range k).filter (fun j => decide (j ≠ i))).map
    (fun j => (E, [tg e i, tg e j])))

/-- Per-variable markers. -/
def marks (k : ℕ) : List Problem.Fact := (List.range k).map (fun i => (tg 2 (i+1), [tg 3 i]))

def clampK (G : Graph) (k : ℕ) : ℕ :=
  ((List.range (G.vertices.length + 1)).filter (fun i => decide (i < k))).length

def noInst : Problem.Instance := ⟨⟨[0], []⟩, ⟨[0], []⟩, 0⟩

def p1 (G1 G2 : Graph) (k1 k2 : ℕ) : Problem.CQ :=
  ⟨[], tFacts G1 0 1 0 ++ sFacts k1 0 1 2 ++ tFacts G2 2 3 1 ++ sFacts k2 2 3 3⟩

def p2 (G1 G2 : Graph) (k2 : ℕ) : Problem.CQ :=
  ⟨[], tFacts G1 0 1 0 ++ tFacts G2 2 3 1 ++ sFacts k2 2 3 3 ++ marks k2⟩

def red (x : CliqueInstance × CliqueInstance) : Problem.Instance :=
  if x.2.m = 0 then noInst else
    ⟨p1 x.1.graph x.2.graph (clampK x.1.graph x.1.m) (clampK x.2.graph x.2.m),
     p2 x.1.graph x.2.graph (clampK x.2.graph x.2.m), clampK x.2.graph x.2.m⟩

/-! ### Polynomial time -/

theorem tFacts_pt : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ × ℕ) => tFacts p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encGraph (encPair encNat (encPair encNat encNat))) (encList Spec.encFact) := by
  unfold tFacts Spec.encFact
  fun_prop


theorem sFacts_pt1 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) =>
    (List.range p.1).map (fun i => (p.2.2.1, [tg p.2.2.2 i])))
    (encPair encUnary (encPair encNat (encPair encNat encNat))) (encList Spec.encFact) := by
  unfold Spec.encFact
  fun_prop

theorem sFacts_inner : ComputableInPolyTime (fun q : (ℕ × (ℕ × ℕ × ℕ)) × ℕ =>
    ((List.range q.1.1).filter (fun j => decide (j ≠ q.2))).map
      (fun j => (q.1.2.1, [tg q.1.2.2.2 q.2, tg q.1.2.2.2 j])))
    (encPair (encPair encUnary (encPair encNat (encPair encNat encNat))) encUnary)
    (encList Spec.encFact) := by
  unfold Spec.encFact
  fun_prop

theorem sFacts_pt : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ × ℕ) => sFacts p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encNat (encPair encNat encNat))) (encList Spec.encFact) := by
  unfold sFacts
  exact ComputableInPolyTime.listAppend' sFacts_pt1
    (ComputableInPolyTime.flatMapWithInput (by fun_prop) sFacts_inner)

theorem marks_pt : ComputableInPolyTime marks encUnary (encList Spec.encFact) := by
  unfold marks Spec.encFact
  fun_prop

theorem clampK_test : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.2 < q.1.2))
    (encPair (encPair encGraph encNat) encUnary) encBool := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encUnary encNat)
      encBool := by fun_prop
  exact h.comp ((ComputableInPolyTime.snd _ _).prod
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))

theorem clampK_list : ComputableInPolyTime (fun p : Graph × ℕ =>
    (List.range (p.1.vertices.length + 1)).filter (fun i => decide (i < p.2)))
    (encPair encGraph encNat) (encList encUnary) :=
  ComputableInPolyTime.filterWithInput (by fun_prop) clampK_test

theorem clampK_pt : ComputableInPolyTime (fun p : Graph × ℕ => clampK p.1 p.2)
    (encPair encGraph encNat) encUnary := by
  unfold clampK
  exact (ComputableInPolyTime.length_list encUnary).comp clampK_list

section comp
variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop] theorem tFacts_pt' {G : γ → Graph} {E W e : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph) (hE : ComputableInPolyTime E enc encNat)
    (hW : ComputableInPolyTime W enc encNat) (he : ComputableInPolyTime e enc encNat) :
    ComputableInPolyTime (fun x => tFacts (G x) (E x) (W x) (e x)) enc (encList Spec.encFact) :=
  tFacts_pt.comp (hG.prod (hE.prod (hW.prod he)))

@[fun_prop] theorem sFacts_pt' {k E W e : γ → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hE : ComputableInPolyTime E enc encNat)
    (hW : ComputableInPolyTime W enc encNat) (he : ComputableInPolyTime e enc encNat) :
    ComputableInPolyTime (fun x => sFacts (k x) (E x) (W x) (e x)) enc (encList Spec.encFact) :=
  sFacts_pt.comp (hk.prod (hE.prod (hW.prod he)))

@[fun_prop] theorem marks_pt' {k : γ → ℕ} (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => marks (k x)) enc (encList Spec.encFact) :=
  marks_pt.comp hk

@[fun_prop] theorem clampK_pt' {G : γ → Graph} {k : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph) (hk : ComputableInPolyTime k enc encNat) :
    ComputableInPolyTime (fun x => clampK (G x) (k x)) enc encUnary :=
  clampK_pt.comp (hG.prod hk)

theorem p1_pt' {G1 G2 : γ → Graph} {k1 k2 : γ → ℕ}
    (hG1 : ComputableInPolyTime G1 enc encGraph) (hG2 : ComputableInPolyTime G2 enc encGraph)
    (hk1 : ComputableInPolyTime k1 enc encUnary) (hk2 : ComputableInPolyTime k2 enc encUnary) :
    ComputableInPolyTime (fun x => p1 (G1 x) (G2 x) (k1 x) (k2 x)) enc Spec.encCQ := by
  unfold p1
  apply Spec.encCQ_mk_polyTime
  · fun_prop
  · fun_prop

theorem p2_pt' {G1 G2 : γ → Graph} {k2 : γ → ℕ}
    (hG1 : ComputableInPolyTime G1 enc encGraph) (hG2 : ComputableInPolyTime G2 enc encGraph)
    (hk2 : ComputableInPolyTime k2 enc encUnary) :
    ComputableInPolyTime (fun x => p2 (G1 x) (G2 x) (k2 x)) enc Spec.encCQ := by
  unfold p2
  apply Spec.encCQ_mk_polyTime
  · fun_prop
  · fun_prop

end comp

theorem red_pt : ComputableInPolyTime red (encPair encCliqueInstance encCliqueInstance) Spec.enc := by
  have hG1 : ComputableInPolyTime (fun x : CliqueInstance × CliqueInstance => x.1.graph)
    (encPair encCliqueInstance encCliqueInstance) encGraph := by fun_prop
  have hG2 : ComputableInPolyTime (fun x : CliqueInstance × CliqueInstance => x.2.graph)
    (encPair encCliqueInstance encCliqueInstance) encGraph := by fun_prop
  have hm1 : ComputableInPolyTime (fun x : CliqueInstance × CliqueInstance => x.1.m)
    (encPair encCliqueInstance encCliqueInstance) encNat := by fun_prop
  have hm2 : ComputableInPolyTime (fun x : CliqueInstance × CliqueInstance => x.2.m)
    (encPair encCliqueInstance encCliqueInstance) encNat := by fun_prop
  have hk1 := clampK_pt' hG1 hm1
  have hk2 := clampK_pt' hG2 hm2
  have hc : ComputableInPolyTime (fun x : CliqueInstance × CliqueInstance => decide (x.2.m = 0))
    (encPair encCliqueInstance encCliqueInstance) encBool := by fun_prop
  have hmain : ComputableInPolyTime (fun x : CliqueInstance × CliqueInstance =>
      (⟨p1 x.1.graph x.2.graph (clampK x.1.graph x.1.m) (clampK x.2.graph x.2.m),
       p2 x.1.graph x.2.graph (clampK x.2.graph x.2.m), clampK x.2.graph x.2.m⟩ :
        Problem.Instance)) (encPair encCliqueInstance encCliqueInstance) Spec.enc :=
    Spec.enc_mk_polyTime (p1_pt' hG1 hG2 hk1 hk2) (p2_pt' hG1 hG2 hk2)
      ((show ComputableInPolyTime (fun n : ℕ => n) encUnary encNat by fun_prop).comp hk2)
  have h := ComputableInPolyTime.ite hc (ComputableInPolyTime.const noInst) hmain
  have heq : red = fun x : CliqueInstance × CliqueInstance =>
      if decide (x.2.m = 0) = true then noInst else
      (⟨p1 x.1.graph x.2.graph (clampK x.1.graph x.1.m) (clampK x.2.graph x.2.m),
       p2 x.1.graph x.2.graph (clampK x.2.graph x.2.m), clampK x.2.graph x.2.m⟩ :
        Problem.Instance) := by
    funext x; simp only [red, decide_eq_true_eq]
  rw [heq]; exact h

end Hard
