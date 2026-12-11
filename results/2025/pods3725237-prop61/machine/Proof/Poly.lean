import Proof.Final
import CslibFrontier.Tactic.PolyTime

/-! # Polynomial-time certificates of the automata -/

namespace Proof

open Problem Turing.MultiTapeTM

/-- The letters allowed by a bit constraint. -/
def optPat : Option Bool → List ℕ
  | none => [0, 1]
  | some b => [bitN b]

theorem bpat_eq (bc : List (Option Bool)) : bpat bc = bc.map optPat := rfl

section Comp

variable {α : Type} {e : α ↪ List Bool}

@[fun_prop] theorem chain_comp {f : α → List (List ℕ)}
    (hf : ComputableInPolyTime f e (encList (encList encNat))) :
    ComputableInPolyTime (fun a => chain (f a)) e Spec.encNFA := chain_polyTime.comp hf

@[fun_prop] theorem union_comp {f : α → List NFAData}
    (hf : ComputableInPolyTime f e (encList Spec.encNFA)) :
    ComputableInPolyTime (fun a => union (f a)) e Spec.encNFA := union_polyTime.comp hf

@[fun_prop] theorem plus_comp {f : α → NFAData} (hf : ComputableInPolyTime f e Spec.encNFA) :
    ComputableInPolyTime (fun a => plus (f a)) e Spec.encNFA := plus_polyTime.comp hf

@[fun_prop] theorem concat_comp {f g : α → NFAData} (hf : ComputableInPolyTime f e Spec.encNFA)
    (hg : ComputableInPolyTime g e Spec.encNFA) :
    ComputableInPolyTime (fun a => Proof.concat (f a) (g a)) e Spec.encNFA := by
  have hp : ComputableInPolyTime (fun a => (f a, g a)) e (encPair Spec.encNFA Spec.encNFA) := by
    polytime
  have hc := concat_polyTime
  polytime

end Comp

/-- Cells with code among `cs` and address pattern `ap`. -/
def cellNFAc (cs : List (List Bool)) (ap : List (List ℕ)) : NFAData :=
  union (cs.map fun c => chain ([2] :: (c.map (fun b => if b then [1] else [0]) ++ ap)))

theorem cellNFA_eq (cs : List (List Bool)) (bc : List (Option Bool)) :
    cellNFA cs bc = cellNFAc cs (bc.map optPat) := by
  simp only [cellNFA, cellNFAc, cellPat, bpat_eq, List.map_append, List.map_map]
  congr 1; apply List.map_congr_left; intro c _
  congr 3; apply List.map_congr_left; intro b _
  cases b <;> rfl

theorem cellPatc_polyTime :
    ComputableInPolyTime (fun p : List Bool × List (List ℕ) =>
      [2] :: (p.1.map (fun b => if b then [1] else [0]) ++ p.2))
      (encPair encBits (encList (encList encNat))) (encList (encList encNat)) := by
  polytime

@[fun_prop] theorem cellNFAc_polyTime :
    ComputableInPolyTime (fun p : List (List Bool) × List (List ℕ) => cellNFAc p.1 p.2)
      (encPair (encList encBits) (encList (encList encNat))) Spec.encNFA := by
  unfold cellNFAc
  have h1 : ComputableInPolyTime (fun p : List Bool × List (List ℕ) =>
      chain ([2] :: (p.1.map (fun b => if b then [1] else [0]) ++ p.2)))
      (encPair encBits (encList (encList encNat))) Spec.encNFA :=
    chain_polyTime.comp cellPatc_polyTime
  have h2 : ComputableInPolyTime (fun p : List (List Bool) × List (List ℕ) =>
      p.1.map fun c => chain ([2] :: (c.map (fun b => if b then [1] else [0]) ++ p.2)))
      (encPair (encList encBits) (encList (encList encNat))) (encList Spec.encNFA) := by
    polytime
  exact union_polyTime.comp h2

@[fun_prop] theorem cellNFAc_comp {α : Type} {enc : α ↪ List Bool} {f : α → List (List Bool)}
    {g : α → List (List ℕ)} (hf : ComputableInPolyTime f enc (encList encBits))
    (hg : ComputableInPolyTime g enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => cellNFAc (f a) (g a)) enc Spec.encNFA := by
  have hp : ComputableInPolyTime (fun a => (f a, g a)) enc
      (encPair (encList encBits) (encList (encList encNat))) := by
    polytime
  have hc := cellNFAc_polyTime
  polytime

/-! ## Address patterns -/

theorem pat_map (N : ℕ) (f : ℕ → Option Bool) :
    (pat N f).map optPat = (List.range N).map fun i => optPat (f i) := by
  simp [pat]

/-- Any address. -/
def anyP (N : ℕ) : List (List ℕ) := (List.range N).map fun _ => [0, 1]
/-- Bit `j` is `b`. -/
def bitjP (N j : ℕ) (b : Bool) : List (List ℕ) :=
  (List.range N).map fun i => if i = j then [if b then 1 else 0] else [0, 1]
/-- Bits below `i` are one and bit `i` is `b`. -/
def inc1P (N i : ℕ) (b : Bool) : List (List ℕ) :=
  (List.range N).map fun l => if l < i then [1] else if l = i then [if b then 1 else 0] else [0, 1]
/-- Bit `l` is zero and bit `i` is `b`. -/
def inc2P (N i l : ℕ) (b : Bool) : List (List ℕ) :=
  (List.range N).map fun m => if m = l then [0] else if m = i then [if b then 1 else 0] else [0, 1]
/-- A constant address. -/
def constP (N : ℕ) (b : Bool) : List (List ℕ) := (List.range N).map fun _ => [if b then 1 else 0]
/-- The address `2 ^ (N - 1) - 1`. -/
def m0P (N : ℕ) : List (List ℕ) := (List.range N).map fun i => [if i + 1 < N then 1 else 0]

theorem anyA_map (N : ℕ) : (anyA N).map optPat = anyP N := by
  simp [anyA, pat_map, anyP, optPat]
theorem bitj_map (N j : ℕ) (b : Bool) : (bitj N j b).map optPat = bitjP N j b := by
  simp only [bitj, pat_map, bitjP]
  congr 1; funext i; split <;> simp [optPat, bitN]
theorem inc1_map (N i : ℕ) (b : Bool) : (inc1 N i b).map optPat = inc1P N i b := by
  simp only [inc1, pat_map, inc1P]
  congr 1; funext l; split
  · simp [optPat, bitN]
  · split <;> simp [optPat, bitN]
theorem inc2_map (N i l : ℕ) (b : Bool) : (inc2 N i l b).map optPat = inc2P N i l b := by
  simp only [inc2, pat_map, inc2P]
  congr 1; funext m; split
  · simp [optPat, bitN]
  · split <;> simp [optPat, bitN]
theorem const_map (N : ℕ) (b : Bool) : (pat N fun _ => some b).map optPat = constP N b := by
  simp [pat_map, constP, optPat, bitN]
theorem fixedA_map (N : ℕ) : (fixedA N (2 ^ (N - 1) - 1)).map optPat = m0P N := by
  simp only [fixedA, pat_map, m0P]
  congr 1; funext i
  simp only [optPat, bitN, Nat.testBit_two_pow_sub_one]
  by_cases h : i + 1 < N <;> simp [h] <;> omega

@[fun_prop] theorem anyP_polyTime : ComputableInPolyTime anyP encUnary (encList (encList encNat)) := by
  unfold anyP; polytime
@[fun_prop] theorem bitjP_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ × Bool => bitjP p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encBool)) (encList (encList encNat)) := by
  unfold bitjP; polytime
@[fun_prop] theorem inc1P_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ × Bool => inc1P p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encBool)) (encList (encList encNat)) := by
  unfold inc1P; polytime
@[fun_prop] theorem inc2P_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × Bool => inc2P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary encBool))) (encList (encList encNat)) := by
  unfold inc2P; polytime
@[fun_prop] theorem constP_polyTime : ComputableInPolyTime (fun p : ℕ × Bool => constP p.1 p.2)
    (encPair encUnary encBool) (encList (encList encNat)) := by
  unfold constP; polytime
@[fun_prop] theorem m0P_polyTime : ComputableInPolyTime m0P encUnary (encList (encList encNat)) := by
  unfold m0P; polytime

end Proof

namespace Proof

open Problem Turing.MultiTapeTM

@[fun_prop] theorem loopThen_comp {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f e (encList encNat)) (hg : ComputableInPolyTime g e encNat) :
    ComputableInPolyTime (fun a => loopThen (f a) (g a)) e Spec.encNFA := by
  have hp : ComputableInPolyTime (fun a => (f a, g a)) e (encPair (encList encNat) encNat) := by
    polytime
  have hc := loopThen_polyTime
  polytime

/-- The code part of a cell pattern. -/
def codeP (c : List Bool) : List (List ℕ) := c.map fun b => if b then [1] else [0]

@[fun_prop] theorem codeP_polyTime : ComputableInPolyTime codeP encBits (encList (encList encNat)) := by
  unfold codeP; polytime

theorem bpat_code_append (c : List Bool) (bc : List (Option Bool)) :
    bpat (c.map some ++ bc) = codeP c ++ bc.map optPat := by
  simp only [bpat_eq, List.map_append, List.map_map, codeP]
  congr 1; apply List.map_congr_left; intro b _; cases b <;> rfl

/-- `gPiece` in computational form. -/
def gPieceC (N j : ℕ) (q : List Bool × List Bool × List Bool × List Bool) (b : Bool) : NFAData :=
  concat (cellNFAc [q.1] (anyP N)) (concat (cellNFAc [q.2.1] (bitjP N j b))
    (concat (cellNFAc [q.2.2.1] (anyP N)) (concat (loopThen nonSep 3)
      (concat (loopThen nonSep 2) (chain (codeP q.2.2.2 ++ bitjP N j b))))))

theorem gPiece_eq (N j : ℕ) (q : List Bool × List Bool × List Bool × List Bool) (b : Bool) :
    Sys.gPiece N j q b = gPieceC N j q b := by
  simp only [Sys.gPiece, gPieceC, cellNFA_eq, anyA_map, bitj_map, bpat_code_append]

@[fun_prop] theorem gPieceC_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool × List Bool × List Bool) × Bool =>
      gPieceC p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encBits (encPair encBits (encPair encBits encBits))) encBool))
      Spec.encNFA := by
  unfold gPieceC nonSep
  polytime

end Proof

namespace Proof

open Problem Turing.MultiTapeTM

/-- `GNFA` in computational form. -/
def GC (qs : List (List Bool × List Bool × List Bool × List Bool)) (N j : ℕ) : NFAData :=
  union (qs.flatMap fun q => [false, true].map fun b => gPieceC N j q b)

theorem GNFA_eq (S : Sys) (N j : ℕ) : S.GNFA N j = GC S.badQuadCodes N j := by
  simp only [Sys.GNFA, GC, gPiece_eq]

theorem GC_polyTime (qs : List (List Bool × List Bool × List Bool × List Bool)) :
    ComputableInPolyTime (fun p : ℕ × ℕ => GC qs p.1 p.2) (encPair encUnary encUnary) Spec.encNFA := by
  unfold GC
  apply union_comp
  apply ComputableInPolyTime.flatMapConst
  intro q _
  have h := gPieceC_polyTime
  polytime

/-- `F1NFA` in computational form. -/
def F1C (ac : List (List Bool)) (N : ℕ) : NFAData :=
  union ((List.range N).flatMap fun i =>
    ([false, true].map fun b => concat (cellNFAc ac (inc1P N i b)) (cellNFAc ac (bitjP N i b))) ++
    ((List.range i).flatMap fun l => [false, true].map fun b =>
      concat (cellNFAc ac (inc2P N i l b)) (cellNFAc ac (bitjP N i (!b)))))

/-- `FNFA` in computational form. -/
def FC (ac nwc bc : List (List Bool)) (pcs : List (List Bool × List Bool)) (N : ℕ) : NFAData :=
  union [F1C ac N, cellNFAc nwc (constP N true),
    union (pcs.map fun p => concat (cellNFAc [p.1] (anyP N)) (cellNFAc [p.2] (anyP N))),
    cellNFAc bc (anyP N)]

theorem FNFA_eq (S : Sys) (N : ℕ) : S.FNFA N = FC (S.codes S.allT) (S.codes S.nonwallT)
    (S.codes S.badCells) (S.badPairs.map fun p => (S.code p.1, S.code p.2)) N := by
  simp only [Sys.FNFA, FC, F1C, Sys.F1NFA, Sys.F2NFA, Sys.F3NFA, Sys.F4NFA, cellNFA_eq, anyA_map,
    bitj_map, inc1_map, inc2_map, const_map]

theorem FC_polyTime (ac nwc bc : List (List Bool)) (pcs : List (List Bool × List Bool)) :
    ComputableInPolyTime (FC ac nwc bc pcs) encUnary Spec.encNFA := by
  have h1 : ComputableInPolyTime (F1C ac) encUnary Spec.encNFA := by
    unfold F1C
    apply union_comp
    apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    · polytime
    · have hin : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).flatMap fun l =>
          [false, true].map fun b => concat (cellNFAc ac (inc2P p.1 p.2 l b))
            (cellNFAc ac (bitjP p.1 p.2 (!b)))) (encPair encUnary encUnary) (encList Spec.encNFA) := by
        apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
        · polytime
        · apply ComputableInPolyTime.mapConst
          intro b _
          polytime
      have hout : ComputableInPolyTime (fun p : ℕ × ℕ => [false, true].map fun b =>
          concat (cellNFAc ac (inc1P p.1 p.2 b)) (cellNFAc ac (bitjP p.1 p.2 b)))
          (encPair encUnary encUnary) (encList Spec.encNFA) := by
        apply ComputableInPolyTime.mapConst
        intro b _
        polytime
      exact ComputableInPolyTime.listAppend' hout hin
  have h3 : ComputableInPolyTime (fun N : ℕ => union (pcs.map fun p =>
      concat (cellNFAc [p.1] (anyP N)) (cellNFAc [p.2] (anyP N)))) encUnary Spec.encNFA := by
    apply union_comp
    apply ComputableInPolyTime.mapConst
    intro p _
    polytime
  unfold FC
  polytime

/-- `Lj` in computational form. -/
def LC (qs : List (List Bool × List Bool × List Bool × List Bool)) (ac nwc bc : List (List Bool))
    (pcs : List (List Bool × List Bool)) (N j : ℕ) : NFAData :=
  union [GC qs N j, FC ac nwc bc pcs N, dolNFA j]

theorem LC_polyTime (qs : List (List Bool × List Bool × List Bool × List Bool))
    (ac nwc bc : List (List Bool)) (pcs : List (List Bool × List Bool)) :
    ComputableInPolyTime (fun p : ℕ × ℕ => LC qs ac nwc bc pcs p.1 p.2)
      (encPair encUnary encUnary) Spec.encNFA := by
  have h1 := GC_polyTime qs
  have h2 := FC_polyTime ac nwc bc pcs
  unfold LC dolNFA
  polytime

end Proof

namespace Proof

open Problem Turing.MultiTapeTM

/-- The first-row cells describing the input. -/
def preC (N : ℕ) (pcs : List (List Bool)) : NFAData :=
  chain (([2] :: (codeP (pcs.headD []) ++ m0P N)) ++
    pcs.tail.flatMap fun c => [2] :: (codeP c ++ anyP N))

/-- `KNFA` in computational form. -/
def KC (cw ct : List Bool) (nwc accc : List (List Bool)) (N : ℕ) (pcs : List (List Bool)) :
    NFAData :=
  union [concat (concat (cellNFAc [cw] (constP N false)) (concat (plus (cellNFAc [ct] (anyP N)))
      (concat (preC N pcs) (concat (plus (cellNFAc [ct] (anyP N)))
        (concat (cellNFAc [cw] (constP N true)) sepNFA)))))
    (concat (cellNFAc [cw] (constP N false)) (concat (cellNFAc accc (anyP N))
      (concat (plus (cellNFAc nwc (anyP N))) (concat (cellNFAc [cw] (constP N true)) sepNFA)))),
    concat (concat (cellNFAc [cw] (constP N false)) (concat (plus (cellNFAc [ct] (anyP N)))
      (concat (preC N pcs) (concat (plus (cellNFAc [ct] (anyP N)))
        (concat (cellNFAc [cw] (constP N true)) sepNFA)))))
    (concat (plus (concat (cellNFAc [cw] (constP N false)) (concat (plus (cellNFAc nwc (anyP N)))
        (concat (cellNFAc [cw] (constP N true)) sepNFA))))
      (concat (cellNFAc [cw] (constP N false)) (concat (cellNFAc accc (anyP N))
        (concat (plus (cellNFAc nwc (anyP N))) (concat (cellNFAc [cw] (constP N true)) sepNFA)))))]

theorem KNFA_eq (S : Sys) (N : ℕ) (pcs : List (List Bool)) :
    S.KNFA N (2 ^ (N - 1) - 1) pcs =
      KC (S.code S.wall) (S.code S.tout) (S.codes S.nonwallT) (S.codes S.accT) N pcs := by
  simp only [Sys.KNFA, Sys.row0NFA, Sys.rowfNFA, Sys.rowNFA, Sys.wall0NFA, Sys.wall1NFA,
    Sys.endNFA, Sys.cellsNFA, Sys.preNFA, cellNFA_eq, zerosA, onesA, const_map, anyA_map,
    cellPat, bpat_code_append, fixedA_map, KC, preC, Sys.codes, List.map_cons, List.map_nil,
    List.cons_append]

theorem preC_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => preC p.1 p.2)
      (encPair encUnary (encList encBits)) Spec.encNFA := by
  unfold preC
  apply chain_comp
  have h1 : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
      p.2.tail.flatMap fun c => [2] :: (codeP c ++ anyP p.1))
      (encPair encUnary (encList encBits)) (encList (encList encNat)) := by
    apply ComputableInPolyTime.flatMapWithInput (encA := encBits)
    · polytime
    · polytime
  have h2 : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
      [2] :: (codeP (p.2.headD []) ++ m0P p.1))
      (encPair encUnary (encList encBits)) (encList (encList encNat)) := by
    polytime
  exact ComputableInPolyTime.listAppend' h2 h1

theorem KC_polyTime (cw : List Bool) (nwc accc : List (List Bool)) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List (List Bool) => KC cw p.1 nwc accc p.2.1 p.2.2)
      (encPair encBits (encPair encUnary (encList encBits))) Spec.encNFA := by
  have hpre : ComputableInPolyTime (fun p : List Bool × ℕ × List (List Bool) => preC p.2.1 p.2.2)
      (encPair encBits (encPair encUnary (encList encBits))) Spec.encNFA := by
    have := preC_polyTime
    polytime
  have hsep : ComputableInPolyTime (fun _ : List Bool × ℕ × List (List Bool) => sepNFA)
      (encPair encBits (encPair encUnary (encList encBits))) Spec.encNFA :=
    ComputableInPolyTime.const _
  unfold KC
  polytime

end Proof
