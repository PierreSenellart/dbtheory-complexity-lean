import Proof.Dec
import Proof.NFAPoly

/-!
# The reduction is computable in polynomial time
-/

namespace Red

open Turing.MultiTapeTM Spec

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

abbrev encPat : List (List ℕ) ↪ List Bool := encList (encList encNat)

section Pats

@[fun_prop]
theorem bitsP_poly : ComputableInPolyTime bitsP encUnary encPat := by
  unfold bitsP; polytime

@[fun_prop]
theorem zeroP_poly : ComputableInPolyTime zeroP encUnary encPat := by
  unfold zeroP; polytime

@[fun_prop]
theorem oneP_poly : ComputableInPolyTime oneP encUnary encPat := by
  unfold oneP; polytime

@[fun_prop]
theorem headP_poly : ComputableInPolyTime headP encUnary encPat := by
  unfold headP; polytime

@[fun_prop]
theorem bitjP_poly (x : Bool) : ComputableInPolyTime (fun p : ℕ × ℕ => bitjP p.1 p.2 x)
    (encPair encUnary encUnary) encPat := by
  unfold bitjP; polytime

omit [DecidableEq Γ] in
@[fun_prop]
theorem cellP_poly (γ : Γ) : ComputableInPolyTime (fun cp => cellP cp γ) encPat encPat := by
  unfold cellP; polytime

omit [DecidableEq Γ] in
theorem cellP_bits_poly (γ : Γ) :
    ComputableInPolyTime (fun N => cellP (bitsP N) γ) encUnary encPat := by
  unfold cellP bitsP; polytime

omit [DecidableEq Γ] in
theorem cellP_zero_poly (γ : Γ) :
    ComputableInPolyTime (fun N => cellP (zeroP N) γ) encUnary encPat := by
  unfold cellP zeroP; polytime

omit [DecidableEq Γ] in
theorem cellP_one_poly (γ : Γ) :
    ComputableInPolyTime (fun N => cellP (oneP N) γ) encUnary encPat := by
  unfold cellP oneP; polytime

omit [DecidableEq Γ] in
theorem cellP_head_poly (γ : Γ) :
    ComputableInPolyTime (fun N => cellP (headP N) γ) encUnary encPat := by
  unfold cellP headP; polytime

omit [DecidableEq Γ] in
theorem cellP_bitj_poly (γ : Γ) (x : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => cellP (bitjP p.1 p.2 x) γ)
      (encPair encUnary encUnary) encPat := by
  unfold cellP bitjP; polytime

omit [DecidableEq Γ] in
theorem cellP_pair_poly (q : Γ × Γ) :
    ComputableInPolyTime (fun N => cellP (bitsP N) q.1 ++ cellP (bitsP N) q.2) encUnary encPat := by
  unfold cellP bitsP; polytime

theorem firstP_poly : ComputableInPolyTime (fun p : ℕ × ℕ => firstP p.1 p.2)
    (encPair encUnary encUnary) encPat := by
  unfold firstP; polytime

theorem lastP_poly : ComputableInPolyTime (fun p : ℕ × ℕ => lastP p.1 Γ p.2)
    (encPair encUnary encUnary) encPat := by
  unfold lastP anyCodeP; polytime

theorem overflowP_poly : ComputableInPolyTime (fun N => overflowP N Γ) encUnary encPat := by
  unfold overflowP oneP anyCodeP; polytime

theorem carryP_poly (x : Bool) : ComputableInPolyTime (fun p : ℕ × ℕ => carryP p.1 Γ p.2 x)
    (encPair encUnary encUnary) encPat := by
  unfold carryP anyCodeP; polytime

theorem nocarryP_poly (x : Bool) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => nocarryP p.1.1 Γ p.1.2 p.2 x)
      (encPair (encPair encUnary encUnary) encUnary) encPat := by
  unfold nocarryP anyCodeP; polytime

/-- The successor patterns of bit `j`. -/
def succJ (Γ : Type) [Fintype Γ] (N j : ℕ) : List (List (List ℕ)) :=
  (carryP N Γ j false :: (List.range j).map fun i => nocarryP N Γ j i false) ++
  (carryP N Γ j true :: (List.range j).map fun i => nocarryP N Γ j i true)

theorem succPats_eq (N : ℕ) : succPats N Γ = overflowP N Γ :: (List.range N).flatMap (succJ Γ N) := by
  unfold succPats succJ
  congr 1
  congr 1
  funext j
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append]

theorem succJ_poly : ComputableInPolyTime (fun p : ℕ × ℕ => succJ Γ p.1 p.2)
    (encPair encUnary encUnary) (encList encPat) := by
  have h1 := carryP_poly (Γ := Γ) false
  have h2 := carryP_poly (Γ := Γ) true
  have h3 := nocarryP_poly (Γ := Γ) false
  have h4 := nocarryP_poly (Γ := Γ) true
  unfold succJ; polytime

theorem succPats_poly : ComputableInPolyTime (fun N => succPats N Γ) encUnary (encList encPat) := by
  have h1 := overflowP_poly (Γ := Γ)
  have h2 := succJ_poly (Γ := Γ)
  simp only [succPats_eq]
  polytime

end Pats

section Errs

variable (rl : Rules Γ)

theorem fPats_poly : ComputableInPolyTime (fun N => fPats rl N) encUnary (encList encPat) := by
  have h1 := fun γ : Γ => cellP_bits_poly γ
  have h2 := fun q : Γ × Γ => cellP_pair_poly q
  have h3 := fun γ : Γ => cellP_zero_poly γ
  have h4 := fun γ : Γ => cellP_one_poly γ
  have h5 := firstP_poly
  have h6 := lastP_poly (Γ := Γ)
  have h7 := succPats_poly (Γ := Γ)
  unfold fPats
  polytime

theorem FN_poly : ComputableInPolyTime (fun N => FN rl N) encUnary encNFA := by
  have := fPats_poly rl
  unfold FN
  polytime

/-- One automaton of vertical errors. -/
noncomputable def gq (a b c d : Γ) (x : Bool) (N j : ℕ) : Problem.NFAData :=
  concat (chain (cellP (bitsP N) a ++ cellP (bitjP N j x) b ++ cellP (bitsP N) c))
    (concat noDlN (concat (chain [[5]]) (concat noDlN (chain (cellP (bitjP N j x) d)))))

theorem GN_eq (N j : ℕ) : GN rl N j = unionList ((badVL rl).flatMap fun q =>
    [gq q.1 q.2.1 q.2.2.1 q.2.2.2 false N j, gq q.1 q.2.1 q.2.2.1 q.2.2.2 true N j]) := by
  rfl

theorem gq_poly (a b c d : Γ) (x : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => gq a b c d x p.1 p.2) (encPair encUnary encUnary)
      encNFA := by
  have h1 := cellP_bitj_poly b x
  have h2 := cellP_bitj_poly d x
  have h3 := cellP_bits_poly a
  have h4 := cellP_bits_poly c
  unfold gq
  polytime

theorem GN_poly : ComputableInPolyTime (fun p : ℕ × ℕ => GN rl p.1 p.2)
    (encPair encUnary encUnary) encNFA := by
  have hq : ∀ q ∈ badVL rl, ComputableInPolyTime (fun p : ℕ × ℕ =>
      [gq q.1 q.2.1 q.2.2.1 q.2.2.2 false p.1 p.2, gq q.1 q.2.1 q.2.2.1 q.2.2.2 true p.1 p.2])
      (encPair encUnary encUnary) (encList encNFA) := by
    intro q _
    have h1 := gq_poly q.1 q.2.1 q.2.2.1 q.2.2.2 false
    have h2 := gq_poly q.1 q.2.1 q.2.2.1 q.2.2.2 true
    polytime
  have := unionList_polyTime.comp (ComputableInPolyTime.flatMapConst _ hq)
  simpa [Function.comp_def, GN_eq] using this

theorem LN_poly : ComputableInPolyTime (fun p : ℕ × ℕ => LN rl p.1 p.2)
    (encPair encUnary encUnary) encNFA := by
  have h1 := GN_poly rl
  have h2 := FN_poly rl
  unfold LN
  polytime

theorem restrict_poly : ComputableInPolyTime restrict encNFA encNFA := by
  unfold restrict; polytime

theorem Ls_poly : ComputableInPolyTime (fun N => (LsN rl N).map restrict) encUnary
    (encList encNFA) := by
  have h1 := LN_poly rl
  have h2 := restrict_poly
  unfold LsN
  polytime

end Errs

end Red

namespace Red

open Turing Turing.MultiTapeTM Spec

section K

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St] (tm : MultiTapeTM k Bool St)

/-- An optional Boolean from two Booleans. -/
def hOf (e b : Bool) : Option Bool := if e then none else some b

theorem head?_eq (x : List Bool) : x.head? = hOf x.isEmpty (x.headD false) := by
  cases x <;> rfl

/-- Initial cells, from the head of the input. -/
def mkC' (h : Option Bool) (s : InS) (inH wH : Bool) : Cell k St :=
  ⟨s, inH, fun _ => none, fun _ => wH, ⟨some tm.q₀, none, h, fun _ => none⟩⟩

theorem mkC_eq (x : List Bool) (s : InS) (inH wH : Bool) :
    mkC tm x s inH wH = mkC' tm x.head? s inH wH := rfl

/-- The input track from Booleans. -/
def inSB (e1 e2 e3 b : Bool) : InS := if e1 then .lend else if e2 then .rend else if e3 then .sym b else .out

theorem inSAt_eq (x : List Bool) (c : ℕ) :
    inSAt x c = inSB (decide (c = 1)) (decide (c = x.length + 2))
      (decide (2 ≤ c ∧ c ≤ x.length + 1)) (x.getD (c - 2) false) := by
  unfold inSAt inSB
  by_cases h1 : c = 1
  · simp [h1]
  by_cases h2 : c = x.length + 2
  · simp [h1, h2]
  by_cases h3 : 2 ≤ c ∧ c ≤ x.length + 1
  · rw [if_neg h1, if_neg h2, if_pos h3]
    simp [h1, h2, h3]
  · rw [if_neg h1, if_neg h2, if_neg h3]
    simp only [h1, h2, decide_false, Bool.false_eq_true, if_false]
    rw [if_neg (by simpa using h3)]

/-- Code pattern of an initial cell, by lookup. -/
noncomputable def LK (p : (Bool × Bool) × (Bool × Bool × Bool × Bool) × Bool) : List (List ℕ) :=
  wpat (code (mkC' tm (hOf p.1.1 p.1.2) (inSB p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2 false))

theorem LK_poly : ComputableInPolyTime (LK tm)
    (encPair (encPair encBool encBool) (encPair (encPair encBool (encPair encBool (encPair encBool encBool))) encBool))
    encPat := by
  polytime

/-- Code pattern of the first initial cell, by lookup. -/
noncomputable def LB (p : Bool × Bool) : List (List ℕ) :=
  wpat (code (mkC' tm (hOf p.1 p.2) .out false false))

theorem LB_poly : ComputableInPolyTime (LB tm) (encPair encBool encBool) encPat := by
  polytime

/-- The head of the input, as two Booleans. -/
def hpOf (x : List Bool) : Bool × Bool := (x.isEmpty, x.headD false)

/-- The key of initial cell `c + 1`. -/
def keyOf (x : List Bool) (c : ℕ) : (Bool × Bool × Bool × Bool) × Bool :=
  ((decide (c + 1 = 1), decide (c + 1 = x.length + 2),
    decide (2 ≤ c + 1 ∧ c + 1 ≤ x.length + 1), x.getD (c + 1 - 2) false), decide (c + 1 = 2))

@[fun_prop]
theorem hpOf_poly : ComputableInPolyTime hpOf encBits (encPair encBool encBool) := by
  unfold hpOf; polytime

@[fun_prop]
theorem keyOf_poly : ComputableInPolyTime (fun p : List Bool × ℕ => keyOf p.1 p.2)
    (encPair encBits encUnary)
    (encPair (encPair encBool (encPair encBool (encPair encBool encBool))) encBool) := by
  unfold keyOf; polytime

/-- The pattern of the explicit initial cells, in a form computable from the input. -/
noncomputable def initPat' (N : ℕ) (x : List Bool) : List (List ℕ) :=
  ([4] :: zeroP N ++ LB tm (hpOf x)) ++
  ((List.range (x.length + 2)).map fun c => [4] :: bitsP N ++ LK tm (hpOf x, keyOf x c)).flatten

theorem initPat_eq (N : ℕ) (x : List Bool) : initPat N (exL tm x) = initPat' tm N x := by
  unfold exL
  rw [show x.length + 3 = (x.length + 2) + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map]
  simp only [initPat, initPat', cellP, List.map_map]
  congr 1
  · simp only [LB, mkC_eq, head?_eq]
    rfl
  · congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, LK, mkC_eq, head?_eq, inSAt_eq]
    rfl

theorem initPat'_poly : ComputableInPolyTime (fun p : ℕ × List Bool => initPat' tm p.1 p.2)
    (encPair encUnary encBits) encPat := by
  have h1 := LK_poly tm
  have h2 := LB_poly tm
  unfold initPat'
  polytime

/-- Codes of the blank initial cell, by lookup. -/
noncomputable def CB (p : Bool × Bool) : Problem.NFAData :=
  codesN [mkC' tm (hOf p.1 p.2) .out false false]

/-- Codes of the head initial cell, by lookup. -/
noncomputable def CH (p : Bool × Bool) : Problem.NFAData :=
  codesN [mkC' tm (hOf p.1 p.2) .out false true]

theorem CB_poly : ComputableInPolyTime (CB tm) (encPair encBool encBool) encNFA := by polytime
theorem CH_poly : ComputableInPolyTime (CH tm) (encPair encBool encBool) encNFA := by polytime

/-- The automaton `K`, in a form computable from the input. -/
noncomputable def KF (N : ℕ) (x : List Bool) : Problem.NFAData :=
  union (concat (concat (chain (initPat' tm N x))
      (concat (star (concat (chain ([4] :: bitsP N)) (CB tm (hpOf x))))
        (concat (concat (chain ([4] :: headP N)) (CH tm (hpOf x)))
          (star (concat (chain ([4] :: bitsP N)) (CB tm (hpOf x)))))))
    (concat (midN N (Cell k St)) (finN N (finL (tmRules tm))))) (chain [[6]])

theorem K_eq (N : ℕ) (x : List Bool) :
    KN (tmRules tm) N (exL tm x) (gB tm x) (gH tm x) = KF tm N x := by
  simp only [KN, K0N, initN, cellN, KF, initPat_eq, CB, CH, gB, gH, mkC_eq, head?_eq, hpOf]

theorem midN_poly (Γ : Type) [Fintype Γ] [DecidableEq Γ] :
    ComputableInPolyTime (fun N => midN N Γ) encUnary encNFA := by
  unfold midN cellN; polytime

theorem finN_poly {Γ : Type} [Fintype Γ] [DecidableEq Γ] (fin : List Γ) :
    ComputableInPolyTime (fun N => finN N fin) encUnary encNFA := by
  unfold finN cellN; polytime

theorem KF_poly : ComputableInPolyTime (fun p : ℕ × List Bool => KF tm p.1 p.2)
    (encPair encUnary encBits) encNFA := by
  have h1 := initPat'_poly tm
  have h2 := CB_poly tm
  have h3 := CH_poly tm
  have h4 := midN_poly (Cell k St)
  have h5 := finN_poly (finL (tmRules tm))
  unfold KF
  polytime

theorem redM_eq (N : ℕ) (x : List Bool) :
    redM tm N x = delta 8 (restrict (KF tm N x)) ((LsN (tmRules tm) N).map restrict) := by
  rw [redM, redQ, K_eq]

theorem redM_poly : ComputableInPolyTime (fun p : ℕ × List Bool => redM tm p.1 p.2)
    (encPair encUnary encBits) Spec.enc := by
  have h1 := KF_poly tm
  have h2 := Ls_poly (tmRules tm)
  have h3 := restrict_poly
  have h4 : ComputableInPolyTime (fun p : Problem.NFAData × List Problem.NFAData => delta 8 p.1 p.2)
      (encPair encNFA (encList encNFA)) Spec.enc := by
    unfold delta allN Spec.enc; polytime
  simp only [redM_eq]
  polytime

end K

end Red
