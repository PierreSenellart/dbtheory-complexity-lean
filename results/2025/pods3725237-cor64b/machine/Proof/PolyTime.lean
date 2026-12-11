import Proof.Reduction
import Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Complexity.Reduction.Guard

/-!
# The reduction is polynomial-time

A regular expression is encoded by its preorder stream of tokens (`Spec.encRegex_apply`), so it
is computed in polynomial time as soon as its tokens are.
-/

namespace CRPQMin

open Turing.MultiTapeTM Cslib.Complexity Cslib.Logic.PL Problem

set_option linter.deprecated false

/-! ### Tokens -/

abbrev Tok := Unit ⊕ Unit ⊕ ℕ ⊕ Unit ⊕ Unit ⊕ Unit

/-- The encoding of tokens. -/
def encTok : Tok ↪ List Bool := Spec.encRegexTokenEncoding

def zeroT : Tok := Sum.inl ()
def epsT : Tok := Sum.inr (Sum.inl ())
def charT (a : ℕ) : Tok := Sum.inr (Sum.inr (Sum.inl a))
def plusT : Tok := Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
def compT : Tok := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
def starT : Tok := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))

/-- The preorder tokens of a regular expression. -/
def rtoks : RegularExpression ℕ → List Tok
  | .zero => [zeroT]
  | .epsilon => [epsT]
  | .char a => [charT a]
  | .plus P Q => plusT :: (rtoks P ++ rtoks Q)
  | .comp P Q => compT :: (rtoks P ++ rtoks Q)
  | .star P => starT :: rtoks P

theorem tokens_ofRE : ∀ r : RegularExpression ℕ, Spec.encRegex_tokens (Spec.Regex.ofRE r) = rtoks r
  | .zero => rfl
  | .epsilon => rfl
  | .char _ => rfl
  | .plus P Q => by
    rw [Spec.Regex.ofRE, Spec.encRegex_tokens.eq_4, tokens_ofRE P, tokens_ofRE Q, List.append_nil]
    rfl
  | .comp P Q => by
    rw [Spec.Regex.ofRE, Spec.encRegex_tokens.eq_5, tokens_ofRE P, tokens_ofRE Q, List.append_nil]
    rfl
  | .star P => by
    rw [Spec.Regex.ofRE, Spec.encRegex_tokens.eq_6, tokens_ofRE P, List.append_nil]
    rfl

theorem encRE_eq (r : RegularExpression ℕ) : Spec.encRE r = encList encTok (rtoks r) := by
  rw [← tokens_ofRE]
  exact Spec.encRegex_apply (Spec.Regex.ofRE r)

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem polyTime_of_rtoks {f : γ → RegularExpression ℕ}
    (h : ComputableInPolyTime (fun x => rtoks (f x)) encIn (encList encTok)) :
    ComputableInPolyTime f encIn Spec.encRE :=
  h.of_enc_eq fun x => encRE_eq (f x)

theorem charT_poly0 : ComputableInPolyTime charT encNat encTok := by
  unfold charT encTok
  exact (ComputableInPolyTime.sumInr _ _).comp
    ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _))

@[fun_prop] theorem charT_poly {a : γ → ℕ} (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => charT (a x)) encIn encTok := charT_poly0.comp ha

/-! ### Tokens of the constructions -/

def charsToks (S : List ℕ) : List Tok := S.flatMap (fun a => [plusT, charT a]) ++ [zeroT]
def patToks (sps : List (List ℕ)) : List Tok := sps.flatMap (fun S => compT :: charsToks S) ++ [epsT]
def sumToks (ts : List (List Tok)) : List Tok := ts.flatMap (fun t => plusT :: t) ++ [zeroT]

theorem rtoks_sumRE : ∀ rs : List (RegularExpression ℕ), rtoks (sumRE rs) = sumToks (rs.map rtoks)
  | [] => rfl
  | r :: rs => by
    simp only [sumRE, rtoks, sumToks, List.map_cons, List.flatMap_cons, rtoks_sumRE rs,
      List.cons_append, List.append_assoc]

theorem rtoks_charsRE (S : List ℕ) : rtoks (charsRE S) = charsToks S := by
  rw [charsRE, rtoks_sumRE, sumToks, charsToks, List.map_map]
  induction S with
  | nil => rfl
  | cons a S ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, Function.comp_apply] at ih ⊢
    rw [ih]; rfl

theorem rtoks_catRE : ∀ rs : List (RegularExpression ℕ),
    rtoks (catRE rs) = rs.flatMap (fun r => compT :: rtoks r) ++ [epsT]
  | [] => rfl
  | r :: rs => by
    simp only [catRE, rtoks, List.flatMap_cons, rtoks_catRE rs, List.cons_append,
      List.append_assoc]

theorem rtoks_patRE (L : ℕ) (sp : ℕ → List ℕ) :
    rtoks (patRE L sp) = patToks ((List.range L).map sp) := by
  rw [patRE, rtoks_catRE, patToks, List.flatMap_map, List.flatMap_map]
  simp only [rtoks_charsRE]

/-! ### Polynomial-time rules -/

@[fun_prop] theorem charsToks_poly {S : γ → List ℕ}
    (hS : ComputableInPolyTime S encIn (encList encNat)) :
    ComputableInPolyTime (fun x => charsToks (S x)) encIn (encList encTok) := by
  unfold charsToks; fun_prop

@[fun_prop] theorem patToks_poly {S : γ → List (List ℕ)}
    (hS : ComputableInPolyTime S encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => patToks (S x)) encIn (encList encTok) := by
  unfold patToks; fun_prop

@[fun_prop] theorem sumToks_poly {T : γ → List (List Tok)}
    (hT : ComputableInPolyTime T encIn (encList (encList encTok))) :
    ComputableInPolyTime (fun x => sumToks (T x)) encIn (encList encTok) := by
  unfold sumToks; fun_prop

@[fun_prop] theorem anySp_poly {n m p : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => anySp (n x) (m x) (p x)) encIn (encList encNat) := by
  unfold anySp bitsL marksL; fun_prop

/-! ### The pattern lists, round by round -/

def ovr (k a : ℕ) (S D : List ℕ) : List ℕ := if k = a then S else D
def ovlt (a k : ℕ) (S D : List ℕ) : List ℕ := if a < k then S else D
def blockL (n : ℕ) (fx fy : ℕ → List ℕ) (mk : List ℕ) : List (List ℕ) :=
  (List.range n).flatMap (fun k => [fx k, fy k]) ++ [mk]

@[fun_prop] theorem ovr_poly {k a : γ → ℕ} {S D : γ → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary)
    (hS : ComputableInPolyTime S encIn (encList encNat))
    (hD : ComputableInPolyTime D encIn (encList encNat)) :
    ComputableInPolyTime (fun x => ovr (k x) (a x) (S x) (D x)) encIn (encList encNat) := by
  unfold ovr; fun_prop

@[fun_prop] theorem ovlt_poly {k a : γ → ℕ} {S D : γ → List ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary)
    (hS : ComputableInPolyTime S encIn (encList encNat))
    (hD : ComputableInPolyTime D encIn (encList encNat)) :
    ComputableInPolyTime (fun x => ovlt (a x) (k x) (S x) (D x)) encIn (encList encNat) := by
  unfold ovlt; fun_prop

@[fun_prop] theorem marksL_poly {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun x => marksL (m x)) encIn (encList encNat) := by
  unfold marksL; fun_prop

@[fun_prop] theorem bitsL_poly : ComputableInPolyTime (fun _ : γ => bitsL) encIn (encList encNat) :=
  ComputableInPolyTime.const _

@[fun_prop] theorem blockL_poly {n : γ → ℕ} {fx fy : γ → ℕ → List ℕ} {mk : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hfx : ComputableInPolyTime (fun p : γ × ℕ => fx p.1 p.2) (encPair encIn encUnary)
      (encList encNat))
    (hfy : ComputableInPolyTime (fun p : γ × ℕ => fy p.1 p.2) (encPair encIn encUnary)
      (encList encNat))
    (hmk : ComputableInPolyTime mk encIn (encList encNat)) :
    ComputableInPolyTime (fun x => blockL (n x) (fx x) (fy x) (mk x)) encIn
      (encList (encList encNat)) := by
  unfold blockL; fun_prop

theorem map_range_eq_blockL {n : ℕ} {sp fx fy : ℕ → List ℕ} {mk : List ℕ}
    (hx : ∀ k < n, sp (2 * k) = fx k) (hy : ∀ k < n, sp (2 * k + 1) = fy k)
    (hm : sp (2 * n) = mk) : (List.range (2 * n + 1)).map sp = blockL n fx fy mk := by
  induction n generalizing mk with
  | zero => simp [blockL, ← hm]
  | succ n ih =>
    have := ih (fun k hk => hx k (by omega)) (fun k hk => hy k (by omega)) rfl
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.map_append, List.map_append, this]
    simp only [blockL, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    rw [hx n (by omega), hy n (by omega), ← hm]
    rfl

theorem map_range_twoSp (n : ℕ) (sp1 sp2 : ℕ → List ℕ) :
    (List.range (2 * (2 * n + 1))).map (twoSp n sp1 sp2) =
      (List.range (2 * n + 1)).map sp1 ++ (List.range (2 * n + 1)).map sp2 := by
  rw [show 2 * (2 * n + 1) = (2 * n + 1) + (2 * n + 1) by ring, List.range_add, List.map_append,
    List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p hp
    rw [List.mem_range] at hp
    simp [twoSp, hp]
  · apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, twoSp, if_neg (show ¬ (2 * n + 1 + p < 2 * n + 1) by omega),
      show 2 * n + 1 + p - (2 * n + 1) = p by omega]

/-! ### The patterns as round-by-round lists -/

section Patterns

variable (n m : ℕ)

theorem anyL_eq : (List.range (2 * n + 1)).map (anySp n m) =
    blockL n (fun _ => bitsL) (fun _ => bitsL) (marksL m) :=
  map_range_eq_blockL (fun k hk => by simp [anySp, show 2 * k < 2 * n by omega])
    (fun k hk => by simp [anySp, show 2 * k + 1 < 2 * n by omega]) (by simp [anySp])

theorem lastL_eq : (List.range (2 * n + 1)).map (lastSp n m) =
    blockL n (fun _ => [1]) (fun _ => bitsL) (marksL m) :=
  map_range_eq_blockL (fun k hk => by simp [lastSp, show 2 * k < 2 * n by omega])
    (fun k hk => by unfold lastSp anySp; split_ifs <;> first | rfl | omega)
    (by simp [lastSp, anySp])

theorem e0L_eq (i : ℕ) : (List.range (2 * n + 1)).map (e0Sp n m i) =
    blockL n (fun k => ovr k i [1] bitsL) (fun _ => bitsL) (ovr n i [1] (marksL m)) :=
  map_range_eq_blockL
    (fun k hk => by
      unfold e0Sp ovr anySp
      split_ifs <;> first | rfl | omega)
    (fun k hk => by unfold e0Sp anySp; split_ifs <;> first | rfl | omega)
    (by unfold e0Sp ovr anySp; split_ifs <;> first | rfl | omega)

theorem e1L_eq (i j b : ℕ) :
    (List.range (2 * (2 * n + 1))).map (twoSp n (e1Sp1 n m i j b) (e1Sp2 n m i b)) =
      blockL n (fun k => ovr k i [b] (ovr k j [0] bitsL)) (fun _ => bitsL)
          (ovr n i [b] (ovr n j [0] (marksL m))) ++
        blockL n (fun k => ovr k i [1 - b] bitsL) (fun _ => bitsL) (ovr n i [1 - b] (marksL m)) := by
  rw [map_range_twoSp]
  congr 1
  · refine map_range_eq_blockL (fun k hk => ?_) (fun k hk => ?_) ?_
    · unfold e1Sp1 ovr anySp
      split_ifs <;> first | rfl | omega
    · unfold e1Sp1 anySp
      split_ifs <;> first | rfl | omega
    · unfold e1Sp1 ovr anySp; split_ifs <;> first | rfl | omega
  · refine map_range_eq_blockL (fun k hk => ?_) (fun k hk => ?_) ?_
    · unfold e1Sp2 ovr anySp
      split_ifs <;> first | rfl | omega
    · unfold e1Sp2 anySp
      split_ifs <;> first | rfl | omega
    · unfold e1Sp2 ovr anySp; split_ifs <;> first | rfl | omega

theorem e2L_eq (i b : ℕ) :
    (List.range (2 * (2 * n + 1))).map (twoSp n (e2Sp1 n m i b) (e2Sp2 n m i b)) =
      blockL n (fun k => ovr k i [b] (ovlt i k [1] bitsL)) (fun _ => bitsL)
          (ovr n i [b] (marksL m)) ++
        blockL n (fun k => ovr k i [b] bitsL) (fun _ => bitsL) (ovr n i [b] (marksL m)) := by
  rw [map_range_twoSp]
  congr 1
  · refine map_range_eq_blockL (fun k hk => ?_) (fun k hk => ?_) ?_
    · unfold e2Sp1 ovr ovlt anySp
      split_ifs <;> first | rfl | omega
    · unfold e2Sp1 anySp
      split_ifs <;> first | rfl | omega
    · unfold e2Sp1 ovr anySp; split_ifs <;> first | rfl | omega
  · refine map_range_eq_blockL (fun k hk => ?_) (fun k hk => ?_) ?_
    · unfold e2Sp2 ovr anySp
      split_ifs <;> first | rfl | omega
    · unfold e2Sp2 anySp
      split_ifs <;> first | rfl | omega
    · unfold e2Sp2 ovr anySp; split_ifs <;> first | rfl | omega

theorem e3L_eq (i j b : ℕ) :
    (List.range (2 * (2 * n + 1))).map (twoSp n (e3Sp1 n m i j b) (e3Sp2 n m i b)) =
      blockL n (fun k => ovr k j [0] bitsL) (fun k => ovr k i [b] bitsL)
          (ovr n j [0] (marksL m)) ++
        blockL n (fun _ => bitsL) (fun k => ovr k i [1 - b] bitsL) (marksL m) := by
  rw [map_range_twoSp]
  congr 1
  · refine map_range_eq_blockL (fun k hk => ?_) (fun k hk => ?_) ?_
    · unfold e3Sp1 ovr anySp
      split_ifs <;> first | rfl | omega
    · unfold e3Sp1 ovr anySp
      split_ifs <;> first | rfl | omega
    · unfold e3Sp1 ovr anySp; split_ifs <;> first | rfl | omega
  · refine map_range_eq_blockL (fun k hk => ?_) (fun k hk => ?_) ?_
    · unfold e3Sp2 anySp
      split_ifs <;> first | rfl | omega
    · unfold e3Sp2 ovr anySp
      split_ifs <;> first | rfl | omega
    · unfold e3Sp2 anySp; split_ifs <;> first | rfl | omega

theorem e4L_eq (j q s : ℕ) : (List.range (2 * n + 1)).map (e4Sp n m j q s) =
    blockL n (fun k => ovr (2 * k) q [s] bitsL) (fun k => ovr (2 * k + 1) q [s] bitsL) [j + 2] :=
  map_range_eq_blockL
    (fun k hk => by
      unfold e4Sp ovr anySp
      split_ifs <;> first | rfl | omega)
    (fun k hk => by
      unfold e4Sp ovr anySp
      split_ifs <;> first | rfl | omega)
    (by simp [e4Sp])

end Patterns

/-! ### Tokens of the languages -/

def sigT (m : ℕ) : List Tok := starT :: charsToks (alphaL m)
def blkT (n m : ℕ) : List Tok := patToks (blockL n (fun _ => bitsL) (fun _ => bitsL) (marksL m))
def L1T (n m : ℕ) : List Tok :=
  compT :: ((starT :: blkT n m) ++ patToks (blockL n (fun _ => [1]) (fun _ => bitsL) (marksL m)))
def e0T (n m i : ℕ) : List Tok :=
  patToks (blockL n (fun k => ovr k i [1] bitsL) (fun _ => bitsL) (ovr n i [1] (marksL m)))
def e1T (n m i j b : ℕ) : List Tok :=
  patToks (blockL n (fun k => ovr k i [b] (ovr k j [0] bitsL)) (fun _ => bitsL)
          (ovr n i [b] (ovr n j [0] (marksL m))) ++
        blockL n (fun k => ovr k i [1 - b] bitsL) (fun _ => bitsL) (ovr n i [1 - b] (marksL m)))
def e2T (n m i b : ℕ) : List Tok :=
  patToks (blockL n (fun k => ovr k i [b] (ovlt i k [1] bitsL)) (fun _ => bitsL)
          (ovr n i [b] (marksL m)) ++
        blockL n (fun k => ovr k i [b] bitsL) (fun _ => bitsL) (ovr n i [b] (marksL m)))
def e3T (n m i j b : ℕ) : List Tok :=
  patToks (blockL n (fun k => ovr k j [0] bitsL) (fun k => ovr k i [b] bitsL)
          (ovr n j [0] (marksL m)) ++
        blockL n (fun _ => bitsL) (fun k => ovr k i [1 - b] bitsL) (marksL m))
def e4T (n j q s : ℕ) : List Tok :=
  patToks (blockL n (fun k => ovr (2 * k) q [s] bitsL) (fun k => ovr (2 * k + 1) q [s] bitsL)
    [j + 2])

def startT (n m : ℕ) : List (List Tok) :=
  (List.range n).map fun i => compT :: (e0T n m i ++ sigT m)

def midT (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) : List (List Tok) :=
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j =>
      if i < j then bitsL.flatMap fun b => [e1T n m i j b, e3T n m i j b] else []) ++
  ((List.range n).flatMap fun i => bitsL.map fun b => e2T n m i b) ++
  ((List.range m).flatMap fun j => (ψ.getD j []).map fun l =>
      e4T n j (GeneralizedGeography.lastIdx xs l.1) (if l.2 then 1 else 0))

def ErrT (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) : List Tok :=
  sumToks (startT n m ++
    (midT n m xs ψ).map fun t => compT :: ((compT :: ((starT :: blkT n m) ++ t)) ++ sigT m))

theorem rtoks_sigmaStar (m : ℕ) : rtoks (sigmaStar m) = sigT m := by
  simp only [sigmaStar, rtoks, rtoks_charsRE, sigT]

theorem rtoks_blkRE (n m : ℕ) : rtoks (blkRE n m) = blkT n m := by
  rw [blkRE, rtoks_patRE, anyL_eq]; rfl

theorem rtoks_L1RE (n m : ℕ) : rtoks (L1RE n m) = L1T n m := by
  simp only [L1RE, rtoks, rtoks_blkRE, rtoks_patRE, lastL_eq, L1T]

theorem midErrs_map (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) :
    (midErrs n m xs ψ).map rtoks = midT n m xs ψ := by
  simp only [midErrs, midT, List.map_append, List.map_flatMap]
  congr 1
  congr 1
  · refine List.flatMap_congr fun i _ => List.flatMap_congr fun j _ => ?_
    split_ifs
    · simp only [List.map_flatMap, List.map_cons, List.map_nil, rtoks_patRE, e1L_eq, e3L_eq,
        e1T, e3T]
    · rfl
  · refine List.flatMap_congr fun i _ => ?_
    simp only [List.map_map]
    refine List.map_congr_left fun b _ => ?_
    simp only [Function.comp_apply, rtoks_patRE, e2L_eq, e2T]
  · refine List.flatMap_congr fun j _ => ?_
    simp only [List.map_map]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply, rtoks_patRE, e4L_eq, e4T]
    cases l.2 <;> rfl

theorem rtoks_ErrRE (n m : ℕ) (xs : List ℕ) (ψ : CNF ℕ) :
    rtoks (ErrRE n m xs ψ) = ErrT n m xs ψ := by
  rw [ErrRE, rtoks_sumRE, ErrT, List.map_append, List.map_map, List.map_map, ← midErrs_map,
    List.map_map]
  congr 2
  · simp only [startErrs, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, rtoks, rtoks_patRE, e0L_eq, rtoks_sigmaStar, e0T]
  · refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, rtoks, rtoks_blkRE, rtoks_sigmaStar]

/-! ### Polynomial time of the token lists -/

section TokPoly

variable {n m i j b q s' : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
  (hm : ComputableInPolyTime m encIn encUnary) (hi : ComputableInPolyTime i encIn encUnary)
  (hj : ComputableInPolyTime j encIn encUnary) (hb : ComputableInPolyTime b encIn encUnary)
  (hq : ComputableInPolyTime q encIn encUnary) (hs : ComputableInPolyTime s' encIn encUnary)

include hm in
@[fun_prop] theorem sigT_poly : ComputableInPolyTime (fun x => sigT (m x)) encIn (encList encTok) := by
  unfold sigT alphaL; fun_prop

include hn hm in
@[fun_prop] theorem blkT_poly :
    ComputableInPolyTime (fun x => blkT (n x) (m x)) encIn (encList encTok) := by
  unfold blkT; fun_prop

include hn hm in
@[fun_prop] theorem L1T_poly :
    ComputableInPolyTime (fun x => L1T (n x) (m x)) encIn (encList encTok) := by
  unfold L1T
  have h1 : ComputableInPolyTime (fun x => starT :: blkT (n x) (m x)) encIn (encList encTok) := by
    fun_prop
  have h2 : ComputableInPolyTime (fun x => patToks (blockL (n x) (fun _ => [1]) (fun _ => bitsL)
      (marksL (m x)))) encIn (encList encTok) := patToks_poly (blockL_poly hn (by fun_prop)
        (by fun_prop) (by fun_prop))
  exact (ComputableInPolyTime.cons _).comp ((ComputableInPolyTime.const compT).prod
    ((ComputableInPolyTime.listAppend _).comp (h1.prod h2)))

include hn hm hi in
@[fun_prop] theorem e0T_poly :
    ComputableInPolyTime (fun x => e0T (n x) (m x) (i x)) encIn (encList encTok) := by
  unfold e0T; fun_prop

theorem append_poly {A B : γ → List (List ℕ)}
    (hA : ComputableInPolyTime A encIn (encList (encList encNat)))
    (hB : ComputableInPolyTime B encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => A x ++ B x) encIn (encList (encList encNat)) :=
  (ComputableInPolyTime.listAppend _).comp (hA.prod hB)

include hn hm hi hj in
@[fun_prop] theorem e1T_poly (b : ℕ) :
    ComputableInPolyTime (fun x => e1T (n x) (m x) (i x) (j x) b) encIn (encList encTok) := by
  unfold e1T
  refine patToks_poly (append_poly (blockL_poly hn ?_ ?_ ?_) (blockL_poly hn ?_ ?_ ?_)) <;> fun_prop

include hn hm hi in
@[fun_prop] theorem e2T_poly (b : ℕ) :
    ComputableInPolyTime (fun x => e2T (n x) (m x) (i x) b) encIn (encList encTok) := by
  unfold e2T
  refine patToks_poly (append_poly (blockL_poly hn ?_ ?_ ?_) (blockL_poly hn ?_ ?_ ?_)) <;> fun_prop

include hn hm hi hj in
@[fun_prop] theorem e3T_poly (b : ℕ) :
    ComputableInPolyTime (fun x => e3T (n x) (m x) (i x) (j x) b) encIn (encList encTok) := by
  unfold e3T
  refine patToks_poly (append_poly (blockL_poly hn ?_ ?_ ?_) (blockL_poly hn ?_ ?_ ?_)) <;> fun_prop

include hn hj hq hs in
@[fun_prop] theorem e4T_poly :
    ComputableInPolyTime (fun x => e4T (n x) (j x) (q x) (s' x)) encIn (encList encTok) := by
  unfold e4T; fun_prop

end TokPoly

/-! ### The languages from the input -/

theorem consT_poly {t : γ → List Tok} (c : Tok)
    (h : ComputableInPolyTime t encIn (encList encTok)) :
    ComputableInPolyTime (fun x => c :: t x) encIn (encList encTok) :=
  (ComputableInPolyTime.cons _).comp ((ComputableInPolyTime.const c).prod h)

theorem appT_poly {a b : γ → List Tok} (ha : ComputableInPolyTime a encIn (encList encTok))
    (hb : ComputableInPolyTime b encIn (encList encTok)) :
    ComputableInPolyTime (fun x => a x ++ b x) encIn (encList encTok) :=
  (ComputableInPolyTime.listAppend _).comp (ha.prod hb)

section Input

variable {n m : γ → ℕ} {xs : γ → List ℕ} {ψ : γ → CNF ℕ}
  (hn : ComputableInPolyTime n encIn encUnary) (hm : ComputableInPolyTime m encIn encUnary)
  (hxs : ComputableInPolyTime xs encIn (encList encNat))
  (hψ : ComputableInPolyTime ψ encIn (encList (encList (encPair encNat encBool))))

include hn hm in
theorem startT_poly :
    ComputableInPolyTime (fun x => startT (n x) (m x)) encIn (encList (encList encTok)) := by
  unfold startT; fun_prop

include hn hm in
theorem midT1_poly : ComputableInPolyTime (fun x => (List.range (n x)).flatMap fun i =>
    (List.range (n x)).flatMap fun j =>
      if i < j then bitsL.flatMap fun b => [e1T (n x) (m x) i j b, e3T (n x) (m x) i j b] else [])
    encIn (encList (encList encTok)) := by
  fun_prop

include hn hm in
theorem midT2_poly : ComputableInPolyTime (fun x => (List.range (n x)).flatMap fun i =>
    bitsL.map fun b => e2T (n x) (m x) i b) encIn (encList (encList encTok)) := by
  fun_prop

include hn hm hxs hψ in
theorem midT3_poly : ComputableInPolyTime (fun x => (List.range (m x)).flatMap fun j =>
    ((ψ x).getD j []).map fun l =>
      e4T (n x) j (GeneralizedGeography.lastIdx (xs x) l.1) (if l.2 then 1 else 0))
    encIn (encList (encList encTok)) := by
  fun_prop

include hn hm hxs hψ in
theorem midT_poly :
    ComputableInPolyTime (fun x => midT (n x) (m x) (xs x) (ψ x)) encIn
      (encList (encList encTok)) := by
  unfold midT
  exact (ComputableInPolyTime.listAppend _).comp
    (((ComputableInPolyTime.listAppend _).comp ((midT1_poly hn hm).prod (midT2_poly hn hm))).prod
      (midT3_poly hn hm hxs hψ))

include hn hm hxs hψ in
theorem ErrT_poly :
    ComputableInPolyTime (fun x => ErrT (n x) (m x) (xs x) (ψ x)) encIn (encList encTok) := by
  unfold ErrT
  have h1 := startT_poly hn hm
  have h2 := midT_poly hn hm hxs hψ
  have hn' := hn.comp (ComputableInPolyTime.fst encIn (encList encTok))
  have hm' := hm.comp (ComputableInPolyTime.fst encIn (encList encTok))
  have hf : ComputableInPolyTime (fun p : γ × List Tok =>
      compT :: ((compT :: ((starT :: blkT (n p.1) (m p.1)) ++ p.2)) ++ sigT (m p.1)))
      (encPair encIn (encList encTok)) (encList encTok) :=
    consT_poly compT (appT_poly (consT_poly compT (appT_poly (consT_poly starT
      (blkT_poly hn' hm')) (ComputableInPolyTime.snd _ _))) (sigT_poly hm'))
  have h3 : ComputableInPolyTime (fun x => (midT (n x) (m x) (xs x) (ψ x)).map fun t =>
      compT :: ((compT :: ((starT :: blkT (n x) (m x)) ++ t)) ++ sigT (m x))) encIn
      (encList (encList encTok)) := ComputableInPolyTime.mapWithInput h2 hf
  exact sumToks_poly ((ComputableInPolyTime.listAppend _).comp (h1.prod h3))

end Input

end CRPQMin
