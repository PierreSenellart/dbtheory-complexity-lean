import Proof.Rainworm.Proof.Correct
import Proof.Rainworm.Spec

/-!
# Computability of the reduction

The input-dependent part of the instruction set is computed primitive recursively from the
input, for the coding of instructions of `RainwormSpec`.
-/

namespace RW.Sim

open Rainworm

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

attribute [local instance] RainwormSpec.denumerableInstr RainwormSpec.primcodableInstr RainwormSpec.primcodable

theorem primrec_codeToInstr : Primrec RainwormSpec.codeToInstr := by
  refine Primrec.encode_iff.1 ?_
  refine (Primrec.encode (α := RainwormSpec.InstrCode)).of_eq fun x => ?_
  change _ = Encodable.encode (RainwormSpec.instrEquiv (RainwormSpec.instrEquiv.symm x))
  rw [Equiv.apply_symm_apply]

theorem primrec_d4 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => Instr.d4 t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  (primrec_codeToInstr.comp (Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))))).of_eq fun t => rfl
theorem primrec_d4' : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => Instr.d4' t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  (primrec_codeToInstr.comp (Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))))).of_eq fun t => rfl
theorem primrec_d6 : Primrec (fun t : ℕ × ℕ × ℕ => Instr.d6 t.1 t.2.1 t.2.2) :=
  (primrec_codeToInstr.comp (Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))))))))).of_eq fun t => rfl
theorem primrec_d6' : Primrec (fun t : ℕ × ℕ × ℕ => Instr.d6' t.1 t.2.1 t.2.2) :=
  (primrec_codeToInstr.comp (Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))))))))).of_eq fun t => rfl
theorem primrec_d7 : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => Instr.d7 t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  (primrec_codeToInstr.comp (Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id))))))))))).of_eq fun t => rfl
theorem primrec_d7' : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => Instr.d7' t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  (primrec_codeToInstr.comp (Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInl.comp Primrec.id)))))))))))).of_eq fun t => rfl
theorem primrec_d8 : Primrec (fun t : ℕ × ℕ => Instr.d8 t.1 t.2) :=
  (primrec_codeToInstr.comp (Primrec.option_some.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.id)))))))))))).of_eq fun t => rfl

section

variable {α : Type} [Primcodable α]

theorem pr_d4 {a b c d : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hd : Primrec d) : Primrec fun x => Instr.d4 (a x) (b x) (c x) (d x) :=
  primrec_d4.comp (ha.pair (hb.pair (hc.pair hd)))
theorem pr_d4' {a b c d : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hd : Primrec d) : Primrec fun x => Instr.d4' (a x) (b x) (c x) (d x) :=
  primrec_d4'.comp (ha.pair (hb.pair (hc.pair hd)))
theorem pr_d6 {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => Instr.d6 (a x) (b x) (c x) :=
  primrec_d6.comp (ha.pair (hb.pair hc))
theorem pr_d6' {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => Instr.d6' (a x) (b x) (c x) :=
  primrec_d6'.comp (ha.pair (hb.pair hc))
theorem pr_d7 {a b c d : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hd : Primrec d) : Primrec fun x => Instr.d7 (a x) (b x) (c x) (d x) :=
  primrec_d7.comp (ha.pair (hb.pair (hc.pair hd)))
theorem pr_d7' {a b c d : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c)
    (hd : Primrec d) : Primrec fun x => Instr.d7' (a x) (b x) (c x) (d x) :=
  primrec_d7'.comp (ha.pair (hb.pair (hc.pair hd)))
theorem pr_d8 {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => Instr.d8 (a x) (b x) :=
  primrec_d8.comp (ha.pair hb)

theorem pr_cons {f : α → Instr} {g : α → List Instr} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x :: g x :=
  Primrec.list_cons.comp hf hg

theorem pr_npair {a b : α → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => Nat.pair (a x) (b x) :=
  Primrec₂.natPair.comp ha hb

theorem pr_2x1 {a : α → ℕ} (ha : Primrec a) : Primrec fun x => 2 * a x + 1 :=
  Primrec.nat_double_succ.comp ha

theorem pr_2x2 {a : α → ℕ} (ha : Primrec a) : Primrec fun x => 2 * a x + 2 :=
  Primrec.succ.comp (Primrec.nat_double_succ.comp ha)

end


variable {Γ Λ : Type} [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Fintype Λ] [DecidableEq Λ]
  [Inhabited Λ] [Primcodable Γ]

open Letter Mode

noncomputable def eU (Λ : Type) [Fintype Λ] (x : Γ) : ℕ := eC ((x, default, none) : Cell Γ Λ)
noncomputable def eH (Λ : Type) [Fintype Λ] [Inhabited Λ] (x : Γ) : ℕ :=
  eC ((x, default, some (default, true)) : Cell Γ Λ)

noncomputable def Uc (Λ : Type) [Fintype Λ] (l : List Γ) (j : ℕ) : ℕ :=
  2 * eU Λ (l.reverse.getI j) + 2
noncomputable def Hc (Λ : Type) [Fintype Λ] [Inhabited Λ] (l : List Γ) (j : ℕ) : ℕ :=
  2 * eH Λ (l.reverse.getI j) + 2
noncomputable def Nc (Λ : Type) [Fintype Λ] [Inhabited Λ] (l : List Γ) (j : ℕ) : ℕ :=
  if j + 2 = l.length then Hc Λ l (j + 1) else 2 * (j + 1) + 1
noncomputable def F0 (Γ Λ : Type) [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ] : ℕ :=
  2 * eC ((default, default, some (default, false)) : Cell Γ Λ) + 2
noncomputable def Fc (Λ : Type) [Fintype Λ] [Inhabited Λ] (l : List Γ) : ℕ :=
  if l.length = 0 then F0 Γ Λ else if l.length = 1 then Hc Λ l 0 else 1
noncomputable def cellCodes (Γ Λ : Type) [Fintype Γ] [Fintype Λ] : List ℕ :=
  (allCells : List (Cell Γ Λ)).map fun c => 2 * eC c + 2

def blk1 (U N j : ℕ) : List Instr :=
  [.d4 0 0 (2 * j + 1) (2 * j + 1), .d4' 0 0 (2 * j + 1) (2 * j + 1),
   .d6' 0 (Nat.pair (2 * j + 1) 0) (2 * j + 1), .d6 0 (Nat.pair (2 * j + 1) 0) (2 * j + 1),
   .d7 (Nat.pair N 0) (Nat.pair (2 * j + 1) 0) 0 U, .d7' (Nat.pair (2 * j + 1) 0) (Nat.pair N 0) U 0,
   .d8 (Nat.pair (2 * j + 1) 0) (2 * j + 1)]

def blk3 (j x : ℕ) : List Instr :=
  [.d7 (Nat.pair (2 * j + 1) 0) (Nat.pair x 0) (2 * j + 1) x,
   .d7' (Nat.pair x 0) (Nat.pair (2 * j + 1) 0) x (2 * j + 1)]

noncomputable def varN (Λ : Type) [Fintype Λ] [Inhabited Λ] (l : List Γ) : List Instr :=
  (List.range l.length).flatMap (fun j => blk1 (Uc Λ l j) (Nc Λ l j) j) ++
  [.d6' 0 (Nat.pair (Fc Λ l) 0) 0, .d6 0 (Nat.pair (Fc Λ l) 0) 0] ++
  (List.range l.length).flatMap (fun j => (cellCodes Γ Λ).flatMap (blk3 j))

theorem cL_nxt (l : List Γ) (j : ℕ) : cL (nxt (Λ := Λ) l j) = Nc Λ l j := by
  unfold nxt Nc
  split_ifs <;> rfl

theorem cL_first (l : List Γ) : cL (first (Λ := Λ) l) = Fc Λ l := by
  unfold first Fc
  split_ifs <;> rfl

theorem varList_eq (l : List Γ) : varList (Γ := Γ) (Λ := Λ) l = varN Λ l := by
  unfold varList varN var1 var2 var3
  congr 1
  · congr 1
    · congr 1
      funext j
      simp only [blk1, leftI, consI, rdI, cS, cM, cL_nxt]
      rfl
    · simp only [consI, cS, cM, cL_first]
      rfl
  · congr 1
    funext j
    simp only [cellCodes, List.flatMap_map, bothRd, blk3, rdI, cS, cM]
    rfl

theorem primrec_Uc : Primrec fun p : List Γ × ℕ => Uc Λ p.1 p.2 :=
  pr_2x2 ((Primrec.dom_finite (eU Λ)).comp
    (Primrec.list_getI.comp (Primrec.list_reverse.comp Primrec.fst) Primrec.snd))

theorem primrec_Hc {f : List Γ × ℕ → ℕ} (hf : Primrec f) :
    Primrec fun p : List Γ × ℕ => Hc Λ p.1 (f p) :=
  pr_2x2 ((Primrec.dom_finite (eH Λ)).comp
    (Primrec.list_getI.comp (Primrec.list_reverse.comp Primrec.fst) hf))

theorem primrec_Nc : Primrec fun p : List Γ × ℕ => Nc Λ p.1 p.2 := by
  unfold Nc
  exact Primrec.ite (Primrec.eq.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.list_length.comp Primrec.fst)) (primrec_Hc (Primrec.succ.comp Primrec.snd))
    (pr_2x1 (Primrec.succ.comp Primrec.snd))

theorem primrec_Fc : Primrec fun l : List Γ => Fc Λ l := by
  unfold Fc
  have hH : Primrec fun l : List Γ => Hc Λ l 0 :=
    (primrec_Hc (Λ := Λ) (Primrec.const 0)).comp (Primrec.pair Primrec.id (Primrec.const 0))
  exact Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0)) (Primrec.const _)
    (Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 1)) hH (Primrec.const _))

theorem primrec_blk1 {U N j : List Γ × ℕ → ℕ} (hU : Primrec U) (hN : Primrec N) (hj : Primrec j) :
    Primrec fun p => blk1 (U p) (N p) (j p) := by
  unfold blk1
  have h0 : Primrec fun _ : List Γ × ℕ => (0 : ℕ) := Primrec.const 0
  have hP := pr_2x1 hj
  have hS := pr_npair hP h0
  exact pr_cons (pr_d4 h0 h0 hP hP) (pr_cons (pr_d4' h0 h0 hP hP) (pr_cons (pr_d6' h0 hS hP)
    (pr_cons (pr_d6 h0 hS hP) (pr_cons (pr_d7 (pr_npair hN h0) hS h0 hU)
    (pr_cons (pr_d7' hS (pr_npair hN h0) hU h0) (pr_cons (pr_d8 hS hP)
    (Primrec.const [])))))))

theorem primrec_blk3 : Primrec fun p : (List Γ × ℕ) × ℕ => blk3 p.1.2 p.2 := by
  unfold blk3
  have h0 : Primrec fun _ : (List Γ × ℕ) × ℕ => (0 : ℕ) := Primrec.const 0
  have hj : Primrec fun p : (List Γ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun p : (List Γ × ℕ) × ℕ => p.2 := Primrec.snd
  have hP := pr_2x1 hj
  exact pr_cons (pr_d7 (pr_npair hP h0) (pr_npair hx h0) hP hx)
    (pr_cons (pr_d7' (pr_npair hx h0) (pr_npair hP h0) hx hP) (Primrec.const []))

theorem primrec_varN : Primrec (varN (Γ := Γ) Λ) := by
  unfold varN
  have hr : Primrec fun l : List Γ => List.range l.length :=
    Primrec.list_range.comp Primrec.list_length
  have h1 : Primrec fun l : List Γ =>
      (List.range l.length).flatMap (fun j => blk1 (Uc Λ l j) (Nc Λ l j) j) :=
    Primrec.list_flatMap hr (primrec_blk1 primrec_Uc primrec_Nc Primrec.snd)
  have hF := primrec_Fc (Γ := Γ) (Λ := Λ)
  have h0 : Primrec fun _ : List Γ => (0 : ℕ) := Primrec.const 0
  have h2 : Primrec fun l : List Γ =>
      [Instr.d6' 0 (Nat.pair (Fc Λ l) 0) 0, Instr.d6 0 (Nat.pair (Fc Λ l) 0) 0] :=
    pr_cons (pr_d6' h0 (pr_npair hF h0) h0) (pr_cons (pr_d6 h0 (pr_npair hF h0) h0)
      (Primrec.const []))
  have h3 : Primrec fun l : List Γ =>
      (List.range l.length).flatMap (fun j => (cellCodes Γ Λ).flatMap (blk3 j)) :=
    Primrec.list_flatMap hr (Primrec.list_flatMap (Primrec.const _) primrec_blk3)
  exact Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3

theorem primrec_varList : Primrec (varList (Γ := Γ) (Λ := Λ)) :=
  (primrec_varN (Γ := Γ) (Λ := Λ)).of_eq fun l => (varList_eq l).symm

end RW.Sim
