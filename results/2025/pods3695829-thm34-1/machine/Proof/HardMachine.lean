import Proof.HardTableau
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Doubled
import CslibFrontier.Tactic.Space
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# The reduction is computable in logarithmic space

A read machine on the framed input `w` counts the length `n` of `w`, then writes the facts of the
database of the circuit of `w` in the order of the canonical listing, once doubled (the framed
code of `D`), then the code of the empty tuple, then once more (the code of `D' = D`). Each fact
is computed from its position within work space linear in the binary lengths of `n` and of the
position, reading at most one bit of `w`.
-/

namespace Problem.Hard
open Turing MultiTapeTM ComputableInSpace

theorem revStep_inSpace :
    ComputableInSpace revStep (encPair encNat encNat) (encPair encNat encNat)
      fun p => (encPair encNat encNat p).length := by
  have hin : (fun p => (encPair encNat encNat p).length) ≼ fun p => (encPair encNat encNat p).length := .refl _
  space [revStep]

theorem iter_revStep (x acc : ℕ) : ∀ k, (revStep^[k] (x, acc)).1 = x / 2 ^ k ∧
    (revStep^[k] (x, acc)).2 < (acc + 1) * 2 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := iter_revStep x acc k
    simp only [revStep, h1]
    refine ⟨by rw [Nat.div_div_eq_div_mul, pow_succ], ?_⟩
    have := Nat.mod_lt (x / 2 ^ k) (show 2 > 0 by norm_num)
    rw [pow_succ]
    nlinarith

section
variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

theorem idOf_inSpace (hin : (fun x => (encIn x).length) ≼ Bs) {L v : α → ℕ}
    (hL : ComputableInSpace L encIn encNat Bs) (hLB : L ≼ Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => idOf (L x) (v x)) encIn encNat Bs := by
  have hinit : ComputableInSpace (fun x => (v x, 1)) encIn (encPair encNat encNat) Bs :=
    budget_prod hv (budget_const 1 hin)
  have hit := budget_iterate (B := fun x => 2 * (encNat (v x)).length + L x + 3) hL hinit
    revStep_inSpace (fun x k hk => by
      obtain ⟨h1, h2⟩ := iter_revStep (v x) 1 k
      rw [length_encPair, h1]
      have e1 : (encNat (v x / 2 ^ k)).length ≤ (encNat (v x)).length :=
        length_encNat_mono (Nat.div_le_self _ _)
      have e2 : (encNat (revStep^[k] (v x, 1)).2).length ≤ k + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (by rw [pow_succ]; omega)
      omega) (by
      exact ((BigOLe.const_mul 2 hv.length_le).add hLB).add (BigOLe.const 3 _))
  exact (snd' hit)

open Cslib.Complexity CircuitValue Cslib.Circuits Cslib.Circuits.Boolean

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
  (tm : Turing.MultiTapeTM k Bool State) (Cc d : ℕ)

/-- The fields of the fact at position `j` of the listing, for inputs of length `n`, when the bit
read is `bit`. -/
noncomputable def chunkFields (n j : ℕ) (bit : Bool) : ℕ × ℕ × List ℕ :=
  if j = 0 then
    (0, 8, [idOf (width k State Cc d n) 0, idOf (width k State Cc d n) (totalW k State Cc d n),
      idOf (width k State Cc d n) (Tableau.outWire k State n (timeBound Cc d n)), 0, 1, 2, 3, 4])
  else
    (1, 5, [idOf (width k State Cc d n) (j - 1), wireTy tm Cc d n (j - 1) bit,
      idOf (width k State Cc d n) (wireA tm Cc d n (j - 1)),
      idOf (width k State Cc d n) (wireB tm Cc d n (j - 1)), idOf (width k State Cc d n) j])

theorem chunkFields_inSpace (hin : (fun x => (encIn x).length) ≼ Bs) {n j : α → ℕ} {b : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs) (hj : ComputableInSpace j encIn encNat Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => chunkFields tm Cc d (n x) (j x) (b x)) encIn
      (encPair encNat (encPair encNat (encList encNat))) Bs := by
  have hT := timeBound_inSpace Cc d hin hn
  have htot : ComputableInSpace (fun x => totalW k State Cc d (n x)) encIn encNat Bs :=
    budget_natAdd hn (numGates_inSpace (k := k) (State := State) hin hT)
  have hL : ComputableInSpace (fun x => width k State Cc d (n x)) encIn encNat Bs :=
    budget_comp_linear (g := Nat.size) natSize htot
  have hLB : (fun x => width k State Cc d (n x)) ≼ Bs := by
    refine (BigOLe.of_le fun x => ?_).trans htot.length_le
    simp only [width, encNat_apply, Nat.size_eq_bits_len, le_refl]
  have hid {v : α → ℕ} (hv : ComputableInSpace v encIn encNat Bs) :=
    idOf_inSpace hin hL hLB hv
  have hout := Tableau.outWire_inSpace (k := k) (State := State) hT hin hn
  have hv := budget_natSub hj (budget_const (encB := encNat) 1 hin)
  have hg := Tableau.gateCode_inSpace tm hn hT hin (budget_natSub hv hn)
  have hlt := budget_natLt hv hn
  have hty : ComputableInSpace (fun x => wireTy tm Cc d (n x) (j x - 1) (b x)) encIn encNat Bs := by
    have h1 := budget_ite hb (budget_const (encB := encNat) 0 hin) (budget_const (encB := encNat) 1 hin)
    have h2 := budget_finite (encC := encNat) tyOf (fst' hg)
    refine (budget_ite hlt h1 h2).of_enc_eq fun x => ?_
    simp only [wireTy]
    by_cases h : j x - 1 < n x <;> simp [h]
  have hA : ComputableInSpace (fun x => wireA tm Cc d (n x) (j x - 1)) encIn encNat Bs := by
    refine (budget_ite hlt hv (budget_headD 0 (snd' hg))).of_enc_eq fun x => ?_
    simp only [wireA]
    by_cases h : j x - 1 < n x <;> simp [h]
  have hB : ComputableInSpace (fun x => wireB tm Cc d (n x) (j x - 1)) encIn encNat Bs := by
    refine (budget_ite hlt hv (budget_headD 0 (budget_tail (snd' hg)))).of_enc_eq fun x => ?_
    simp only [wireB]
    by_cases h : j x - 1 < n x <;> simp [h]
  have hnil := budget_const (encB := encList encNat) ([] : List ℕ) hin
  have hc (c : ℕ) := budget_const (encB := encNat) c hin
  have hmeta := budget_prod (hc 0) (budget_prod (hc 8) (budget_cons (hid (hc 0))
    (budget_cons (hid htot) (budget_cons (hid hout) (budget_cons (hc 0) (budget_cons (hc 1)
      (budget_cons (hc 2) (budget_cons (hc 3) (budget_cons (hc 4) hnil)))))))))
  have hw := budget_prod (hc 1) (budget_prod (hc 5) (budget_cons (hid hv)
    (budget_cons hty (budget_cons (hid hA) (budget_cons (hid hB) (budget_cons (hid hj) hnil))))))
  refine (budget_ite (budget_natEq hj (hc 0)) hmeta hw).of_enc_eq fun x => ?_
  simp only [chunkFields]
  by_cases h : j x = 0 <;> simp [h]


/-! ### The machine -/

/-- The word emitted for the fact at position `j`. -/
noncomputable def chunk (n j : ℕ) (bit : Bool) : List Bool :=
  frame (encPair encNat (encPair encNat (encList encNat)) (chunkFields tm Cc d n j bit))

variable (k State) in
/-- The number of facts. -/
noncomputable def numChunks (n : ℕ) : ℕ := totalW k State Cc d n + 1

/-- The address of the input bit read for the fact at position `j`. -/
def rdAddr (n j : ℕ) : Option ℕ := if 0 < j ∧ j - 1 < n then some (2 * (j - 1) + 1) else none

/-- The address read by the machine. -/
def mAddr (s : ℕ × ℕ × ℕ) : Option ℕ :=
  if s.1 = 0 then some (2 * s.2.2) else if s.1 = 1 ∨ s.1 = 2 then rdAddr s.2.1 s.2.2 else none

/-- The step of the machine: phase `0` counts the input, phases `1` and `2` write the facts
(doubled, then plain), phase `3` halts. -/
noncomputable def mStep (s : ℕ × ℕ × ℕ) (b : Bool) : (ℕ × ℕ × ℕ) × List Bool :=
  if s.1 = 0 then
    if b then ((0, 0, s.2.2 + 1), []) else ((1, s.2.2, 0), [])
  else if s.1 = 1 then
    if s.2.2 < numChunks k State Cc d s.2.1 then
      ((1, s.2.1, s.2.2 + 1), doubled (chunk tm Cc d s.2.1 s.2.2 b))
    else ((2, s.2.1, 0), [false, false])
  else if s.1 = 2 then
    if s.2.2 < numChunks k State Cc d s.2.1 then
      ((2, s.2.1, s.2.2 + 1), chunk tm Cc d s.2.1 s.2.2 b)
    else ((3, s.2.1, 0), [])
  else (s, [])

/-- **The machine.** -/
noncomputable def machine : ReadMachine (ℕ × ℕ × ℕ) where
  init := (0, 0, 0)
  halt s := decide (s.1 = 3)
  addr := mAddr
  step := mStep tm Cc d

/-- The bit read for the fact at position `j`. -/
def bitAt (w : List Bool) (j : ℕ) : Bool :=
  if 0 < j ∧ j - 1 < w.length then w.getD (j - 1) false else false

/-- The word written on input `w`. -/
noncomputable def outWord (w : List Bool) : List Bool :=
  doubled (((List.range (numChunks k State Cc d w.length)).map fun j =>
      chunk tm Cc d w.length j (bitAt w j)).flatten) ++ [false, false] ++
    ((List.range (numChunks k State Cc d w.length)).map fun j =>
      chunk tm Cc d w.length j (bitAt w j)).flatten

variable (k State) in
/-- The number of steps of the machine. -/
noncomputable def rounds (n : ℕ) : ℕ :=
  (n + 1) + (numChunks k State Cc d n + 1) + (numChunks k State Cc d n + 1)

theorem readBit_count (w : List Bool) (i : ℕ) :
    (machine tm Cc d).readBit (frame w) (0, 0, i) = decide (i < w.length) := by
  simp only [ReadMachine.readBit, machine, mAddr, ↓reduceIte]
  exact getD_frame_two_mul w i

theorem readBit_write (w : List Bool) (ph j : ℕ) (hph : ph = 1 ∨ ph = 2) :
    (machine tm Cc d).readBit (frame w) (ph, w.length, j) = bitAt w j := by
  have h0 : ph ≠ 0 := by omega
  simp only [ReadMachine.readBit, machine, mAddr, h0, ↓reduceIte, hph, rdAddr, bitAt]
  by_cases h : 0 < j ∧ j - 1 < w.length
  · simp only [h, and_self, ↓reduceIte]
    exact getD_frame_two_mul_add_one w (j - 1)
  · simp only [h, ↓reduceIte]

theorem doubled_flatten' (L : List (List Bool)) :
    doubled L.flatten = (L.map doubled).flatten := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [doubled_append, ih]

/-- **The machine halts with its output.** -/
theorem run_machine (w : List Bool) :
    (machine tm Cc d).run (frame w) (rounds k State Cc d w.length) =
      ⟨(3, w.length, 0), outWord tm Cc d w⟩ := by
  set m := machine tm Cc d
  set N := numChunks k State Cc d w.length
  have hstep (s : ℕ × ℕ × ℕ) (out : List Bool) (h : m.halt s = false) :
      m.next (frame w) ⟨s, out⟩ =
        ⟨(m.step s (m.readBit (frame w) s)).1, out ++ (m.step s (m.readBit (frame w) s)).2⟩ :=
    ReadMachine.next_of_not_halt _ _ h
  have h₀ := m.runFrom_loop (frame w) (fun i => (0, 0, i)) (fun _ => [])
    (M := w.length) (fun i hi => ⟨rfl, by
      rw [readBit_count, decide_eq_true hi]
      simp only [m, machine, mStep, ↓reduceIte]⟩) [] le_rfl
  have h₀' (out : List Bool) : m.next (frame w) ⟨(0, 0, w.length), out⟩ =
      ⟨(1, w.length, 0), out⟩ := by
    rw [hstep _ _ rfl, readBit_count]
    simp [m, machine, mStep]
  have h₁ (out : List Bool) := m.runFrom_loop (frame w) (fun j => (1, w.length, j))
    (fun j => doubled (chunk tm Cc d w.length j (bitAt w j))) (M := N) (fun j hj => ⟨rfl, by
      rw [readBit_write tm Cc d w 1 j (Or.inl rfl)]
      simp only [m, machine, mStep, one_ne_zero, ↓reduceIte, N] at hj ⊢
      simp [hj]⟩) out le_rfl
  have h₁' (out : List Bool) : m.next (frame w) ⟨(1, w.length, N), out⟩ =
      ⟨(2, w.length, 0), out ++ [false, false]⟩ := by
    rw [hstep _ _ rfl]
    simp [m, machine, mStep, N]
  have h₂ (out : List Bool) := m.runFrom_loop (frame w) (fun j => (2, w.length, j))
    (fun j => chunk tm Cc d w.length j (bitAt w j)) (M := N) (fun j hj => ⟨rfl, by
      rw [readBit_write tm Cc d w 2 j (Or.inr rfl)]
      simp only [m, machine, mStep, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, N]
        at hj ⊢
      simp [hj]⟩) out le_rfl
  have h₂' (out : List Bool) : m.next (frame w) ⟨(2, w.length, N), out⟩ =
      ⟨(3, w.length, 0), out⟩ := by
    rw [hstep _ _ rfl]
    simp [m, machine, mStep, N]
  set out₁ := [] ++ ((List.range w.length).map fun _ => ([] : List Bool)).flatten
  set out₂ := out₁ ++ ((List.range N).map fun j =>
    doubled (chunk tm Cc d w.length j (bitAt w j))).flatten ++ [false, false]
  have hA : m.runFrom (frame w) ⟨(0, 0, 0), []⟩ (w.length + 1) = ⟨(1, w.length, 0), out₁⟩ := by
    rw [ReadMachine.runFrom_add, h₀, ReadMachine.runFrom_one, h₀']
  have hB : m.runFrom (frame w) ⟨(1, w.length, 0), out₁⟩ (N + 1) = ⟨(2, w.length, 0), out₂⟩ := by
    rw [ReadMachine.runFrom_add, h₁, ReadMachine.runFrom_one, h₁']
  have hC : m.runFrom (frame w) ⟨(2, w.length, 0), out₂⟩ (N + 1) =
      ⟨(3, w.length, 0), out₂ ++ ((List.range N).map fun j =>
        chunk tm Cc d w.length j (bitAt w j)).flatten⟩ := by
    rw [ReadMachine.runFrom_add, h₂, ReadMachine.runFrom_one, h₂']
  rw [ReadMachine.run, rounds, show m.init = (0, 0, 0) from rfl,
    m.runFrom_add (frame w) _ (w.length + 1 + (N + 1)) (N + 1),
    m.runFrom_add (frame w) _ (w.length + 1) (N + 1), hA, hB, hC]
  simp only [out₂, out₁, outWord, doubled_flatten', List.map_map, N]
  simp [Function.comp_def, List.append_assoc]

/-! ### The written word is the encoded instance -/

theorem chunkFields_eq (w : List Bool) (j : ℕ) :
    chunkFields tm Cc d w.length j (bitAt w j) =
      Spec.factFields (factAt (tabCirc tm Cc d w) j) := by
  cases j with
  | zero => rfl
  | succ v =>
    simp only [chunkFields, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, factAt, wFact,
      tabCirc, Spec.factFields, pW]
    congr 3
    simp only [wireTy, bitAt, Nat.zero_lt_succ, true_and, Nat.add_sub_cancel]
    by_cases h : v < w.length <;> simp [h]

theorem outWord_eq (w : List Bool) :
    outWord tm Cc d w = Spec.enc (inst (tabCirc tm Cc d w)) := by
  rw [enc_inst (tabCirc tm Cc d w) (L := width k State Cc d w.length) rfl
    (total_lt_two_pow Cc d w.length)]
  have hc : ∀ j, chunk tm Cc d w.length j (bitAt w j) =
      frame (Spec.encFact (factAt (tabCirc tm Cc d w) j)) := fun j => by
    rw [chunk, chunkFields_eq]
    rfl
  simp only [outWord, hc]
  rfl

/-! ### Logarithmic space -/

open Cslib

theorem mAddr_inSpace : ComputableInSpace mAddr encNat3 (encOption encNat) wBudget := by
  have hin : (fun s => (encNat3 s).length) ≼ wBudget := .of_le fun _ => by
    simp only [wBudget]; omega
  space [mAddr, rdAddr]

theorem halt_inSpace : ComputableInSpace (machine tm Cc d).halt encNat3 encBool wBudget := by
  have hin : (fun s => (encNat3 s).length) ≼ wBudget := .of_le fun _ => by
    simp only [wBudget]; omega
  have hph := (ComputableInSpace.fst encNat (encPair encNat encNat)).weaken hin
  exact budget_natEq hph (budget_const (encB := encNat) 3 hin)

theorem step_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => mStep tm Cc d p.1 p.2) WriterSpec.encStepIn
      (encPair encNat3 encBits) fun p => wBudget p.1 := by
  have hin : (fun p => (WriterSpec.encStepIn p).length) ≼ fun p => wBudget p.1 :=
    .of_le_linear 2 0 fun p => by
      simp only [length_encPair, encBool_apply, wBudget]
      enc_len [encNat_apply, zero_add, add_zero, Order.add_one_le_iff]
  have hs := (ComputableInSpace.fst encNat3 encBool).weaken hin
  have hn := fst' (snd' hs)
  have hj := snd' (snd' hs)
  have hb := (ComputableInSpace.snd encNat3 encBool).weaken hin
  have hN : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => numChunks k State Cc d p.1.2.1)
      WriterSpec.encStepIn encNat fun p => wBudget p.1 :=
    budget_natSucc (budget_natAdd hn (numGates_inSpace (k := k) (State := State) hin
      (timeBound_inSpace Cc d hin hn)))
  have hC : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => chunk tm Cc d p.1.2.1 p.1.2.2 p.2)
      WriterSpec.encStepIn encBits fun p => wBudget p.1 :=
    budget_comp_linear (g := fun a => frame (encPair encNat (encPair encNat (encList encNat)) a))
      (ComputableInSpace.frame (encPair encNat (encPair encNat (encList encNat))))
      (chunkFields_inSpace tm Cc d hin hn hj hb)
  have hD : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool => doubled (chunk tm Cc d p.1.2.1 p.1.2.2 p.2))
      WriterSpec.encStepIn encBits fun p => wBudget p.1 :=
    budget_comp_linear Turing.MultiTapeTM.doubled_inSpace hC
  space [mStep]

/-- The states of the machine on an input of length `n`, with `N` facts. -/
def MInv (n N : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  (s.1 = 0 ∧ s.2.1 = 0 ∧ s.2.2 ≤ n) ∨ (s.1 = 1 ∧ s.2.1 = n ∧ s.2.2 ≤ N) ∨
    (s.1 = 2 ∧ s.2.1 = n ∧ s.2.2 ≤ N) ∨ (s.1 = 3 ∧ s.2.1 = n ∧ s.2.2 = 0)

theorem le_of_mInv {n N : ℕ} {s : ℕ × ℕ × ℕ} (h : MInv n N s) :
    s.1 ≤ 3 ∧ s.2.1 ≤ n ∧ s.2.2 ≤ n + N := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> omega

theorem mInv_run (w : List Bool) (j : ℕ) :
    MInv w.length (numChunks k State Cc d w.length) ((machine tm Cc d).run (frame w) j).state := by
  induction j with
  | zero => exact Or.inl ⟨rfl, rfl, Nat.zero_le _⟩
  | succ j ih =>
    rw [ReadMachine.run, ReadMachine.runFrom, Function.iterate_succ_apply', ← ReadMachine.runFrom,
      ← ReadMachine.run]
    generalize (machine tm Cc d).run (frame w) j = cfg at ih ⊢
    obtain ⟨⟨ph, nn, i⟩, out⟩ := cfg
    simp only [MInv] at ih
    rcases ih with ⟨rfl, rfl, hi⟩ | ⟨rfl, rfl, hi⟩ | ⟨rfl, rfl, hi⟩ | ⟨rfl, rfl, rfl⟩
    · rw [ReadMachine.next_of_not_halt _ _ rfl, readBit_count]
      change MInv _ _ (mStep tm Cc d (0, 0, i) (decide (i < w.length))).1
      rcases Nat.lt_or_ge i w.length with h | h
      · simp only [decide_eq_true h, mStep, ↓reduceIte]
        exact Or.inl ⟨rfl, rfl, h⟩
      · simp only [decide_eq_false (Nat.not_lt.2 h), mStep, ↓reduceIte, Bool.false_eq_true]
        exact Or.inr (Or.inl ⟨rfl, by simp only; omega, Nat.zero_le _⟩)
    · rw [ReadMachine.next_of_not_halt _ _ rfl]
      change MInv _ _ (mStep tm Cc d (1, w.length, i)
        ((machine tm Cc d).readBit (frame w) (1, w.length, i))).1
      rcases Nat.lt_or_ge i (numChunks k State Cc d w.length) with h | h
      · simp only [mStep, one_ne_zero, ↓reduceIte, h]
        exact Or.inr (Or.inl ⟨rfl, rfl, h⟩)
      · simp only [mStep, one_ne_zero, ↓reduceIte, Nat.not_lt.2 h]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Nat.zero_le _⟩))
    · rw [ReadMachine.next_of_not_halt _ _ rfl]
      change MInv _ _ (mStep tm Cc d (2, w.length, i)
        ((machine tm Cc d).readBit (frame w) (2, w.length, i))).1
      rcases Nat.lt_or_ge i (numChunks k State Cc d w.length) with h | h
      · simp only [mStep, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, h]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
      · simp only [mStep, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, Nat.not_lt.2 h]
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    · rw [show (machine tm Cc d).next (frame w) ⟨(3, w.length, 0), out⟩ =
        ⟨(3, w.length, 0), out⟩ by simp [ReadMachine.next, machine]]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

omit [DecidableEq State] in
theorem stateS_le (w : List Bool) {q : (ℕ × ℕ × ℕ) × ℕ}
    (hq : MInv w.length (numChunks k State Cc d w.length) q.1)
    (hpos : q.2 ≤ (frame w).length + 1) :
    ReadMachine.stateS encNat3 wBudget q ≤
      30 * ((encNat (numChunks k State Cc d w.length + 3 * w.length + 5)).length + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := le_of_mInv hq
  rw [length_frame] at hpos
  have hm (a : ℕ) (ha : a ≤ numChunks k State Cc d w.length + 3 * w.length + 5) :
      (encNat a).length ≤ (encNat (numChunks k State Cc d w.length + 3 * w.length + 5)).length :=
    length_encNat_mono ha
  have e₁ := hm q.1.1 (by omega)
  have e₂ := hm q.1.2.1 (by omega)
  have e₃ := hm q.1.2.2 (by omega)
  have e₄ := hm q.2 (by omega)
  enc_len [ReadMachine.stateS, wBudget]

variable (k State) in
theorem polynomiallyBounded_numChunks : PolynomiallyBounded (numChunks k State Cc d) := by
  have h := polynomiallyBounded_numGates_timeBound (k := k) (State := State) Cc d
  show PolynomiallyBounded fun n => n + Tableau.numGates k State (timeBound Cc d n) + 1
  fun_prop

/-- **The reduction is computable in logarithmic space**, from framed inputs. -/
theorem computableInLogSpace_inst :
    ComputableInLogSpace (fun w => inst (tabCirc tm Cc d w)) (encFramed encBits) Spec.enc := by
  obtain ⟨T, hT'⟩ := ReadMachine.exists_toStepMachine_resourceCertificate
    (halt_inSpace tm Cc d) mAddr_inSpace (step_inSpace tm Cc d)
  have hc (w : List Bool) : (machine tm Cc d).toStepMachine.Computes (encFramed encBits w)
      (Spec.enc (inst (tabCirc tm Cc d w))) := by
    have hrun := run_machine tm Cc d w
    have := ReadMachine.computes_toStepMachine (m := machine tm Cc d) (x := frame w)
      (n := rounds k State Cc d w.length) (by rw [hrun]; rfl)
    rwa [hrun, outWord_eq] at this
  choose rounds hr ho using hc
  have hpoly' : PolynomiallyBounded fun n => numChunks k State Cc d n + 3 * n + 5 := by
    have := polynomiallyBounded_numChunks k State Cc d
    fun_prop
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.1 hpoly'
  let tS := ReadMachine.stateT encNat3 T wBudget
  let tMax (w : List Bool) : ℕ := ∑ i ∈ Finset.range (rounds w + 1),
    tS ((machine tm Cc d).toStepMachine.run (encFramed encBits w) i).state
  have hbig := hT'.computableInBigO (fun w => inst (tabCirc tm Cc d w)) rounds hr
    (fun w => (ho w).symm)
    (tMax := tMax)
    (sMax := fun w => 30 * ((encNat (numChunks k State Cc d w.length + 3 * w.length + 5)).length
      + 1))
    fun w i hi => ⟨Finset.single_le_sum (f := fun i => tS ((machine tm Cc d).toStepMachine.run
      (encFramed encBits w) i).state) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)),
      by
        obtain ⟨j, hq, hpos⟩ := ReadMachine.exists_state_run (m := machine tm Cc d)
          (encFramed encBits w) i
        rw [hq]
        exact stateS_le (k := k) (State := State) Cc d w (mInv_run tm Cc d w j) (by simpa using hpos)⟩
  obtain ⟨c, hc⟩ := hbig
  refine ⟨_, c * (31 * (Nat.size A + 2 * D + 2)), hc.mono
    (fun _ => le_rfl) fun w => ?_⟩
  have hM : numChunks k State Cc d w.length + 3 * w.length + 5 ≤
      A * ((encFramed encBits w).length + 1) ^ D :=
    (hAD w.length).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      simp only [encFramed_apply, encBits_apply, length_frame]; omega) D))
  have hl := length_encNat_le_of_le_mul_pow hM
  have hX : 1 ≤ Nat.log2 (encFramed encBits w).length + 1 := by omega
  beta_reduce
  generalize Nat.log2 (encFramed encBits w).length + 1 = X at hl hX ⊢
  generalize (encNat (numChunks k State Cc d w.length + 3 * w.length + 5)).length = L at hl ⊢
  generalize Nat.size A + 2 * D = B at hl ⊢
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left c ?_
  nlinarith

end

end Problem.Hard
