import Proof.UpperPoly
import Proof.UpperSize
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding

/-!
# FC-Datalog model checking is in `EXP` (Lemma 3.2)
-/

namespace FCProof.Upper

open Turing Turing.MultiTapeTM Problem Spec FCProof Cslib.Complexity

/-! ### Well-formedness check -/

def wfAtom (P : Program) (φ : Atom) : Bool :=
  encAtom_elim φ (fun _ => true) (fun a => decide ((a.1, a.2.length) ∈ P.rels))

def wfRule (P : Program) (ρ : Rule) : Bool :=
  decide ((ρ.head, ρ.headArgs.length) ∈ P.rels) && !ρ.body.isEmpty && ρ.body.all (wfAtom P) &&
    ρ.headArgs.all (fun x => ρ.body.any fun φ => decide (x ∈ atomVars φ))

def wfB (P : Program) : Bool :=
  decide (P.rels.map Prod.fst).Nodup && decide ((P.ans, 0) ∈ P.rels) && P.rules.all (wfRule P)

theorem wfAtom_iff (P : Program) (φ : Atom) : wfAtom P φ = true ↔ P.AtomWF φ := by
  cases φ <;> simp [wfAtom, encAtom_elim, encAtom_toSum, Program.AtomWF, Program.HasArity]

theorem wfB_iff (P : Program) : wfB P = true ↔ P.IsBooleanProgram := by
  simp only [wfB, wfRule, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.any_eq_true, wfAtom_iff, Program.IsBooleanProgram,
    Program.RuleWF, Program.HasArity]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun ρ hρ => by
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h3 ρ hρ
      exact ⟨a, b, c, d⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun ρ hρ => by
      obtain ⟨a, b, c, d⟩ := h3 ρ hρ
      exact ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

@[fun_prop] theorem wfB_poly {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Program}
    (hP : ComputableInPolyTime P encIn encProgram) :
    ComputableInPolyTime (fun x => wfB (P x)) encIn encBool := by
  unfold wfB wfRule wfAtom
  have hrels : ComputableInPolyTime (fun x => (P x).rels) encIn (encList (encPair encNat encNat)) := by
    fun_prop
  have hnd := ComputableInPolyTime.decide_nodup (encA := encNat)
    (list := fun x => ((P x).rels.map Prod.fst)) (by fun_prop)
  fun_prop

/-! ### Numeric bounds -/

theorem length_sections_replicate {α : Type} (F : List α) (n : ℕ) :
    (List.sections (List.replicate n F)).length = F.length ^ n := by
  induction n with
  | zero => simp [List.sections]
  | succ n ih =>
    simp [List.replicate_succ, List.sections, List.length_flatMap, ih, pow_succ, mul_comm]

theorem length_univFacts_le (P : Program) (w : Word) :
    (univFacts P w).length ≤ P.rules.length * (factors w).length ^ programSize P := by
  unfold univFacts
  rw [List.length_flatMap]
  have hF := factors_length_pos w
  have : ∀ ρ ∈ P.rules, ((List.sections (List.replicate ρ.headArgs.length (factors w))).map
      fun τ => (ρ.head, τ)).length ≤ (factors w).length ^ programSize P := by
    intro ρ hρ
    rw [List.length_map, length_sections_replicate]
    apply Nat.pow_le_pow_right hF
    have := length_le_sum_bits ρ.headArgs
    have := ruleSize_le_programSize hρ
    simp only [ruleSize] at this; omega
  have key := List.sum_le_length_nsmul (P.rules.map fun ρ =>
    ((List.sections (List.replicate ρ.headArgs.length (factors w))).map
      fun τ => (ρ.head, τ)).length) ((factors w).length ^ programSize P) (by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨ρ, hρ, rfl⟩ := ha
    exact this ρ hρ)
  simpa [List.map_map] using key

theorem big_bound (I : Instance) :
    ((univFacts I.program I.word).length + 1) *
      (I.program.rules.length * (factors I.word).length ^ programSize I.program) ≤
      2 ^ (24 * ((Spec.enc I).length + 1) ^ 2) := by
  set P := I.program
  set w := I.word
  set s := size I
  set n := (Spec.enc I).length
  have hs : s ≤ 2 * n + 1 := size_le_length_enc I
  have hps : programSize P ≤ s := by simp only [s, size, P]; omega
  have hR : P.rules.length ≤ s := (length_rules_le P).trans hps
  have hw : w.length ≤ s := by
    have := length_le_sum_bits w; simp only [s, size, w] at this ⊢; omega
  have hFL : (factors w).length ≤ 2 ^ (2 * s) := by
    rw [factors_length, pow_mul, sq]
    have : w.length + 1 ≤ 2 ^ s := (Nat.succ_le_succ hw).trans Nat.lt_two_pow_self
    calc (w.length + 1) * (w.length + 1) ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul this this
      _ = (2 ^ 2) ^ s := by rw [← mul_pow]; norm_num
  have hFpos := factors_length_pos w
  have hpow : (factors w).length ^ programSize P ≤ 2 ^ (2 * s * s) := by
    calc (factors w).length ^ programSize P ≤ (factors w).length ^ s :=
          Nat.pow_le_pow_right hFpos hps
      _ ≤ (2 ^ (2 * s)) ^ s := Nat.pow_le_pow_left hFL s
      _ = 2 ^ (2 * s * s) := by rw [← pow_mul]
  have hs2 : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have hA : P.rules.length * (factors w).length ^ programSize P ≤ 2 ^ (s + 2 * s * s) := by
    rw [pow_add]; exact Nat.mul_le_mul (hR.trans hs2) hpow
  have hU := (length_univFacts_le P w).trans hA
  have hU1 : (univFacts P w).length + 1 ≤ 2 ^ (s + 2 * s * s + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := s + 2 * s * s); omega
  calc ((univFacts P w).length + 1) * (P.rules.length * (factors w).length ^ programSize P)
      ≤ 2 ^ (s + 2 * s * s + 1) * 2 ^ (s + 2 * s * s) := Nat.mul_le_mul hU1 hA
    _ = 2 ^ (2 * s + 4 * s * s + 1) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (24 * (n + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-! ### The decision procedure -/

def Ψ (p : Instance × ℕ) : Bool :=
  wfB p.1.program && decide ((p.1.program.ans, []) ∈ (run p.1.program p.1.word p.2).1)

def L (I : Instance) : ℕ := 24 * ((Spec.enc I).length + 1) ^ 2

theorem Ψ_iff (I : Instance) : Ψ (I, 2 ^ L I) = true ↔ IsYes I := by
  simp only [Ψ, L, Bool.and_eq_true, wfB_iff, IsYes]
  rw [accepts_iff_run I.program I.word (programSize I.program)
    (fun ρ hρ => (length_ruleVars_le ρ).trans (ruleSize_le_programSize hρ)) _ (big_bound I)]
  exact and_congr_right fun _ => decide_eq_true_iff

theorem run_poly : ComputableInPolyTime (fun p : Instance × ℕ => run p.1.program p.1.word p.2)
    (encPair Spec.enc encUnary) encState := by
  unfold run
  have hP : ComputableInPolyTime (fun p : (Instance × ℕ) × State => p.1.1.program)
      (encPair (encPair Spec.enc encUnary) encState) encProgram := by
    unfold Spec.enc; fun_prop
  have hw : ComputableInPolyTime (fun p : (Instance × ℕ) × State => p.1.1.word)
      (encPair (encPair Spec.enc encUnary) encState) (encList encNat) := by
    unfold Spec.enc; fun_prop
  have hs : ComputableInPolyTime (fun p : (Instance × ℕ) × State => p.2)
      (encPair (encPair Spec.enc encUnary) encState) encState := by fun_prop
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (step := fun (p : Instance × ℕ) (s : State) => stepFn p.1.program p.1.word s)
    (count := fun p => p.2) (init := fun _ => ([], 0)) (by fun_prop) (by fun_prop)
    (stepFn_poly hP hw hs) ⟨?_, fun p s => length_stepFn_le p.1 s⟩
  refine PolyBounded.of_forall_le 160 2 fun p => ?_
  have h1 := size_le_length_enc p.1
  have h2 : (Spec.enc p.1).length ≤ (encPair Spec.enc encUnary p).length := by
    rw [length_encPair]; omega
  have h3 : programSize p.1.program ≤ size p.1 := by simp only [size]; omega
  unfold factBound
  have h4 : programSize p.1.program * (2 * (3 * size p.1) + 1) ≤
      (2 * (encPair Spec.enc encUnary p).length + 1) * (6 * (2 * (encPair Spec.enc encUnary p).length + 1) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem mem_EXP : {i | IsYes i} ∈ EXP Spec.enc := by
  have hΨ : ComputableInPolyTime Ψ (encPair Spec.enc encUnary) encBool := by
    unfold Ψ
    have hP : ComputableInPolyTime (fun p : Instance × ℕ => p.1.program)
        (encPair Spec.enc encUnary) encProgram := by
      unfold Spec.enc; fun_prop
    have hfacts : ComputableInPolyTime (fun p : Instance × ℕ => (run p.1.program p.1.word p.2).1)
        (encPair Spec.enc encUnary) encFacts :=
      (ComputableInPolyTime.fst encFacts encNat).comp run_poly
    have hans : ComputableInPolyTime (fun p : Instance × ℕ => (p.1.program.ans, ([] : List Word)))
        (encPair Spec.enc encUnary) (encPair encNat (encList (encList encNat))) := by
      fun_prop
    have hm := ComputableInPolyTime.decide_mem hfacts hans
    have hw := wfB_poly hP
    exact ComputableInPolyTime.bool_and.comp (hw.prod hm)
  have hL : ComputableInPolyTime L Spec.enc encUnary := by
    unfold L
    have h1 := ComputableInPolyTime.encoding_length Spec.enc
    have h2 : ComputableInPolyTime (fun I => (Spec.enc I).length + 1) Spec.enc encUnary :=
      ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1)
    have h3 : ComputableInPolyTime (fun I => ((Spec.enc I).length + 1) ^ 2) Spec.enc encUnary := by
      simp only [sq]; exact ComputableInPolyTime.unary_mul' h2 h2
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 24) h3
  have := setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL
  convert this using 1
  ext I
  simp only [Set.mem_ofPred_eq, Ψ_iff]

end FCProof.Upper
