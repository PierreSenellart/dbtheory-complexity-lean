import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip

/-!
# Encoding instances and decoding oracle answers
-/

open Turing.MultiTapeTM

namespace Problem

/-! ### Sorting facts -/

/-- Strict comparison of facts by their codes. -/
def factLtB (x y : Fact) : Bool := decide (Spec.encFact x < Spec.encFact y)

/-- Insert a fact into a strictly sorted list of facts, dropping a duplicate. -/
def insFact (acc : List Fact) (x : Fact) : List Fact :=
  acc.filter (fun y => factLtB y x) ++ x :: acc.filter (fun y => factLtB x y)

/-- Sort a list of facts by their codes, removing duplicates. -/
def sortF (l : List Fact) : List Fact := l.foldl insFact []

theorem factLtB_iff (x y : Fact) : factLtB x y = true ↔ Spec.encFact x < Spec.encFact y := by
  simp [factLtB]

theorem pairwise_insFact {acc : List Fact} (h : acc.Pairwise fun a b => factLtB a b = true)
    (x : Fact) : (insFact acc x).Pairwise fun a b => factLtB a b = true := by
  unfold insFact
  rw [List.pairwise_append]
  refine ⟨h.filter _, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨fun a ha => (List.mem_filter.1 ha).2, h.filter _⟩
  · intro a ha b hb
    have ha' := (factLtB_iff _ _).1 (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (factLtB_iff _ _).2 ha'
    · have hb' := (factLtB_iff _ _).1 (List.mem_filter.1 hb).2
      exact (factLtB_iff _ _).2 (lt_trans ha' hb')

theorem mem_insFact {acc : List Fact} (x y : Fact) : y ∈ insFact acc x ↔ y = x ∨ y ∈ acc := by
  unfold insFact
  simp only [List.mem_append, List.mem_filter, List.mem_cons, factLtB_iff]
  constructor
  · rintro (⟨h, _⟩ | rfl | ⟨h, _⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy (Spec.encFact y) (Spec.encFact x) with hl | he | hg
      · exact Or.inl ⟨h, hl⟩
      · exact Or.inr (Or.inl (Spec.encFact.injective he))
      · exact Or.inr (Or.inr ⟨h, hg⟩)

theorem sortF_spec (l : List Fact) (acc : List Fact) (h : acc.Pairwise fun a b => factLtB a b = true) :
    (l.foldl insFact acc).Pairwise (fun a b => factLtB a b = true) ∧
      ∀ y, y ∈ l.foldl insFact acc ↔ y ∈ l ∨ y ∈ acc := by
  induction l generalizing acc with
  | nil => simp [h]
  | cons x l ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (insFact acc x) (pairwise_insFact h x)
    refine ⟨h1, fun y => ?_⟩
    rw [h2, mem_insFact, List.mem_cons]
    tauto

theorem sortF_eq (l : List Fact) : sortF l = Spec.sortedFacts l.toFinset := by
  obtain ⟨h1, h2⟩ := sortF_spec l [] List.Pairwise.nil
  apply List.Perm.eq_of_pairwise' (r := Spec.FactLE)
  · exact h1.imp fun h => le_of_lt ((factLtB_iff _ _).1 h)
  · exact Finset.pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup _ (Finset.sort_nodup _ _)).2
    · intro y
      rw [Finset.mem_sort, List.mem_toFinset]
      unfold sortF
      rw [h2]; simp
    · exact h1.imp fun h => ne_of_lt ((factLtB_iff _ _).1 h) ∘ congrArg Spec.encFact


/-! ### Polynomial time of the sorting -/

theorem factLtB_poly : ComputableInPolyTime (fun p : Fact × Fact => factLtB p.1 p.2)
    (encPair Spec.encFact Spec.encFact) encBool := by
  have h1 : ComputableInPolyTime (fun p : Fact × Fact => (Spec.encFact p.2, Spec.encFact p.1))
      (encPair Spec.encFact Spec.encFact) (encPair encBits encBits) := by polytime
  have h2 := ComputableInPolyTime.bits_lex_le.comp h1
  have : (fun p : Fact × Fact => factLtB p.1 p.2) =
      fun p => !decide (Spec.encFact p.2 ≤ Spec.encFact p.1) := by
    funext p; simp only [factLtB, ← not_le, decide_not]
  rw [this]
  polytime

theorem insFact_poly : ComputableInPolyTime (fun p : List Fact × Fact => insFact p.1 p.2)
    (encPair (encList Spec.encFact) Spec.encFact) (encList Spec.encFact) := by
  unfold insFact
  have := factLtB_poly
  polytime

theorem length_encList_filter {α : Type} (enc : α ↪ List Bool) (l : List α) (p : α → Bool) :
    (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [h] <;> omega

theorem length_encList_insFact (acc : List Fact) (x : Fact) :
    (encList Spec.encFact (insFact acc x)).length ≤
      (encList Spec.encFact acc).length + (frame (Spec.encFact x)).length := by
  unfold insFact
  simp only [encList_append, encList_cons, List.length_append]
  have : (encList Spec.encFact (acc.filter (fun y => factLtB y x))).length +
      (encList Spec.encFact (acc.filter (fun y => factLtB x y))).length ≤
        (encList Spec.encFact acc).length := by
    induction acc with
    | nil => simp
    | cons a l ih =>
      by_cases h1 : factLtB a x = true
      · have h2 : factLtB x a = false := by
          rw [factLtB_iff] at h1
          simp only [factLtB, decide_eq_false_iff_not, not_lt]; exact le_of_lt h1
        simp [h1, h2] at ih ⊢; omega
      · by_cases h2 : factLtB x a = true
        · simp [h1, h2] at ih ⊢; omega
        · simp [h1, h2] at ih ⊢; omega
  omega

theorem mem_length_frame_le {α : Type} (enc : α ↪ List Bool) (l : List α) (x : α) (h : x ∈ l) :
    (frame (enc x)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [encList_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem sortF_poly : ComputableInPolyTime sortF (encList Spec.encFact) (encList Spec.encFact) := by
  have hstep : ComputableInPolyTime (fun p : (List Fact × List Fact) × Fact => insFact p.1.2 p.2)
      (encPair (encPair (encList Spec.encFact) (encList Spec.encFact)) Spec.encFact)
      (encList Spec.encFact) := by
    have := insFact_poly
    polytime
  have hgrowth : ∀ (l : List Fact) (acc : List Fact) (x : Fact), x ∈ l →
      (encList Spec.encFact (insFact acc x)).length ≤
        (encList Spec.encFact acc).length + (encList Spec.encFact l).length := by
    intro l acc x hx
    exact (length_encList_insFact acc x).trans
      (Nat.add_le_add_left (mem_length_frame_le _ l x hx) _)
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := Spec.encFact)
    (encL := encList Spec.encFact) (list := fun l => l) (init := fun _ => [])
    (step := fun (_ : List Fact) acc x => insFact acc x)
    (growth := fun l => (encList Spec.encFact l).length) (ComputableInPolyTime.const [])
    ⟨ComputableInPolyTime.id', hstep, inferInstance, inferInstance⟩
    ⟨PolyBounded.of_forall_le 1 1 (fun l => by simp), hgrowth⟩

/-- **Encoding an instance given by lists of facts.** -/
theorem enc_poly {α : Type} {enc : α ↪ List Bool} (F : α → Instance)
    (endoL exoL : α → List Fact) (fct : α → Fact)
    (h1 : ∀ a, (endoL a).toFinset = (F a).endo) (h2 : ∀ a, (exoL a).toFinset = (F a).exo)
    (h3 : ∀ a, fct a = (F a).fact)
    (p1 : ComputableInPolyTime endoL enc (encList Spec.encFact))
    (p2 : ComputableInPolyTime exoL enc (encList Spec.encFact))
    (p3 : ComputableInPolyTime fct enc Spec.encFact) :
    ComputableInPolyTime F enc Spec.enc := by
  have h : ComputableInPolyTime (fun a => (sortF (endoL a), sortF (exoL a), fct a)) enc
      (encPair (encList Spec.encFact) (encPair (encList Spec.encFact) Spec.encFact)) :=
    (sortF_poly.comp p1).prod ((sortF_poly.comp p2).prod p3)
  refine h.of_enc_eq fun a => ?_
  show encPair (encList Spec.encFact) (encPair (encList Spec.encFact) Spec.encFact)
    (Spec.sortedFacts (F a).endo, Spec.sortedFacts (F a).exo, (F a).fact) = _
  rw [sortF_eq, sortF_eq, h1, h2, h3]


/-! ### Decoding the answers -/

theorem ofBits_testBits (W c : ℕ) (hc : c < 2 ^ W) :
    ofBits ((List.range W).map fun b => c.testBit b) = c := by
  induction W generalizing c with
  | zero => simp at hc; subst hc; rfl
  | succ W ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    unfold ofBits
    rw [List.foldr_cons]
    have h2 : c / 2 < 2 ^ W := by rw [pow_succ] at hc; omega
    have := ih (c / 2) h2
    unfold ofBits at this
    have hfun : ((fun b => c.testBit b) ∘ Nat.succ) = fun b => (c / 2).testBit b := by
      funext b; simp [Nat.testBit_succ]
    rw [hfun, this]
    rw [Nat.testBit_zero]
    have : Nat.bit (decide (c % 2 = 1)) (c / 2) = c := by
      rw [Nat.bit_val]
      rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h] <;> omega
    exact this

/-- First component of `Nat.unpair`. -/
def unA (N : ℕ) : ℕ := if N - N.sqrt * N.sqrt < N.sqrt then N - N.sqrt * N.sqrt else N.sqrt

/-- Second component of `Nat.unpair`. -/
def unB (N : ℕ) : ℕ := if N - N.sqrt * N.sqrt < N.sqrt then N.sqrt else N - N.sqrt * N.sqrt - N.sqrt

theorem unpair_eq (N : ℕ) : N.unpair = (unA N, unB N) := by
  unfold unA unB
  simp only [Nat.unpair]
  split_ifs <;> rfl

/-- The integer of the code `intCode`. -/
def intDecode (a : ℕ) : ℤ := if decide (a % 2 < 1) then ((a / 2 : ℕ) : ℤ) else -(((a + 1) / 2 : ℕ) : ℤ)

/-- Decoding of `ratCode`. -/
def decodeRat (N : ℕ) : ℚ := Rat.divInt (intDecode (unA N)) (unB N)

theorem decodeRat_ratCode (r : ℚ) : decodeRat (ratCode r) = r := by
  have h := Nat.unpair_pair (intCode r.num) r.den
  rw [unpair_eq] at h
  unfold decodeRat
  unfold ratCode
  rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have : intDecode (intCode r.num) = r.num := by
    unfold intDecode intCode
    simp only [decide_eq_true_eq]
    split_ifs with h1 h2 h2
    · omega
    · omega
    · omega
    · omega
  rw [this, Rat.num_divInt_den]

theorem sqrt_poly : ComputableInPolyTime Nat.sqrt encNat encNat :=
  ComputableInPolyTime.binary_sqrt

theorem unA_poly : ComputableInPolyTime unA encNat encNat := by
  unfold unA
  have := sqrt_poly
  have h1 : ComputableInPolyTime (fun N : ℕ => N - N.sqrt * N.sqrt) encNat encNat := by polytime
  have h2 : ComputableInPolyTime (fun N : ℕ => decide (N - N.sqrt * N.sqrt < N.sqrt)) encNat encBool :=
    ComputableInPolyTime.binary_lt' h1 this
  polytime

theorem unB_poly : ComputableInPolyTime unB encNat encNat := by
  unfold unB
  have := sqrt_poly
  have h1 : ComputableInPolyTime (fun N : ℕ => N - N.sqrt * N.sqrt) encNat encNat := by polytime
  have h2 : ComputableInPolyTime (fun N : ℕ => decide (N - N.sqrt * N.sqrt < N.sqrt)) encNat encBool :=
    ComputableInPolyTime.binary_lt' h1 this
  polytime

theorem intDecode_poly : ComputableInPolyTime intDecode encNat encIntBin := by
  unfold intDecode
  have h1 : ComputableInPolyTime (fun a : ℕ => a % 2) encNat encNat :=
    ComputableInPolyTime.binary_mod' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)
  have h2 : ComputableInPolyTime (fun a : ℕ => a / 2) encNat encNat :=
    ComputableInPolyTime.binary_div' ComputableInPolyTime.id' (ComputableInPolyTime.const 2)
  have h3 : ComputableInPolyTime (fun a : ℕ => (a + 1) / 2) encNat encNat :=
    ComputableInPolyTime.binary_div' (by polytime) (ComputableInPolyTime.const 2)
  have hc : ComputableInPolyTime (fun a : ℕ => decide (a % 2 < 1)) encNat encBool :=
    ComputableInPolyTime.binary_lt' h1 (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.ite' hc (ComputableInPolyTime.intBin_natCast.comp h2)
    (ComputableInPolyTime.intBin_neg.comp (ComputableInPolyTime.intBin_natCast.comp h3))

theorem decodeRat_poly : ComputableInPolyTime decodeRat encNat encRat := by
  unfold decodeRat
  have := unA_poly; have := unB_poly; have := intDecode_poly
  exact ComputableInPolyTime.rat_divInt' (intDecode_poly.comp unA_poly) (by polytime)

/-! ### The size of the code -/

theorem ratCode_lt (r : ℚ) (L : ℕ) (D : ℕ) (hD : 0 < D) (hDL : D ≤ 2 ^ L)
    (hint : ∃ z : ℤ, r * D = z) (hr : |r| ≤ 2 ^ L) : ratCode r < 2 ^ (4 * L + 4) := by
  obtain ⟨z, hz⟩ := hint
  have hden : r.den ≤ D := by
    have : (r.den : ℤ) ∣ D := by
      have := Rat.den_dvd z D
      have hr' : r = Rat.divInt z D := by
        rw [Rat.divInt_eq_div]; push_cast; field_simp; linarith [hz]
      rw [hr'] at *
      exact_mod_cast this
    exact Nat.le_of_dvd hD (by exact_mod_cast this)
  have hnum : (r.num.natAbs : ℚ) ≤ 2 ^ L * 2 ^ L := by
    have h1 : (r.num : ℚ) = r * r.den := by rw [Rat.mul_den_eq_num]
    have h2 : (r.num.natAbs : ℚ) = |r| * r.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ r.den)]
    rw [h2]
    apply mul_le_mul hr _ (by positivity) (by positivity)
    exact_mod_cast hden.trans hDL
  have hnum' : r.num.natAbs ≤ 2 ^ (2 * L) := by
    rw [pow_mul', sq]; exact_mod_cast hnum
  have hcode : intCode r.num ≤ 2 ^ (2 * L + 1) := by
    unfold intCode
    split_ifs
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
  have hdenL : r.den ≤ 2 ^ (2 * L + 1) := by
    calc r.den ≤ 2 ^ L := hden.trans hDL
      _ ≤ 2 ^ (2 * L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc ratCode r < (max (intCode r.num) r.den + 1) ^ 2 := Nat.pair_lt_max_add_one_sq _ _
    _ ≤ (2 ^ (2 * L + 1) + 1) ^ 2 := by
        apply Nat.pow_le_pow_left; omega
    _ ≤ (2 ^ (2 * L + 2)) ^ 2 := by
        apply Nat.pow_le_pow_left
        have : 1 ≤ 2 ^ (2 * L + 1) := Nat.one_le_two_pow
        rw [pow_succ 2 (2 * L + 1)]; omega
    _ = 2 ^ (4 * L + 4) := by rw [← pow_mul]; ring_nf

end Problem
