import Proof.Basic
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT

/-!
# The reduction from `∀∃`-QBF: definitions and the gate structure of a formula

A quantifier-free matrix is turned into a "typed circuit": every node `i` of the formula (in
prefix order, as in `QBF.tokens`) becomes the query variable `2 i`, every propositional
variable `v` the query variable `2 v + 1`, and every node an atom with its own relation symbol
`relNode i` relating the node to its children (or to its variable).
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

/-! ### Numbering -/

/-- The element of type `t` carrying bit (or copy) `b`. -/
def elem (t b : ℕ) : ℕ := 4 * t + 2 * b
/-- The gadget elements. -/
def gad (j : ℕ) : ℕ := 2 * j + 1

def relRoot : ℕ := 0
def relNode (i : ℕ) : ℕ := 4 * i + 4
def relT (v : ℕ) : ℕ := 4 * v + 5
def relF (v : ℕ) : ℕ := 4 * v + 6
def relA (j : ℕ) : ℕ := 4 * j + 7

def bitN (b : Bool) : ℕ := if b then 1 else 0

@[simp] lemma bitN_true : bitN true = 1 := rfl
@[simp] lemma bitN_false : bitN false = 0 := rfl

lemma elem_inj {t t' b b' : ℕ} (hb : b ≤ 1) (hb' : b' ≤ 1) (h : elem t b = elem t' b') :
    t = t' ∧ b = b' := by
  unfold elem at h; omega

lemma elem_bitN_inj {t t' : ℕ} {b b' : Bool} (h : elem t (bitN b) = elem t' (bitN b')) :
    t = t' ∧ b = b' := by
  have := elem_inj (by cases b <;> simp) (by cases b' <;> simp) h
  refine ⟨this.1, ?_⟩
  cases b <;> cases b' <;> simp_all

/-! ### Gates -/

/-- The gate atoms of a formula whose root is node `off`, with their kinds. -/
def gateList : QBF ℕ → ℕ → List (QBF.Kind × Atom)
  | .var v, off => [(.var, ⟨relNode off, [2 * off, 2 * v + 1]⟩)]
  | .top, off => [(.top, ⟨relNode off, [2 * off]⟩)]
  | .bot, off => [(.bot, ⟨relNode off, [2 * off]⟩)]
  | .not φ, off => (.not, ⟨relNode off, [2 * off, 2 * (off + 1)]⟩) :: gateList φ (off + 1)
  | .and φ ψ, off =>
    (.and, ⟨relNode off, [2 * off, 2 * (off + 1), 2 * (off + 1 + φ.tokens.length)]⟩) ::
      (gateList φ (off + 1) ++ gateList ψ (off + 1 + φ.tokens.length))
  | .or φ ψ, off =>
    (.or, ⟨relNode off, [2 * off, 2 * (off + 1), 2 * (off + 1 + φ.tokens.length)]⟩) ::
      (gateList φ (off + 1) ++ gateList ψ (off + 1 + φ.tokens.length))
  | .ex _ _, _ => []
  | .all _ _, _ => []

/-- The facts of the negative example describing the possible evaluations of a gate. -/
def evalFacts : QBF.Kind × Atom → List Atom
  | (.var, γ) => [false, true].map fun b =>
      ⟨γ.rel, [elem (γ.args.getD 0 0) (bitN b), elem (γ.args.getD 1 0) (bitN b)]⟩
  | (.top, γ) => [⟨γ.rel, [elem (γ.args.getD 0 0) 1]⟩]
  | (.bot, γ) => [⟨γ.rel, [elem (γ.args.getD 0 0) 0]⟩]
  | (.not, γ) => [false, true].map fun b =>
      ⟨γ.rel, [elem (γ.args.getD 0 0) (bitN !b), elem (γ.args.getD 1 0) (bitN b)]⟩
  | (.and, γ) => [false, true].flatMap fun b₁ => [false, true].map fun b₂ =>
      ⟨γ.rel, [elem (γ.args.getD 0 0) (bitN (b₁ && b₂)), elem (γ.args.getD 1 0) (bitN b₁),
        elem (γ.args.getD 2 0) (bitN b₂)]⟩
  | (.or, γ) => [false, true].flatMap fun b₁ => [false, true].map fun b₂ =>
      ⟨γ.rel, [elem (γ.args.getD 0 0) (bitN (b₁ || b₂)), elem (γ.args.getD 1 0) (bitN b₁),
        elem (γ.args.getD 2 0) (bitN b₂)]⟩
  | _ => []

lemma two_mul_mod_ne (n : ℕ) : ¬ (2 * n % 2 = 1) := by omega

lemma tokens_length_pos (φ : QBF ℕ) : 0 < φ.tokens.length := by
  cases φ <;> simp [QBF.tokens]

lemma length_gateList {φ : QBF ℕ} (hφ : φ.QuantifierFree) (off : ℕ) :
    (gateList φ off).length = φ.tokens.length := by
  induction φ generalizing off with
  | var v => rfl
  | top => rfl
  | bot => rfl
  | not φ ih => simp [gateList, QBF.tokens, ih hφ]
  | and φ ψ ihφ ihψ => simp [gateList, QBF.tokens, ihφ hφ.1, ihψ hφ.2]
  | or φ ψ ihφ ihψ => simp [gateList, QBF.tokens, ihφ hφ.1, ihψ hφ.2]
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

/-- The shape of the gates: relation symbol and first argument give the node, arguments are
variables or nodes of the subformula. -/
lemma gateList_range (φ : QBF ℕ) (off : ℕ) :
    ∀ x ∈ gateList φ off, (∃ i, off ≤ i ∧ i < off + φ.tokens.length ∧
      x.2.rel = relNode i ∧ x.2.args.head? = some (2 * i)) ∧
      ∀ t ∈ x.2.args, t % 2 = 1 ∨ (off ≤ t / 2 ∧ t / 2 < off + φ.tokens.length) := by
  induction φ generalizing off with
  | var v =>
    simp only [gateList, List.mem_singleton, QBF.tokens, List.length_singleton]
    rintro x rfl
    refine ⟨⟨off, le_rfl, by omega, rfl, rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl) <;> omega
  | top | bot =>
    simp only [gateList, List.mem_singleton, QBF.tokens, List.length_singleton]
    rintro x rfl
    refine ⟨⟨off, le_rfl, by omega, rfl, rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro t rfl; omega
  | not φ ih =>
    simp only [gateList, List.mem_cons, QBF.tokens, List.length_cons]
    rintro x (rfl | hx)
    · refine ⟨⟨off, le_rfl, by omega, rfl, rfl⟩, ?_⟩
      have := tokens_length_pos φ
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl) <;> omega
    · obtain ⟨⟨i, h1, h2, h3, h4⟩, h5⟩ := ih (off + 1) x hx
      refine ⟨⟨i, by omega, by omega, h3, h4⟩, fun t ht => ?_⟩
      rcases h5 t ht with h | h
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    simp only [gateList, List.mem_cons, List.mem_append, QBF.tokens, List.length_cons,
      List.length_append]
    have := tokens_length_pos φ
    have := tokens_length_pos ψ
    rintro x (rfl | hx | hx)
    · refine ⟨⟨off, le_rfl, by omega, rfl, rfl⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl | rfl) <;> omega
    · obtain ⟨⟨i, h1, h2, h3, h4⟩, h5⟩ := ihφ (off + 1) x hx
      refine ⟨⟨i, by omega, by omega, h3, h4⟩, fun t ht => ?_⟩
      rcases h5 t ht with h | h
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
    · obtain ⟨⟨i, h1, h2, h3, h4⟩, h5⟩ := ihψ _ x hx
      refine ⟨⟨i, by omega, by omega, h3, h4⟩, fun t ht => ?_⟩
      rcases h5 t ht with h | h
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
  | ex v φ => simp [gateList]
  | all v φ => simp [gateList]

lemma relNode_inj {i j : ℕ} (h : relNode i = relNode j) : i = j := by
  unfold relNode at h; omega

/-- Distinct gates have distinct relation symbols. -/
lemma gateList_rel_inj (φ : QBF ℕ) (off : ℕ) :
    ∀ x ∈ gateList φ off, ∀ y ∈ gateList φ off, x.2.rel = y.2.rel → x = y := by
  induction φ generalizing off with
  | var v | top | bot => simp [gateList]
  | not φ ih =>
    simp only [gateList, List.mem_cons]
    have hr := gateList_range φ (off + 1)
    rintro x (rfl | hx) y (rfl | hy) e
    · rfl
    · obtain ⟨⟨i, h1, -, h3, -⟩, -⟩ := hr y hy
      rw [h3] at e; have := relNode_inj e; omega
    · obtain ⟨⟨i, h1, -, h3, -⟩, -⟩ := hr x hx
      rw [h3] at e; have := relNode_inj e; omega
    · exact ih _ x hx y hy e
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    simp only [gateList, List.mem_cons, List.mem_append]
    have hr1 := gateList_range φ (off + 1)
    have hr2 := gateList_range ψ (off + 1 + φ.tokens.length)
    rintro x (rfl | hx | hx) y (rfl | hy | hy) e
    · rfl
    · obtain ⟨⟨i, h1, -, h3, -⟩, -⟩ := hr1 y hy
      rw [h3] at e; have := relNode_inj e; omega
    · obtain ⟨⟨i, h1, -, h3, -⟩, -⟩ := hr2 y hy
      rw [h3] at e; have := relNode_inj e; omega
    · obtain ⟨⟨i, h1, -, h3, -⟩, -⟩ := hr1 x hx
      rw [h3] at e; have := relNode_inj e; omega
    · exact ihφ _ x hx y hy e
    · obtain ⟨⟨i, -, h2, h3, -⟩, -⟩ := hr1 x hx
      obtain ⟨⟨j, h1', -, h3', -⟩, -⟩ := hr2 y hy
      rw [h3, h3'] at e; have := relNode_inj e; omega
    · obtain ⟨⟨i, h1, -, h3, -⟩, -⟩ := hr2 x hx
      rw [h3] at e; have := relNode_inj e; omega
    · obtain ⟨⟨i, h1, -, h3, -⟩, -⟩ := hr2 x hx
      obtain ⟨⟨j, -, h2', h3', -⟩, -⟩ := hr1 y hy
      rw [h3, h3'] at e; have := relNode_inj e; omega
    · exact ihψ _ x hx y hy e
  | ex v φ => simp [gateList]
  | all v φ => simp [gateList]

/-- Evaluations satisfy all gates. -/
lemma exists_val (σ : ℕ → Bool) {φ : QBF ℕ} (hφ : φ.QuantifierFree) (off : ℕ) :
    ∃ val : ℕ → Bool, (∀ v, val (2 * v + 1) = σ v) ∧ val (2 * off) = φ.eval σ ∧
      ∀ x ∈ gateList φ off, x.2.map (fun t => elem t (bitN (val t))) ∈ evalFacts x := by
  induction φ generalizing off with
  | var v =>
    refine ⟨fun t => if t % 2 = 1 then σ (t / 2) else σ v, fun w => ?_, ?_, ?_⟩
    · simp only [show (2 * w + 1) % 2 = 1 by omega, ite_true]; congr 1; omega
    · simp only [two_mul_mod_ne off, ite_false, QBF.eval_var]
    · simp only [gateList, List.mem_singleton, forall_eq]
      simp only [evalFacts, Atom.map, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, two_mul_mod_ne off, ite_false,
        show (2 * v + 1) % 2 = 1 by omega, ite_true, show (2 * v + 1) / 2 = v by omega,
        List.mem_cons, Atom.mk.injEq, List.cons.injEq, true_and, and_true, List.not_mem_nil,
        or_false]
      cases σ v <;> simp
  | top =>
    refine ⟨fun t => if t % 2 = 1 then σ (t / 2) else true, fun w => ?_, ?_, ?_⟩
    · simp only [show (2 * w + 1) % 2 = 1 by omega, ite_true]; congr 1; omega
    · simp only [two_mul_mod_ne off, ite_false, QBF.eval_top]
    · simp [gateList, evalFacts, Atom.map, two_mul_mod_ne off]
  | bot =>
    refine ⟨fun t => if t % 2 = 1 then σ (t / 2) else false, fun w => ?_, ?_, ?_⟩
    · simp only [show (2 * w + 1) % 2 = 1 by omega, ite_true]; congr 1; omega
    · simp only [two_mul_mod_ne off, ite_false, QBF.eval_bot]
    · simp [gateList, evalFacts, Atom.map, two_mul_mod_ne off]
  | not φ ih =>
    obtain ⟨v1, hv1, hr1, hg1⟩ := ih hφ (off + 1)
    let val : ℕ → Bool := fun t => if t = 2 * off then !φ.eval σ else v1 t
    have hodd : ∀ w, val (2 * w + 1) = σ w := fun w => by
      simp only [val, show 2 * w + 1 ≠ 2 * off by omega, ite_false, hv1]
    refine ⟨val, hodd, by simp [val], ?_⟩
    simp only [gateList, List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, fun x hx => ?_⟩
    · have : val (2 * (off + 1)) = φ.eval σ := by
        simp only [val, show 2 * (off + 1) ≠ 2 * off by omega, ite_false, hr1]
      simp only [evalFacts, Atom.map, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.getD_cons_succ, this]
      simp only [val, ite_true, List.mem_cons, Atom.mk.injEq, List.cons.injEq, true_and,
        and_true, List.not_mem_nil, or_false]
      cases φ.eval σ <;> simp
    · have : x.2.map (fun t => elem t (bitN (val t))) = x.2.map (fun t => elem t (bitN (v1 t))) := by
        apply Atom.map_congr
        intro t ht
        rcases ((gateList_range φ (off + 1)) x hx).2 t ht with h | h
        · obtain ⟨w, rfl⟩ : ∃ w, t = 2 * w + 1 := ⟨t / 2, by omega⟩
          rw [hodd, hv1]
        · simp only [val, show t ≠ 2 * off by omega, ite_false]
      rw [this]; exact hg1 x hx
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    obtain ⟨v1, hv1, hr1, hg1⟩ := ihφ hφ.1 (off + 1)
    obtain ⟨v2, hv2, hr2, hg2⟩ := ihψ hφ.2 (off + 1 + φ.tokens.length)
    have hpos := tokens_length_pos φ
    first
    | let val : ℕ → Bool := fun t => if t % 2 = 1 then σ (t / 2) else
        if t = 2 * off then (φ.eval σ && ψ.eval σ) else
        if t / 2 < off + 1 + φ.tokens.length then v1 t else v2 t
      have hodd : ∀ w, val (2 * w + 1) = σ w := fun w => by
        simp only [val, show (2 * w + 1) % 2 = 1 by omega, ite_true]; congr 1; omega
      refine ⟨val, hodd, by simp [val, two_mul_mod_ne off], ?_⟩
      simp only [gateList, List.mem_cons, List.mem_append, forall_eq_or_imp]
      refine ⟨?_, fun x hx => ?_⟩
      · have e1 : val (2 * (off + 1)) = φ.eval σ := by
          simp only [val, two_mul_mod_ne (off + 1),
            show 2 * (off + 1) ≠ 2 * off by omega, ite_false,
            show 2 * (off + 1) / 2 < off + 1 + φ.tokens.length by omega, ite_true, hr1]
        have e2 : val (2 * (off + 1 + φ.tokens.length)) = ψ.eval σ := by
          simp only [val, two_mul_mod_ne (off + 1 + φ.tokens.length),
            show 2 * (off + 1 + φ.tokens.length) ≠ 2 * off by omega, ite_false,
            show ¬ 2 * (off + 1 + φ.tokens.length) / 2 < off + 1 + φ.tokens.length by omega, hr2]
        have e0 : val (2 * off) = (φ.eval σ && ψ.eval σ) := by
          simp [val, two_mul_mod_ne off]
        simp only [evalFacts, Atom.map, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, e0, e1, e2]
        cases φ.eval σ <;> cases ψ.eval σ <;> simp
      · rcases hx with hx | hx
        · have : x.2.map (fun t => elem t (bitN (val t))) =
              x.2.map (fun t => elem t (bitN (v1 t))) := by
            apply Atom.map_congr
            intro t ht
            by_cases hpar : t % 2 = 1
            · obtain ⟨w, rfl⟩ : ∃ w, t = 2 * w + 1 := ⟨t / 2, by omega⟩
              rw [hodd, hv1]
            · have h := (((gateList_range φ (off + 1)) x hx).2 t ht).resolve_left hpar
              simp only [val, hpar, show t ≠ 2 * off by omega,
                ite_false, show t / 2 < off + 1 + φ.tokens.length by omega, ite_true]
          rw [this]; exact hg1 x hx
        · have : x.2.map (fun t => elem t (bitN (val t))) =
              x.2.map (fun t => elem t (bitN (v2 t))) := by
            apply Atom.map_congr
            intro t ht
            by_cases hpar : t % 2 = 1
            · obtain ⟨w, rfl⟩ : ∃ w, t = 2 * w + 1 := ⟨t / 2, by omega⟩
              rw [hodd, hv2]
            · have h := (((gateList_range ψ _) x hx).2 t ht).resolve_left hpar
              simp only [val, hpar, show t ≠ 2 * off by omega,
                ite_false, show ¬ t / 2 < off + 1 + φ.tokens.length by omega]
          rw [this]; exact hg2 x hx
    | let val : ℕ → Bool := fun t => if t % 2 = 1 then σ (t / 2) else
        if t = 2 * off then (φ.eval σ || ψ.eval σ) else
        if t / 2 < off + 1 + φ.tokens.length then v1 t else v2 t
      have hodd : ∀ w, val (2 * w + 1) = σ w := fun w => by
        simp only [val, show (2 * w + 1) % 2 = 1 by omega, ite_true]; congr 1; omega
      refine ⟨val, hodd, by simp [val, two_mul_mod_ne off], ?_⟩
      simp only [gateList, List.mem_cons, List.mem_append, forall_eq_or_imp]
      refine ⟨?_, fun x hx => ?_⟩
      · have e1 : val (2 * (off + 1)) = φ.eval σ := by
          simp only [val, two_mul_mod_ne (off + 1),
            show 2 * (off + 1) ≠ 2 * off by omega, ite_false,
            show 2 * (off + 1) / 2 < off + 1 + φ.tokens.length by omega, ite_true, hr1]
        have e2 : val (2 * (off + 1 + φ.tokens.length)) = ψ.eval σ := by
          simp only [val, two_mul_mod_ne (off + 1 + φ.tokens.length),
            show 2 * (off + 1 + φ.tokens.length) ≠ 2 * off by omega, ite_false,
            show ¬ 2 * (off + 1 + φ.tokens.length) / 2 < off + 1 + φ.tokens.length by omega, hr2]
        have e0 : val (2 * off) = (φ.eval σ || ψ.eval σ) := by
          simp [val, two_mul_mod_ne off]
        simp only [evalFacts, Atom.map, List.map_cons, List.map_nil, List.getD_cons_zero,
          List.getD_cons_succ, e0, e1, e2]
        cases φ.eval σ <;> cases ψ.eval σ <;> simp
      · rcases hx with hx | hx
        · have : x.2.map (fun t => elem t (bitN (val t))) =
              x.2.map (fun t => elem t (bitN (v1 t))) := by
            apply Atom.map_congr
            intro t ht
            by_cases hpar : t % 2 = 1
            · obtain ⟨w, rfl⟩ : ∃ w, t = 2 * w + 1 := ⟨t / 2, by omega⟩
              rw [hodd, hv1]
            · have h := (((gateList_range φ (off + 1)) x hx).2 t ht).resolve_left hpar
              simp only [val, hpar, show t ≠ 2 * off by omega,
                ite_false, show t / 2 < off + 1 + φ.tokens.length by omega, ite_true]
          rw [this]; exact hg1 x hx
        · have : x.2.map (fun t => elem t (bitN (val t))) =
              x.2.map (fun t => elem t (bitN (v2 t))) := by
            apply Atom.map_congr
            intro t ht
            by_cases hpar : t % 2 = 1
            · obtain ⟨w, rfl⟩ : ∃ w, t = 2 * w + 1 := ⟨t / 2, by omega⟩
              rw [hodd, hv2]
            · have h := (((gateList_range ψ _) x hx).2 t ht).resolve_left hpar
              simp only [val, hpar, show t ≠ 2 * off by omega,
                ite_false, show ¬ t / 2 < off + 1 + φ.tokens.length by omega]
          rw [this]; exact hg2 x hx
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

/-- The assignment read off a map into the negative example. -/
def readσ (h : ℕ → ℕ) (v : ℕ) : Bool := decide (h (2 * v + 1) / 2 % 2 = 1)

lemma readσ_of_eq {h : ℕ → ℕ} {v : ℕ} {b : Bool} (e : h (2 * v + 1) = elem (2 * v + 1) (bitN b)) :
    readσ h v = b := by
  unfold readσ; rw [e]; unfold elem; cases b <;> simp <;> omega

/-- A map sending every gate into its own evaluation facts computes the value of the formula. -/
lemma eval_of_map (h : ℕ → ℕ) {φ : QBF ℕ} (hφ : φ.QuantifierFree) (off : ℕ)
    (hg : ∀ x ∈ gateList φ off, x.2.map h ∈ evalFacts x) :
    h (2 * off) = elem (2 * off) (bitN (φ.eval (readσ h))) := by
  induction φ generalizing off with
  | var v =>
    have := hg _ (List.mem_singleton_self _)
    simp only [evalFacts, Atom.map, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.mem_cons, Atom.mk.injEq, List.cons.injEq, true_and, and_true,
      List.not_mem_nil, or_false] at this
    simp only [QBF.eval_var]
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [readσ_of_eq h2, h1]
    · rw [readσ_of_eq h2, h1]
  | top =>
    have := hg _ (List.mem_singleton_self _)
    simpa [evalFacts, Atom.map] using this
  | bot =>
    have := hg _ (List.mem_singleton_self _)
    simpa [evalFacts, Atom.map] using this
  | not φ ih =>
    have h0 := hg _ List.mem_cons_self
    have h1 := ih hφ (off + 1) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    simp only [evalFacts, Atom.map, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.mem_cons, Atom.mk.injEq, List.cons.injEq, true_and, and_true,
      List.not_mem_nil, or_false] at h0
    simp only [QBF.eval_not]
    rcases h0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    · rw [h1] at e2
      have := (elem_bitN_inj e2).2
      rw [e1, this]
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    have h0 := hg _ List.mem_cons_self
    have h1 := ihφ hφ.1 (off + 1) (fun x hx => hg x (List.mem_cons_of_mem _
      (List.mem_append_left _ hx)))
    have h2 := ihψ hφ.2 _ (fun x hx => hg x (List.mem_cons_of_mem _
      (List.mem_append_right _ hx)))
    simp only [evalFacts, Atom.map, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, Atom.mk.injEq, List.cons.injEq,
      true_and, and_true, List.not_mem_nil, or_false] at h0
    simp only [QBF.eval_and, QBF.eval_or]
    rcases h0 with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
    · rw [h1] at e1
      rw [h2] at e2
      have a1 := (elem_bitN_inj e1).2
      have a2 := (elem_bitN_inj e2).2
      rw [e0, a1, a2]
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

/-! ### The truth condition -/

def blockX (p : PrenexQBF) : List ℕ := p.blocks.getD 0 []
def blockY (p : PrenexQBF) : List ℕ := p.blocks.getD 1 []

/-- The universally quantified variables that are not rebound by the existential block. -/
def XV (p : PrenexQBF) : List ℕ := (blockX p).filter (fun v => !(blockY p).contains v)

def Truth (p : PrenexQBF) : Prop :=
  ∀ α : ℕ → Bool, ∃ β : ℕ → Bool, p.matrix.eval (fun v => if v ∈ XV p then α v else β v) = true

lemma updates_map_self (σ f : ℕ → Bool) (vs : List ℕ) (v : ℕ) (hv : v ∈ vs) :
    QBF.updates σ vs (vs.map f) v = f v := by
  induction vs generalizing σ with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [List.map_cons, QBF.updates]
    by_cases h : v ∈ xs
    · exact ih _ h
    · rw [QBF.updates_of_notMem h]
      have : v = x := by simp at hv; tauto
      subst this; simp

lemma mem_XV {p : PrenexQBF} {v : ℕ} : v ∈ XV p ↔ v ∈ blockX p ∧ v ∉ blockY p := by
  simp [XV]

theorem truth_iff {p : PrenexQBF} (hp : p.WellFormed 2) :
    (p.formula false).eval (fun _ => false) = true ↔ Truth p := by
  obtain ⟨hlen, hqf, hfree⟩ := hp
  obtain ⟨X, Y, hXY⟩ : ∃ X Y, p.blocks = [X, Y] := by
    match h : p.blocks, hlen with
    | [X, Y], _ => exact ⟨X, Y, rfl⟩
  have hX : blockX p = X := by simp [blockX, hXY]
  have hY : blockY p = Y := by simp [blockY, hXY]
  rw [PrenexQBF.eval_formula, hXY]
  simp only [List.map_cons, List.map_nil, alternation_false_cons, alternation_true_cons,
    alternation_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  constructor
  · intro H α
    obtain ⟨w2, hw2, hev⟩ := H (X.map α) (by simp)
    rw [QBF.updates_append (by simp)] at hev
    refine ⟨QBF.updates (QBF.updates (fun _ => false) X (X.map α)) Y w2, ?_⟩
    convert hev using 2
    funext v
    by_cases hv : v ∈ XV p
    · rw [ite_cond_eq_true _ _ (eq_true hv)]
      rw [mem_XV, hX, hY] at hv
      rw [QBF.updates_of_notMem hv.2, updates_map_self _ _ _ _ hv.1]
    · rw [ite_cond_eq_false _ _ (eq_false hv)]
  · intro H w1 hw1
    obtain ⟨β, hβ⟩ := H (QBF.updates (fun _ => false) X w1)
    refine ⟨Y.map β, by simp, ?_⟩
    rw [QBF.updates_append hw1]
    rw [← hβ]
    apply QBF.eval_congr
    intro v hv
    have hv' : v ∈ X ∨ v ∈ Y := by
      have := hfree hv
      rw [hXY] at this
      simpa using this
    by_cases hvY : v ∈ Y
    · rw [updates_map_self _ _ _ _ hvY]
      rw [if_neg]; rw [mem_XV, hY]; tauto
    · rw [QBF.updates_of_notMem hvY]
      rw [if_pos]; rw [mem_XV, hX, hY]; tauto

end Hard
