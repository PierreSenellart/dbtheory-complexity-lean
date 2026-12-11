import Proof.Basic
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# The formula gadget of the hardness reduction

A quantifier-free formula is turned into a set of atoms over the gate symbols: every
non-variable node of the formula becomes a query variable, related to the query variables of its
children by an atom `NOT(c, n)`, `AND(c₁, c₂, n)`, `OR(c₁, c₂, n)`, `TOP(n)` or `BOT(n)`.
Formula variables are numbered by their index in a list `L` (`vid`), nodes by their position in
the reversed token list (`node`). The gadget is computed by a right-to-left scan of the tokens
with a stack (`step`), and described recursively by `gad`.

Symbols: `0 = T`, `1 = F`, `2 = R` (root), `3 = TOP`, `4 = BOT`, `5 = NOT`, `6 = AND`, `7 = OR`,
and `8 + u` is the identity marker of the query variable `u`.
-/

namespace Hard

open Cslib.Logic.PL Problem

abbrev Tok := QBF.Kind × ℕ

/-- Query variable of the formula variable `v`. -/
def vid (L : List ℕ) (v : ℕ) : ℕ := 2 * L.idxOf v

/-- Query variable of the node at reversed token position `j`. -/
def node (j : ℕ) : ℕ := 2 * j + 1

def kindIs (k k' : QBF.Kind) : Bool := decide (k = k')

/-- One step of the scan of the reversed tokens: a stack of query variables and the atoms so far. -/
def step (L : List ℕ) (s : List ℕ × List Atom) (e : Tok × ℕ) : List ℕ × List Atom :=
  if kindIs e.1.1 .var then (vid L e.1.2 :: s.1, s.2)
  else if kindIs e.1.1 .top then (node e.2 :: s.1, s.2 ++ [(3, [node e.2])])
  else if kindIs e.1.1 .bot then (node e.2 :: s.1, s.2 ++ [(4, [node e.2])])
  else if kindIs e.1.1 .not then (node e.2 :: s.1.tail, s.2 ++ [(5, [s.1.headD 0, node e.2])])
  else if kindIs e.1.1 .and then
    (node e.2 :: s.1.tail.tail, s.2 ++ [(6, [s.1.headD 0, s.1.tail.headD 0, node e.2])])
  else if kindIs e.1.1 .or then
    (node e.2 :: s.1.tail.tail, s.2 ++ [(7, [s.1.headD 0, s.1.tail.headD 0, node e.2])])
  else s

/-- Number of tokens. -/
abbrev sz (φ : QBF ℕ) : ℕ := φ.tokens.length

/-- The gadget of a formula whose reversed tokens start at position `j`: its atoms and its root. -/
def gad (L : List ℕ) : QBF ℕ → ℕ → List Atom × ℕ
  | .var v, _ => ([], vid L v)
  | .top, j => ([(3, [node j])], node j)
  | .bot, j => ([(4, [node j])], node j)
  | .not φ, j =>
    ((gad L φ j).1 ++ [(5, [(gad L φ j).2, node (j + sz φ)])], node (j + sz φ))
  | .and φ ψ, j =>
    ((gad L ψ j).1 ++ (gad L φ (j + sz ψ)).1 ++
      [(6, [(gad L φ (j + sz ψ)).2, (gad L ψ j).2, node (j + sz ψ + sz φ)])],
      node (j + sz ψ + sz φ))
  | .or φ ψ, j =>
    ((gad L ψ j).1 ++ (gad L φ (j + sz ψ)).1 ++
      [(7, [(gad L φ (j + sz ψ)).2, (gad L ψ j).2, node (j + sz ψ + sz φ)])],
      node (j + sz ψ + sz φ))
  | .ex _ _, _ => ([], 0)
  | .all _ _, _ => ([], 0)

theorem foldl_step {φ : QBF ℕ} (hφ : φ.QuantifierFree) (L : List ℕ) (j : ℕ) (st : List ℕ)
    (A : List Atom) :
    (φ.tokens.reverse.zipIdx j).foldl (step L) (st, A) =
      ((gad L φ j).2 :: st, A ++ (gad L φ j).1) := by
  induction φ generalizing j st A with
  | var v => simp [QBF.tokens, step, kindIs, gad]
  | top => simp [QBF.tokens, step, kindIs, gad]
  | bot => simp [QBF.tokens, step, kindIs, gad]
  | not φ ih =>
    simp only [QBF.tokens, List.reverse_cons, List.zipIdx_append, List.foldl_append,
      ih hφ, List.length_reverse, List.zipIdx_singleton, List.foldl_cons, List.foldl_nil]
    simp [step, kindIs, gad, sz]
  | and φ ψ ihφ ihψ =>
    simp only [QBF.tokens, List.reverse_cons, List.reverse_append, List.zipIdx_append,
      List.foldl_append, ihψ hφ.2, ihφ hφ.1, List.length_reverse, List.zipIdx_singleton,
      List.foldl_cons, List.foldl_nil]
    simp [step, kindIs, gad, sz, Nat.add_assoc]
  | or φ ψ ihφ ihψ =>
    simp only [QBF.tokens, List.reverse_cons, List.reverse_append, List.zipIdx_append,
      List.foldl_append, ihψ hφ.2, ihφ hφ.1, List.length_reverse, List.zipIdx_singleton,
      List.foldl_cons, List.foldl_nil]
    simp [step, kindIs, gad, sz, Nat.add_assoc]
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

theorem sz_pos (φ : QBF ℕ) : 0 < sz φ := by
  cases φ <;> simp [sz, QBF.tokens]

/-! ### Support of the gadget -/

/-- A query variable belongs to the gadget of `φ` at `j`: a formula variable or a node in range. -/
def InSupp (L : List ℕ) (φ : QBF ℕ) (j u : ℕ) : Prop :=
  (∃ v ∈ φ.freeVars, u = vid L v) ∨ (∃ k, j ≤ k ∧ k < j + sz φ ∧ u = node k)

theorem gad_supp {φ : QBF ℕ} (hφ : φ.QuantifierFree) (L : List ℕ) (j : ℕ) :
    InSupp L φ j (gad L φ j).2 ∧ ∀ f ∈ (gad L φ j).1, ∀ u ∈ f.2, InSupp L φ j u := by
  induction φ generalizing j with
  | var v => exact ⟨.inl ⟨v, by simp, rfl⟩, by simp [gad]⟩
  | top | bot =>
    refine ⟨.inr ⟨j, le_rfl, by simp [sz, QBF.tokens], rfl⟩, ?_⟩
    intro f hf u hu
    simp only [gad, List.mem_singleton] at hf
    subst hf
    simp only [List.mem_singleton] at hu
    subst hu
    exact .inr ⟨j, le_rfl, by simp [sz, QBF.tokens], rfl⟩
  | not φ ih =>
    obtain ⟨h1, h2⟩ := ih hφ j
    have hsz : sz φ.not = sz φ + 1 := by simp [sz, QBF.tokens]
    have hmono : ∀ u, InSupp L φ j u → InSupp L φ.not j u := by
      rintro u (⟨v, hv, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
      · exact .inl ⟨v, by simpa using hv, rfl⟩
      · exact .inr ⟨k, hk1, by omega, rfl⟩
    have htop : InSupp L φ.not j (node (j + sz φ)) := .inr ⟨j + sz φ, by omega, by omega, rfl⟩
    refine ⟨htop, ?_⟩
    intro f hf u hu
    simp only [gad, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact hmono u (h2 f hf u hu)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hmono _ h1
      · exact htop
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    obtain ⟨h1, h2⟩ := ihφ hφ.1 (j + sz ψ)
    obtain ⟨g1, g2⟩ := ihψ hφ.2 j
    have hsz : sz (φ.and ψ) = sz φ + sz ψ + 1 ∧ sz (φ.or ψ) = sz φ + sz ψ + 1 := by
      simp [sz, QBF.tokens] <;> omega
    first
    | (have hmono1 : ∀ u, InSupp L φ (j + sz ψ) u → InSupp L (φ.and ψ) j u := by
        rintro u (⟨v, hv, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
        · exact .inl ⟨v, by simp [hv], rfl⟩
        · exact .inr ⟨k, by omega, by omega, rfl⟩
       have hmono2 : ∀ u, InSupp L ψ j u → InSupp L (φ.and ψ) j u := by
        rintro u (⟨v, hv, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
        · exact .inl ⟨v, by simp [hv], rfl⟩
        · exact .inr ⟨k, by omega, by omega, rfl⟩
       have htop : InSupp L (φ.and ψ) j (node (j + sz ψ + sz φ)) :=
        .inr ⟨j + sz ψ + sz φ, by omega, by omega, rfl⟩
       refine ⟨htop, ?_⟩
       intro f hf u hu
       simp only [gad, List.mem_append, List.mem_singleton] at hf
       rcases hf with (hf | hf) | rfl
       · exact hmono2 u (g2 f hf u hu)
       · exact hmono1 u (h2 f hf u hu)
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl | rfl
         · exact hmono1 _ h1
         · exact hmono2 _ g1
         · exact htop)
    | (have hmono1 : ∀ u, InSupp L φ (j + sz ψ) u → InSupp L (φ.or ψ) j u := by
        rintro u (⟨v, hv, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
        · exact .inl ⟨v, by simp [hv], rfl⟩
        · exact .inr ⟨k, by omega, by omega, rfl⟩
       have hmono2 : ∀ u, InSupp L ψ j u → InSupp L (φ.or ψ) j u := by
        rintro u (⟨v, hv, rfl⟩ | ⟨k, hk1, hk2, rfl⟩)
        · exact .inl ⟨v, by simp [hv], rfl⟩
        · exact .inr ⟨k, by omega, by omega, rfl⟩
       have htop : InSupp L (φ.or ψ) j (node (j + sz ψ + sz φ)) :=
        .inr ⟨j + sz ψ + sz φ, by omega, by omega, rfl⟩
       refine ⟨htop, ?_⟩
       intro f hf u hu
       simp only [gad, List.mem_append, List.mem_singleton] at hf
       rcases hf with (hf | hf) | rfl
       · exact hmono2 u (g2 f hf u hu)
       · exact hmono1 u (h2 f hf u hu)
       · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
         rcases hu with rfl | rfl | rfl
         · exact hmono1 _ h1
         · exact hmono2 _ g1
         · exact htop)
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

/-- The symbols of gadget atoms are gate symbols `3, …, 7`, with the right arities. -/
theorem gad_atoms (L : List ℕ) (φ : QBF ℕ) (j : ℕ) :
    ∀ f ∈ (gad L φ j).1, (f.1 = 3 ∧ f.2.length = 1) ∨ (f.1 = 4 ∧ f.2.length = 1) ∨
      (f.1 = 5 ∧ f.2.length = 2) ∨ (f.1 = 6 ∧ f.2.length = 3) ∨ (f.1 = 7 ∧ f.2.length = 3) := by
  induction φ generalizing j with
  | var v => simp [gad]
  | top => simp [gad]
  | bot => simp [gad]
  | not φ ih =>
    intro f hf
    simp only [gad, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · exact ih j f hf
    · simp
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    intro f hf
    simp only [gad, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hf | hf) | rfl
    · exact ihψ j f hf
    · exact ihφ _ f hf
    · simp
  | ex v φ => simp [gad]
  | all v φ => simp [gad]

/-! ### Truth tables -/

/-- The gate facts of the negative example: truth tables over `{0, 1}`, true constants and
choices, and a false root. -/
def gateNeg : List Atom :=
  [(0, [1]), (1, [0]), (2, [0]), (3, [1]), (4, [0]), (5, [0, 1]), (5, [1, 0]),
    (6, [0, 0, 0]), (6, [0, 1, 0]), (6, [1, 0, 0]), (6, [1, 1, 1]),
    (7, [0, 0, 0]), (7, [0, 1, 1]), (7, [1, 0, 1]), (7, [1, 1, 1])]

theorem not_mem_gateNeg {a b : ℕ} : ((5 : ℕ), [a, b]) ∈ gateNeg ↔ (a = 0 ∧ b = 1) ∨
    (a = 1 ∧ b = 0) := by
  simp [gateNeg]

theorem and_mem_gateNeg {a b c : ℕ} : ((6 : ℕ), [a, b, c]) ∈ gateNeg ↔
    (a ≤ 1 ∧ b ≤ 1 ∧ c = a * b) := by
  simp only [gateNeg, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, List.cons.injEq, and_true,
    or_false]
  norm_num
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
  · rintro ⟨ha, hb, rfl⟩
    interval_cases a <;> interval_cases b <;> simp

theorem or_mem_gateNeg {a b c : ℕ} : ((7 : ℕ), [a, b, c]) ∈ gateNeg ↔
    (a ≤ 1 ∧ b ≤ 1 ∧ c = max a b) := by
  simp only [gateNeg, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, List.cons.injEq, and_true,
    or_false]
  norm_num
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
  · rintro ⟨ha, hb, rfl⟩
    interval_cases a <;> interval_cases b <;> simp

theorem top_mem_gateNeg {a : ℕ} : ((3 : ℕ), [a]) ∈ gateNeg ↔ a = 1 := by
  simp [gateNeg]

theorem bot_mem_gateNeg {a : ℕ} : ((4 : ℕ), [a]) ∈ gateNeg ↔ a = 0 := by
  simp [gateNeg]

/-- **Gadget soundness.** A map sending the gadget into the truth tables computes the value of
the formula at its root, under the assignment read off the formula variables. -/
theorem gad_eval_of_hom {φ : QBF ℕ} (hφ : φ.QuantifierFree) (L : List ℕ) (j : ℕ) (h : ℕ → ℕ)
    (hatoms : ∀ f ∈ (gad L φ j).1, (f.1, f.2.map h) ∈ gateNeg)
    (hvars : ∀ v ∈ φ.freeVars, h (vid L v) ≤ 1) :
    h (gad L φ j).2 = (φ.eval fun v => decide (h (vid L v) = 1)).toNat := by
  induction φ generalizing j with
  | var v =>
    have := hvars v (by simp)
    simp only [gad, QBF.eval_var]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h0 | h1 <;> simp [*]
  | top =>
    have := hatoms (3, [node j]) (by simp [gad])
    simpa [top_mem_gateNeg, gad] using this
  | bot =>
    have := hatoms (4, [node j]) (by simp [gad])
    simpa [bot_mem_gateNeg, gad] using this
  | not φ ih =>
    have hsub := ih hφ j (fun f hf => hatoms f (by simp [gad, hf]))
      (fun v hv => hvars v (by simpa using hv))
    have := hatoms (5, [(gad L φ j).2, node (j + sz φ)]) (by simp [gad])
    simp only [List.map_cons, List.map_nil] at this
    rw [not_mem_gateNeg, hsub] at this
    simp only [gad, QBF.eval_not]
    cases hb : φ.eval (fun v => decide (h (vid L v) = 1)) <;> simp_all
  | and φ ψ ihφ ihψ =>
    have h1 := ihφ hφ.1 (j + sz ψ) (fun f hf => hatoms f (by simp [gad, hf]))
      (fun v hv => hvars v (by simp [hv]))
    have h2 := ihψ hφ.2 j (fun f hf => hatoms f (by simp [gad, hf]))
      (fun v hv => hvars v (by simp [hv]))
    have := hatoms (6, [(gad L φ (j + sz ψ)).2, (gad L ψ j).2, node (j + sz ψ + sz φ)])
      (by simp [gad])
    simp only [List.map_cons, List.map_nil] at this
    rw [and_mem_gateNeg, h1, h2] at this
    simp only [gad, QBF.eval_and]
    rw [this.2.2]
    cases φ.eval (fun v => decide (h (vid L v) = 1)) <;>
      cases ψ.eval (fun v => decide (h (vid L v) = 1)) <;> rfl
  | or φ ψ ihφ ihψ =>
    have h1 := ihφ hφ.1 (j + sz ψ) (fun f hf => hatoms f (by simp [gad, hf]))
      (fun v hv => hvars v (by simp [hv]))
    have h2 := ihψ hφ.2 j (fun f hf => hatoms f (by simp [gad, hf]))
      (fun v hv => hvars v (by simp [hv]))
    have := hatoms (7, [(gad L φ (j + sz ψ)).2, (gad L ψ j).2, node (j + sz ψ + sz φ)])
      (by simp [gad])
    simp only [List.map_cons, List.map_nil] at this
    rw [or_mem_gateNeg, h1, h2] at this
    simp only [gad, QBF.eval_or]
    rw [this.2.2]
    cases φ.eval (fun v => decide (h (vid L v) = 1)) <;>
      cases ψ.eval (fun v => decide (h (vid L v) = 1)) <;> rfl
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

/-! ### The canonical map of an assignment -/

/-- The map sending every node of the gadget to the value of its subformula under `t`, and
every other query variable `u` to `base u`. -/
def hval (base : ℕ → ℕ) (t : ℕ → Bool) : QBF ℕ → ℕ → ℕ → ℕ
  | .var _, _ => base
  | .top, j => fun u => if u = node j then 1 else base u
  | .bot, j => fun u => if u = node j then 0 else base u
  | .not φ, j => fun u => if u = node (j + sz φ) then (!φ.eval t).toNat else hval base t φ j u
  | .and φ ψ, j => fun u =>
    if u = node (j + sz ψ + sz φ) then (φ.eval t && ψ.eval t).toNat
    else if u < node (j + sz ψ) then hval base t ψ j u else hval base t φ (j + sz ψ) u
  | .or φ ψ, j => fun u =>
    if u = node (j + sz ψ + sz φ) then (φ.eval t || ψ.eval t).toNat
    else if u < node (j + sz ψ) then hval base t ψ j u else hval base t φ (j + sz ψ) u
  | .ex _ _, _ => base
  | .all _ _, _ => base

theorem hval_outside (base : ℕ → ℕ) (t : ℕ → Bool) (φ : QBF ℕ) (j u : ℕ)
    (hu : ¬∃ k, j ≤ k ∧ k < j + sz φ ∧ u = node k) : hval base t φ j u = base u := by
  induction φ generalizing j with
  | var v => rfl
  | top =>
    simp only [hval]
    rw [if_neg]
    rintro rfl
    exact hu ⟨j, le_rfl, by simp [sz, QBF.tokens], rfl⟩
  | bot =>
    simp only [hval]
    rw [if_neg]
    rintro rfl
    exact hu ⟨j, le_rfl, by simp [sz, QBF.tokens], rfl⟩
  | not φ ih =>
    have hsz : sz φ.not = sz φ + 1 := by simp [sz, QBF.tokens]
    simp only [hval]
    rw [if_neg, ih]
    · rintro ⟨k, hk1, hk2, rfl⟩; exact hu ⟨k, hk1, by omega, rfl⟩
    · rintro rfl; exact hu ⟨j + sz φ, by omega, by omega, rfl⟩
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    have hsz : sz (φ.and ψ) = sz φ + sz ψ + 1 ∧ sz (φ.or ψ) = sz φ + sz ψ + 1 := by
      simp [sz, QBF.tokens] <;> omega
    simp only [hval]
    rw [if_neg]
    · split_ifs
      · rw [ihψ]; rintro ⟨k, hk1, hk2, rfl⟩; exact hu ⟨k, hk1, by omega, rfl⟩
      · rw [ihφ]; rintro ⟨k, hk1, hk2, rfl⟩; exact hu ⟨k, by omega, by omega, rfl⟩
    · rintro rfl; exact hu ⟨j + sz ψ + sz φ, by omega, by omega, rfl⟩
  | ex v φ => rfl
  | all v φ => rfl

theorem vid_ne_node (L : List ℕ) (v k : ℕ) : vid L v ≠ node k := by
  unfold vid node; omega

/-- **Gadget completeness.** Under `t`, the canonical map sends the gadget into the truth tables
and its root to the value of the formula. -/
theorem gad_hom_of_eval {φ : QBF ℕ} (hφ : φ.QuantifierFree) (L : List ℕ) (j : ℕ)
    (base : ℕ → ℕ) (t : ℕ → Bool) (hbase : ∀ v ∈ φ.freeVars, base (vid L v) = (t v).toNat) :
    (∀ f ∈ (gad L φ j).1, (f.1, f.2.map (hval base t φ j)) ∈ gateNeg) ∧
      hval base t φ j (gad L φ j).2 = (φ.eval t).toNat := by
  induction φ generalizing j with
  | var v =>
    refine ⟨by simp [gad], ?_⟩
    simpa [gad, hval] using hbase v (by simp)
  | top => simp [gad, hval, gateNeg]
  | bot => simp [gad, hval, gateNeg]
  | not φ ih =>
    obtain ⟨ih1, ih2⟩ := ih hφ j (fun v hv => hbase v (by simpa using hv))
    have hsupp := gad_supp (φ := φ) hφ L j
    have hagree : ∀ u, InSupp L φ j u → hval base t φ.not j u = hval base t φ j u := by
      intro u hu
      simp only [hval]
      rw [if_neg]
      rintro rfl
      rcases hu with ⟨v, -, hv⟩ | ⟨k, -, hk, hk'⟩
      · exact vid_ne_node L v _ hv.symm
      · unfold node at hk'; omega
    refine ⟨?_, by simp [gad, hval]⟩
    intro f hf
    simp only [gad, List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | rfl
    · rw [List.map_congr_left fun u hu => hagree u (hsupp.2 f hf u hu)]
      exact ih1 f hf
    · simp only [List.map_cons, List.map_nil]
      rw [hagree _ hsupp.1, ih2, not_mem_gateNeg]
      simp only [hval, if_pos rfl]
      cases φ.eval t <;> simp
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    obtain ⟨i1, i2⟩ := ihφ hφ.1 (j + sz ψ) (fun v hv => hbase v (by simp [hv]))
    obtain ⟨k1, k2⟩ := ihψ hφ.2 j (fun v hv => hbase v (by simp [hv]))
    have s1 := gad_supp hφ.1 L (j + sz ψ)
    have s2 := gad_supp hφ.2 L j
    first
    | (have a1 : ∀ u, InSupp L φ (j + sz ψ) u →
          hval base t (φ.and ψ) j u = hval base t φ (j + sz ψ) u := by
        intro u hu
        simp only [hval]
        rcases hu with ⟨v, -, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
        · rw [if_neg (vid_ne_node L v _)]
          split_ifs
          · rw [hval_outside, hval_outside]
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
          · rfl
        · rw [if_neg (by unfold node; omega), if_neg (by unfold node; omega)]
       have a2 : ∀ u, InSupp L ψ j u → hval base t (φ.and ψ) j u = hval base t ψ j u := by
        intro u hu
        simp only [hval]
        rcases hu with ⟨v, -, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
        · rw [if_neg (vid_ne_node L v _)]
          split_ifs
          · rfl
          · rw [hval_outside, hval_outside]
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
        · rw [if_neg (by unfold node; omega), if_pos (by unfold node; omega)]
       refine ⟨?_, by simp [gad, hval]⟩
       intro f hf
       simp only [gad, List.mem_append, List.mem_singleton] at hf
       rcases hf with (hf | hf) | rfl
       · rw [List.map_congr_left fun u hu => a2 u (s2.2 f hf u hu)]
         exact k1 f hf
       · rw [List.map_congr_left fun u hu => a1 u (s1.2 f hf u hu)]
         exact i1 f hf
       · simp only [List.map_cons, List.map_nil]
         rw [a1 _ s1.1, a2 _ s2.1, i2, k2, and_mem_gateNeg]
         simp only [hval, if_pos rfl]
         cases φ.eval t <;> cases ψ.eval t <;> simp)
    | (have a1 : ∀ u, InSupp L φ (j + sz ψ) u →
          hval base t (φ.or ψ) j u = hval base t φ (j + sz ψ) u := by
        intro u hu
        simp only [hval]
        rcases hu with ⟨v, -, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
        · rw [if_neg (vid_ne_node L v _)]
          split_ifs
          · rw [hval_outside, hval_outside]
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
          · rfl
        · rw [if_neg (by unfold node; omega), if_neg (by unfold node; omega)]
       have a2 : ∀ u, InSupp L ψ j u → hval base t (φ.or ψ) j u = hval base t ψ j u := by
        intro u hu
        simp only [hval]
        rcases hu with ⟨v, -, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
        · rw [if_neg (vid_ne_node L v _)]
          split_ifs
          · rfl
          · rw [hval_outside, hval_outside]
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
            · rintro ⟨k, -, -, hk⟩; exact vid_ne_node L v k hk
        · rw [if_neg (by unfold node; omega), if_pos (by unfold node; omega)]
       refine ⟨?_, by simp [gad, hval]⟩
       intro f hf
       simp only [gad, List.mem_append, List.mem_singleton] at hf
       rcases hf with (hf | hf) | rfl
       · rw [List.map_congr_left fun u hu => a2 u (s2.2 f hf u hu)]
         exact k1 f hf
       · rw [List.map_congr_left fun u hu => a1 u (s1.2 f hf u hu)]
         exact i1 f hf
       · simp only [List.map_cons, List.map_nil]
         rw [a1 _ s1.1, a2 _ s2.1, i2, k2, or_mem_gateNeg]
         simp only [hval, if_pos rfl]
         cases φ.eval t <;> cases ψ.eval t <;> simp)
  | ex v φ => exact hφ.elim
  | all v φ => exact hφ.elim

end Hard
