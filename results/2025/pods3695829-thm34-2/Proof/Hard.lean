import Proof.HardProg
import Proof.Member
import DescriptiveComplexity.Problems.Reachability
import DescriptiveComplexity.TransitiveClosureReach
import DescriptiveComplexity.OrderWalk

/-!
# NL-hardness (lower bound of Theorem 3.4, item 2)

An ordered first-order reduction from REACH. A graph `G` with marked sources and targets on a
linearly ordered universe `A` is mapped to the database over the universe `Fin 3 × A` (tagged
elements) in which

* the graph `E'` has the edges of `G` on the copy `0 × A`, an edge from `s⋆ = (2, max)` to every
  marked source, and an edge from every marked target to `t⋆ = (1, min)`;
* every pair of elements carries `E` if it is an edge of `E'`, and `N` otherwise;
* `X` is the successor relation of the lexicographic order on pairs, `F` holds of the least pair
  and `Ls` of the greatest one, `(s⋆, s⋆)`;
* the candidate `D'` is the whole database, and the tuple is `(t⋆)`.

Every derivation of `R(t⋆)` uses every fact (`WhyMin.Hard.all_used`), so `D'` is in the
whyminimal-provenance iff `R(t⋆)` is derivable, iff `t⋆` is reachable from `s⋆` in `E'`, iff
some marked target is reachable from some marked source in `G`.
-/

open Problem Spec Spec.Gen FirstOrder Language Structure DescriptiveComplexity

namespace WhyMin.Hard

/-- The fixed part used for the lower bound, for each class of proof trees. -/
def qh (c : Case) : Param := ⟨c, prog, pR, prog_wellFormed, prog_linear, pR_idb⟩

/-- The vocabulary of ordered graphs with marked sources and targets. -/
abbrev LG : Language := Language.stGraph.sum Language.order

/-- The coordinate of the `i`-th argument. -/
def vr {n : ℕ} (i : Fin n) : Fin n × Fin 1 := (i, 0)

/-- The `i`-th and `j`-th arguments are equal. -/
noncomputable def eqE {n : ℕ} (t : Fin n → Fin 3) (i j : Fin n) : LG.Formula (Fin n × Fin 1) :=
  if t i = t j then Term.equal (Term.var (vr i)) (Term.var (vr j)) else ⊥

/-- The `j`-th argument is the successor of the `i`-th one. -/
noncomputable def succE {n : ℕ} (t : Fin n → Fin 3) (i j : Fin n) : LG.Formula (Fin n × Fin 1) :=
  if t i = t j then succF (vr i) (vr j)
  else if (t j : ℕ) = t i + 1 then maxF (vr i) ⊓ minF (vr j) else ⊥

/-- The `i`-th argument is the least element. -/
noncomputable def minE {n : ℕ} (t : Fin n → Fin 3) (i : Fin n) : LG.Formula (Fin n × Fin 1) :=
  if t i = 0 then minF (vr i) else ⊥

/-- The `i`-th argument is the greatest element. -/
noncomputable def maxE {n : ℕ} (t : Fin n → Fin 3) (i : Fin n) : LG.Formula (Fin n × Fin 1) :=
  if t i = 2 then maxF (vr i) else ⊥

/-- The pair of the `i`-th and `j`-th arguments is an edge of `E'`. -/
noncomputable def edgeE {n : ℕ} (t : Fin n → Fin 3) (i j : Fin n) : LG.Formula (Fin n × Fin 1) :=
  if t i = 2 ∧ t j = 0 then
    maxF (vr i) ⊓ Relations.formula₁ sgSourceO (Term.var (vr j))
  else if t i = 0 ∧ t j = 0 then
    Relations.formula₂ sgEdgeO (Term.var (vr i)) (Term.var (vr j))
  else if t i = 0 ∧ t j = 1 then
    Relations.formula₁ sgTargetO (Term.var (vr i)) ⊓ minF (vr j)
  else ⊥

/-- The defining formulas of the facts. -/
noncomputable def factF : (P : Pred) → (Fin P.arity → Fin 3) → LG.Formula (Fin P.arity × Fin 1)
  | ⟨0, 2⟩, t => edgeE t 0 1
  | ⟨1, 2⟩, t => ∼(edgeE t 0 1)
  | ⟨2, 2⟩, t => minE t 0 ⊓ minE t 1
  | ⟨3, 4⟩, t => (eqE t 0 2 ⊓ succE t 1 3) ⊔ (maxE t 1 ⊓ minE t 3 ⊓ succE t 0 2)
  | ⟨4, 2⟩, t => maxE t 0 ⊓ maxE t 1
  | _, _ => ⊥

/-- The defining formulas of the relation symbols. -/
noncomputable def relF (c : Case) : {n : ℕ} → Rel (qh c) n → (Fin n → Fin 3) →
    LG.Formula (Fin n × Fin 1)
  | _, .db P _, t => factF P t
  | _, .cand P _, t => factF P t
  | _, .tup _, t => if t 0 = 1 then minF (vr 0) else ⊥
  | _, .digit, _ => ⊥
  | _, .digitSucc, _ => ⊥
  | _, .digitOne, _ => ⊥
  | _, .junk, _ => ⊥

/-- The interpretation. -/
noncomputable def interp (c : Case) : FOInterpretation LG (L (qh c)) (Fin 3) 1 :=
  ⟨fun R t => relF c R t⟩

/-! ### Semantics of the formulas -/

section Sem

variable {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

/-- The elements of the interpreted structure. -/
abbrev M (A : Type) : Type := Fin 3 × (Fin 1 → A)

/-- The position of an element in the lexicographic order. -/
def key (m : M A) : Fin 3 ×ₗ A := toLex (m.1, m.2 0)

/-- The position of a pair in the lexicographic order. -/
def pk (p : M A × M A) : (Fin 3 ×ₗ A) ×ₗ (Fin 3 ×ₗ A) := toLex (key p.1, key p.2)

/-- The graph `E'`. -/
def Eg (m m' : M A) : Prop :=
  (m.1 = 2 ∧ (∀ y : A, y ≤ m.2 0) ∧ m'.1 = 0 ∧ SGSource (m'.2 0)) ∨
  (m.1 = 0 ∧ m'.1 = 0 ∧ SGEdge (m.2 0) (m'.2 0)) ∨
  (m.1 = 0 ∧ SGTarget (m.2 0) ∧ m'.1 = 1 ∧ ∀ y : A, m'.2 0 ≤ y)

theorem key_injective : Function.Injective (key (A := A)) := by
  rintro ⟨t, f⟩ ⟨t', f'⟩ h
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  congr 1
  funext i
  fin_cases i
  exact h

theorem key_surjective : Function.Surjective (key (A := A)) := by
  intro k
  exact ⟨((ofLex k).1, fun _ => (ofLex k).2), rfl⟩

theorem pk_injective : Function.Injective (pk (A := A)) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [pk, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  rw [key_injective h.1, key_injective h.2]

theorem pk_surjective : Function.Surjective (pk (A := A)) := by
  intro w
  obtain ⟨a, ha⟩ := key_surjective (ofLex w).1
  obtain ⟨b, hb⟩ := key_surjective (ofLex w).2
  exact ⟨(a, b), by simp [pk, ha, hb]⟩

variable {n : ℕ} (xs : Fin n → M A)

/-- The valuation of the formulas defining the relations. -/
def val : Fin n × Fin 1 → A := fun p => (xs p.1).2 p.2

theorem lex_le_iff {a a' : Fin 3} {b b' : A} :
    toLex (a, b) ≤ toLex (a', b') ↔ a < a' ∨ a = a' ∧ b ≤ b' :=
  Prod.Lex.toLex_le_toLex

theorem realize_eqE (i j : Fin n) :
    (eqE (fun i => (xs i).1) i j).Realize (val xs) ↔ xs i = xs j := by
  unfold eqE
  split
  · next h =>
    rw [Formula.realize_equal]
    simp only [Term.realize_var, val, vr]
    constructor
    · intro he
      apply Prod.ext h
      funext k
      fin_cases k
      exact he
    · intro he
      rw [he]
  · next h =>
    simp only [Formula.realize_bot, false_iff]
    intro he
    exact h (congrArg Prod.fst he)

theorem realize_minE (i : Fin n) :
    (minE (fun i => (xs i).1) i).Realize (val xs) ↔ ∀ k, key (xs i) ≤ k := by
  unfold minE
  have hkey : ∀ k : Fin 3 ×ₗ A, ∃ t y, k = toLex (t, y) := fun k => ⟨(ofLex k).1, (ofLex k).2, rfl⟩
  split
  · next h =>
    try simp only at h
    rw [realize_minF]
    simp only [val, vr, key]
    constructor
    · intro H k
      obtain ⟨t, y, rfl⟩ := hkey k
      rw [lex_le_iff, h]
      rcases (Fin.zero_le t).lt_or_eq with ht | ht
      · exact Or.inl ht
      · exact Or.inr ⟨ht, H y⟩
    · intro H y
      have := H (toLex (0, y))
      rw [lex_le_iff, h] at this
      rcases this with h' | h'
      · exact absurd h' (lt_irrefl _)
      · exact h'.2
  · next h =>
    simp only [Formula.realize_bot, false_iff, not_forall, not_le]
    refine ⟨toLex (0, (xs i).2 0), ?_⟩
    simp only [key]
    rw [Prod.Lex.toLex_lt_toLex]
    left
    exact Fin.pos_iff_ne_zero.mpr h

theorem realize_maxE (i : Fin n) :
    (maxE (fun i => (xs i).1) i).Realize (val xs) ↔ ∀ k, k ≤ key (xs i) := by
  unfold maxE
  have hkey : ∀ k : Fin 3 ×ₗ A, ∃ t y, k = toLex (t, y) := fun k => ⟨(ofLex k).1, (ofLex k).2, rfl⟩
  have h2 : ∀ t : Fin 3, t ≤ 2 := fun t => by fin_cases t <;> decide
  split
  · next h =>
    try simp only at h
    rw [realize_maxF]
    simp only [val, vr, key]
    constructor
    · intro H k
      obtain ⟨t, y, rfl⟩ := hkey k
      rw [lex_le_iff, h]
      rcases (h2 t).lt_or_eq with ht | ht
      · exact Or.inl ht
      · exact Or.inr ⟨ht, H y⟩
    · intro H y
      have := H (toLex (2, y))
      rw [lex_le_iff, h] at this
      rcases this with h' | h'
      · exact absurd h' (lt_irrefl _)
      · exact h'.2
  · next h =>
    simp only [Formula.realize_bot, false_iff, not_forall, not_le]
    refine ⟨toLex (2, (xs i).2 0), ?_⟩
    simp only [key]
    rw [Prod.Lex.toLex_lt_toLex]
    left
    exact lt_of_le_of_ne (h2 _) h

theorem covBy_iff_succF {a b : A} : a ⋖ b ↔ a < b ∧ ∀ c : A, ¬(a < c ∧ c < b) := by
  constructor
  · exact fun h => ⟨h.1, fun c hc => h.2 hc.1 hc.2⟩
  · exact fun h => ⟨h.1, fun c h1 h2 => h.2 c ⟨h1, h2⟩⟩

theorem realize_succE [Nonempty A] (i j : Fin n) :
    (succE (fun i => (xs i).1) i j).Realize (val xs) ↔ key (xs i) ⋖ key (xs j) := by
  unfold succE
  simp only [key]
  rw [prodLex_covBy_iff, finCovBy_iff]
  split
  · next h =>
    try simp only at h
    rw [realize_succF, ← covBy_iff_succF]
    simp only [val, vr]
    constructor
    · exact fun h' => Or.inl ⟨h, h'⟩
    · rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · exact h'
      · rw [h] at h'; omega
  · next h =>
    try simp only at h
    split
    · next h' =>
      try simp only at h'
      rw [Formula.realize_inf, realize_maxF, realize_minF]
      simp only [val, vr]
      constructor
      · exact fun h'' => Or.inr ⟨h'.symm, h''⟩
      · rintro (⟨h'', -⟩ | ⟨-, h''⟩)
        · exact absurd h'' h
        · exact h''
    · next h' =>
      try simp only at h'
      simp only [Formula.realize_bot, false_iff, not_or, not_and]
      exact ⟨fun h'' => absurd h'' h, fun h'' => absurd h''.symm h'⟩

theorem realize_source (i : Fin n) :
    (Relations.formula₁ sgSourceO (Term.var (vr i))).Realize (val xs) ↔ SGSource ((xs i).2 0) := by
  rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl]
  exact Iff.rfl

theorem realize_target (i : Fin n) :
    (Relations.formula₁ sgTargetO (Term.var (vr i))).Realize (val xs) ↔ SGTarget ((xs i).2 0) := by
  rw [Formula.realize_rel₁, DescriptiveComplexity.relMap_sumInl]
  exact Iff.rfl

theorem realize_edge (i j : Fin n) :
    (Relations.formula₂ sgEdgeO (Term.var (vr i)) (Term.var (vr j))).Realize (val xs) ↔
      SGEdge ((xs i).2 0) ((xs j).2 0) := by
  rw [Formula.realize_rel₂, DescriptiveComplexity.relMap_sumInl]
  exact Iff.rfl

theorem realize_edgeE (i j : Fin n) :
    (edgeE (fun i => (xs i).1) i j).Realize (val xs) ↔ Eg (xs i) (xs j) := by
  unfold edgeE Eg
  simp only
  split_ifs with h1 h2 h3
  · rw [Formula.realize_inf, realize_maxF, realize_source]
    simp [val, vr, h1.1, h1.2]
  · rw [realize_edge]
    simp [h2.1, h2.2]
  · rw [Formula.realize_inf, realize_minF, realize_target]
    simp [val, vr, h3.1, h3.2]
  · simp only [Formula.realize_bot, false_iff, not_or, not_and]
    refine ⟨fun a _ b _ => h1 ⟨a, b⟩, fun a b _ => h2 ⟨a, b⟩, fun a _ b _ => h3 ⟨a, b⟩⟩

end Sem

/-! ### The interpreted structure -/

section Red

theorem lex_bot_iff {α β : Type} [LinearOrder α] [LinearOrder β] (a : α) (b : β) :
    (∀ w : α ×ₗ β, toLex (a, b) ≤ w) ↔ (∀ x, a ≤ x) ∧ (∀ y, b ≤ y) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun y => ?_⟩
    · rcases Prod.Lex.toLex_le_toLex.mp (h (toLex (x, b))) with h' | h'
      · exact h'.le
      · exact h'.1.le
    · rcases Prod.Lex.toLex_le_toLex.mp (h (toLex (a, y))) with h' | h'
      · exact absurd h' (lt_irrefl _)
      · exact h'.2
  · rintro ⟨h1, h2⟩ w
    obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : α × β, toLex p = w := ⟨ofLex w, rfl⟩
    rw [Prod.Lex.toLex_le_toLex]
    rcases (h1 x).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 y⟩

theorem lex_top_iff {α β : Type} [LinearOrder α] [LinearOrder β] (a : α) (b : β) :
    (∀ w : α ×ₗ β, w ≤ toLex (a, b)) ↔ (∀ x, x ≤ a) ∧ (∀ y, y ≤ b) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun y => ?_⟩
    · rcases Prod.Lex.toLex_le_toLex.mp (h (toLex (x, b))) with h' | h'
      · exact h'.le
      · exact h'.1.le
    · rcases Prod.Lex.toLex_le_toLex.mp (h (toLex (a, y))) with h' | h'
      · exact absurd h' (lt_irrefl _)
      · exact h'.2
  · rintro ⟨h1, h2⟩ w
    obtain ⟨⟨x, y⟩, rfl⟩ : ∃ p : α × β, toLex p = w := ⟨ofLex w, rfl⟩
    rw [Prod.Lex.toLex_le_toLex]
    rcases (h1 x).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 y⟩

theorem ofFn2 {α : Type} (y : Fin 2 → α) : List.ofFn y = [y 0, y 1] := by
  simp [List.ofFn_succ]

theorem ofFn4 {α : Type} (y : Fin 4 → α) : List.ofFn y = [y 0, y 1, y 2, y 3] := by
  simp [List.ofFn_succ]

variable (c : Case) {A : Type} [Language.stGraph.Structure A] [LinearOrder A]

/-- The facts of the interpreted database. -/
noncomputable abbrev Fc (c : Case) (A : Type) [Language.stGraph.Structure A] [LinearOrder A] :
    Set (Atom (M A)) :=
  factsOf (q := qh c) ((interp c).Map A)

theorem hPE : pE ∈ edb (qh c).program := mem_edb.mpr (Or.inl rfl)
theorem hPN : pN ∈ edb (qh c).program := mem_edb.mpr (Or.inr (Or.inl rfl))
theorem hPF : pF ∈ edb (qh c).program := mem_edb.mpr (Or.inr (Or.inr (Or.inl rfl)))
theorem hPX : pX ∈ edb (qh c).program := mem_edb.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
theorem hPL : pL ∈ edb (qh c).program := mem_edb.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem mem_fc {P : Pred} (hP : P ∈ edb (qh c).program) (y : Fin P.arity → M A) :
    (⟨P, List.ofFn y⟩ : Atom (M A)) ∈ Fc c A ↔
      (factF P fun i => (y i).1).Realize (val y) :=
  mem_atomsOf (q := qh c) (A := (interp c).Map A) (r := Rel.db) hP y

theorem memE_c (a b : M A) : (⟨pE, [a, b]⟩ : Atom (M A)) ∈ Fc c A ↔ Eg a b := by
  have h := mem_fc c (hPE c) (![a, b] : Fin pE.arity → M A)
  refine h.trans ?_
  exact realize_edgeE (A := A) ![a, b] 0 1

theorem memN_c (a b : M A) : (⟨pN, [a, b]⟩ : Atom (M A)) ∈ Fc c A ↔ ¬ Eg a b := by
  have h := mem_fc c (hPN c) (![a, b] : Fin pN.arity → M A)
  refine h.trans ?_
  exact not_congr (realize_edgeE (A := A) ![a, b] 0 1)

theorem minmin_iff (xs : Fin 2 → M A) :
    (minE (fun i => (xs i).1) 0 ⊓ minE (fun i => (xs i).1) 1).Realize (val xs) ↔
      ∀ p, pk (xs 0, xs 1) ≤ pk p := by
  rw [Formula.realize_inf, realize_minE, realize_minE]
  have := lex_bot_iff (key (xs 0)) (key (xs 1))
  rw [← this]
  constructor
  · intro h p
    exact h (pk p)
  · intro h w
    obtain ⟨p, rfl⟩ := pk_surjective w
    exact h p

theorem memF_c (a b : M A) :
    (⟨pF, [a, b]⟩ : Atom (M A)) ∈ Fc c A ↔ ∀ p, pk (a, b) ≤ pk p :=
  (mem_fc c (hPF c) (![a, b] : Fin pF.arity → M A)).trans (minmin_iff ![a, b])

theorem maxmax_iff (xs : Fin 2 → M A) :
    (maxE (fun i => (xs i).1) 0 ⊓ maxE (fun i => (xs i).1) 1).Realize (val xs) ↔
      ∀ p, pk p ≤ pk (xs 0, xs 1) := by
  rw [Formula.realize_inf, realize_maxE, realize_maxE]
  have := lex_top_iff (key (xs 0)) (key (xs 1))
  rw [← this]
  constructor
  · intro h p
    exact h (pk p)
  · intro h w
    obtain ⟨p, rfl⟩ := pk_surjective w
    exact h p

theorem memL_c (a b : M A) :
    (⟨pL, [a, b]⟩ : Atom (M A)) ∈ Fc c A ↔ ∀ p, pk p ≤ pk (a, b) :=
  (mem_fc c (hPL c) (![a, b] : Fin pL.arity → M A)).trans (maxmax_iff ![a, b])

theorem succPair_iff [Nonempty A] (xs : Fin 4 → M A) :
    ((eqE (fun i => (xs i).1) 0 2 ⊓ succE (fun i => (xs i).1) 1 3) ⊔
      (maxE (fun i => (xs i).1) 1 ⊓ minE (fun i => (xs i).1) 3 ⊓
        succE (fun i => (xs i).1) 0 2)).Realize (val xs) ↔
      pk (xs 0, xs 1) ⋖ pk (xs 2, xs 3) := by
  rw [Formula.realize_sup, Formula.realize_inf, Formula.realize_inf, Formula.realize_inf,
    realize_eqE, realize_succE, realize_maxE, realize_minE, realize_succE]
  simp only [pk]
  rw [prodLex_covBy_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact Or.inl ⟨congrArg key h1, h2⟩
    · exact Or.inr ⟨h3, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨key_injective h1, h2⟩
    · exact Or.inr ⟨⟨h2, h3⟩, h1⟩

theorem memX_c [Nonempty A] (a b d e : M A) :
    (⟨pX, [a, b, d, e]⟩ : Atom (M A)) ∈ Fc c A ↔ pk (a, b) ⋖ pk (d, e) :=
  (mem_fc c (hPX c) (![a, b, d, e] : Fin pX.arity → M A)).trans (succPair_iff ![a, b, d, e])

theorem cover_c (g : Atom (M A)) (hg : g ∈ Fc c A) :
    (∃ a b, g = ⟨pE, [a, b]⟩) ∨ (∃ a b, g = ⟨pN, [a, b]⟩) ∨
    (∃ a b, g = ⟨pF, [a, b]⟩) ∨ (∃ a b d e, g = ⟨pX, [a, b, d, e]⟩) ∨
    ∃ a b, g = ⟨pL, [a, b]⟩ := by
  obtain ⟨P, hP, y, -, rfl⟩ := hg
  rcases mem_edb.mp hP with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, _, congrArg _ (ofFn2 y)⟩
  · exact Or.inr (Or.inl ⟨_, _, congrArg _ (ofFn2 y)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, congrArg _ (ofFn2 y)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, congrArg _ (ofFn4 y)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, congrArg _ (ofFn2 y)⟩)))

theorem setting_c [Nonempty A] : Setting (pk (A := A)) Eg (Fc c A) where
  pk_inj := pk_injective
  pk_surj := pk_surjective
  memE := memE_c c
  memN := memN_c c
  memF := memF_c c
  memX := memX_c c
  memL := memL_c c
  cover := cover_c c

/-! ### The special elements -/

/-- `s⋆`. -/
noncomputable def sStar (amax : A) : M A := (2, fun _ => amax)

/-- `t⋆`. -/
noncomputable def tStar (amin : A) : M A := (1, fun _ => amin)

theorem sStar_top {amax : A} (hmax : ∀ y, y ≤ amax) : ∀ p, pk p ≤ pk (sStar amax, sStar amax) := by
  have h2 : ∀ t : Fin 3, t ≤ 2 := fun t => by fin_cases t <;> decide
  have hk : ∀ k, k ≤ key (sStar amax) := by
    intro k
    obtain ⟨⟨t, y⟩, rfl⟩ : ∃ p : Fin 3 × A, toLex p = k := ⟨ofLex k, rfl⟩
    simp only [key, sStar, Prod.Lex.toLex_le_toLex]
    rcases (h2 t).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hmax y⟩
  intro p
  exact (lex_top_iff _ _).mpr ⟨hk, hk⟩ (pk p)

theorem tupAt_c (i : Fin (qh c).answer.arity) (m : M A) :
    TupAt (q := qh c) (A := (interp c).Map A) i m ↔ m.1 = 1 ∧ ∀ y : A, m.2 0 ≤ y := by
  change (if (![m] 0).1 = 1 then minF (vr 0) else ⊥).Realize (val ![m]) ↔ _
  split_ifs with h
  · rw [realize_minF]
    simp only [Matrix.cons_val_zero] at h
    simp [val, vr, h]
  · simp only [Matrix.cons_val_zero] at h
    simp [h]

/-- Paths from `s⋆` to `t⋆` are paths from a source to a target. -/
theorem path_iff {amax amin : A} (hmax : ∀ y, y ≤ amax) (hmin : ∀ y, amin ≤ y) :
    Relation.ReflTransGen Eg (sStar amax) (tStar amin) ↔ Reachable A := by
  constructor
  · intro h
    have key : ∀ m, Relation.ReflTransGen Eg (sStar amax) m →
        m = sStar amax ∨ (m.1 = 0 ∧ ∃ s, SGSource s ∧ Relation.ReflTransGen SGEdge s (m.2 0)) ∨
          (m.1 = 1 ∧ Reachable A) := by
      intro m hm
      induction hm with
      | refl => exact Or.inl rfl
      | @tail b d _ hbd ih =>
        rcases ih with rfl | ⟨hb, s, hs, hp⟩ | ⟨hb, hr⟩
        · rcases hbd with ⟨-, -, hd, hsd⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
          · exact Or.inr (Or.inl ⟨hd, _, hsd, Relation.ReflTransGen.refl⟩)
          · exact absurd h0 (by simp [sStar])
          · exact absurd h0 (by simp [sStar])
        · rcases hbd with ⟨h2, -⟩ | ⟨-, hd, he⟩ | ⟨-, ht, hd, -⟩
          · rw [hb] at h2; exact absurd h2 (by decide)
          · exact Or.inr (Or.inl ⟨hd, s, hs, hp.tail he⟩)
          · exact Or.inr (Or.inr ⟨hd, s, _, hs, ht, hp⟩)
        · rcases hbd with ⟨h2, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
          · rw [hb] at h2; exact absurd h2 (by decide)
          · rw [hb] at h0; exact absurd h0 (by decide)
          · rw [hb] at h0; exact absurd h0 (by decide)
    rcases key _ h with h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd (congrArg Prod.fst h1) (by simp [sStar, tStar])
    · exact absurd h1 (by simp [tStar])
    · exact h1
  · rintro ⟨s, t, hs, ht, hst⟩
    have lift : ∀ u, Relation.ReflTransGen SGEdge s u →
        Relation.ReflTransGen Eg ((0, fun _ => s) : M A) (0, fun _ => u) := by
      intro u hu
      induction hu with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ he ih => exact ih.tail (Or.inr (Or.inl ⟨rfl, rfl, he⟩))
    have h1 : Eg (sStar amax) ((0, fun _ => s) : M A) := Or.inl ⟨rfl, hmax, rfl, hs⟩
    have h2 : Eg ((0, fun _ => t) : M A) (tStar amin) :=
      Or.inr (Or.inr ⟨rfl, ht, rfl, hmin⟩)
    exact (Relation.ReflTransGen.single h1).trans ((lift t hst).tail h2)

theorem candOf_c : candOf (q := qh c) ((interp c).Map A) = Fc c A := by
  ext f
  simp only [candOf, factsOf, mem_atomsOf_iff]
  rfl

/-- Correctness of the reduction. -/
theorem correct_c (A : Type) [Language.stGraph.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : REACH A ↔ problem (qh c) ((interp c).Map A) := by
  have : Nonempty ((interp c).Map A) := (interp c).map_nonempty A
  have := Fintype.ofFinite A
  obtain ⟨amax, hmax'⟩ := Finite.exists_max (id : A → A)
  obtain ⟨amin, hmin'⟩ := Finite.exists_min (id : A → A)
  have hF := setting_c c (A := A)
  have hW : Finite ((Fin 3 ×ₗ A) ×ₗ (Fin 3 ×ₗ A)) :=
    Finite.of_equiv ((Fin 3 × A) × (Fin 3 × A))
      ((Equiv.prodCongr toLex toLex).trans toLex)
  change Reachable A ↔ Holds (qh c) ((interp c).Map A)
  rw [holds_iff, candOf_c, ← path_iff hmax' hmin']
  constructor
  · intro hp
    refine ⟨fun _ => tStar amin, fun i => (tupAt_c c i _).mpr ⟨rfl, hmin'⟩, subset_rfl, ?_, ?_⟩
    · exact der_of_path hF (sStar_top hmax') hp
    · intro β hβ hd
      have := all_used (S := Fc c A \ {β}) Set.diff_subset hF hd rfl hβ
      exact this.2 rfl
  · rintro ⟨x, hx, -, hd, -⟩
    let i0 : Fin (qh c).answer.arity := ⟨0, by simp [qh, pR]⟩
    have hx0 : x i0 = tStar amin := by
      obtain ⟨h1, h2⟩ := (tupAt_c c i0 (x i0)).mp (hx i0)
      apply Prod.ext h1
      funext k
      fin_cases k
      exact le_antisymm (h2 amin) (hmin' _)
    have key1 : ∀ (n : ℕ) (hn : n = 1) (y : Fin n → M A) (t : M A),
        y ⟨0, by omega⟩ = t → List.ofFn y = [t] := by
      intro n hn y t hy
      subst hn
      rw [List.ofFn_succ, List.ofFn_zero, ← hy]
      rfl
    have : List.ofFn x = [tStar amin] := key1 _ rfl x _ hx0
    rw [this] at hd
    exact der_path hF (sStar_top hmax') hd _ rfl

/-- The reduction from REACH. -/
noncomputable def red (c : Case) : REACH ≤ᶠᵒ[≤] problem (qh c) where
  Tag := Fin 3
  dim := 1
  toInterpretation := interp c
  correct A _ _ _ _ := correct_c c A

theorem wf_c (A : Type) [Language.stGraph.Structure A] [LinearOrder A] [Finite A]
    [Nonempty A] : wellFormed (qh c) ((interp c).Map A) := by
  have := Fintype.ofFinite A
  obtain ⟨amin, hmin'⟩ := Finite.exists_min (id : A → A)
  change (interp c).Map A ⊨ wfSentence (qh c)
  rw [realize_wf]
  refine ⟨fun a ha => ?_, fun i => ⟨tStar amin, (tupAt_c c i _).mpr ⟨rfl, hmin'⟩, fun b hb => ?_⟩⟩
  · exact (show False from ha)
  · obtain ⟨h1, h2⟩ := (tupAt_c c i b).mp hb
    apply Prod.ext h1
    funext k
    fin_cases k
    exact le_antisymm (h2 amin) (hmin' _)

/-- **Lower bound**: for each class of proof trees, `WhyMinimal_PT[Q]` is NL-hard for the linear
query `Q = (prog, R)`. -/
theorem hard (c : Case) : NL.Hard (wellFormed (qh c) ⊓ problem (qh c)) :=
  NL.hard_of_orderedReduction ((red c).withInvariant (wellFormed (qh c))
    fun A _ _ _ _ => wf_c c A) reach_NL_hard

end Red

end WhyMin.Hard
