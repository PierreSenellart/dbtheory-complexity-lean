import Proof.Basic
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Completeness

/-!
# The formula gadget of the hardness reduction

A quantifier-free formula `M` is turned into a set of facts, one per node of its syntax tree
(numbered by the position of its token in prefix order). The facts of node `i` use the relation
symbol `symS i`. The negative example `B` contains, for every node, the tuples over `{0, 1}`
consistent with the Boolean operation of the node. Homomorphisms from the gadget to `B` are then
exactly the evaluations of the formula.
-/

set_option linter.unusedSimpArgs false

namespace Hard

open Problem Cslib.Logic.PL

/-! ## Numbering of elements and relation symbols -/

/-- The hub element. -/
def u : ℕ := 0
/-- The element of the dummy literal. -/
def dd : ℕ := 1
/-- The element of variable `v`. -/
def ev (v : ℕ) : ℕ := 2 * v + 3
/-- The element of node `i`. -/
def nd (i : ℕ) : ℕ := 2 * i + 2
/-- The symbol of node `i`. -/
def symS (i : ℕ) : ℕ := 3 * i + 3
/-- The symbol of the positive literal of `v`. -/
def symT (v : ℕ) : ℕ := 3 * v + 4
/-- The symbol of the negative literal of `v`. -/
def symF (v : ℕ) : ℕ := 3 * v + 5

theorem nd_injective : Function.Injective nd := fun a b h => by simp [nd] at h; omega
theorem ev_injective : Function.Injective ev := fun a b h => by simp [ev] at h; omega
theorem symS_injective : Function.Injective symS := fun a b h => by simp [symS] at h; omega
theorem symT_injective : Function.Injective symT := fun a b h => by simp [symT] at h; omega
theorem symF_injective : Function.Injective symF := fun a b h => by simp [symF] at h; omega

/-- Booleans as the elements `0` and `1`. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

/-! ## The gadget, computed by a stack machine on the tokens -/

/-- The arguments of the fact of a node. -/
def argsOf (k : QBF.Kind) (v i s0 s1 : ℕ) : List ℕ :=
  if k = .var then [2 * v + 3, nd i]
  else if k = .top ∨ k = .bot then [nd i, 0]
  else if k = .and ∨ k = .or then [nd s0, nd s1, nd i]
  else [nd s0, nd i]

/-- The number of children of a node. -/
def popCount (k : QBF.Kind) : ℕ :=
  if k = .and ∨ k = .or then 2 else if k = .var ∨ k = .top ∨ k = .bot then 0 else 1

/-- One step of the right-to-left scan of the indexed tokens: the stack holds the indices of
the roots of the subformulas already read. Popped indices are capped by `N`. -/
def gstep (N : ℕ) (st : List ℕ × List Atom) (t : (QBF.Kind × ℕ) × ℕ) : List ℕ × List Atom :=
  (t.2 :: st.1.drop (popCount t.1.1),
    (symS t.2, argsOf t.1.1 t.1.2 t.2 (min (st.1.headD 0) N) (min (st.1.tail.headD 0) N)) ::
      st.2)

/-- The gadget of a token list. -/
def gadgetOf (T : List (QBF.Kind × ℕ)) : List Atom :=
  (T.zipIdx.reverse.foldl (gstep T.length) ([], [])).2

/-- The gadget of a formula whose root has index `o`, by recursion. -/
def gad : QBF ℕ → ℕ → List Atom
  | .var v, o => [(symS o, [ev v, nd o])]
  | .top, o => [(symS o, [nd o, u])]
  | .bot, o => [(symS o, [nd o, u])]
  | .not φ, o => (symS o, [nd (o + 1), nd o]) :: gad φ (o + 1)
  | .and φ ψ, o => (symS o, [nd (o + 1), nd (o + 1 + φ.tokens.length), nd o]) ::
      (gad φ (o + 1) ++ gad ψ (o + 1 + φ.tokens.length))
  | .or φ ψ, o => (symS o, [nd (o + 1), nd (o + 1 + φ.tokens.length), nd o]) ::
      (gad φ (o + 1) ++ gad ψ (o + 1 + φ.tokens.length))
  | .ex _ φ, o => (symS o, [nd (o + 1), nd o]) :: gad φ (o + 1)
  | .all _ φ, o => (symS o, [nd (o + 1), nd o]) :: gad φ (o + 1)

theorem foldr_gstep (φ : QBF ℕ) (o N : ℕ) (hN : o + φ.tokens.length ≤ N)
    (s : List ℕ) (out : List Atom) :
    (φ.tokens.zipIdx o).foldr (fun t st => gstep N st t) (s, out) = (o :: s, gad φ o ++ out) := by
  induction φ generalizing o s out with
  | var v =>
    simp [QBF.tokens, gstep, gad, argsOf, popCount, ev]
  | top => simp [QBF.tokens, gstep, gad, argsOf, popCount, u]
  | bot => simp [QBF.tokens, gstep, gad, argsOf, popCount, u]
  | not φ ih =>
    simp only [QBF.tokens, List.length_cons] at hN
    simp only [QBF.tokens, List.zipIdx_cons, List.foldr_cons]
    rw [ih (o + 1) (by omega)]
    simp only [gstep, popCount, argsOf, gad]
    simp only [reduceCtorEq, or_self, ite_false, List.drop_one, List.tail_cons, List.headD_cons,
      List.cons_append]
    have : min (o + 1) N = o + 1 := by omega
    rw [this]
  | and φ ψ ihφ ihψ =>
    simp only [QBF.tokens, List.length_cons, List.length_append] at hN
    simp only [QBF.tokens, List.zipIdx_cons, List.zipIdx_append, List.foldr_cons,
      List.foldr_append]
    rw [ihψ _ (by omega), ihφ _ (by omega)]
    simp only [gstep, popCount, argsOf, gad]
    simp only [reduceCtorEq, or_true, true_or, ite_true, or_false, ite_false, List.drop_succ_cons,
      List.drop_zero, List.tail_cons, List.headD_cons, List.cons_append, List.append_assoc]
    have h1 : min (o + 1) N = o + 1 := by omega
    have h2 : min (o + 1 + φ.tokens.length) N = o + 1 + φ.tokens.length := by omega
    rw [h1, h2]
  | or φ ψ ihφ ihψ =>
    simp only [QBF.tokens, List.length_cons, List.length_append] at hN
    simp only [QBF.tokens, List.zipIdx_cons, List.zipIdx_append, List.foldr_cons,
      List.foldr_append]
    rw [ihψ _ (by omega), ihφ _ (by omega)]
    simp only [gstep, popCount, argsOf, gad]
    simp only [reduceCtorEq, or_true, true_or, ite_true, or_false, ite_false, List.drop_succ_cons,
      List.drop_zero, List.tail_cons, List.headD_cons, List.cons_append, List.append_assoc]
    have h1 : min (o + 1) N = o + 1 := by omega
    have h2 : min (o + 1 + φ.tokens.length) N = o + 1 + φ.tokens.length := by omega
    rw [h1, h2]
  | ex v φ ih =>
    simp only [QBF.tokens, List.length_cons] at hN
    simp only [QBF.tokens, List.zipIdx_cons, List.foldr_cons]
    rw [ih (o + 1) (by omega)]
    simp only [gstep, popCount, argsOf, gad]
    simp only [reduceCtorEq, or_self, ite_false, List.drop_one, List.tail_cons, List.headD_cons,
      List.cons_append]
    have : min (o + 1) N = o + 1 := by omega
    rw [this]
  | all v φ ih =>
    simp only [QBF.tokens, List.length_cons] at hN
    simp only [QBF.tokens, List.zipIdx_cons, List.foldr_cons]
    rw [ih (o + 1) (by omega)]
    simp only [gstep, popCount, argsOf, gad]
    simp only [reduceCtorEq, or_self, ite_false, List.drop_one, List.tail_cons, List.headD_cons,
      List.cons_append]
    have : min (o + 1) N = o + 1 := by omega
    rw [this]

theorem gadgetOf_tokens (φ : QBF ℕ) : gadgetOf φ.tokens = gad φ 0 := by
  rw [gadgetOf, List.foldl_reverse]
  have := foldr_gstep φ 0 φ.tokens.length (by omega) [] []
  rw [this, List.append_nil]

end Hard

namespace Hard

open Problem Cslib.Logic.PL

/-! ## The node relations of the negative example `B` -/

/-- The tuples of the relation of a node of the given kind in `B`. -/
def kindTuples (k : QBF.Kind) : List (List ℕ) :=
  if k = .var then [[0, 0], [1, 1]]
  else if k = .top then [[1, 0], [1, 1]]
  else if k = .bot then [[0, 0], [0, 1]]
  else if k = .and then [[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 1]]
  else if k = .or then [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 1]]
  else [[0, 1], [1, 0]]

/-- The facts of `B` for the nodes of the token list. -/
def bNodes (T : List (QBF.Kind × ℕ)) : List Atom :=
  T.zipIdx.flatMap fun t => (kindTuples t.1.1).map fun l => (symS t.2, l)

theorem mem_bNodes {T : List (QBF.Kind × ℕ)} {i : ℕ} {l : List ℕ} :
    (symS i, l) ∈ bNodes T ↔ ∃ t, T[i]? = some t ∧ l ∈ kindTuples t.1 := by
  simp only [bNodes, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨tk, j⟩, ht, l', hl', hs, rfl⟩
    have := symS_injective hs; subst this
    exact ⟨tk, List.mem_zipIdx_iff_getElem?.mp ht, hl'⟩
  · rintro ⟨t, ht, hl⟩
    exact ⟨(t, i), List.mem_zipIdx_iff_getElem?.mpr ht, l, hl, rfl, rfl⟩

theorem fst_mem_bNodes {T : List (QBF.Kind × ℕ)} {α : Atom} (h : α ∈ bNodes T) :
    ∃ i < T.length, α.1 = symS i := by
  simp only [bNodes, List.mem_flatMap, List.mem_map] at h
  obtain ⟨t, ht, l, -, rfl⟩ := h
  exact ⟨t.2, (List.mem_zipIdx' ht).1, rfl⟩

/-- The formula `φ` occurs in the token list at position `o`. -/
def Aligned (T : List (QBF.Kind × ℕ)) (φ : QBF ℕ) (o : ℕ) : Prop :=
  ∃ pre post, T = pre ++ φ.tokens ++ post ∧ pre.length = o

theorem Aligned.head {T φ o} (h : Aligned T φ o) : T[o]? = φ.tokens.head? := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]
  cases hφ : φ.tokens with
  | nil => exact absurd hφ (QBF.tokens_ne_nil φ)
  | cons a l => simp

theorem Aligned.not {T φ o} (h : Aligned T (.not φ) o) : Aligned T φ (o + 1) := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ [(.not, 0)], post, by simp [QBF.tokens], by simp⟩

theorem Aligned.and_left {T φ ψ o} (h : Aligned T (.and φ ψ) o) : Aligned T φ (o + 1) := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ [(.and, 0)], ψ.tokens ++ post, by simp [QBF.tokens], by simp⟩

theorem Aligned.and_right {T φ ψ o} (h : Aligned T (.and φ ψ) o) :
    Aligned T ψ (o + 1 + φ.tokens.length) := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ [(.and, 0)] ++ φ.tokens, post, by simp [QBF.tokens], by simp; omega⟩

theorem Aligned.or_left {T φ ψ o} (h : Aligned T (.or φ ψ) o) : Aligned T φ (o + 1) := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ [(.or, 0)], ψ.tokens ++ post, by simp [QBF.tokens], by simp⟩

theorem Aligned.or_right {T φ ψ o} (h : Aligned T (.or φ ψ) o) :
    Aligned T ψ (o + 1 + φ.tokens.length) := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ [(.or, 0)] ++ φ.tokens, post, by simp [QBF.tokens], by simp; omega⟩

/-- Soundness: a homomorphism from the gadget to `B` evaluates the formula. -/
theorem gad_sound {T : List (QBF.Kind × ℕ)} (g : ℕ → ℕ) :
    ∀ (φ : QBF ℕ) (o : ℕ), φ.QuantifierFree → Aligned T φ o →
      (∀ α ∈ gad φ o, renameAtom g α ∈ bNodes T) →
      g (nd o) = b2n (φ.eval (fun v => decide (g (ev v) = 1))) := by
  intro φ
  induction φ with
  | var v =>
    intro o _ hal hg
    have h1 := hg (symS o, [ev v, nd o]) (by simp [gad])
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    simp only [renameAtom, List.map_cons, List.map_nil] at h1
    obtain ⟨t, ht, hl⟩ := mem_bNodes.mp h1
    rw [hh] at ht; cases ht
    simp only [kindTuples, ite_true, List.mem_cons, List.cons.injEq, List.not_mem_nil,
      or_false, and_true] at hl
    simp only [QBF.eval_var, b2n]
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  | top =>
    intro o _ hal hg
    have h1 := hg (symS o, [nd o, u]) (by simp [gad])
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    simp only [renameAtom, List.map_cons, List.map_nil] at h1
    obtain ⟨t, ht, hl⟩ := mem_bNodes.mp h1
    rw [hh] at ht; cases ht
    simp [kindTuples] at hl
    simp only [QBF.eval_top, b2n, ite_true]
    rcases hl with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  | bot =>
    intro o _ hal hg
    have h1 := hg (symS o, [nd o, u]) (by simp [gad])
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    simp only [renameAtom, List.map_cons, List.map_nil] at h1
    obtain ⟨t, ht, hl⟩ := mem_bNodes.mp h1
    rw [hh] at ht; cases ht
    simp [kindTuples] at hl
    simp only [QBF.eval_bot, b2n]
    rcases hl with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simpa using h1
  | not φ ih =>
    intro o hqf hal hg
    have h1 := hg (symS o, [nd (o + 1), nd o]) (by simp [gad])
    have hc := ih (o + 1) hqf hal.not (fun α hα => hg α (by simp [gad, hα]))
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    simp only [renameAtom, List.map_cons, List.map_nil] at h1
    obtain ⟨t, ht, hl⟩ := mem_bNodes.mp h1
    rw [hh] at ht; cases ht
    simp [kindTuples] at hl
    simp only [QBF.eval_not]
    rw [hc] at hl
    cases hb : φ.eval (fun v => decide (g (ev v) = 1)) <;> simp [hb, b2n] at hl ⊢ <;> omega
  | and φ ψ ihφ ihψ =>
    intro o hqf hal hg
    have h1 := hg (symS o, [nd (o + 1), nd (o + 1 + φ.tokens.length), nd o]) (by simp [gad])
    have hc1 := ihφ (o + 1) hqf.1 hal.and_left (fun α hα => hg α (by simp [gad, hα]))
    have hc2 := ihψ _ hqf.2 hal.and_right (fun α hα => hg α (by simp [gad, hα]))
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    simp only [renameAtom, List.map_cons, List.map_nil] at h1
    obtain ⟨t, ht, hl⟩ := mem_bNodes.mp h1
    rw [hh] at ht; cases ht
    simp [kindTuples] at hl
    simp only [QBF.eval_and]
    rw [hc1, hc2] at hl
    cases hb1 : φ.eval (fun v => decide (g (ev v) = 1)) <;>
      cases hb2 : ψ.eval (fun v => decide (g (ev v) = 1)) <;> simp [hb1, hb2, b2n] at hl ⊢ <;> omega
  | or φ ψ ihφ ihψ =>
    intro o hqf hal hg
    have h1 := hg (symS o, [nd (o + 1), nd (o + 1 + φ.tokens.length), nd o]) (by simp [gad])
    have hc1 := ihφ (o + 1) hqf.1 hal.or_left (fun α hα => hg α (by simp [gad, hα]))
    have hc2 := ihψ _ hqf.2 hal.or_right (fun α hα => hg α (by simp [gad, hα]))
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    simp only [renameAtom, List.map_cons, List.map_nil] at h1
    obtain ⟨t, ht, hl⟩ := mem_bNodes.mp h1
    rw [hh] at ht; cases ht
    simp [kindTuples] at hl
    simp only [QBF.eval_or]
    rw [hc1, hc2] at hl
    cases hb1 : φ.eval (fun v => decide (g (ev v) = 1)) <;>
      cases hb2 : ψ.eval (fun v => decide (g (ev v) = 1)) <;> simp [hb1, hb2, b2n] at hl ⊢ <;> omega
  | ex v φ _ => intro o hqf; exact absurd hqf (by simp [QBF.QuantifierFree])
  | all v φ _ => intro o hqf; exact absurd hqf (by simp [QBF.QuantifierFree])

/-- The values of the nodes of a formula (indexed from `o`) under an assignment. -/
def nodeVal (τ : ℕ → Bool) : QBF ℕ → ℕ → ℕ → Bool
  | .var v, _, _ => τ v
  | .top, _, _ => true
  | .bot, _, _ => false
  | .not φ, o, i => if i = o then !φ.eval τ else nodeVal τ φ (o + 1) i
  | .and φ ψ, o, i => if i = o then φ.eval τ && ψ.eval τ
      else if i < o + 1 + φ.tokens.length then nodeVal τ φ (o + 1) i
      else nodeVal τ ψ (o + 1 + φ.tokens.length) i
  | .or φ ψ, o, i => if i = o then φ.eval τ || ψ.eval τ
      else if i < o + 1 + φ.tokens.length then nodeVal τ φ (o + 1) i
      else nodeVal τ ψ (o + 1 + φ.tokens.length) i
  | .ex _ _, _, _ => false
  | .all _ _, _, _ => false

theorem nodeVal_self (τ : ℕ → Bool) (φ : QBF ℕ) (o : ℕ) (hqf : φ.QuantifierFree) :
    nodeVal τ φ o o = φ.eval τ := by
  cases φ <;> simp_all [nodeVal, QBF.QuantifierFree]

/-- Completeness: the evaluation of the formula is a homomorphism from the gadget to `B`. -/
theorem gad_complete {T : List (QBF.Kind × ℕ)} (τ : ℕ → Bool) (f : ℕ → ℕ)
    (hu : f u = 0) (hev : ∀ v, f (ev v) = b2n (τ v)) :
    ∀ (φ : QBF ℕ) (o : ℕ), φ.QuantifierFree → Aligned T φ o →
      (∀ i, o ≤ i → i < o + φ.tokens.length → f (nd i) = b2n (nodeVal τ φ o i)) →
      ∀ α ∈ gad φ o, renameAtom f α ∈ bNodes T := by
  intro φ
  induction φ with
  | var v =>
    intro o _ hal hf α hα
    simp only [gad, List.mem_singleton] at hα; subst hα
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    have h0 := hf o le_rfl (by simp [QBF.tokens])
    simp only [renameAtom, List.map_cons, List.map_nil]
    refine mem_bNodes.mpr ⟨_, hh, ?_⟩
    rw [hev, h0]
    simp only [nodeVal]
    cases τ v <;> simp [kindTuples, b2n]
  | top =>
    intro o _ hal hf α hα
    simp only [gad, List.mem_singleton] at hα; subst hα
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    have h0 := hf o le_rfl (by simp [QBF.tokens])
    simp only [renameAtom, List.map_cons, List.map_nil]
    refine mem_bNodes.mpr ⟨_, hh, ?_⟩
    rw [hu, h0]
    simp [kindTuples, b2n, nodeVal]
  | bot =>
    intro o _ hal hf α hα
    simp only [gad, List.mem_singleton] at hα; subst hα
    have hh := hal.head
    simp only [QBF.tokens, List.head?_cons] at hh
    have h0 := hf o le_rfl (by simp [QBF.tokens])
    simp only [renameAtom, List.map_cons, List.map_nil]
    refine mem_bNodes.mpr ⟨_, hh, ?_⟩
    rw [hu, h0]
    simp [kindTuples, b2n, nodeVal]
  | not φ ih =>
    intro o hqf hal hf α hα
    have hlen : (QBF.not φ).tokens.length = φ.tokens.length + 1 := by simp [QBF.tokens]
    simp only [gad, List.mem_cons] at hα
    rcases hα with rfl | hα
    · have hh := hal.head
      simp only [QBF.tokens, List.head?_cons] at hh
      have h0 := hf o le_rfl (by omega)
      have hpos : 0 < φ.tokens.length := List.length_pos_iff.mpr (QBF.tokens_ne_nil φ)
      have h1 := hf (o + 1) (by omega) (by omega)
      simp only [renameAtom, List.map_cons, List.map_nil]
      refine mem_bNodes.mpr ⟨_, hh, ?_⟩
      rw [h0, h1]
      simp only [nodeVal, ite_true, show o + 1 ≠ o by omega, ite_false]
      rw [nodeVal_self τ φ _ hqf]
      cases φ.eval τ <;> simp [kindTuples, b2n]
    · refine ih (o + 1) hqf hal.not (fun i hi1 hi2 => ?_) α hα
      rw [hf i (by omega) (by omega)]
      simp [nodeVal, show i ≠ o by omega]
  | and φ ψ ihφ ihψ =>
    intro o hqf hal hf α hα
    have hlen : (QBF.and φ ψ).tokens.length = φ.tokens.length + ψ.tokens.length + 1 := by
      simp [QBF.tokens]; try omega
    have hpφ : 0 < φ.tokens.length := List.length_pos_iff.mpr (QBF.tokens_ne_nil φ)
    have hpψ : 0 < ψ.tokens.length := List.length_pos_iff.mpr (QBF.tokens_ne_nil ψ)
    simp only [gad, List.mem_cons, List.mem_append] at hα
    rcases hα with rfl | hα | hα
    · have hh := hal.head
      simp only [QBF.tokens, List.head?_cons] at hh
      have h0 := hf o le_rfl (by omega)
      have h1 := hf (o + 1) (by omega) (by omega)
      have h2 := hf (o + 1 + φ.tokens.length) (by omega) (by omega)
      simp only [renameAtom, List.map_cons, List.map_nil]
      refine mem_bNodes.mpr ⟨_, hh, ?_⟩
      rw [h0, h1, h2]
      simp only [nodeVal, ite_true, show o + 1 ≠ o by omega, ite_false,
        show o + 1 < o + 1 + φ.tokens.length by omega,
        show o + 1 + φ.tokens.length ≠ o by omega, lt_irrefl]
      rw [nodeVal_self τ φ _ hqf.1, nodeVal_self τ ψ _ hqf.2]
      cases φ.eval τ <;> cases ψ.eval τ <;> simp [kindTuples, b2n]
    · refine ihφ (o + 1) hqf.1 hal.and_left (fun i hi1 hi2 => ?_) α hα
      rw [hf i (by omega) (by omega)]
      simp [nodeVal, show i ≠ o by omega, hi2]
    · refine ihψ _ hqf.2 hal.and_right (fun i hi1 hi2 => ?_) α hα
      rw [hf i (by omega) (by omega)]
      simp [nodeVal, show i ≠ o by omega, show ¬ i < o + 1 + φ.tokens.length by omega]
  | or φ ψ ihφ ihψ =>
    intro o hqf hal hf α hα
    have hlen : (QBF.or φ ψ).tokens.length = φ.tokens.length + ψ.tokens.length + 1 := by
      simp [QBF.tokens]; try omega
    have hpφ : 0 < φ.tokens.length := List.length_pos_iff.mpr (QBF.tokens_ne_nil φ)
    have hpψ : 0 < ψ.tokens.length := List.length_pos_iff.mpr (QBF.tokens_ne_nil ψ)
    simp only [gad, List.mem_cons, List.mem_append] at hα
    rcases hα with rfl | hα | hα
    · have hh := hal.head
      simp only [QBF.tokens, List.head?_cons] at hh
      have h0 := hf o le_rfl (by omega)
      have h1 := hf (o + 1) (by omega) (by omega)
      have h2 := hf (o + 1 + φ.tokens.length) (by omega) (by omega)
      simp only [renameAtom, List.map_cons, List.map_nil]
      refine mem_bNodes.mpr ⟨_, hh, ?_⟩
      rw [h0, h1, h2]
      simp only [nodeVal, ite_true, show o + 1 ≠ o by omega, ite_false,
        show o + 1 < o + 1 + φ.tokens.length by omega,
        show o + 1 + φ.tokens.length ≠ o by omega, lt_irrefl]
      rw [nodeVal_self τ φ _ hqf.1, nodeVal_self τ ψ _ hqf.2]
      cases φ.eval τ <;> cases ψ.eval τ <;> simp [kindTuples, b2n]
    · refine ihφ (o + 1) hqf.1 hal.or_left (fun i hi1 hi2 => ?_) α hα
      rw [hf i (by omega) (by omega)]
      simp [nodeVal, show i ≠ o by omega, hi2]
    · refine ihψ _ hqf.2 hal.or_right (fun i hi1 hi2 => ?_) α hα
      rw [hf i (by omega) (by omega)]
      simp [nodeVal, show i ≠ o by omega, show ¬ i < o + 1 + φ.tokens.length by omega]
  | ex v φ _ => intro o hqf; exact absurd hqf (by simp [QBF.QuantifierFree])
  | all v φ _ => intro o hqf; exact absurd hqf (by simp [QBF.QuantifierFree])

/-- The symbols of the gadget are those of its nodes. -/
theorem map_fst_gad (φ : QBF ℕ) (o : ℕ) :
    (gad φ o).map Prod.fst = (List.range' o φ.tokens.length).map symS := by
  induction φ generalizing o with
  | var v => simp [gad, QBF.tokens]
  | top => simp [gad, QBF.tokens]
  | bot => simp [gad, QBF.tokens]
  | not φ ih => simp [gad, QBF.tokens, ih, List.range'_succ]
  | and φ ψ ihφ ihψ =>
    simp only [gad, QBF.tokens, List.map_cons, List.map_append, ihφ, ihψ, List.length_cons,
      List.length_append]
    rw [List.range'_succ, ← List.range'_append_1, List.map_cons, List.map_append]
  | or φ ψ ihφ ihψ =>
    simp only [gad, QBF.tokens, List.map_cons, List.map_append, ihφ, ihψ, List.length_cons,
      List.length_append]
    rw [List.range'_succ, ← List.range'_append_1, List.map_cons, List.map_append]
  | ex v φ ih => simp [gad, QBF.tokens, ih, List.range'_succ]
  | all v φ ih => simp [gad, QBF.tokens, ih, List.range'_succ]

/-- Every gadget fact has two distinct arguments. -/
theorem gad_nonrefl (φ : QBF ℕ) (o : ℕ) :
    ∀ α ∈ gad φ o, ∃ a ∈ α.2, ∃ b ∈ α.2, a ≠ b := by
  induction φ generalizing o with
  | var v => simp [gad, ev, nd]; omega
  | top => simp [gad, u, nd]
  | bot => simp [gad, u, nd]
  | not φ ih =>
    intro α hα
    simp only [gad, List.mem_cons] at hα
    rcases hα with rfl | hα
    · exact ⟨nd (o + 1), by simp, nd o, by simp, by simp [nd]⟩
    · exact ih _ α hα
  | and φ ψ ihφ ihψ =>
    intro α hα
    simp only [gad, List.mem_cons, List.mem_append] at hα
    rcases hα with rfl | hα | hα
    · exact ⟨nd (o + 1), by simp, nd o, by simp, by simp [nd]⟩
    · exact ihφ _ α hα
    · exact ihψ _ α hα
  | or φ ψ ihφ ihψ =>
    intro α hα
    simp only [gad, List.mem_cons, List.mem_append] at hα
    rcases hα with rfl | hα | hα
    · exact ⟨nd (o + 1), by simp, nd o, by simp, by simp [nd]⟩
    · exact ihφ _ α hα
    · exact ihψ _ α hα
  | ex v φ ih =>
    intro α hα
    simp only [gad, List.mem_cons] at hα
    rcases hα with rfl | hα
    · exact ⟨nd (o + 1), by simp, nd o, by simp, by simp [nd]⟩
    · exact ih _ α hα
  | all v φ ih =>
    intro α hα
    simp only [gad, List.mem_cons] at hα
    rcases hα with rfl | hα
    · exact ⟨nd (o + 1), by simp, nd o, by simp, by simp [nd]⟩
    · exact ih _ α hα

end Hard
