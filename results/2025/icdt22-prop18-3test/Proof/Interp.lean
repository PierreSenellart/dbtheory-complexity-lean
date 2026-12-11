import Proof.Comb
import Proof.Blocks

/-!
# The first-order interpretation

For an `∃SO[new]` kernel, the interpretation maps an ordered structure `A` to the encoding of
the instance `instA`: the nodes of the template are tagged by their address, and the nodes of
the comb filling a hole by the address of the hole, a kind, and a tuple of elements of `A`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- The data of a kernel. -/
structure KSetup (L : FirstOrder.Language.{0, 0}) where
  B : SOBlock
  nB : ℕ
  eB : B.ι ≃ Fin nB
  φ : (KL L B).Sentence

/-- The kinds of nodes. `T`: template node; `U`: union of the comb; `C`, `CN i`, `CB i`: constant
tuple, its `i`-th value, the bits of that value; `ED`, `EC j`, `ECN j i`: empty expression
standing for a tuple out of the relation; `XD`, `XC j`, `XCN j i`: the empty expression ending
the comb. -/
inductive Kind (K : ℕ) : Type
  | T
  | U
  | C
  | CN (i : Fin K)
  | CB (i : Fin K)
  | ED
  | EC (j : Fin 2)
  | ECN (j : Fin 2) (i : Fin K)
  | XD
  | XC (j : Fin 2)
  | XCN (j : Fin 2) (i : Fin K)
  deriving DecidableEq, Fintype

namespace Kind

variable {K : ℕ}

/-- The sort key of a kind. -/
def key : Kind K → ℕ ×ₗ ℕ ×ₗ ℕ
  | .T => toLex (0, toLex (0, 0))
  | .U => toLex (1, toLex (0, 0))
  | .XD => toLex (2, toLex (0, 0))
  | .XC j => toLex (3, toLex (j.1, 0))
  | .XCN j i => toLex (4, toLex (j.1, i.1))
  | .C => toLex (5, toLex (0, 0))
  | .CN i => toLex (6, toLex (i.1, 0))
  | .CB i => toLex (7, toLex (i.1, 0))
  | .ED => toLex (8, toLex (0, 0))
  | .EC j => toLex (9, toLex (j.1, 0))
  | .ECN j i => toLex (10, toLex (j.1, i.1))

theorem key_injective : Function.Injective (key (K := K)) := by
  intro a b h
  cases a <;> cases b <;> simp [key] at h ⊢ <;> (try omega) <;> (try (constructor <;> omega))
    <;> (try exact Fin.ext h) <;> (try exact ⟨Fin.ext h.1, Fin.ext h.2⟩)

/-- The label of a kind of hole node. -/
def tok : Kind K → Tok
  | .T => .inst
  | .U => .union
  | .C => .const
  | .CN _ => .num
  | .CB _ => .b1
  | .ED => .diff
  | .EC _ => .const
  | .ECN _ _ => .num
  | .XD => .diff
  | .XC _ => .const
  | .XCN _ _ => .num

end Kind

noncomputable section

namespace KSetup

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (S : KSetup L)

/-- The template. -/
abbrev T : HRT (Hole L) := tmpl S.B S.eB S.φ

/-- The hole at an address. -/
def holeAt (p : List ℕ) : Option (Hole L) :=
  match S.T.sub p with
  | some (.hole h) => some h
  | _ => none

/-- The label of the template node at an address (if any). -/
def nodeAt (p : List ℕ) : Option (Tok × List (HRT (Hole L))) :=
  match S.T.sub p with
  | some (.node t cs) => some (t, cs)
  | _ => none

/-- The arity of the hole at an address (`0` if none). -/
def arAt (p : List ℕ) : ℕ := ((S.holeAt p).map Sigma.fst).getD 0

/-- The addresses of the template. -/
abbrev Addr : Type := {p : List ℕ // (S.T.sub p).isSome}

/-- A bound on the arities of the holes. -/
noncomputable def K : ℕ := by
  classical
  letI := Fintype.ofFinite S.Addr
  exact Finset.univ.sup fun p : S.Addr => S.arAt p.1

theorem arAt_le_K (p : List ℕ) : S.arAt p ≤ S.K := by
  classical
  by_cases hp : (S.T.sub p).isSome
  · letI := Fintype.ofFinite S.Addr
    have := Finset.le_sup (f := fun p : S.Addr => S.arAt p.1) (Finset.mem_univ ⟨p, hp⟩)
    unfold K
    convert this
  · have : S.holeAt p = none := by
      unfold holeAt; cases h : S.T.sub p <;> simp_all
    simp [arAt, this]

/-- The dimension. -/
noncomputable def dim : ℕ := S.K + 1

theorem arAt_lt_dim (p : List ℕ) : S.arAt p < S.dim := Nat.lt_succ_of_le (S.arAt_le_K p)

/-- The tags. -/
abbrev Tag : Type := S.Addr × Kind S.K

/-- The sort key of a tag. -/
noncomputable def tagKey (t : S.Tag) : List ℕ ×ₗ (ℕ ×ₗ ℕ ×ₗ ℕ) := toLex (t.1.1, t.2.key)

theorem tagKey_injective : Function.Injective S.tagKey := by
  intro a b h
  simp only [tagKey, toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) (Kind.key_injective h.2)

noncomputable instance : LinearOrder S.Tag := LinearOrder.lift' S.tagKey S.tagKey_injective

theorem tag_lt_iff (a b : S.Tag) : a < b ↔ S.tagKey a < S.tagKey b := Iff.rfl

instance : Finite S.Tag := inferInstance

/-! ## Predicates on raw nodes -/

section Pred

variable {A : Type} [L.Structure A] [LinearOrder A]

/-- The coordinate `c` of a tuple (`x 0` if out of range: never used). -/
def get (x : Fin S.dim → A) (c : ℕ) : A :=
  if h : c < S.dim then x ⟨c, h⟩ else x ⟨0, Nat.succ_pos _⟩

/-- The first `k` coordinates. -/
def tup (k : ℕ) (x : Fin S.dim → A) : Fin k → A := fun j => S.get x j.1

/-- The coordinates from `m` on are the least element. -/
def lowB (m : ℕ) (x : Fin S.dim → A) : Prop := ∀ c : Fin S.dim, m ≤ c.1 → ∀ w, x c ≤ w

/-- The domain condition of a hole node of arity `k` for the relation `R`. -/
def kindOK (k : ℕ) (R : (newLang L).Relations k) (x : Fin S.dim → A) : Kind S.K → Prop
  | .T => False
  | .U => S.lowB k x
  | .C => holeP R (S.tup k x) ∧ S.lowB k x
  | .CN i => i.1 < k ∧ holeP R (S.tup k x) ∧ S.lowB k x
  | .CB i => i.1 < k ∧ holeP R (S.tup k x) ∧ S.get x k ≤ S.get x i ∧ S.lowB (k + 1) x
  | .ED => ¬ holeP R (S.tup k x) ∧ S.lowB k x
  | .EC _ => ¬ holeP R (S.tup k x) ∧ S.lowB k x
  | .ECN _ i => i.1 < k ∧ ¬ holeP R (S.tup k x) ∧ S.lowB k x
  | .XD => S.lowB 0 x
  | .XC _ => S.lowB 0 x
  | .XCN _ i => i.1 < k ∧ S.lowB 0 x

/-- The domain condition of a node. -/
def domR (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) : Prop :=
  match κ with
  | .T => (S.nodeAt p).isSome ∧ S.lowB 0 x
  | κ => match S.holeAt p with
    | none => False
    | some ⟨k, R⟩ => S.kindOK k R x κ

/-- The child relation. -/
def childR (p : List ℕ) (κ : Kind S.K) (x : Fin S.dim → A) (q : List ℕ) (κ' : Kind S.K)
    (y : Fin S.dim → A) : Prop :=
  match κ, κ' with
  | .T, .T => ∃ i, q = p ++ [i]
  | .T, .U => (∃ i, q = p ++ [i]) ∧ S.lowB 0 y
  | .U, .U => p = q ∧ toLex x < toLex y ∧
      ∀ z, S.lowB (S.arAt p) z → ¬ (toLex x < toLex z ∧ toLex z < toLex y)
  | .U, .XD => p = q ∧ ∀ z, S.lowB (S.arAt p) z → ¬ toLex x < toLex z
  | .U, .C => p = q ∧ x = y
  | .U, .ED => p = q ∧ x = y
  | .C, .CN _ => p = q ∧ x = y
  | .ED, .EC _ => p = q ∧ x = y
  | .EC j, .ECN j' _ => p = q ∧ j = j' ∧ x = y
  | .CN i, .CB i' => p = q ∧ i = i' ∧ ∀ c : Fin S.dim, c.1 < S.arAt p → x c = y c
  | .XD, .XC _ => p = q
  | .XC j, .XCN j' _ => p = q ∧ j = j'
  | _, _ => False

/-- The label of a node. -/
def labOf (p : List ℕ) (κ : Kind S.K) : Tok :=
  match κ with
  | .T => ((S.nodeAt p).map Prod.fst).getD .inst
  | κ => κ.tok

end Pred

/-! ## Formulas -/

section Formulas

open Classical

/-- The atom of a hole. -/
noncomputable def holePF (k : ℕ) (R : (newLang L).Relations k) :
    (L.sum Language.order).Formula (Fin S.dim) :=
  if h : k ≤ S.K then
    match R with
    | .inl r => Relations.formula (Sum.inl r : (L.sum Language.order).Relations k)
        (fun j => Term.var (Fin.castLE (Nat.le_succ_of_le h) j))
    | .inr _ => ⊤
  else ⊥

/-- The coordinates from `m` on are the least element. -/
noncomputable def lowF {α : Type} (m : ℕ) (u : Fin S.dim → α) :
    (L.sum Language.order).Formula α :=
  fBots (fun c => m ≤ c.1) u

/-- The domain formula of a hole node. -/
noncomputable def kindF (k : ℕ) (R : (newLang L).Relations k) :
    Kind S.K → (L.sum Language.order).Formula (Fin S.dim)
  | .T => ⊥
  | .U => S.lowF k id
  | .C => S.holePF k R ⊓ S.lowF k id
  | .CN i => if i.1 < k then S.holePF k R ⊓ S.lowF k id else ⊥
  | .CB i => if h : i.1 < k ∧ k < S.dim then
      S.holePF k R ⊓ fLe ⟨k, h.2⟩ ⟨i.1, by omega⟩ ⊓ S.lowF (k + 1) id else ⊥
  | .ED => ∼(S.holePF k R) ⊓ S.lowF k id
  | .EC _ => ∼(S.holePF k R) ⊓ S.lowF k id
  | .ECN _ i => if i.1 < k then ∼(S.holePF k R) ⊓ S.lowF k id else ⊥
  | .XD => S.lowF 0 id
  | .XC _ => S.lowF 0 id
  | .XCN _ i => if i.1 < k then S.lowF 0 id else ⊥

/-- The domain formula. -/
noncomputable def domF (t : S.Tag) : (L.sum Language.order).Formula (Fin S.dim) :=
  match t.2 with
  | .T => if (S.nodeAt t.1.1).isSome then S.lowF 0 id else ⊥
  | κ => match S.holeAt t.1.1 with
    | none => ⊥
    | some ⟨k, R⟩ => S.kindF k R κ

/-- The child formula. -/
noncomputable def childF (t₁ t₂ : S.Tag) : (L.sum Language.order).Formula (Fin 2 × Fin S.dim) :=
  let X : Fin S.dim → Fin 2 × Fin S.dim := fun c => (0, c)
  let Y : Fin S.dim → Fin 2 × Fin S.dim := fun c => (1, c)
  let p := t₁.1.1
  let q := t₂.1.1
  let k := S.arAt p
  match t₁.2, t₂.2 with
  | .T, .T => if ∃ i, q = p ++ [i] then ⊤ else ⊥
  | .T, .U => if ∃ i, q = p ++ [i] then S.lowF 0 Y else ⊥
  | .U, .U => if p = q then fTupLt X Y ⊓ fAllTup S.dim
      (S.lowF k Sum.inr ⟹ ∼(fTupLt (Sum.inl ∘ X) Sum.inr ⊓ fTupLt Sum.inr (Sum.inl ∘ Y)))
      else ⊥
  | .U, .XD => if p = q then fAllTup S.dim (S.lowF k Sum.inr ⟹ ∼(fTupLt (Sum.inl ∘ X) Sum.inr))
      else ⊥
  | .U, .C => if p = q then fTupEq (fun _ => True) X Y else ⊥
  | .U, .ED => if p = q then fTupEq (fun _ => True) X Y else ⊥
  | .C, .CN _ => if p = q then fTupEq (fun _ => True) X Y else ⊥
  | .ED, .EC _ => if p = q then fTupEq (fun _ => True) X Y else ⊥
  | .EC j, .ECN j' _ => if p = q ∧ j = j' then fTupEq (fun _ => True) X Y else ⊥
  | .CN i, .CB i' => if p = q ∧ i = i' then fTupEq (fun c => c.1 < k) X Y else ⊥
  | .XD, .XC _ => if p = q then ⊤ else ⊥
  | .XC j, .XCN j' _ => if p = q ∧ j = j' then ⊤ else ⊥
  | _, _ => ⊥

/-- **The interpretation.** -/
noncomputable def interp : RelFOInterpretation (L.sum Language.order) Spec.L S.Tag S.dim where
  relFormula := fun {n} R ts => match n, R with
    | _, .le => lexLeF L S.dim (ts 0) (ts 1)
    | _, .child => S.childF (ts 0) (ts 1)
    | _, .lab s => if S.labOf (ts 0).1.1 (ts 0).2 = s then ⊤ else ⊥
  domFormula := S.domF

end Formulas

/-! ## Realization -/

section Realize

variable {A : Type} [L.Structure A] [LinearOrder A]

theorem get_of_lt (x : Fin S.dim → A) (c : ℕ) (h : c < S.dim) : S.get x c = x ⟨c, h⟩ := by
  simp [get, h]

theorem realize_holePF (k : ℕ) (R : (newLang L).Relations k) (hk : k ≤ S.K)
    (x : Fin S.dim → A) : (S.holePF k R).Realize x ↔ holeP R (S.tup k x) := by
  unfold holePF
  rw [dif_pos hk]
  cases R with
  | inl r =>
    simp only [holeP]
    change RelMap (L := L.sum Language.order) (Sum.inl r)
      (fun j => x (Fin.castLE (Nat.le_succ_of_le hk) j)) ↔ _
    rw [DescriptiveComplexity.relMap_sumInl]
    have : (fun j : Fin k => x (Fin.castLE (Nat.le_succ_of_le hk) j)) = S.tup k x := by
      funext j
      simp only [tup]
      rw [get_of_lt]
      rfl
    rw [this]
  | inr o => simp [holeP]

theorem realize_lowF {α : Type} (m : ℕ) (u : Fin S.dim → α) (v : α → A) :
    (S.lowF m u).Realize v ↔ S.lowB m (v ∘ u) := by
  simp [lowF, lowB]

theorem realize_kindF (k : ℕ) (R : (newLang L).Relations k) (hk : k ≤ S.K)
    (x : Fin S.dim → A) (κ : Kind S.K) : (S.kindF k R κ).Realize x ↔ S.kindOK k R x κ := by
  have hd : k < S.dim := Nat.lt_succ_of_le hk
  cases κ with
  | T => simp [kindF, kindOK]
  | U => simp [kindF, kindOK, realize_lowF]
  | C => simp [kindF, kindOK, realize_lowF, realize_holePF S k R hk]
  | CN i =>
    simp only [kindF, kindOK]
    split_ifs with hi
    · simp [realize_lowF, realize_holePF S k R hk, hi]
    · simp [hi]
  | CB i =>
    simp only [kindF, kindOK]
    split_ifs with hi
    · simp only [Formula.realize_inf, realize_holePF S k R hk, realize_fLe, realize_lowF,
        get_of_lt S x k hd, get_of_lt S x i.1 (by omega), hi.1, true_and, Function.comp_id]
      tauto
    · simp only [Formula.realize_bot, false_iff, not_and]
      intro hik; exact absurd ⟨hik, hd⟩ hi
  | ED => simp [kindF, kindOK, realize_lowF, realize_holePF S k R hk]
  | EC j => simp [kindF, kindOK, realize_lowF, realize_holePF S k R hk]
  | ECN j i =>
    simp only [kindF, kindOK]
    split_ifs with hi
    · simp [realize_lowF, realize_holePF S k R hk, hi]
    · simp [hi]
  | XD => simp [kindF, kindOK, realize_lowF]
  | XC j => simp [kindF, kindOK, realize_lowF]
  | XCN j i =>
    simp only [kindF, kindOK]
    split_ifs with hi
    · simp [realize_lowF, hi]
    · simp [hi]

theorem holeAt_le (p : List ℕ) (k : ℕ) (R : (newLang L).Relations k)
    (h : S.holeAt p = some ⟨k, R⟩) : k ≤ S.K := by
  have := S.arAt_le_K p
  simp [arAt, h] at this
  exact this

theorem realize_domF (t : S.Tag) (x : Fin S.dim → A) :
    (S.domF t).Realize x ↔ S.domR t.1.1 t.2 x := by
  obtain ⟨⟨p, hp⟩, κ⟩ := t
  cases κ with
  | T =>
    simp only [domF, domR]
    split_ifs with h
    · simp [realize_lowF, h]
    · simp [h]
  | _ =>
    simp only [domF, domR]
    split
    · simp
    · next k R hR => exact S.realize_kindF k R (S.holeAt_le p k R hR) x _

theorem realize_childF (t₁ t₂ : S.Tag) (v : Fin 2 × Fin S.dim → A) :
    (S.childF t₁ t₂).Realize v ↔
      S.childR t₁.1.1 t₁.2 (fun c => v (0, c)) t₂.1.1 t₂.2 (fun c => v (1, c)) := by
  obtain ⟨⟨p, hp⟩, κ⟩ := t₁
  obtain ⟨⟨q, hq⟩, κ'⟩ := t₂
  cases κ <;> cases κ' <;> simp only [childF, childR] <;>
    (try split_ifs) <;>
    simp_all [realize_lowF, Function.comp_def, funext_iff, lowB]

end Realize

end KSetup

end

end Proof
