import Proof.Gadget

/-!
# Encoding partial triples by a kind and three coordinates
-/

namespace Proof

open Classical

/-- Kinds of node components. -/
inductive NK
  | none
  | var
  | cl
  | taut
  deriving DecidableEq

instance : Fintype NK := ⟨{.none, .var, .cl, .taut}, by intro x; cases x <;> simp⟩

/-- Kinds of literal components. -/
inductive LK
  | none
  | neg
  | pos
  deriving DecidableEq

instance : Fintype LK := ⟨{.none, .neg, .pos}, by intro x; cases x <;> simp⟩

/-- Kinds of partial triples. -/
abbrev Kind := NK × LK × NK

/-- Index of a node kind. -/
def nIdx : NK → ℕ
  | .none => 0
  | .var => 1
  | .cl => 2
  | .taut => 3

/-- Index of a literal kind. -/
def lIdx : LK → ℕ
  | .none => 0
  | .neg => 1
  | .pos => 2

/-- Index of a kind. -/
def kIdx (k : Kind) : ℕ := 12 * nIdx k.1 + 4 * lIdx k.2.1 + nIdx k.2.2

theorem nIdx_lt (a : NK) : nIdx a < 4 := by cases a <;> decide
theorem lIdx_lt (a : LK) : lIdx a < 3 := by cases a <;> decide
theorem nIdx_inj {a b : NK} (h : nIdx a = nIdx b) : a = b := by
  cases a <;> cases b <;> simp_all [nIdx]
theorem lIdx_inj {a b : LK} (h : lIdx a = lIdx b) : a = b := by
  cases a <;> cases b <;> simp_all [lIdx]

theorem kIdx_lt (k : Kind) : kIdx k < 48 := by
  have := nIdx_lt k.1; have := lIdx_lt k.2.1; have := nIdx_lt k.2.2
  unfold kIdx; omega

theorem kIdx_inj {k k' : Kind} (h : kIdx k = kIdx k') : k = k' := by
  obtain ⟨a, b, c⟩ := k
  obtain ⟨a', b', c'⟩ := k'
  unfold kIdx at h
  simp only at h
  have := nIdx_lt a; have := lIdx_lt b; have := nIdx_lt c
  have := nIdx_lt a'; have := lIdx_lt b'; have := nIdx_lt c'
  have h1 : nIdx a = nIdx a' := by omega
  have h2 : lIdx b = lIdx b' := by omega
  have h3 : nIdx c = nIdx c' := by omega
  rw [nIdx_inj h1, lIdx_inj h2, nIdx_inj h3]

/-- Tags of the interpretation: counters, facts (an atom and a kind), and values. -/
inductive Tag (NC NA : ℕ)
  | cnt (i : Fin NC)
  | fct (h : Fin NA) (k : Kind)
  | val (k : Kind)
  deriving DecidableEq

/-- Tags as a sum type. -/
def Tag.equiv (NC NA : ℕ) : Tag NC NA ≃ Fin NC ⊕ (Fin NA × Kind) ⊕ Kind where
  toFun
    | .cnt i => .inl i
    | .fct h k => .inr (.inl (h, k))
    | .val k => .inr (.inr k)
  invFun
    | .inl i => .cnt i
    | .inr (.inl (h, k)) => .fct h k
    | .inr (.inr k) => .val k
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with i | ⟨h, k⟩ | k <;> rfl

instance (NC NA : ℕ) : Fintype (Tag NC NA) := Fintype.ofEquiv _ (Tag.equiv NC NA).symm

/-- The rank of a tag: counters first, then facts, then values. -/
def tagRank {NC NA : ℕ} : Tag NC NA → ℕ
  | .cnt i => i
  | .fct h k => NC + 48 * h + kIdx k
  | .val k => NC + 48 * NA + kIdx k

theorem tagRank_inj {NC NA : ℕ} {t t' : Tag NC NA} (h : tagRank t = tagRank t') : t = t' := by
  cases t with
  | cnt i =>
    cases t' with
    | cnt i' => simp only [tagRank] at h; rw [Fin.ext h]
    | fct h' k' => simp only [tagRank] at h; have := i.isLt; omega
    | val k' => simp only [tagRank] at h; have := i.isLt; omega
  | fct h1 k =>
    cases t' with
    | cnt i' => simp only [tagRank] at h; have := i'.isLt; omega
    | fct h' k' =>
      simp only [tagRank] at h
      have := kIdx_lt k; have := kIdx_lt k'
      have e1 : (h1 : ℕ) = h' := by omega
      have e2 : kIdx k = kIdx k' := by omega
      rw [Fin.ext e1, kIdx_inj e2]
    | val k' =>
      simp only [tagRank] at h
      have := kIdx_lt k; have := kIdx_lt k'; have := h1.isLt
      omega
  | val k =>
    cases t' with
    | cnt i' => simp only [tagRank] at h; have := i'.isLt; omega
    | fct h' k' =>
      simp only [tagRank] at h
      have := kIdx_lt k; have := kIdx_lt k'; have := h'.isLt
      omega
    | val k' =>
      simp only [tagRank] at h
      rw [kIdx_inj (by omega : kIdx k = kIdx k')]

theorem tagRank_cnt_lt {NC NA : ℕ} (i : Fin NC) : tagRank (Tag.cnt (NA := NA) i) < NC := i.isLt

theorem tagRank_ge {NC NA : ℕ} {t : Tag NC NA} (h : ∀ i, t ≠ .cnt i) : NC ≤ tagRank t := by
  cases t with
  | cnt i => exact absurd rfl (h i)
  | fct _ _ => simp only [tagRank]; omega
  | val _ => simp only [tagRank]; omega

theorem tagRank_fct_lt_val {NC NA : ℕ} (h : Fin NA) (k k' : Kind) :
    tagRank (Tag.fct (NC := NC) h k) < tagRank (Tag.val (NC := NC) (NA := NA) k') := by
  simp only [tagRank]
  have := kIdx_lt k; have := h.isLt
  have : 48 * (h : ℕ) + 48 ≤ 48 * NA := by
    have := h.isLt; omega
  omega

/-! ### Decoding partial triples -/

variable {A : Type}

/-- Decoding a node component. -/
def decN : NK → A → Option (Node A)
  | .none, _ => none
  | .var, a => some (.var a)
  | .cl, a => some (.cl a)
  | .taut, a => some (.taut a)

/-- Decoding a literal component. -/
def decL : LK → A → Option (A × Bool)
  | .none, _ => none
  | .neg, a => some (a, false)
  | .pos, a => some (a, true)

/-- The kind of a node component. -/
def nkOf : Option (Node A) → NK
  | none => .none
  | some (.var _) => .var
  | some (.cl _) => .cl
  | some (.taut _) => .taut

/-- The kind of a literal component. -/
def lkOf : Option (A × Bool) → LK
  | none => .none
  | some (_, false) => .neg
  | some (_, true) => .pos

/-- The element of a node component. -/
def eltN (b0 : A) : Option (Node A) → A
  | none => b0
  | some (.var a) => a
  | some (.cl a) => a
  | some (.taut a) => a

/-- The element of a literal component. -/
def eltL (b0 : A) : Option (A × Bool) → A
  | none => b0
  | some (a, _) => a

/-- Decoding a partial triple. -/
def decode (k : Kind) (w : Fin 3 → A) : Val A :=
  (decN k.1 (w 0), decL k.2.1 (w 1), decN k.2.2 (w 2))

/-- The kind of a partial triple. -/
def kindOf (v : Val A) : Kind := (nkOf v.1, lkOf v.2.1, nkOf v.2.2)

/-- The coordinates of a partial triple. -/
def coordsOf (b0 : A) (v : Val A) : Fin 3 → A := ![eltN b0 v.1, eltL b0 v.2.1, eltN b0 v.2.2]

theorem decN_nkOf (b0 : A) (o : Option (Node A)) : decN (nkOf o) (eltN b0 o) = o := by
  rcases o with _ | (a | a | a) <;> rfl

theorem decL_lkOf (b0 : A) (o : Option (A × Bool)) : decL (lkOf o) (eltL b0 o) = o := by
  rcases o with _ | ⟨a, _ | _⟩ <;> rfl

theorem decode_kindOf (b0 : A) (v : Val A) : decode (kindOf v) (coordsOf b0 v) = v := by
  obtain ⟨a, b, c⟩ := v
  simp [decode, kindOf, coordsOf, decN_nkOf, decL_lkOf]

theorem decN_eq_none {k : NK} {a : A} : decN k a = none ↔ k = .none := by
  cases k <;> simp [decN]

theorem decL_eq_none {k : LK} {a : A} : decL k a = none ↔ k = .none := by
  cases k <;> simp [decL]

theorem decN_inj {k k' : NK} {a a' : A} (hk : k ≠ .none) (h : decN k a = decN k' a') :
    k = k' ∧ a = a' := by
  cases k <;> cases k' <;> simp_all [decN]

theorem decL_inj {k k' : LK} {a a' : A} (hk : k ≠ .none) (h : decL k a = decL k' a') :
    k = k' ∧ a = a' := by
  cases k <;> cases k' <;> simp_all [decL]

theorem nkOf_decN {k : NK} {a : A} : nkOf (decN k a) = k := by cases k <;> rfl
theorem lkOf_decL {k : LK} {a : A} : lkOf (decL k a) = k := by cases k <;> rfl
theorem eltN_decN {b0 : A} {k : NK} {a : A} (hk : k ≠ .none) : eltN b0 (decN k a) = a := by
  cases k <;> simp_all [decN, eltN]
theorem eltL_decL {b0 : A} {k : LK} {a : A} (hk : k ≠ .none) : eltL b0 (decL k a) = a := by
  cases k <;> simp_all [decL, eltL]

/-- Absent components have the coordinate `b0`. -/
def Canon (b0 : A) (k : Kind) (w : Fin 3 → A) : Prop :=
  (k.1 = .none → w 0 = b0) ∧ (k.2.1 = .none → w 1 = b0) ∧ (k.2.2 = .none → w 2 = b0)

theorem eltN_decN' {b0 : A} {k : NK} {a : A} (h : k = .none → a = b0) : eltN b0 (decN k a) = a := by
  cases k <;> simp_all [decN, eltN]
theorem eltL_decL' {b0 : A} {k : LK} {a : A} (h : k = .none → a = b0) : eltL b0 (decL k a) = a := by
  cases k <;> simp_all [decL, eltL]

theorem kindOf_decode (k : Kind) (w : Fin 3 → A) : kindOf (decode k w) = k := by
  simp [kindOf, decode, nkOf_decN, lkOf_decL]

theorem coordsOf_decode {b0 : A} {k : Kind} {w : Fin 3 → A} (h : Canon b0 k w) :
    coordsOf b0 (decode k w) = w := by
  obtain ⟨h1, h2, h3⟩ := h
  funext c
  fin_cases c
  · exact eltN_decN' h1
  · exact eltL_decL' h2
  · exact eltN_decN' h3

theorem canon_coordsOf (b0 : A) (v : Val A) : Canon b0 (kindOf v) (coordsOf b0 v) := by
  obtain ⟨a, b, c⟩ := v
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · rcases a with _ | (x | x | x) <;> simp_all [kindOf, nkOf, coordsOf, eltN]
  · rcases b with _ | ⟨x, _ | _⟩ <;> simp_all [kindOf, lkOf, coordsOf, eltL]
  · rcases c with _ | (x | x | x) <;> simp_all [kindOf, nkOf, coordsOf, eltN]

theorem decode_inj {b0 : A} {k k' : Kind} {w w' : Fin 3 → A} (h : Canon b0 k w)
    (h' : Canon b0 k' w') (e : decode k w = decode k' w') : k = k' ∧ w = w' := by
  have e1 := kindOf_decode k w
  rw [e, kindOf_decode] at e1
  subst e1
  refine ⟨rfl, ?_⟩
  rw [← coordsOf_decode h, ← coordsOf_decode h', e]

/-! ### Patterns and projections -/

/-- A pattern: which components are kept. -/
abbrev Pat := Bool × Bool × Bool

/-- Projection of a partial triple on a pattern. -/
def projV (P : Pat) (v : Val A) : Val A :=
  (if P.1 then v.1 else none, if P.2.1 then v.2.1 else none, if P.2.2 then v.2.2 else none)

/-- Projection of a kind on a pattern. -/
def projK (P : Pat) (k : Kind) : Kind :=
  (if P.1 then k.1 else .none, if P.2.1 then k.2.1 else .none, if P.2.2 then k.2.2 else .none)

/-- The pattern of a kind. -/
def patK (k : Kind) : Pat := (k.1 != .none, k.2.1 != .none, k.2.2 != .none)

/-- The full partial triple of a triple. -/
def full (τ : Trip A) : Val A := (some τ.1, some τ.2.1, some τ.2.2)

/-- Pattern inclusion. -/
def PatLe (P Q : Pat) : Prop := (P.1 → Q.1) ∧ (P.2.1 → Q.2.1) ∧ (P.2.2 → Q.2.2)

theorem projV_projV {P Q : Pat} (h : PatLe P Q) (v : Val A) : projV P (projV Q v) = projV P v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨p1, p2, p3⟩ := P
  obtain ⟨q1, q2, q3⟩ := Q
  simp only at h1 h2 h3
  cases p1 <;> cases p2 <;> cases p3 <;> simp_all [projV]

theorem kindOf_projV (P : Pat) (v : Val A) : kindOf (projV P v) = projK P (kindOf v) := by
  obtain ⟨p1, p2, p3⟩ := P
  cases p1 <;> cases p2 <;> cases p3 <;> simp [projV, projK, kindOf, nkOf, lkOf]

end Proof
