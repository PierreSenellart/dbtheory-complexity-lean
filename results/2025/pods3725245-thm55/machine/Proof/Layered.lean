import Proof.Words

/-!
# Layered databases

A layered database consists of *in-legs* (paths ending at a *tail* node), *x-edges* (single facts
from a tail to a *head* node) and *out-legs* (paths starting at a head node). Every walk of such a
database lies on a *route*: an in-leg, an x-edge and an out-leg. This file classifies the walks
whose label is in a reduced language with stable legs, when in-legs are labeled `α` or `γ` and
out-legs `β` or `δ`.
-/

namespace Proof

open Problem

/-- Nodes of a layered database. -/
inductive Node (ι τ η ο : Type) where
  | inN : ι → ℕ → Node ι τ η ο
  | tail : τ → Node ι τ η ο
  | head : η → Node ι τ η ο
  | outN : ο → ℕ → Node ι τ η ο
  deriving DecidableEq

/-- Walks in an abstract set of facts. -/
def WalkA {N σ : Type} (G : Set (N × σ × N)) : N → List σ → Prop
  | _, [] => True
  | u, a :: w => ∃ v, (u, a, v) ∈ G ∧ WalkA G v w

@[simp] theorem walkA_nil {N σ : Type} (G : Set (N × σ × N)) (u : N) : WalkA G u [] := trivial

@[simp] theorem walkA_cons {N σ : Type} (G : Set (N × σ × N)) (u : N) (a : σ) (w : List σ) :
    WalkA G u (a :: w) ↔ ∃ v, (u, a, v) ∈ G ∧ WalkA G v w := Iff.rfl

theorem WalkA.mono {N σ : Type} {G G' : Set (N × σ × N)} (h : G ⊆ G') :
    ∀ {u : N} {w : List σ}, WalkA G u w → WalkA G' u w
  | _, [], _ => trivial
  | _, _ :: _, ⟨v, hv, hw⟩ => ⟨v, h hv, WalkA.mono h hw⟩

/-- A layered database: the shape of its legs and x-edges, and which of them are present. -/
structure Layered (σ ι τ η ο χ : Type) where
  inWord : ι → List σ
  inTail : ι → τ
  outWord : ο → List σ
  outHead : ο → η
  xTail : χ → τ
  xHead : χ → η
  xl : σ
  Ins : Set ι
  Outs : Set ο
  Xs : Set χ

namespace Layered

variable {σ ι τ η ο χ : Type} (S : Layered σ ι τ η ο χ)

/-- The node following position `k` of in-leg `i`. -/
def inNext (i : ι) (k : ℕ) : Node ι τ η ο :=
  if k + 1 < (S.inWord i).length then .inN i (k + 1) else .tail (S.inTail i)

/-- The `k`-th fact of in-leg `i`. -/
def inFact (i : ι) (k : ℕ) : Node ι τ η ο × σ × Node ι τ η ο :=
  (.inN i k, (S.inWord i).getD k S.xl, S.inNext i k)

/-- The x-edge `X`. -/
def xFact (X : χ) : Node ι τ η ο × σ × Node ι τ η ο :=
  (.tail (S.xTail X), S.xl, .head (S.xHead X))

/-- The node at position `k` of out-leg `o`. -/
def outSrc (o : ο) (k : ℕ) : Node ι τ η ο :=
  if k = 0 then .head (S.outHead o) else .outN o k

/-- The `k`-th fact of out-leg `o`. -/
def outFact (o : ο) (k : ℕ) : Node ι τ η ο × σ × Node ι τ η ο :=
  (S.outSrc o k, (S.outWord o).getD k S.xl, .outN o (k + 1))

/-- The facts of the layered database. -/
def Facts : Set (Node ι τ η ο × σ × Node ι τ η ο) :=
  {f | (∃ i ∈ S.Ins, ∃ k < (S.inWord i).length, f = S.inFact i k) ∨ (∃ X ∈ S.Xs, f = S.xFact X) ∨
    (∃ o ∈ S.Outs, ∃ k < (S.outWord o).length, f = S.outFact o k)}

@[simp] theorem inFact_fst (i : ι) (k : ℕ) : (S.inFact i k).1 = .inN i k := rfl
@[simp] theorem xFact_fst (X : χ) : (S.xFact X).1 = .tail (S.xTail X) := rfl
@[simp] theorem outFact_fst (o : ο) (k : ℕ) : (S.outFact o k).1 = S.outSrc o k := rfl
@[simp] theorem outFact_snd_snd (o : ο) (k : ℕ) : (S.outFact o k).2.2 = .outN o (k + 1) := rfl
@[simp] theorem xFact_snd_snd (X : χ) : (S.xFact X).2.2 = .head (S.xHead X) := rfl

theorem outSrc_ne_inN (o : ο) (k : ℕ) (i : ι) (k' : ℕ) : S.outSrc o k ≠ .inN i k' := by
  unfold outSrc; split <;> simp

theorem outSrc_ne_tail (o : ο) (k : ℕ) (t : τ) : S.outSrc o k ≠ .tail t := by
  unfold outSrc; split <;> simp

theorem outSrc_eq_head {o : ο} {k : ℕ} {h : η} (e : S.outSrc o k = .head h) :
    k = 0 ∧ S.outHead o = h := by
  unfold outSrc at e; split at e <;> simp_all

theorem outSrc_eq_outN {o o' : ο} {k k' : ℕ} (e : S.outSrc o k = .outN o' k') :
    o = o' ∧ k = k' ∧ k ≠ 0 := by
  unfold outSrc at e; split at e <;> simp_all

variable {S}

/-- The fact leaving a node, read from the facts of the database. -/
theorem mem_facts_src_inN {f} (hf : f ∈ S.Facts) {i : ι} {k : ℕ} (e : f.1 = .inN i k) :
    i ∈ S.Ins ∧ k < (S.inWord i).length ∧ f = S.inFact i k := by
  rcases hf with ⟨i', hi', k', hk', rfl⟩ | ⟨X, _, rfl⟩ | ⟨o, _, k', _, rfl⟩
  · simp only [inFact_fst, Node.inN.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hi', hk', rfl⟩
  · simp at e
  · exact absurd e (S.outSrc_ne_inN _ _ _ _)

theorem mem_facts_src_tail {f} (hf : f ∈ S.Facts) {t : τ} (e : f.1 = .tail t) :
    ∃ X ∈ S.Xs, S.xTail X = t ∧ f = S.xFact X := by
  rcases hf with ⟨i', hi', k', hk', rfl⟩ | ⟨X, hX, rfl⟩ | ⟨o, _, k', _, rfl⟩
  · simp at e
  · simp only [xFact_fst, Node.tail.injEq] at e
    exact ⟨X, hX, e, rfl⟩
  · exact absurd e (S.outSrc_ne_tail _ _ _)

theorem mem_facts_src_head {f} (hf : f ∈ S.Facts) {h : η} (e : f.1 = .head h) :
    ∃ o ∈ S.Outs, 0 < (S.outWord o).length ∧ S.outHead o = h ∧ f = S.outFact o 0 := by
  rcases hf with ⟨i', hi', k', hk', rfl⟩ | ⟨X, hX, rfl⟩ | ⟨o, ho, k', hk', rfl⟩
  · simp at e
  · simp at e
  · obtain ⟨rfl, h2⟩ := S.outSrc_eq_head e
    exact ⟨o, ho, hk', h2, rfl⟩

theorem mem_facts_src_outN {f} (hf : f ∈ S.Facts) {o : ο} {k : ℕ} (e : f.1 = .outN o k) :
    o ∈ S.Outs ∧ k < (S.outWord o).length ∧ k ≠ 0 ∧ f = S.outFact o k := by
  rcases hf with ⟨i', hi', k', hk', rfl⟩ | ⟨X, hX, rfl⟩ | ⟨o', ho, k', hk', rfl⟩
  · simp at e
  · simp at e
  · obtain ⟨rfl, rfl, h3⟩ := S.outSrc_eq_outN e
    exact ⟨ho, hk', h3, rfl⟩

theorem getD_eq_getElem' {l : List σ} {k : ℕ} {d : σ} (hk : k < l.length) :
    l.getD k d = l[k] := by simp [List.getD_eq_getElem?_getD, hk]

/-- Walks from inside an out-leg read a prefix of its remainder. -/
theorem walk_outN {G : Set _} (hG : G ⊆ S.Facts) :
    ∀ {o : ο} {k : ℕ} {w : List σ}, WalkA G (.outN o k) w →
      w <+: (S.outWord o).drop k ∧ ∀ k', k ≤ k' → k' < k + w.length → S.outFact o k' ∈ G
  | _, _, [], _ => ⟨List.nil_prefix, fun _ _ h2 => by simp at h2; omega⟩
  | o, k, a :: w, ⟨v, hv, hw⟩ => by
    obtain ⟨_, hk, _, he⟩ := mem_facts_src_outN (hG hv) rfl
    simp only [outFact, Prod.mk.injEq] at he
    obtain ⟨hsrc, rfl, rfl⟩ := he
    obtain ⟨ih1, ih2⟩ := walk_outN hG hw
    refine ⟨?_, fun k' h1 h2 => ?_⟩
    · rw [List.drop_eq_getElem_cons hk, getD_eq_getElem' hk]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih1⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rw [outFact, ← hsrc]; exact hv
      · exact ih2 k' h1 (by simp at h2; omega)

/-- Walks from a head node read a prefix of an out-leg. -/
theorem walk_head {G : Set _} (hG : G ⊆ S.Facts) {h : η} {w : List σ}
    (hw : WalkA G (.head h) w) (hne : w ≠ []) :
    ∃ o ∈ S.Outs, S.outHead o = h ∧ w <+: S.outWord o ∧
      ∀ k' < w.length, S.outFact o k' ∈ G := by
  obtain _ | ⟨a, w⟩ := w
  · exact absurd rfl hne
  obtain ⟨v, hv, hw⟩ := hw
  obtain ⟨o, ho, hk, hh, he⟩ := mem_facts_src_head (hG hv) rfl
  have he' := he
  simp only [outFact, Prod.mk.injEq] at he
  obtain ⟨_, rfl, rfl⟩ := he
  obtain ⟨ih1, ih2⟩ := walk_outN hG hw
  refine ⟨o, ho, hh, ?_, fun k' hk' => ?_⟩
  · conv_rhs => rw [← List.drop_zero (l := S.outWord o), List.drop_eq_getElem_cons hk]
    rw [getD_eq_getElem' hk]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih1⟩
  · rcases Nat.eq_zero_or_pos k' with rfl | h1
    · rw [← he']; exact hv
    · exact ih2 k' h1 (by simp at hk'; omega)

/-- Walks from a tail node start with an x-edge. -/
theorem walk_tail {G : Set _} (hG : G ⊆ S.Facts) {t : τ} {a : σ} {w : List σ}
    (hw : WalkA G (.tail t) (a :: w)) :
    ∃ X ∈ S.Xs, S.xTail X = t ∧ S.xFact X ∈ G ∧ a = S.xl ∧ WalkA G (.head (S.xHead X)) w := by
  obtain ⟨v, hv, hw⟩ := hw
  obtain ⟨X, hX, ht, he⟩ := mem_facts_src_tail (hG hv) rfl
  have he' := he
  simp only [xFact, Prod.mk.injEq] at he
  obtain ⟨_, rfl, rfl⟩ := he
  exact ⟨X, hX, ht, he' ▸ hv, rfl, hw⟩

/-- Walks from inside an in-leg read its remainder, possibly continuing from its tail. -/
theorem walk_inN {G : Set _} (hG : G ⊆ S.Facts) :
    ∀ {i : ι} {k : ℕ} {w : List σ}, WalkA G (.inN i k) w →
      w <+: (S.inWord i).drop k ∨
      (∃ w', w = (S.inWord i).drop k ++ w' ∧ WalkA G (.tail (S.inTail i)) w' ∧ i ∈ S.Ins ∧
        k < (S.inWord i).length ∧ ∀ k', k ≤ k' → k' < (S.inWord i).length → S.inFact i k' ∈ G)
  | _, _, [], _ => Or.inl List.nil_prefix
  | i, k, a :: w, ⟨v, hv, hw⟩ => by
    obtain ⟨hi, hk, he⟩ := mem_facts_src_inN (hG hv) rfl
    have he' := he
    simp only [inFact, Prod.mk.injEq] at he
    obtain ⟨_, rfl, rfl⟩ := he
    rw [getD_eq_getElem' hk] at hv ⊢
    rw [List.drop_eq_getElem_cons hk]
    unfold inNext at hw
    split at hw
    · rcases walk_inN hG hw with h1 | ⟨w', rfl, h2, _, _, h5⟩
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
      · refine Or.inr ⟨w', rfl, h2, hi, hk, fun k' h1 h2 => ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · rw [← he']; convert hv using 2; simp [List.getElem?_eq_getElem hk]
        · exact h5 k' h1 h2
    · have hdrop : (S.inWord i).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      refine Or.inr ⟨w, by rw [hdrop]; rfl, hw, hi, hk, fun k' h1 h2 => ?_⟩
      have : k' = k := by omega
      subst this
      rw [← he']; convert hv using 2; simp [List.getElem?_eq_getElem hk]

/-! ### Walks along a whole route -/

theorem walk_out_full {G : Set _} {o : ο} (hfacts : ∀ k < (S.outWord o).length, S.outFact o k ∈ G) :
    ∀ n k, n + k = (S.outWord o).length → WalkA G (S.outSrc o k) ((S.outWord o).drop k)
  | 0, k, h => by rw [List.drop_eq_nil_of_le (by omega)]; trivial
  | n + 1, k, h => by
    have hk : k < (S.outWord o).length := by omega
    rw [List.drop_eq_getElem_cons hk]
    refine ⟨.outN o (k + 1), ?_, ?_⟩
    · have := hfacts k hk
      simpa [outFact, List.getElem?_eq_getElem hk] using this
    · have := walk_out_full hfacts n (k + 1) (by omega)
      simpa [outSrc] using this

theorem walk_in_full {G : Set _} {i : ι} {w' : List σ}
    (hfacts : ∀ k < (S.inWord i).length, S.inFact i k ∈ G)
    (hw' : WalkA G (.tail (S.inTail i)) w') :
    ∀ n k, n + k + 1 = (S.inWord i).length →
      WalkA G (.inN i k) ((S.inWord i).drop k ++ w')
  | 0, k, h => by
    have hk : k < (S.inWord i).length := by omega
    rw [List.drop_eq_getElem_cons hk, List.drop_eq_nil_of_le (by omega)]
    refine ⟨.tail (S.inTail i), ?_, hw'⟩
    have := hfacts k hk
    simpa [inFact, inNext, List.getElem?_eq_getElem hk, show ¬ (k + 1 < (S.inWord i).length) by omega]
      using this
  | n + 1, k, h => by
    have hk : k < (S.inWord i).length := by omega
    rw [List.drop_eq_getElem_cons hk, List.cons_append]
    refine ⟨.inN i (k + 1), ?_, walk_in_full hfacts hw' n (k + 1) (by omega)⟩
    have := hfacts k hk
    simpa [inFact, inNext, List.getElem?_eq_getElem hk, show k + 1 < (S.inWord i).length by omega]
      using this

/-- The facts of a whole route form a walk labeled by `inWord i ++ x :: outWord o`. -/
theorem walk_route {G : Set _} {i : ι} {X : χ} {o : ο} (hi : S.inWord i ≠ [])
    (ht : S.inTail i = S.xTail X) (hh : S.xHead X = S.outHead o)
    (hin : ∀ k < (S.inWord i).length, S.inFact i k ∈ G) (hX : S.xFact X ∈ G)
    (hout : ∀ k < (S.outWord o).length, S.outFact o k ∈ G) :
    WalkA G (.inN i 0) (S.inWord i ++ S.xl :: S.outWord o) := by
  have hlen : 0 < (S.inWord i).length := List.length_pos_iff.mpr hi
  have := walk_in_full hin (w' := S.xl :: S.outWord o) ?_ ((S.inWord i).length - 1) 0 (by omega)
  · simpa using this
  refine ⟨.head (S.xHead X), by rw [ht]; exact hX, ?_⟩
  have := walk_out_full hout (S.outWord o).length 0 (by omega)
  simpa [outSrc, hh] using this


/-! ### Routes -/

/-- The facts of the route made of in-leg `i`, x-edge `X` and out-leg `o`. -/
def routeSet (i : ι) (X : χ) (o : ο) : Set (Node ι τ η ο × σ × Node ι τ η ο) :=
  {f | (∃ k < (S.inWord i).length, f = S.inFact i k) ∨ f = S.xFact X ∨
    (∃ k < (S.outWord o).length, f = S.outFact o k)}

/-- Routes with distinct in-legs, x-edges and out-legs are disjoint. -/
theorem route_disjoint {i i' : ι} {X X' : χ} {o o' : ο} (hi : i ≠ i')
    (hX : S.xFact X ≠ S.xFact X') (ho : o ≠ o') {f : Node ι τ η ο × σ × Node ι τ η ο}
    (h1 : f ∈ S.routeSet i X o) (h2 : f ∈ S.routeSet i' X' o') : False := by
  rcases h1 with ⟨k, _, rfl⟩ | rfl | ⟨k, _, rfl⟩ <;>
    rcases h2 with ⟨k', _, h⟩ | h | ⟨k', _, h⟩
  · have := congrArg Prod.fst h; simp at this; exact hi this.1
  · have := congrArg Prod.fst h; simp at this
  · have := congrArg Prod.fst h; exact S.outSrc_ne_inN _ _ _ _ (by simpa using this.symm)
  · have := congrArg Prod.fst h; simp at this
  · exact hX h
  · have := congrArg Prod.fst h; exact S.outSrc_ne_tail _ _ _ (by simpa using this.symm)
  · have := congrArg Prod.fst h; exact S.outSrc_ne_inN _ _ _ _ (by simpa using this)
  · have := congrArg Prod.fst h; exact S.outSrc_ne_tail _ _ _ (by simpa using this)
  · have := congrArg (fun f => f.2.2) h; simp at this; exact ho this.1

/-- A contingency set meets every route whose label is in `L`. -/
theorem hit_route {L : Set (List σ)} {D : Set (Node ι τ η ο × σ × Node ι τ η ο)}
    (hno : ∀ n w, w ∈ L → ¬ WalkA (S.Facts \ D) n w) {i : ι} {X : χ} {o : ο}
    (hi : i ∈ S.Ins) (hX : X ∈ S.Xs) (ho : o ∈ S.Outs) (ht : S.inTail i = S.xTail X)
    (hh : S.xHead X = S.outHead o) (hne : S.inWord i ≠ [])
    (hw : S.inWord i ++ S.xl :: S.outWord o ∈ L) : ∃ f ∈ D, f ∈ S.routeSet i X o := by
  by_contra hcon
  push Not at hcon
  refine hno _ _ hw (S.walk_route hne ht hh (fun k hk => ⟨?_, ?_⟩) ⟨?_, ?_⟩ (fun k hk => ⟨?_, ?_⟩))
  · exact Or.inl ⟨i, hi, k, hk, rfl⟩
  · exact fun h => hcon _ h (Or.inl ⟨k, hk, rfl⟩)
  · exact Or.inr (Or.inl ⟨X, hX, rfl⟩)
  · exact fun h => hcon _ h (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr ⟨o, ho, k, hk, rfl⟩)
  · exact fun h => hcon _ h (Or.inr (Or.inr ⟨k, hk, rfl⟩))

/-! ### Classification of `L`-walks -/

section Classification

variable {L : Set (List σ)} {x : σ} {α β γ δ : List σ}

/-- **Classification of walks.** Every `L`-walk of a sub-database of a layered database, whose
in-legs are labeled `α` or `γ` and out-legs `β` or `δ`, contains the last fact of an in-leg, an
x-edge and the first fact of an out-leg forming a route that is not of type `(α, δ)`. -/
theorem classify (hL : Reduced L) (hS : StableLegs L x α β γ δ) (hx : S.xl = x)
    (hIn : ∀ i ∈ S.Ins, S.inWord i = α ∨ S.inWord i = γ)
    (hOut : ∀ o ∈ S.Outs, S.outWord o = β ∨ S.outWord o = δ)
    {G : Set _} (hG : G ⊆ S.Facts) {n : Node ι τ η ο} {w : List σ} (hw : WalkA G n w)
    (hwL : w ∈ L) :
    ∃ i ∈ S.Ins, ∃ X ∈ S.Xs, ∃ o ∈ S.Outs, S.inTail i = S.xTail X ∧ S.xHead X = S.outHead o ∧
      S.inFact i ((S.inWord i).length - 1) ∈ G ∧ S.xFact X ∈ G ∧ S.outFact o 0 ∈ G ∧
      ¬ (S.inWord i = α ∧ S.outWord o = δ) := by
  have hAlen : 0 < α.length := List.length_pos_iff.mpr hS.hα
  have hGlen : 0 < γ.length := List.length_pos_iff.mpr hS.hγ
  have hBlen : 0 < β.length := List.length_pos_iff.mpr hS.hβ
  have hDlen : 0 < δ.length := List.length_pos_iff.mpr hS.hδ
  -- short words are not in `L`
  have hnot : ∀ v u, u ∈ L → v <:+: u → v.length < u.length → v ∉ L :=
    fun v u hu h hlt => not_mem_of_infix_of_length_lt hL hu h hlt
  have hnil : w ≠ [] := by
    rintro rfl
    exact hnot [] _ hS.hA List.nil_infix (by simp) hwL
  -- prefixes of out-legs are not in `L`
  have hout_not : ∀ o ∈ S.Outs, ∀ v, v <:+: x :: S.outWord o → v ∉ L := by
    intro o ho v hv
    rcases hOut o ho with h | h <;> rw [h] at hv
    · exact hnot v _ hS.hA (hv.trans (List.suffix_append _ _).isInfix)
        (by have := hv.length_le; simp at this ⊢; omega)
    · exact hnot v _ hS.hB (hv.trans (List.suffix_append _ _).isInfix)
        (by have := hv.length_le; simp at this ⊢; omega)
  have hin_not : ∀ i ∈ S.Ins, ∀ v, v <:+: S.inWord i ++ [x] → v ∉ L := by
    intro i hi v hv
    rcases hIn i hi with h | h <;> rw [h] at hv
    · refine hnot v _ hS.hA (hv.trans ?_) (by have := hv.length_le; simp at this ⊢; omega)
      rw [show α ++ x :: β = (α ++ [x]) ++ β by simp]; exact (List.prefix_append _ _).isInfix
    · refine hnot v _ hS.hB (hv.trans ?_) (by have := hv.length_le; simp at this ⊢; omega)
      rw [show γ ++ x :: δ = (γ ++ [x]) ++ δ by simp]; exact (List.prefix_append _ _).isInfix
  -- walks from a tail
  have htail : ∀ t (v : List σ), WalkA G (.tail t) v → v ≠ [] →
      (v = [x] ∧ ∃ X ∈ S.Xs, S.xTail X = t ∧ S.xFact X ∈ G) ∨
      ∃ X ∈ S.Xs, S.xTail X = t ∧ S.xFact X ∈ G ∧ ∃ o ∈ S.Outs, S.xHead X = S.outHead o ∧
        S.outFact o 0 ∈ G ∧ ∃ v', v' ≠ [] ∧ v = x :: v' ∧ v' <+: S.outWord o := by
    intro t v hv hne
    obtain _ | ⟨a, v'⟩ := v
    · exact absurd rfl hne
    obtain ⟨X, hX, ht, hXG, rfl, hv'⟩ := walk_tail hG hv
    by_cases hv'e : v' = []
    · subst hv'e; exact Or.inl ⟨by rw [hx], X, hX, ht, hXG⟩
    obtain ⟨o, ho, hoh, hpre, hfacts⟩ := walk_head hG hv' hv'e
    exact Or.inr ⟨X, hX, ht, hXG, o, ho, hoh.symm, hfacts 0
      (List.length_pos_iff.mpr hv'e), v', hv'e, by rw [hx], hpre⟩
  cases n with
  | outN o k =>
    obtain ⟨hpre, _⟩ := walk_outN hG hw
    obtain _ | ⟨a, w'⟩ := w
    · exact absurd rfl hnil
    obtain ⟨v, hv, _⟩ := hw
    obtain ⟨ho, _, _, _⟩ := mem_facts_src_outN (hG hv) rfl
    exact absurd hwL (hout_not o ho _ (hpre.isInfix.trans
      ((List.drop_suffix _ _).isInfix.trans (List.suffix_cons _ _).isInfix)))
  | head h =>
    obtain ⟨o, ho, _, hpre, _⟩ := walk_head hG hw hnil
    exact absurd hwL (hout_not o ho _ (hpre.isInfix.trans (List.suffix_cons _ _).isInfix))
  | tail t =>
    rcases htail t w hw hnil with ⟨rfl, X, hX, _, _⟩ | ⟨X, hX, _, _, o, ho, _, _, v', _, rfl, hpre⟩
    · exact absurd hwL (hnot [x] _ hS.hA ⟨α, β, by simp⟩ (by simp; omega))
    · exact absurd hwL (hout_not o ho _ (List.prefix_cons_inj _ |>.mpr hpre).isInfix)
  | inN i k =>
    rcases walk_inN hG hw with hpre | ⟨w', rfl, hw', hi, hk, hfacts⟩
    · obtain _ | ⟨a, w'⟩ := w
      · exact absurd rfl hnil
      obtain ⟨v, hv, _⟩ := hw
      obtain ⟨hi, _, _⟩ := mem_facts_src_inN (hG hv) rfl
      exact absurd hwL (hin_not i hi _ (hpre.isInfix.trans
        ((List.drop_suffix _ _).isInfix.trans (List.prefix_append _ _).isInfix)))
    by_cases hw'e : w' = []
    · subst hw'e
      exact absurd hwL (hin_not i hi _ (by
        simpa using (List.drop_suffix k _).isInfix.trans (List.prefix_append _ [x]).isInfix))
    rcases htail _ w' hw' hw'e with ⟨rfl, X, hX, ht, hXG⟩ |
      ⟨X, hX, ht, hXG, o, ho, hoh, ho0, v', hv'e, rfl, hpre⟩
    · exact absurd hwL (hin_not i hi _ ⟨(S.inWord i).take k, [], by
        rw [List.append_nil, ← List.append_assoc, List.take_append_drop]⟩)
    refine ⟨i, hi, X, hX, o, ho, ht.symm, hoh, hfacts _ (by omega) (by omega), hXG, ho0, ?_⟩
    rintro ⟨h1, h2⟩
    apply hS.hS _ _ hwL
    rw [h2] at hpre
    rw [h1]
    obtain ⟨r, hr⟩ := hpre
    refine ⟨α.take k, r, ?_⟩
    rw [← hr]
    simp only [List.append_assoc, List.cons_append]
    rw [← List.append_assoc, List.take_append_drop]

end Classification

end Layered

end Proof
