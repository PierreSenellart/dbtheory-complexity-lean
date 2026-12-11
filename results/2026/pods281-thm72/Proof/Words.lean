import Spec

/-!
# Word structures from sorted keys

A finite structure over `Spec.wordLang` whose positions are identified with the keys `x`
satisfying `(G x).isSome` of a sorted list of keys, ordered as the keys and lettered by `G`,
is the structure of the word `Lk.filterMap G`.
-/

namespace Proof

open FirstOrder Language Structure Spec

section Generic

variable {X : Type}

theorem filterMap_eq_map_filter' (G : X → Option Tok) (l : List X) :
    l.filterMap G = (l.filter fun x => (G x).isSome).map fun x => (G x).getD Tok.b0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases h : G a with _ | t
    · simp [h, ih]
    · simp [h, ih]

theorem wordIso [LinearOrder X] (Lk : List X) (hs : Lk.Pairwise (· < ·)) (hc : ∀ x, x ∈ Lk)
    (G : X → Option Tok) {M : Type} [wordLang.Structure M]
    (φ : M ≃ {x : X // (G x).isSome})
    (hlt : ∀ a b, Lt a b ↔ (φ a).1 < (φ b).1)
    (hsym : ∀ t a, Sym t a ↔ G (φ a).1 = some t) :
    Nonempty (M ≃[wordLang] Fin (wordPres (Lk.filterMap G)).card) := by
  set l := Lk.filter fun x => (G x).isSome with hl
  have hsl : l.SortedLT := by
    rw [List.sortedLT_iff_pairwise]
    exact hs.filter _
  have hmem : ∀ x, x ∈ l ↔ (G x).isSome := fun x => by simp [hl, hc x]
  have hlen : (Lk.filterMap G).length = l.length := by
    rw [filterMap_eq_map_filter', List.length_map]
  let ψ : Fin l.length ≃o {x // x ∈ l} := List.SortedLT.getIso l hsl
  let χ : {x // x ∈ l} ≃ {x : X // (G x).isSome} :=
    Equiv.subtypeEquivRight hmem
  let κ : Fin (wordPres (Lk.filterMap G)).card ≃ Fin l.length := finCongr hlen
  let f : M ≃ Fin (wordPres (Lk.filterMap G)).card :=
    φ.trans (χ.symm.trans (ψ.symm.toEquiv.trans κ.symm))
  have hf : ∀ a, ((ψ (κ (f a))).1 : X) = (φ a).1 := by
    intro a
    simp [f, χ]
  refine ⟨mkWordEquiv f ?_ ?_⟩
  · intro a b
    rw [lt_word, hlt, ← hf a, ← hf b]
    constructor
    · intro h
      have : ψ (κ (f a)) < ψ (κ (f b)) := h
      rw [ψ.lt_iff_lt] at this
      exact this
    · intro h
      have : κ (f a) < κ (f b) := h
      exact (ψ.lt_iff_lt.mpr this)
  · intro t a
    rw [sym_word, hsym]
    have hfa : (f a).1 < (Lk.filterMap G).length := (f a).2
    have e1 : (Lk.filterMap G).get (f a) = (Lk.filterMap G)[(f a).1]'hfa := rfl
    have hget : (Lk.filterMap G)[(f a).1]'hfa = (G (φ a).1).getD Tok.b0 := by
      rw [List.getElem_of_eq (filterMap_eq_map_filter' G Lk), List.getElem_map, ← hf a]
      rfl
    rw [e1, hget]
    have hs : (G (φ a).1).isSome := (φ a).2
    rcases h : G (φ a).1 with _ | t'
    · simp [h] at hs
    · simp
end Generic

/-! ## Lexicographic lists of keys -/

section LexList

variable {α β γ : Type}

/-- All pairs of two lists, in lexicographic order. -/
def lexList (la : List α) (lb : List β) : List (α ×ₗ β) :=
  la.flatMap fun a => lb.map fun b => toLex (a, b)

theorem pairwise_lexList [LinearOrder α] [LinearOrder β] {la : List α} {lb : List β}
    (ha : la.Pairwise (· < ·)) (hb : lb.Pairwise (· < ·)) :
    (lexList la lb).Pairwise (· < ·) := by
  unfold lexList
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hb.imp fun {b b'} h => (Prod.Lex.toLex_lt_toLex (x := (a, b)) (y := (a, b'))).mpr
      (Or.inr ⟨rfl, h⟩)
  · refine ha.imp fun {a a'} h => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨b, -, rfl⟩ := hx
    obtain ⟨b', -, rfl⟩ := hy
    exact (Prod.Lex.toLex_lt_toLex (x := (a, b)) (y := (a', b'))).mpr (Or.inl h)

theorem mem_lexList {la : List α} {lb : List β} (ha : ∀ a, a ∈ la) (hb : ∀ b, b ∈ lb)
    (x : α ×ₗ β) : x ∈ lexList la lb := by
  unfold lexList
  rw [List.mem_flatMap]
  exact ⟨(ofLex x).1, ha _, List.mem_map.mpr ⟨(ofLex x).2, hb _, rfl⟩⟩

theorem filterMap_lexList (la : List α) (lb : List β) (G : α ×ₗ β → Option γ) :
    (lexList la lb).filterMap G = la.flatMap fun a => lb.filterMap fun b => G (toLex (a, b)) := by
  unfold lexList
  rw [List.filterMap_flatMap]
  congr 1
  funext a
  rw [List.filterMap_map]
  rfl

end LexList

end Proof
