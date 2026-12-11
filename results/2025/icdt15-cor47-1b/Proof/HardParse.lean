import Proof.HardWord
import Proof.Core
import Proof.Block

/-!
# The reduction from non-3-colorability: parsing the output word
-/

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

/-! ### Stops are ignored -/

theorem foldl_filter_stop (w : List Letter) (s : St) :
    w.foldl step s = (w.filter fun c => c ≠ .stop).foldl step s := by
  induction w generalizing s with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : c = .stop
    · subst hc
      simp only [List.foldl_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg]
      exact ih s
    · rw [List.filter_cons_of_pos (by simpa using hc)]
      simp only [List.foldl_cons]
      exact ih _

theorem parse_filter_stop (w : List Letter) : parse w = parse (w.filter fun c => c ≠ .stop) := by
  unfold parse
  rw [foldl_filter_stop w St.init]

/-! ### Facts -/

/-- A fact with two entries, as a word. -/
def factW' (sb e1 e2 : List Bool) : List Letter :=
  sb.map digS ++ e1.map digE ++ [Letter.sep] ++ e2.map digE ++ [Letter.sep, Letter.close]

theorem foldl_factW' (s : St) (hp : s.phase = .body ∨ s.phase = .db) (hd : s.digs = [])
    (hs : s.sym = []) (ht : s.tup = []) (sb e1 e2 : List Bool) :
    (factW' sb e1 e2).foldl step s =
      { s with facts := s.facts ++ [(ofBits sb, [ofBits e1, ofBits e2])] } := by
  obtain ⟨ph, dg, sy, tu, fa, he, bo, po, ne⟩ := s
  simp only at hp hd hs ht
  subst hd hs ht
  simp only [factW', List.foldl_append, foldl_digS, foldl_digE, List.foldl_cons, List.foldl_nil]
  rcases hp with rfl | rfl <;> simp [step]

theorem factW_eq (e1 e2 : List Bool) : factW e1 e2 = factW' [false] e1 e2 := rfl

/-- Folding facts. -/
theorem foldl_flatMap_facts {α : Type} (l : List α) (g : α → List Letter)
    (h : α → List Problem.Fact)
    (hg : ∀ a (s : St), (s.phase = .body ∨ s.phase = .db) → s.digs = [] → s.sym = [] →
      s.tup = [] → (g a).foldl step s = { s with facts := s.facts ++ h a })
    (s : St) (hp : s.phase = .body ∨ s.phase = .db) (hd : s.digs = []) (hs : s.sym = [])
    (ht : s.tup = []) :
    (l.flatMap g).foldl step s = { s with facts := s.facts ++ l.flatMap h } := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.foldl_append, hg a s hp hd hs ht]
    rw [ih { s with facts := s.facts ++ h a } hp hd hs ht]
    simp

/-! ### The parsed input -/

variable {V : Type} [LinearOrder V] [Language.graph.Structure V] [Fintype V] [Nonempty V]

/-- The digits of a vertex. -/
def vDigits (x : V) : List Bool := (sortV V).map fun w => decide (w = x)

/-- The value of a vertex. -/
def vVal (x : V) : ℕ := ofBits (vDigits x)

/-- The atoms of the query. -/
def bodyFacts (V : Type) [LinearOrder V] [Language.graph.Structure V] [Fintype V] :
    List Problem.Fact :=
  (sortV V).flatMap fun x => (sortV V).flatMap fun y =>
    if Edge x y then [(0, [vVal x, vVal y])] else []

/-- The facts of `K₃`. -/
def k3Facts : List Problem.Fact :=
  k3Pairs.flatMap fun p => [(0, [ofBits (colDigits p.1), ofBits (colDigits p.2)])]

/-- The input produced from the graph. -/
def xG (V : Type) [LinearOrder V] [Language.graph.Structure V] [Fintype V] : Problem.Instance :=
  ⟨⟨[], bodyFacts V⟩, ∅, {(k3Facts.toFinset, [])}⟩

/-- The body part of the filtered word. -/
def bodyW (V : Type) [LinearOrder V] [Language.graph.Structure V] [Fintype V] : List Letter :=
  (sortV V).flatMap fun x => (sortV V).flatMap fun y =>
    if Edge x y then factW' ((sortV V).map fun _ => false) (vDigits x) (vDigits y) else []

theorem ofBits_false (l : List Bool) (h : ∀ b ∈ l, b = false) : ofBits l = 0 := by
  rw [ofBits_eq_zero_iff]
  intro t
  rcases Nat.lt_or_ge t l.length with ht | ht
  · rw [List.getD_eq_getElem _ _ ht]; exact h _ (List.getElem_mem ht)
  · rw [List.getD_eq_default _ _ ht]

theorem parse_filtered :
    parse ([Letter.close] ++ bodyW V ++ tailW) = xG V := by
  have hrow : ∀ (x : V) (s : St), (s.phase = .body ∨ s.phase = .db) → s.digs = [] →
      s.sym = [] → s.tup = [] →
      ((sortV V).flatMap fun y =>
        if Edge x y then factW' ((sortV V).map fun _ => false) (vDigits x) (vDigits y)
        else []).foldl step s =
      { s with facts := s.facts ++ (sortV V).flatMap fun y =>
          if Edge x y then [(0, [vVal x, vVal y])] else [] } := by
    intro x s hp hd hs ht
    apply foldl_flatMap_facts _ _ _ _ s hp hd hs ht
    intro y s hp hd hs ht
    split_ifs with he
    · rw [foldl_factW' s hp hd hs ht, ofBits_false _ (by simp)]
      rfl
    · simp
  have htail : ∀ (s : St), (s.phase = .body ∨ s.phase = .db) → s.digs = [] →
      s.sym = [] → s.tup = [] →
      (k3Pairs.flatMap fun p => factW (colDigits p.1) (colDigits p.2)).foldl step s =
        { s with facts := s.facts ++ k3Facts } := by
    intro s hp hd hs ht
    apply foldl_flatMap_facts _ _ _ _ s hp hd hs ht
    intro p s hp hd hs ht
    rw [factW_eq, foldl_factW' s hp hd hs ht]
    rfl
  unfold parse
  rw [List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, St.init, step]
  rw [bodyW, foldl_flatMap_facts _ _ _ hrow _ (Or.inl rfl) rfl rfl rfl]
  simp only [tailW, List.foldl_append, List.foldl_cons, List.foldl_nil, step]
  rw [htail _ (Or.inr rfl) rfl rfl rfl]
  simp [xG, bodyFacts, step]

end Proof

end
