import Spec

/-!
# The parser, read off the token list

`parseToks` folds the token list from the right; its result is described by recursive
functions on the token list: the numbers and atoms that directly follow a token, the
examples of the markers, and the query of the leftmost query marker.
-/

namespace Spec

open Problem

/-- The numbers at the head of a token list. -/
def leadNums : List Tok → List ℕ
  | .num n :: ts => n :: leadNums ts
  | _ => []

/-- The atoms at the head of a token list, before the first marker. -/
def leadAtoms : List Tok → List Atom
  | .num _ :: ts => leadAtoms ts
  | .rel r :: ts => ⟨r, leadNums ts⟩ :: leadAtoms ts
  | _ => []

/-- The examples of the markers `mk` of a token list. -/
def exs (mk : Tok) : List Tok → List DataExample
  | [] => []
  | t :: ts => (if t = mk then [⟨(leadAtoms ts).toFinset, leadNums ts⟩] else []) ++ exs mk ts

/-- The query of the leftmost query marker of a token list. -/
def qry : List Tok → Option CQ
  | [] => none
  | .query :: ts => some ⟨leadNums ts, leadAtoms ts⟩
  | _ :: ts => qry ts

theorem foldr_tokStep (ts : List Tok) :
    ts.foldr tokStep ParseState.init =
      ⟨leadNums ts, leadAtoms ts, exs .pos ts, exs .neg ts, (qry ts).getD ⟨[], []⟩⟩ := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons, ih]
    cases t <;> simp [tokStep, leadNums, leadAtoms, exs, qry]

theorem parseToks_eq (ts : List Tok) :
    parseToks ts = ⟨(qry ts).getD ⟨[], []⟩, (exs .pos ts).toFinset, (exs .neg ts).toFinset⟩ := by
  rw [parseToks, foldr_tokStep]

/-- Whether a token is a number. -/
def Tok.isNum : Tok → Bool
  | .num _ => true
  | _ => false

/-- Whether a token is a marker. -/
def Tok.isMark : Tok → Bool
  | .query | .pos | .neg => true
  | _ => false

/-- The value of a number or relation token. -/
def Tok.val : Tok → ℕ
  | .num n => n
  | .rel n => n
  | _ => 0

theorem leadNums_eq (ts : List Tok) : leadNums ts = (ts.takeWhile Tok.isNum).map Tok.val := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [leadNums, Tok.isNum, Tok.val, ih, List.takeWhile_cons]

/-! ### Token lists indexed by a sorted list of positions -/

section Sorted

variable (f : ℕ → Tok)

theorem filter_lt_cons {a : ℕ} {l : List ℕ} (hs : (a :: l).Pairwise (· < ·)) {r : ℕ} (hr : r ∈ l) :
    (a :: l).filter (fun x => decide (r < x)) = l.filter (fun x => decide (r < x)) := by
  have : a < r := List.rel_of_pairwise_cons hs hr
  simp [show ¬ r < a from not_lt.mpr this.le]

theorem filter_self_cons {a : ℕ} {l : List ℕ} (hs : (a :: l).Pairwise (· < ·)) :
    (a :: l).filter (fun x => decide (a < x)) = l := by
  simp only [List.filter_cons, lt_irrefl, decide_false]
  exact List.filter_eq_self.mpr fun x hx => by simpa using List.rel_of_pairwise_cons hs hx

theorem leadNums_map (l : List ℕ) :
    leadNums (l.map f) = (l.takeWhile fun r => (f r).isNum).map fun r => (f r).val := by
  rw [leadNums_eq, List.takeWhile_map, List.map_map]
  rfl

theorem mem_leadAtoms_map (l : List ℕ) (hs : l.Pairwise (· < ·)) (α : Atom) :
    α ∈ leadAtoms (l.map f) ↔ ∃ r ∈ l, f r = .rel α.rel ∧
      (∀ r' ∈ l, r' < r → (f r').isMark = false) ∧
      α.args = leadNums ((l.filter fun x => decide (r < x)).map f) := by
  induction l with
  | nil => simp [leadAtoms]
  | cons a l ih =>
    have ih := ih hs.of_cons
    have hl : ∀ r ∈ l, a < r := fun r hr => List.rel_of_pairwise_cons hs hr
    have key : ∀ r ∈ l, (f r = .rel α.rel ∧ (∀ r' ∈ a :: l, r' < r → (f r').isMark = false) ∧
        α.args = leadNums (((a :: l).filter fun x => decide (r < x)).map f)) ↔
        (f a).isMark = false ∧ (f r = .rel α.rel ∧ (∀ r' ∈ l, r' < r → (f r').isMark = false) ∧
        α.args = leadNums ((l.filter fun x => decide (r < x)).map f)) := by
      intro r hr
      rw [filter_lt_cons hs hr]
      simp only [List.mem_cons, forall_eq_or_imp, hl r hr, true_imp_iff]
      tauto
    have hself : (f a = .rel α.rel ∧ (∀ r' ∈ a :: l, r' < a → (f r').isMark = false) ∧
        α.args = leadNums (((a :: l).filter fun x => decide (a < x)).map f)) ↔
        (f a = .rel α.rel ∧ α.args = leadNums (l.map f)) := by
      rw [filter_self_cons hs]
      simp only [List.mem_cons, forall_eq_or_imp, lt_irrefl, false_imp_iff, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨h1, fun r' hr' h => absurd h (not_lt.mpr (hl r' hr').le), h3⟩
    rw [List.exists_mem_cons_iff, hself]
    simp only [List.map_cons]
    rw [show (∃ r ∈ l, _) ↔ ∃ r ∈ l, (f a).isMark = false ∧ _ from
      exists_congr fun r => ⟨fun ⟨hr, h⟩ => ⟨hr, (key r hr).mp h⟩, fun ⟨hr, h⟩ => ⟨hr, (key r hr).mpr h⟩⟩]
    cases hfa : f a with
    | num n =>
      simp [leadAtoms, Tok.isMark, ih]
    | rel R =>
      simp only [leadAtoms, List.mem_cons, Tok.isMark, true_and, Tok.rel.injEq, ih]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr h
      · rintro (⟨rfl, h⟩ | h)
        · exact Or.inl (by cases α; simp_all)
        · exact Or.inr h
    | query => simp [leadAtoms, Tok.isMark]
    | pos => simp [leadAtoms, Tok.isMark]
    | neg => simp [leadAtoms, Tok.isMark]

/-- The example of a marker at `r`. -/
def exAfter (l : List ℕ) (r : ℕ) : DataExample :=
  ⟨(leadAtoms ((l.filter fun x => decide (r < x)).map f)).toFinset,
    leadNums ((l.filter fun x => decide (r < x)).map f)⟩

theorem mem_exs_map (mk : Tok) (l : List ℕ) (hs : l.Pairwise (· < ·)) (e : DataExample) :
    e ∈ exs mk (l.map f) ↔ ∃ r ∈ l, f r = mk ∧ e = exAfter f l r := by
  induction l with
  | nil => simp [exs]
  | cons a l ih =>
    have ih := ih hs.of_cons
    have key : ∀ r ∈ l, exAfter f (a :: l) r = exAfter f l r := by
      intro r hr
      simp only [exAfter, filter_lt_cons hs hr]
    simp only [List.map_cons, exs, List.mem_append, ih, List.exists_mem_cons_iff]
    rw [show (∃ r ∈ l, f r = mk ∧ e = exAfter f (a :: l) r) ↔ ∃ r ∈ l, f r = mk ∧ e = exAfter f l r
      from exists_congr fun r => ⟨fun ⟨hr, h⟩ => ⟨hr, key r hr ▸ h⟩,
        fun ⟨hr, h⟩ => ⟨hr, (key r hr).symm ▸ h⟩⟩]
    have hself : exAfter f (a :: l) a = ⟨(leadAtoms (l.map f)).toFinset, leadNums (l.map f)⟩ := by
      simp only [exAfter, filter_self_cons hs]
    rw [hself]
    split_ifs with h
    · simp [h]
    · simp [h]

/-- The query of a query marker at `r`. -/
def qAfter (l : List ℕ) (r : ℕ) : CQ :=
  ⟨leadNums ((l.filter fun x => decide (r < x)).map f),
    leadAtoms ((l.filter fun x => decide (r < x)).map f)⟩

theorem qry_map (l : List ℕ) (hs : l.Pairwise (· < ·)) :
    qry (l.map f) = (l.find? fun r => f r = .query).map (qAfter f l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih hs.of_cons
    have key : ∀ r ∈ l, qAfter f (a :: l) r = qAfter f l r := by
      intro r hr
      simp only [qAfter, filter_lt_cons hs hr]
    by_cases ha : f a = .query
    · simp only [List.map_cons, ha, qry, List.find?_cons, decide_true]
      simp only [Option.map_some, qAfter, filter_self_cons hs]
    · have hq : qry (f a :: l.map f) = qry (l.map f) := by
        cases hfa : f a <;> simp_all [qry]
      rw [List.map_cons, hq, ih, List.find?_cons, decide_eq_false ha]
      simp only
      cases hf : l.find? (fun r => decide (f r = .query)) with
      | none => rfl
      | some r =>
        simp only [Option.map_some, key r (List.mem_of_find?_eq_some hf)]

/-- The entries of the numbers at the head of the tokens of a sorted list. -/
theorem getElem?_takeWhile_map (l : List ℕ) (hs : l.Pairwise (· < ·)) (P : ℕ → Bool)
    (g : ℕ → ℕ) (j v : ℕ) :
    ((l.takeWhile P).map g)[j]? = some v ↔
      ∃ u ∈ l, (∀ r ∈ l, r ≤ u → P r = true) ∧ (l.filter fun x => decide (x < u)).length = j ∧
        g u = v := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    have ih := ih hs.of_cons
    have hl : ∀ r ∈ l, a < r := fun r hr => List.rel_of_pairwise_cons hs hr
    have hfa : (l.filter fun x => decide (x < a)) = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simpa using (hl x hx).le
    by_cases hPa : P a = true
    · rw [List.takeWhile_cons_of_pos hPa, List.map_cons]
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero, Option.some.injEq]
        constructor
        · rintro rfl
          refine ⟨a, List.mem_cons_self, ?_, ?_, rfl⟩
          · intro r hr hra
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hPa
            · exact absurd hra (not_le.mpr (hl r hr))
          · simp [List.filter_cons, hfa]
        · rintro ⟨u, hu, h1, h2, h3⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact h3
          · simp [List.filter_cons, hl u hu] at h2
      | succ j =>
        rw [List.getElem?_cons_succ, ih]
        constructor
        · rintro ⟨u, hu, h1, h2, h3⟩
          refine ⟨u, List.mem_cons_of_mem _ hu, ?_, ?_, h3⟩
          · intro r hr hru
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hPa
            · exact h1 r hr hru
          · simp [List.filter_cons, hl u hu, h2]
        · rintro ⟨u, hu, h1, h2, h3⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · simp [List.filter_cons, hfa] at h2
          · exact ⟨u, hu, fun r hr hru => h1 r (List.mem_cons_of_mem _ hr) hru,
              by simpa [List.filter_cons, hl u hu] using h2, h3⟩
    · rw [List.takeWhile_cons_of_neg hPa]
      simp only [List.map_nil, List.getElem?_nil, reduceCtorEq, false_iff, not_exists, not_and]
      intro u hu h1
      refine absurd (h1 a List.mem_cons_self ?_) hPa
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_rfl
      · exact (hl u hu).le

end Sorted

end Spec
