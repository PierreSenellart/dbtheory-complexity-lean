import Proof.Section9

/-!
# Evaluation and scoping of the generated atoms
-/

open Problem Cslib.Logic.FO

namespace Red

variable {D : Str}

theorem map_tup' (τ : ℕ → D.Dom) (n : ℕ) :
    (tup n).map (Term.eval D τ) = (List.range n).map τ := by
  simp [tup, Function.comp_def, Term.eval]

theorem holds_atT (τ : ℕ → D.Dom) (N c : ℕ) :
    (atT N c).Holds D τ ↔ D.rel (nT c) ((List.range (N + 1)).map τ) := by
  simp [Atom.Holds, atT, map_tup']

theorem holds_atTSub (τ : ℕ → D.Dom) (N c i : ℕ) :
    (atTSub N c i).Holds D τ ↔
      D.rel (nT c) ((List.range (N + 1)).map (Function.update τ (i + 1) (τ (N + 1)))) := by
  simp only [Atom.Holds, atTSub, tupSub, List.map_map]
  apply Iff.of_eq
  congr 1
  apply List.map_congr_left
  intro k _
  by_cases h : k = i + 1
  · subst h; simp [Term.eval]
  · simp [h, Term.eval]

theorem holds_atS (τ : ℕ → D.Dom) (N c : ℕ) :
    (atS N c).Holds D τ ↔ D.rel (nS c) ((List.range (N + 1)).map τ ++ [τ (N + 1)]) := by
  simp [Atom.Holds, atS, map_tup', Term.eval]

theorem holds_atE (τ : ℕ → D.Dom) (i j : ℕ) :
    (atE i j).Holds D τ ↔ D.rel nE [τ 0, τ (i + 1), τ (j + 1)] := by
  simp [Atom.Holds, atE, Term.eval]

theorem holds_atErefl (τ : ℕ → D.Dom) :
    atErefl.Holds D τ ↔ D.rel nE [τ 0, τ 1, τ 1] := by
  simp [Atom.Holds, atErefl, Term.eval]

theorem holds_atP (τ : ℕ → D.Dom) (r : ℕ) (args : List ℕ) :
    (atP r args).Holds D τ ↔ D.rel (nP r args.length) (τ 0 :: args.map fun a => τ (a + 1)) := by
  simp [Atom.Holds, atP, Term.eval, Function.comp_def]

theorem range_map_congr {α : Type*} {τ τ' : ℕ → α} {n : ℕ} (h : ∀ k < n, τ k = τ' k) :
    (List.range n).map τ = (List.range n).map τ' :=
  List.map_congr_left fun k hk => h k (List.mem_range.1 hk)

/-! ### Scoping -/

/-- Scoping of a piece: all its CQs are scoped. -/
def PScoped : Piece → Prop
  | .p0 P K => Scoped P K
  | .p1 P X K => Scoped (P ++ [X]) K
  | .p2 P X Y K => Scoped (P ++ [X, Y]) K
  | .deg _ _ => True

theorem scoped_cons {a : Atom} {q : CQ} {K : ℕ} :
    Scoped (a :: q) K ↔ (∀ t ∈ a.args, ∃ i < K, t = Term.var i) ∧ Scoped q K := by
  simp [Scoped]

theorem scoped_nil (K : ℕ) : Scoped [] K := by simp [Scoped]

theorem scoped_append {q q' : CQ} {K : ℕ} : Scoped (q ++ q') K ↔ Scoped q K ∧ Scoped q' K := by
  simp only [Scoped, List.mem_append]
  constructor
  · intro h; exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
  · rintro ⟨h1, h2⟩ a (ha | ha)
    · exact h1 a ha
    · exact h2 a ha

theorem tup_scoped {n K : ℕ} (h : n ≤ K) : ∀ t ∈ tup n, ∃ i < K, t = Term.var i := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
  exact ⟨i, by have := List.mem_range.1 hi; omega, rfl⟩

theorem atT_scoped {N c K : ℕ} (h : N + 1 ≤ K) : ∀ t ∈ (atT N c).args, ∃ i < K, t = Term.var i :=
  tup_scoped h

theorem atTSub_scoped (N c i : ℕ) : ∀ t ∈ (atTSub N c i).args, ∃ i < N + 2, t = Term.var i := by
  intro t ht
  simp only [atTSub, tupSub, List.mem_map, List.mem_range] at ht
  obtain ⟨k, hk, rfl⟩ := ht
  split_ifs
  · exact ⟨N + 1, by omega, rfl⟩
  · exact ⟨k, by omega, rfl⟩

theorem atS_scoped (N c : ℕ) : ∀ t ∈ (atS N c).args, ∃ i < N + 2, t = Term.var i := by
  intro t ht
  simp only [atS, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact tup_scoped (by omega) t ht
  · exact ⟨N + 1, by omega, rfl⟩

theorem atE_scoped {N i j : ℕ} (hi : i < N) (hj : j < N) :
    ∀ t ∈ (atE i j).args, ∃ k < N + 1, t = Term.var k := by
  intro t ht
  simp only [atE, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨i + 1, by omega, rfl⟩
  · exact ⟨j + 1, by omega, rfl⟩

theorem atP_scoped {N r : ℕ} {args : List ℕ} (h : ∀ a ∈ args, a < N) :
    ∀ t ∈ (atP r args).args, ∃ k < N + 1, t = Term.var k := by
  intro t ht
  simp only [atP, List.mem_cons, List.mem_map] at ht
  rcases ht with rfl | ⟨a, ha, rfl⟩
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨a + 1, by have := h a ha; omega, rfl⟩

theorem own_scoped {N : ℕ} (θ : RawFormula) (hθ : θ.varBound ≤ N) :
    ∀ p ∈ own N θ, PScoped p := by
  cases θ with
  | falsum =>
    simp only [own, List.mem_singleton, forall_eq, PScoped]
    exact scoped_cons.2 ⟨atT_scoped le_rfl, scoped_nil _⟩
  | equal i j =>
    simp only [RawFormula.varBound] at hθ
    have hE := atE_scoped (N := N) (i := i) (j := j) (by omega) (by omega)
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped, List.cons_append, List.nil_append]
    exact ⟨scoped_cons.2 ⟨atT_scoped le_rfl, scoped_cons.2 ⟨hE, scoped_nil _⟩⟩,
      scoped_cons.2 ⟨hE, scoped_cons.2 ⟨atT_scoped le_rfl, scoped_nil _⟩⟩⟩
  | rel r args =>
    simp only [RawFormula.varBound] at hθ
    have hP := atP_scoped (N := N) (r := r) (args := args)
      fun a ha => lt_of_lt_of_le (RawFormula.lt_varBound_of_mem ha) hθ
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped, List.cons_append, List.nil_append]
    exact ⟨scoped_cons.2 ⟨atT_scoped le_rfl, scoped_cons.2 ⟨hP, scoped_nil _⟩⟩,
      scoped_cons.2 ⟨hP, scoped_cons.2 ⟨atT_scoped le_rfl, scoped_nil _⟩⟩⟩
  | imp φ χ =>
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped, List.cons_append, List.nil_append]
    have h := fun c => atT_scoped (N := N) (c := c) (K := N + 1) le_rfl
    refine ⟨scoped_cons.2 ⟨h _, scoped_cons.2 ⟨h _, scoped_cons.2 ⟨h _, scoped_nil _⟩⟩⟩,
      scoped_cons.2 ⟨h _, scoped_cons.2 ⟨h _, scoped_nil _⟩⟩,
      scoped_cons.2 ⟨h _, scoped_cons.2 ⟨h _, scoped_nil _⟩⟩⟩
  | all i φ =>
    simp only [own, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      PScoped, List.cons_append, List.nil_append, and_true]
    refine ⟨?_, ?_⟩
    · exact scoped_cons.2 ⟨atT_scoped (by omega), scoped_cons.2 ⟨atTSub_scoped _ _ _,
        scoped_nil _⟩⟩
    · exact scoped_cons.2 ⟨atS_scoped _ _, scoped_cons.2 ⟨atTSub_scoped _ _ _,
        scoped_cons.2 ⟨atT_scoped (by omega), scoped_nil _⟩⟩⟩

theorem own_sub_pieces (N : ℕ) (θ : RawFormula) : ∀ p ∈ own N θ, p ∈ pieces N θ := by
  intro p hp
  cases θ <;> simp only [pieces, List.mem_append] <;> first | exact hp | exact Or.inl hp

theorem pieces_scoped {N : ℕ} (θ : RawFormula) (hθ : θ.varBound ≤ N) :
    ∀ p ∈ pieces N θ, PScoped p := by
  induction θ with
  | falsum => exact own_scoped _ hθ
  | equal i j => exact own_scoped _ hθ
  | rel r args => exact own_scoped _ hθ
  | imp φ χ ih1 ih2 =>
    simp only [RawFormula.varBound] at hθ
    intro p hp
    simp only [pieces, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact own_scoped _ (by simp [RawFormula.varBound]; omega) p hp
    · exact ih1 (by omega) p hp
    · exact ih2 (by omega) p hp
  | all i φ ih =>
    simp only [RawFormula.varBound] at hθ
    intro p hp
    simp only [pieces, List.mem_append] at hp
    rcases hp with hp | hp
    · exact own_scoped _ (by simp [RawFormula.varBound]; omega) p hp
    · exact ih (by omega) p hp

theorem allPieces_scoped (ψ : RawFormula) : ∀ p ∈ allPieces ψ, PScoped p := by
  intro p hp
  simp only [allPieces, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | hp
  · exact scoped_cons.2 ⟨atT_scoped le_rfl, scoped_nil _⟩
  · refine scoped_cons.2 ⟨?_, scoped_nil _⟩
    intro t ht
    simp only [atErefl, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
  · trivial
  · exact pieces_scoped _ le_rfl p hp

theorem degAt_scoped (s n : ℕ) : Scoped [degAt s n, degAt' s n] (n + 2) := by
  refine scoped_cons.2 ⟨?_, scoped_cons.2 ⟨?_, scoped_nil _⟩⟩
  · intro t ht
    simp only [degAt, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact tup_scoped (by omega) t ht
    · exact ⟨n, by omega, rfl⟩
  · intro t ht
    simp only [degAt', List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact tup_scoped (by omega) t ht
    · exact ⟨n + 1, by omega, rfl⟩

theorem piece_cq_scoped {p : Piece} (hp : PScoped p) :
    ∀ q ∈ p.pos ++ p.neg, Scoped q.1 q.2 := by
  intro q hq
  cases p with
  | p0 P K =>
    simp [Piece.pos, Piece.neg] at hq
    subst hq; exact hp
  | p1 P X K =>
    simp only [Piece.pos, Piece.neg, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    simp only [PScoped] at hp
    rcases hq with rfl | rfl
    · exact (scoped_append.1 hp).1
    · exact hp
  | p2 P X Y K =>
    simp only [Piece.pos, Piece.neg, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    simp only [PScoped] at hp
    have h1 := (scoped_append.1 hp).1
    have h2 := (scoped_append.1 hp).2
    rcases hq with rfl | rfl | rfl | rfl
    · exact h1
    · exact hp
    · exact scoped_append.2 ⟨h1, scoped_cons.2 ⟨(scoped_cons.1 h2).1, scoped_nil _⟩⟩
    · exact scoped_append.2 ⟨h1, (scoped_cons.1 h2).2⟩
  | deg s n =>
    simp only [Piece.pos, Piece.neg, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    have hd := degAt_scoped s n
    have hd1 : Scoped [degAt s n] (n + 1) := by
      refine scoped_cons.2 ⟨?_, scoped_nil _⟩
      intro t ht
      simp only [degAt, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact tup_scoped (by omega) t ht
      · exact ⟨n, by omega, rfl⟩
    rcases hq with rfl | rfl | rfl | rfl
    · exact hd
    · exact scoped_nil _
    · exact hd1
    · exact hd1

theorem src_scoped (ψ : RawFormula) : ∀ q ∈ srcSmall ψ ++ srcBig ψ, Scoped q.1 q.2 := by
  intro q hq
  have hA : ∀ q ∈ srcA ψ, Scoped q.1 q.2 := by
    intro q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact piece_cq_scoped (allPieces_scoped ψ p hp) q (List.mem_append.2 (Or.inl hq))
  have hB : ∀ q ∈ srcB ψ, Scoped q.1 q.2 := by
    intro q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact piece_cq_scoped (allPieces_scoped ψ p hp) q (List.mem_append.2 (Or.inr hq))
  simp only [srcSmall, srcBig, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ((hq | hq) | rfl | rfl) | hq | hq
  · exact hB q hq
  · exact hB q hq
  · exact scoped_nil _
  · exact scoped_nil _
  · exact hA q hq
  · exact hA q hq

end Red
