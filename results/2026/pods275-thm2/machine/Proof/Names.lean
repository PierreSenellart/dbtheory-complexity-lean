import Proof.Section9

/-!
# Relation names and arities of the generated atoms; well-formedness
-/

open Problem Cslib.Logic.FO

namespace Red

/-- The arity of each relation name, given the number `N` of formula variables. -/
def ar (N n : ℕ) : ℕ :=
  if n = nR ∨ n = nV then 2
  else if n = nE then 3
  else if n % 4 = 3 then (Nat.unpair (n / 4)).2 + 1
  else if n % 4 = 0 then N + 1
  else if n % 4 = 1 then N + 2
  else 0

theorem ar_R (N : ℕ) : ar N nR = 2 := by simp [ar]
theorem ar_V (N : ℕ) : ar N nV = 2 := by simp [ar]
theorem ar_E (N : ℕ) : ar N nE = 3 := by simp [ar, nE, nR, nV]
theorem ar_P (N r k : ℕ) : ar N (nP r k) = k + 1 := by
  have h1 : ¬ (nP r k = nR ∨ nP r k = nV) := by unfold nP nR nV; omega
  have h2 : nP r k ≠ nE := by unfold nP nE; omega
  have h3 : nP r k % 4 = 3 := by unfold nP; omega
  have h4 : nP r k / 4 = Nat.pair r k := by unfold nP; omega
  simp [ar, h1, h2, h3, h4]
theorem ar_T (N c : ℕ) : ar N (nT c) = N + 1 := by
  have h1 : ¬ (nT c = nR ∨ nT c = nV) := by unfold nT nR nV; omega
  have h2 : nT c ≠ nE := by unfold nT nE; omega
  have h3 : nT c % 4 = 0 := by unfold nT; omega
  simp [ar, h1, h2, h3]
theorem ar_S (N c : ℕ) : ar N (nS c) = N + 2 := by
  have h1 : ¬ (nS c = nR ∨ nS c = nV) := by unfold nS nR nV; omega
  have h2 : nS c ≠ nE := by unfold nS nE; omega
  have h3 : nS c % 4 = 1 := by unfold nS; omega
  simp [ar, h1, h2, h3]

/-- A `Σ`-atom with the right arity. -/
def SigOK (N : ℕ) (a : Atom) : Prop := a.rel ≠ nR ∧ a.rel ≠ nV ∧ a.args.length = ar N a.rel

def PNamed (N : ℕ) : Piece → Prop
  | .p0 P _ => ∀ a ∈ P, SigOK N a
  | .p1 P X _ => ∀ a ∈ P ++ [X], SigOK N a
  | .p2 P X Y _ => ∀ a ∈ P ++ [X, Y], SigOK N a
  | .deg s n => s ≠ nR ∧ s ≠ nV ∧ n + 1 = ar N s

theorem len_tup (n : ℕ) : (tup n).length = n := by simp [tup]

theorem sig_atT (N c : ℕ) : SigOK N (atT N c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [atT, nT, nR]
  · simp [atT, nT, nV]
  · simp [atT, ar_T, len_tup]

theorem sig_atTSub (N c i : ℕ) : SigOK N (atTSub N c i) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [atTSub, nT, nR]
  · simp [atTSub, nT, nV]
  · simp [atTSub, ar_T, tupSub]

theorem sig_atS (N c : ℕ) : SigOK N (atS N c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [atS, nS, nR]
  · simp [atS, nS, nV]
  · simp [atS, ar_S, len_tup]

theorem sig_atE (N i j : ℕ) : SigOK N (atE i j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [atE, nE, nR]
  · simp [atE, nE, nV]
  · simp [atE, ar_E]

theorem sig_atErefl (N : ℕ) : SigOK N atErefl := by
  refine ⟨?_, ?_, ?_⟩
  · simp [atErefl, nE, nR]
  · simp [atErefl, nE, nV]
  · simp [atErefl, ar_E]

theorem sig_atP (N r : ℕ) (args : List ℕ) : SigOK N (atP r args) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [atP, nP, nR]
  · simp [atP, nP, nV]
  · simp [atP, ar_P]

theorem nS_ne_R (c : ℕ) : nS c ≠ nR := by unfold nS nR; omega
theorem nS_ne_V (c : ℕ) : nS c ≠ nV := by unfold nS nV; omega

theorem own_named (N : ℕ) (θ : RawFormula) : ∀ p ∈ own N θ, PNamed N p := by
  intro p hp
  cases θ <;> simp only [own, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;>
    simp [PNamed, sig_atT, sig_atTSub, sig_atS, sig_atE, sig_atP, or_imp, forall_and,
      nS_ne_R, nS_ne_V, ar_S]

theorem pieces_named (N : ℕ) (θ : RawFormula) : ∀ p ∈ pieces N θ, PNamed N p := by
  induction θ with
  | falsum => exact own_named N _
  | equal i j => exact own_named N _
  | rel r args => exact own_named N _
  | imp φ χ ih1 ih2 =>
    intro p hp
    simp only [pieces, List.mem_append] at hp
    rcases hp with hp | hp | hp
    · exact own_named N _ p hp
    · exact ih1 p hp
    · exact ih2 p hp
  | all i φ ih =>
    intro p hp
    simp only [pieces, List.mem_append] at hp
    rcases hp with hp | hp
    · exact own_named N _ p hp
    · exact ih p hp

theorem allPieces_named (ψ : RawFormula) : ∀ p ∈ allPieces ψ, PNamed (NN ψ) p := by
  intro p hp
  simp only [allPieces, List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | hp
  · simp [PNamed, sig_atT]
  · simp [PNamed, sig_atErefl]
  · refine ⟨by simp [nE, nR], by simp [nE, nV], by rw [ar_E]⟩
  · exact pieces_named _ _ p hp

theorem piece_cq_named {N : ℕ} {p : Piece} (hp : PNamed N p) :
    ∀ q ∈ p.pos ++ p.neg, ∀ a ∈ q.1, SigOK N a := by
  intro q hq a ha
  cases p with
  | p0 P K =>
    simp [Piece.pos, Piece.neg] at hq
    subst hq; exact hp a ha
  | p1 P X K =>
    simp only [Piece.pos, Piece.neg, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hp a (List.mem_append.2 (Or.inl ha))
    · exact hp a ha
  | p2 P X Y K =>
    simp only [Piece.pos, Piece.neg, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    simp only [PNamed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      first
      | exact hp a (Or.inl ha)
      | (rcases ha with ha | ha | ha
         · exact hp a (Or.inl ha)
         · exact hp a (Or.inr (Or.inl ha))
         · exact hp a (Or.inr (Or.inr ha)))
      | (rcases ha with ha | ha
         · exact hp a (Or.inl ha)
         · exact hp a (Or.inr (Or.inl ha)))
      | (rcases ha with ha | ha
         · exact hp a (Or.inl ha)
         · exact hp a (Or.inr (Or.inr ha)))
  | deg s n =>
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [Piece.pos, Piece.neg, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      (try rcases ha with rfl | rfl) <;> (try subst ha) <;>
      first
      | exact ⟨h1, h2, by simp [degAt, len_tup]; omega⟩
      | exact ⟨h1, h2, by simp [degAt', len_tup]; omega⟩

theorem src_named (ψ : RawFormula) :
    ∀ q ∈ srcSmall ψ ++ srcBig ψ, ∀ a ∈ q.1, SigOK (NN ψ) a := by
  intro q hq
  have hA : ∀ q ∈ srcA ψ, ∀ a ∈ q.1, SigOK (NN ψ) a := by
    intro q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact piece_cq_named (allPieces_named ψ p hp) q (List.mem_append.2 (Or.inl hq))
  have hB : ∀ q ∈ srcB ψ, ∀ a ∈ q.1, SigOK (NN ψ) a := by
    intro q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact piece_cq_named (allPieces_named ψ p hp) q (List.mem_append.2 (Or.inr hq))
  simp only [srcSmall, srcBig, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with ((hq | hq) | rfl | rfl) | hq | hq
  · exact hB q hq
  · exact hB q hq
  · simp
  · simp
  · exact hA q hq
  · exact hA q hq

/-! ### Well-formedness -/

theorem arity_ok (ψ : RawFormula) : ∀ a ∈ (T ψ).atoms, a.args.length = ar (NN ψ) a.rel := by
  have hsrc := src_named ψ
  have hgood : ∀ a ∈ goodOf ψ, a.args.length = ar (NN ψ) a.rel := by
    intro a ha
    simp only [goodOf, good, List.mem_cons, List.mem_map, List.mem_flatMap] at ha
    rcases ha with rfl | rfl | ⟨b, ⟨q, hq, hb⟩, rfl⟩
    · simp [ar_V]
    · simp [ar_R]
    · simp [venusAtom, (hsrc q hq b hb).2.2]
  have hplanet : ∀ t, ∀ a ∈ planet t, a.args.length = ar (NN ψ) a.rel := by
    intro t a ha
    simp only [planet, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp [ar_R]
  intro a ha
  simp only [Instance.atoms, T, List.mem_append, List.mem_flatten] at ha
  rcases ha with ⟨q, hq, ha⟩ | ha
  · simp only [small, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simp only [relat, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with ((ha | ha) | (ha | ha) | ⟨j, -, rfl⟩)
    · exact hgood a ha
    · exact hplanet _ a ha
    · exact (hsrc p (List.mem_append.2 (Or.inl hp)) a ha).2.2
    · exact hplanet _ a ha
    · simp [ar_V]
  · simp only [big] at ha
    rcases mem_cqize_cases ha with ⟨x, -, y, -, -, rfl⟩ | ⟨j, hj, h⟩
    · simp [ar_R]
    · rcases h with ⟨b, hb, rfl⟩ | rfl | rfl | ⟨s, -, rfl⟩
      · have := (hsrc _ (List.mem_append.2 (Or.inr (List.getElem_mem hj))) b hb).2.2
        simp [renameAtom, this]
      · simp [ar_R]
      · simp [ar_R]
      · simp [ar_V]

theorem wellFormed (ψ : RawFormula) : (T ψ).WellFormed := by
  intro a ha b hb e
  rw [arity_ok ψ a ha, arity_ok ψ b hb, e]

end Red
