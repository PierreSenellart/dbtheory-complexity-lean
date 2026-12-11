import Proof.Hard.Basic

/-!
# The hardness reduction: decoding the database and inverting rule applications
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

variable (x : List (ℕ × ℕ) × CNF ℕ)

/-- Proof trees for the instance `red x`. -/
abbrev Valid (T : PTree) : Prop := IsProofTree query (red x).db T

theorem mem_db {f : Fact} : f ∈ (red x).db ↔ f ∈ (pairs x).map Prod.fst := by
  simp [red]

theorem decode {f : Fact} (h : f ∈ (red x).db) :
    (∃ k ≤ 2 * x.1.length, k % 2 = 0 ∧ f = fEx (qc k)) ∨
    (∃ k ≤ 2 * x.1.length, k % 2 = 1 ∧ f = fUn (qc k)) ∨
    (∃ k < 2 * x.1.length, f = fNx (qc k) (qc (k + 1))) ∨
    f = fLs (qc (2 * x.1.length)) (cc 0) ∨
    (∃ t l k, (items x.2)[t]? = some (some l) ∧ lastIdx (qs x.1) l.1 = some k ∧
      f = fLt (cc t) (qc k) (cc (t + 1)) (bitc !l.2) (bitc l.2)) ∨
    (∃ t, (items x.2)[t]? = some none ∧ f = fEn (cc t) (cc (t + 1))) ∨
    f = fFn (cc (items x.2).length) := by
  rw [mem_db] at h
  simp only [pairs, List.map_append, List.mem_append, List.map_map, List.mem_map,
    List.mem_range, Function.comp_apply, List.map_cons, List.map_nil, List.mem_singleton,
    List.mem_filterMap] at h
  rcases h with ((((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl) | ⟨⟨p, c⟩, ⟨⟨it, t⟩, hmem, hch⟩, rfl⟩) | rfl)
  · simp only [qPair]
    split_ifs with h
    · exact Or.inl ⟨k, by omega, h, rfl⟩
    · exact Or.inr (Or.inl ⟨k, by omega, by omega, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, hk, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · rw [List.mem_zipIdx_iff_getElem?] at hmem
    simp only [chainPair] at hch
    rcases it with _ | l
    · simp only [Option.some.injEq, Prod.mk.injEq] at hch
      obtain ⟨rfl, rfl⟩ := hch
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hmem, rfl⟩)))))
    · rcases hk : lastIdx (qs x.1) l.1 with _ | k
      · simp [hk] at hch
      · simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hch
        obtain ⟨rfl, rfl⟩ := hch
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, l, k, hmem, hk, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem db_pred {f : Fact} (h : f ∈ (red x).db) : 3 ≤ f.pred := by
  rcases decode x h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl <;>
    simp [fEx, fUn, fNx, fLs, fLt, fEn, fFn]

theorem decEx {a b c : ℕ} (h : (⟨3, [a, b, c]⟩ : Fact) ∈ (red x).db) :
    ∃ k ≤ 2 * x.1.length, k % 2 = 0 ∧ a = qc k ∧ b = 0 ∧ c = 1 := by
  rcases decode x h with ⟨k, hk, hk2, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | he |
    ⟨_, _, _, _, _, he⟩ | ⟨_, _, he⟩ | he <;>
    simp only [fEx, fUn, fNx, fLs, fLt, fEn, fFn, Fact.mk.injEq, List.cons.injEq] at he <;>
    try omega
  exact ⟨k, hk, hk2, he.2.1, he.2.2.1, he.2.2.2.1⟩

theorem decUn {a b c : ℕ} (h : (⟨4, [a, b, c]⟩ : Fact) ∈ (red x).db) :
    ∃ k ≤ 2 * x.1.length, k % 2 = 1 ∧ a = qc k ∧ b = 0 ∧ c = 1 := by
  rcases decode x h with ⟨_, _, _, he⟩ | ⟨k, hk, hk2, he⟩ | ⟨_, _, he⟩ | he |
    ⟨_, _, _, _, _, he⟩ | ⟨_, _, he⟩ | he <;>
    simp only [fEx, fUn, fNx, fLs, fLt, fEn, fFn, Fact.mk.injEq, List.cons.injEq] at he <;>
    try omega
  exact ⟨k, hk, hk2, he.2.1, he.2.2.1, he.2.2.2.1⟩

theorem decNx {a b c d : ℕ} (h : (⟨5, [a, b, c, d]⟩ : Fact) ∈ (red x).db) :
    ∃ k < 2 * x.1.length, a = qc k ∧ b = qc (k + 1) ∧ c = 0 ∧ d = 1 := by
  rcases decode x h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨k, hk, he⟩ | he |
    ⟨_, _, _, _, _, he⟩ | ⟨_, _, he⟩ | he <;>
    simp only [fEx, fUn, fNx, fLs, fLt, fEn, fFn, Fact.mk.injEq, List.cons.injEq] at he <;>
    try omega
  exact ⟨k, hk, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1⟩

theorem decLs {a b c d : ℕ} (h : (⟨6, [a, b, c, d]⟩ : Fact) ∈ (red x).db) :
    a = qc (2 * x.1.length) ∧ b = cc 0 ∧ c = 0 ∧ d = 1 := by
  rcases decode x h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | he |
    ⟨_, _, _, _, _, he⟩ | ⟨_, _, he⟩ | he <;>
    simp only [fEx, fUn, fNx, fLs, fLt, fEn, fFn, Fact.mk.injEq, List.cons.injEq] at he <;>
    try omega

theorem decLt {a b c d e f g : ℕ} (h : (⟨7, [a, b, c, d, e, f, g]⟩ : Fact) ∈ (red x).db) :
    ∃ t l k, (items x.2)[t]? = some (some l) ∧ lastIdx (qs x.1) l.1 = some k ∧
      a = cc t ∧ b = qc k ∧ c = cc (t + 1) ∧ d = bitc !l.2 ∧ e = bitc l.2 ∧ f = 0 ∧ g = 1 := by
  rcases decode x h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | he |
    ⟨t, l, k, ht, hk, he⟩ | ⟨_, _, he⟩ | he <;>
    simp only [fEx, fUn, fNx, fLs, fLt, fEn, fFn, Fact.mk.injEq, List.cons.injEq] at he <;>
    try omega
  exact ⟨t, l, k, ht, hk, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
    he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1⟩

theorem decEn {a b c d : ℕ} (h : (⟨8, [a, b, c, d]⟩ : Fact) ∈ (red x).db) :
    ∃ t, (items x.2)[t]? = some none ∧ a = cc t ∧ b = cc (t + 1) ∧ c = 0 ∧ d = 1 := by
  rcases decode x h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | he |
    ⟨_, _, _, _, _, he⟩ | ⟨t, ht, he⟩ | he <;>
    simp only [fEx, fUn, fNx, fLs, fLt, fEn, fFn, Fact.mk.injEq, List.cons.injEq] at he <;>
    try omega
  exact ⟨t, ht, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1⟩

theorem decFn {a b c : ℕ} (h : (⟨9, [a, b, c]⟩ : Fact) ∈ (red x).db) :
    a = cc (items x.2).length ∧ b = 0 ∧ c = 1 := by
  rcases decode x h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | he |
    ⟨_, _, _, _, _, he⟩ | ⟨_, _, he⟩ | he <;>
    simp only [fEx, fUn, fNx, fLs, fLt, fEn, fFn, Fact.mk.injEq, List.cons.injEq] at he <;>
    try omega

/-! ### Inverting rule applications -/

theorem rule_cases {σ : Rule} (h : σ ∈ query.program) :
    σ = r1 ∨ σ = r2 ∨ σ = r3 ∨ σ = r4 ∨ σ = r5 ∨ σ = r6 ∨ σ = r7 ∨ σ = r8 ∨ σ = r9 ∨
      σ = r10 ∨ σ = r11 ∨ σ = r12 ∨ σ = r13 ∨ σ = r14 ∨ σ = r15 := by
  have := mem_prog.1 h
  simpa [rules] using this

/-- A node labeled with an extensional fact is a leaf of the database. -/
theorem leaf_of_edb {a : Fact} {cs : List PTree} (hT : Valid x (.node a cs)) (ha : 3 ≤ a.pred) :
    cs = [] ∧ a ∈ (red x).db := by
  rcases hT.inv with ⟨h1, h2, -⟩ | ⟨-, -, σ, hσ, g, hag, -, -⟩
  · exact ⟨h1, h2⟩
  · exfalso
    rcases rule_cases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      subst hag <;> simp [RAtom.inst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
        r15] at ha

theorem leaf_eq {T : PTree} (hT : Valid x T) {a : Fact} (hl : T.label = a) (ha : 3 ≤ a.pred) :
    T = .node a [] ∧ a ∈ (red x).db := by
  obtain ⟨a', cs⟩ := T
  simp only [PTree.label_node] at hl
  subst hl
  obtain ⟨rfl, h⟩ := leaf_of_edb x hT ha
  exact ⟨rfl, h⟩

theorem map_label_one {cs : List PTree} {a : Fact} (h : cs.map PTree.label = [a]) :
    ∃ T1, cs = [T1] ∧ T1.label = a := by
  match cs, h with
  | [T1], h => exact ⟨T1, rfl, by simpa using h⟩

theorem map_label_two {cs : List PTree} {a b : Fact} (h : cs.map PTree.label = [a, b]) :
    ∃ T1 T2, cs = [T1, T2] ∧ T1.label = a ∧ T2.label = b := by
  match cs, h with
  | [T1, T2], h => simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
                   exact ⟨T1, T2, rfl, h.1, h.2.1⟩

theorem map_label_three {cs : List PTree} {a b c : Fact} (h : cs.map PTree.label = [a, b, c]) :
    ∃ T1 T2 T3, cs = [T1, T2, T3] ∧ T1.label = a ∧ T2.label = b ∧ T3.label = c := by
  match cs, h with
  | [T1, T2, T3], h => simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
                       exact ⟨T1, T2, T3, rfl, h.1, h.2.1, h.2.2.1⟩

theorem invQ {c : ℕ} {cs : List PTree} (hT : Valid x (.node (fQ c) cs)) :
    (∀ T ∈ cs, Valid x T) ∧ ∃ g : ℕ → ℕ,
      (cs.map PTree.label = [⟨3, [c, g 1, g 2]⟩, ⟨1, [c, g 1]⟩] ∨
       cs.map PTree.label = [⟨3, [c, g 1, g 2]⟩, ⟨1, [c, g 2]⟩] ∨
       cs.map PTree.label = [⟨4, [c, g 1, g 2]⟩, ⟨1, [c, g 1]⟩, ⟨1, [c, g 2]⟩]) := by
  rcases hT.inv with ⟨-, h2, -⟩ | ⟨-, -, σ, hσ, g, hag, hcs, hc⟩
  · have := db_pred x h2; simp [fQ] at this
  · refine ⟨hc, g, ?_⟩
    rcases rule_cases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [RAtom.inst, fQ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
        r15, litAtom] at hag hcs ⊢ <;> subst hag <;> simp [hcs]

theorem invA {c b : ℕ} {cs : List PTree} (hT : Valid x (.node (fA c b) cs)) :
    (∀ T ∈ cs, Valid x T) ∧ ∃ g : ℕ → ℕ,
      ((b = g 1 ∨ b = g 2) ∧ cs.map PTree.label = [⟨5, [c, g 0, g 1, g 2]⟩, ⟨0, [g 0]⟩]) ∨
      ((b = g 1 ∨ b = g 2) ∧ cs.map PTree.label = [⟨6, [c, g 4, g 1, g 2]⟩, ⟨2, [g 4, g 1]⟩]) ∨
      ((b = g 6 ∨ b = g 7) ∧ cs.map PTree.label = [⟨7, [g 4, c, g 5, g 6, g 7, g 1, g 2]⟩]) := by
  rcases hT.inv with ⟨-, h2, -⟩ | ⟨-, -, σ, hσ, g, hag, hcs, hc⟩
  · have := db_pred x h2; simp [fA] at this
  · refine ⟨hc, g, ?_⟩
    rcases rule_cases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [RAtom.inst, fA, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
        r15, litAtom] at hag hcs ⊢ <;> obtain ⟨rfl, rfl⟩ := hag <;> simp [hcs]

theorem invK {p f : ℕ} {cs : List PTree} (hT : Valid x (.node (fK p f) cs)) :
    (∀ T ∈ cs, Valid x T) ∧ ∃ g : ℕ → ℕ,
      (f = g 1 ∧ cs.map PTree.label = [⟨7, [p, g 3, g 5, g 6, g 7, g 1, g 2]⟩, ⟨1, [g 3, g 6]⟩,
        ⟨2, [g 5, g 2]⟩]) ∨
      (f = g 2 ∧ cs.map PTree.label = [⟨7, [p, g 3, g 5, g 6, g 7, g 1, g 2]⟩, ⟨1, [g 3, g 6]⟩,
        ⟨2, [g 5, g 2]⟩]) ∨
      (f = g 1 ∧ cs.map PTree.label = [⟨7, [p, g 3, g 5, g 6, g 7, g 1, g 2]⟩, ⟨1, [g 3, g 7]⟩,
        ⟨2, [g 5, g 1]⟩]) ∨
      (f = g 2 ∧ cs.map PTree.label = [⟨7, [p, g 3, g 5, g 6, g 7, g 1, g 2]⟩, ⟨1, [g 3, g 7]⟩,
        ⟨2, [g 5, g 2]⟩]) ∨
      (f = g 2 ∧ cs.map PTree.label = [⟨8, [p, g 5, g 1, g 2]⟩, ⟨2, [g 5, g 1]⟩]) ∨
      (f = g 1 ∧ cs.map PTree.label = [⟨9, [p, g 1, g 2]⟩]) := by
  rcases hT.inv with ⟨-, h2, -⟩ | ⟨-, -, σ, hσ, g, hag, hcs, hc⟩
  · have := db_pred x h2; simp [fK] at this
  · refine ⟨hc, g, ?_⟩
    rcases rule_cases hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [RAtom.inst, fK, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
        r15, litAtom] at hag hcs ⊢ <;> obtain ⟨rfl, rfl⟩ := hag <;> simp [hcs]

end Hard
