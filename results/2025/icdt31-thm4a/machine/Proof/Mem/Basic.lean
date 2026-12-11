import Proof.Mem.Defs

namespace Proof.Mem
open Problem

variable (q : Query)

theorem mem_tuples (D : List ℕ) (k : ℕ) (tup : List ℕ) :
    tup ∈ tuples D k ↔ tup.length = k ∧ ∀ x ∈ tup, x ∈ D := by
  induction k generalizing tup with
  | zero =>
    simp only [tuples, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ k ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨d, hd, t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := (ih t).1 ht
      refine ⟨by simp [h1], ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hd
      · exact h2 x hx
    · rintro ⟨h1, h2⟩
      match tup, h1 with
      | d :: t, h1 =>
        exact ⟨d, h2 d (by simp), t, (ih t).2 ⟨by simpa using h1, fun x hx => h2 x (by simp [hx])⟩,
          rfl⟩

theorem mem_dom (I : Instance) (d : ℕ) : d ∈ dom I ↔ I.InDomain d := by
  simp only [dom, List.mem_flatMap, List.mem_flatten, Instance.InDomain]
  constructor
  · rintro ⟨a, ⟨s, hs, ha⟩, hd⟩; exact ⟨s, hs, a, ha, hd⟩
  · rintro ⟨s, hs, a, ha, hd⟩; exact ⟨a, ⟨s, hs, ha⟩, hd⟩

theorem arity_eq (hq : q.WellFormed) {R n : ℕ} (h : q.HasArity R n) : arity q R = n := by
  obtain ⟨a, ha, hR, hn⟩ := h
  unfold arity
  have hfind : ∃ b, q.atoms.find? (fun a => a.rel = R) = some b := by
    rcases hf : q.atoms.find? (fun a => decide (a.rel = R)) with _ | b
    · rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hR) (hf a ha)
    · exact ⟨b, hf⟩
  obtain ⟨b, hb⟩ := hfind
  rw [hb]
  have hbm := List.mem_of_find?_eq_some hb
  have hbR : b.rel = R := by simpa using List.find?_some hb
  simp only [Option.map_some, Option.getD_some]
  rw [← hn]
  exact hq.1 b hbm a ha (hbR.trans hR.symm)

theorem hasArity_of_mem_idb (hq : q.WellFormed) {R : ℕ} (hR : R ∈ q.idb) :
    q.HasArity R (arity q R) := by
  simp only [Query.idb, List.mem_map] at hR
  obtain ⟨r, hr, rfl⟩ := hR
  have h : q.HasArity r.head.rel r.head.args.length :=
    ⟨r.head, by simp only [Query.atoms, List.mem_flatMap]; exact ⟨r, hr, by simp⟩, rfl, rfl⟩
  rw [arity_eq q hq h]
  exact h

theorem mem_GA (I : Instance) (a : ℕ × List ℕ) :
    a ∈ GA q I ↔ a.1 ∈ q.idb ∧ a.2.length = arity q a.1 ∧ ∀ x ∈ a.2, x ∈ dom I := by
  obtain ⟨R, args⟩ := a
  simp only [GA, List.mem_flatMap, List.mem_map, List.mem_dedup, mem_tuples]
  constructor
  · rintro ⟨R', hR', t, ⟨h1, h2⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hR', h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨R, h1, args, ⟨h2, h3⟩, rfl⟩

/-! ### Blocks -/

theorem lo_le_hi {K : ℕ} {s : Shape} (hs : s.off ≤ K) : Shape.lo K s ≤ Shape.hi K s := by
  cases s <;> simp only [Shape.lo, Shape.hi, Shape.off] at hs ⊢ <;> omega

theorem hi_le {K : ℕ} {s : Shape} (hs : s.off ≤ K) : Shape.hi K s ≤ 2 * K + 2 := by
  cases s <;> simp only [Shape.hi, Shape.off] at hs ⊢ <;> omega

theorem sem_blocks {K : ℕ} {s : Shape} (hs : s.off ≤ K) (P : ℤ → Prop) (t : ℤ) :
    s.sem P t ↔ ∃ b, Shape.lo K s ≤ b ∧ b ≤ Shape.hi K s ∧ ∃ t', inBlock K t b t' ∧ P t' := by
  cases s with
  | exact c =>
    simp only [Shape.off] at hs
    simp only [Shape.sem, Shape.lo, Shape.hi, inBlock]
    constructor
    · intro h
      exact ⟨(c + K + 1).toNat, le_rfl, le_rfl, t + c, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), h⟩
    · rintro ⟨b, h1, h2, t', hb, hP⟩
      convert hP using 1
      omega
  | ge c =>
    simp only [Shape.off] at hs
    simp only [Shape.sem, Shape.lo, Shape.hi, inBlock]
    constructor
    · rintro ⟨t', h1, hP⟩
      by_cases h : t' ≤ t + K
      · exact ⟨(t' - t + K + 1).toNat, by omega, by omega, t',
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), hP⟩
      · exact ⟨2 * K + 2, by omega, le_rfl, t', Or.inr (Or.inr ⟨le_rfl, by omega⟩), hP⟩
    · rintro ⟨b, h1, h2, t', hb, hP⟩
      exact ⟨t', by omega, hP⟩
  | le c =>
    simp only [Shape.off] at hs
    simp only [Shape.sem, Shape.lo, Shape.hi, inBlock]
    constructor
    · rintro ⟨t', h1, hP⟩
      by_cases h : t - K ≤ t'
      · exact ⟨(t' - t + K + 1).toNat, by omega, by omega, t',
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), hP⟩
      · exact ⟨0, le_rfl, by omega, t', Or.inl ⟨rfl, by omega⟩, hP⟩
    · rintro ⟨b, h1, h2, t', hb, hP⟩
      exact ⟨t', by omega, hP⟩
  | any =>
    simp only [Shape.sem, Shape.lo, Shape.hi, inBlock]
    constructor
    · rintro ⟨t', hP⟩
      by_cases h1 : t' ≤ t - K - 1
      · exact ⟨0, le_rfl, by omega, t', Or.inl ⟨rfl, h1⟩, hP⟩
      by_cases h2 : t + K + 1 ≤ t'
      · exact ⟨2 * K + 2, by omega, le_rfl, t', Or.inr (Or.inr ⟨le_rfl, h2⟩), hP⟩
      · exact ⟨(t' - t + K + 1).toNat, by omega, by omega, t',
          Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), hP⟩
    · rintro ⟨b, -, -, t', -, hP⟩
      exact ⟨t', hP⟩

/-- The union of the blocks `lo … hi` is an interval. -/
theorem exists_block_iff {K lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ 2 * K + 2) (t T : ℤ) :
    (∃ b, lo ≤ b ∧ b ≤ hi ∧ inBlock K t b T) ↔
      (lo = 0 ∨ t + lo - K - 1 ≤ T) ∧ (hi = 2 * K + 2 ∨ T ≤ t + hi - K - 1) := by
  simp only [inBlock]
  constructor
  · rintro ⟨b, hb1, hb2, hb⟩
    omega
  · rintro ⟨hl, hh⟩
    by_cases hA : lo = 0 ∧ T ≤ t - K - 1
    · exact ⟨0, by omega, by omega, Or.inl ⟨rfl, hA.2⟩⟩
    by_cases hB : hi = 2 * K + 2 ∧ t + K + 1 ≤ T
    · exact ⟨2 * K + 2, by omega, by omega, Or.inr (Or.inr ⟨le_rfl, hB.2⟩)⟩
    refine ⟨(T - t + K + 1).toNat, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩

theorem fact_iff (I : Instance) (T : ℤ) (R : ℕ) (args : List ℕ) :
    I.Fact T R args ↔ ∃ j < I.slices.length, T = I.start + j ∧
      (⟨R, args⟩ : GroundAtom) ∈ I.slices.getD j [] := by
  simp only [Instance.Fact]
  constructor
  · rintro ⟨j, hj, s, hs, ha⟩
    have hlt : j < I.slices.length := by
      by_contra h; rw [List.getElem?_eq_none (by omega)] at hs; cases hs
    refine ⟨j, hlt, hj.symm, ?_⟩
    rw [List.getD_eq_getElem?_getD, hs]; exact ha
  · rintro ⟨j, hj, hT, ha⟩
    refine ⟨j, hT.symm, I.slices[j], List.getElem?_eq_getElem hj, ?_⟩
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at ha

theorem edbEval_iff (I : Instance) {i lo hi : ℕ} {t : ℤ} (hal : Aligned q I i t)
    (h1 : lo ≤ hi) (h2 : hi ≤ 2 * K q + 2) (a : ℕ × List ℕ) :
    edbEval q I i lo hi a = true ↔
      ∃ b, lo ≤ b ∧ b ≤ hi ∧ ∃ t', inBlock (K q) t b t' ∧ I.Fact t' a.1 a.2 := by
  have key : (∃ b, lo ≤ b ∧ b ≤ hi ∧ ∃ t', inBlock (K q) t b t' ∧ I.Fact t' a.1 a.2) ↔
      ∃ T, ((lo = 0 ∨ t + lo - K q - 1 ≤ T) ∧ (hi = 2 * K q + 2 ∨ T ≤ t + hi - K q - 1)) ∧
        I.Fact T a.1 a.2 := by
    constructor
    · rintro ⟨b, hb1, hb2, t', hb, hf⟩
      exact ⟨t', (exists_block_iff h1 h2 t t').1 ⟨b, hb1, hb2, hb⟩, hf⟩
    · rintro ⟨T, hT, hf⟩
      obtain ⟨b, hb1, hb2, hb⟩ := (exists_block_iff h1 h2 t T).2 hT
      exact ⟨b, hb1, hb2, T, hb, hf⟩
  rw [key]
  simp only [edbEval, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem]
  simp only [fact_iff]
  unfold Aligned L at hal
  clear key
  generalize K q = k at hal h2 ⊢
  constructor
  · rintro ⟨j, hj, ⟨hl, hh⟩, hm⟩
    refine ⟨I.start + j, ⟨?_, ?_⟩, j, hj, rfl, hm⟩ <;>
      rcases hal with ⟨rfl, h⟩ | ⟨h3, h4, rfl⟩ | ⟨rfl, h⟩ <;> omega
  · rintro ⟨T, ⟨hl, hh⟩, j, hj, rfl, hm⟩
    refine ⟨j, hj, ⟨?_, ?_⟩, hm⟩ <;>
      rcases hal with ⟨rfl, h⟩ | ⟨h3, h4, rfl⟩ | ⟨rfl, h⟩ <;> omega

theorem idbEval_iff (I : Instance) (u : List Bool) (lo hi : ℕ) (a : ℕ × List ℕ) :
    idbEval q I u lo hi a = true ↔ ∃ b, lo ≤ b ∧ b ≤ hi ∧ atomBit q I u b a = true := by
  simp only [idbEval, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨lo + d, by omega, by omega, h⟩
  · rintro ⟨b, h1, h2, h⟩; exact ⟨b - lo, by omega, by rwa [Nat.add_sub_cancel' h1]⟩

theorem off_le_K {r : Rule} (hr : r ∈ q.rules) {lit : Literal} (hl : lit ∈ r.body) :
    (shape lit.ops).off ≤ K q := by
  refine (off_shape_le _).trans ?_
  unfold K
  have hmem : lit.ops.length ∈ (q.rules.flatMap (·.body)).map (·.ops.length) :=
    List.mem_map.2 ⟨lit, List.mem_flatMap.2 ⟨r, hr, hl⟩, rfl⟩
  generalize (q.rules.flatMap (·.body)).map (·.ops.length) = l at hmem
  induction l with
  | nil => cases hmem
  | cons x l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hmem with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

end Proof.Mem
