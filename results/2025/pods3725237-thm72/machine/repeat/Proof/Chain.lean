import Proof.NFABasic

/-!
# Chains: ε-free NFAs for languages `S₀* C₁ S₁* ⋯ Cᵣ Sᵣ*`

A chain is given by its initial loop class `S₀` and its steps `(Cᵢ, Sᵢ)`, all classes being
lists of letters. A finite union of chains is compiled to a single `NFAData` by placing chain
number `j` on the states `j * W, …, j * W + r`.
-/

namespace Chains

open Problem Problem.NFAData

/-- A chain `S₀* C₁ S₁* ⋯ Cᵣ Sᵣ*`. -/
structure Chain where
  init : List ℕ
  steps : List (List ℕ × List ℕ)

/-- The language of a chain, given by its first loop class and its steps. -/
def Lang : List ℕ → List (List ℕ × List ℕ) → List ℕ → Prop
  | S₀, [], u => ∀ a ∈ u, a ∈ S₀
  | S₀, (C, S) :: rest, u =>
      ∃ u₁ a u₂, u = u₁ ++ a :: u₂ ∧ (∀ b ∈ u₁, b ∈ S₀) ∧ a ∈ C ∧ Lang S rest u₂

/-- The loop class at position `i` of a chain. -/
def Chain.loopAt (ch : Chain) : ℕ → List ℕ
  | 0 => ch.init
  | i + 1 => (ch.steps.getD i ([], [])).2

/-- The advance class from position `i` to `i + 1`. -/
def Chain.advAt (ch : Chain) (i : ℕ) : List ℕ := (ch.steps.getD i ([], [])).1

/-- The number of advancing steps. -/
def Chain.len (ch : Chain) : ℕ := ch.steps.length

/-- The transitions of a chain placed at offset `o`. -/
def Chain.trans (ch : Chain) (o : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (ch.len + 1)).flatMap (fun i => (ch.loopAt i).map fun a => (o + i, a, o + i)) ++
  (List.range ch.len).flatMap (fun i => (ch.advAt i).map fun a => (o + i, a, o + i + 1))

theorem Chain.mem_trans (ch : Chain) (o p a q : ℕ) :
    (p, a, q) ∈ ch.trans o ↔
      (∃ i ≤ ch.len, p = o + i ∧ q = o + i ∧ a ∈ ch.loopAt i) ∨
      (∃ i < ch.len, p = o + i ∧ q = o + i + 1 ∧ a ∈ ch.advAt i) := by
  simp only [Chain.trans, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro (⟨i, hi, b, hb, rfl, rfl, rfl⟩ | ⟨i, hi, b, hb, rfl, rfl, rfl⟩)
    · exact Or.inl ⟨i, by omega, rfl, rfl, hb⟩
    · exact Or.inr ⟨i, hi, rfl, rfl, hb⟩
  · rintro (⟨i, hi, rfl, rfl, hb⟩ | ⟨i, hi, rfl, rfl, hb⟩)
    · exact Or.inl ⟨i, by omega, a, hb, rfl, rfl, rfl⟩
    · exact Or.inr ⟨i, hi, a, hb, rfl, rfl, rfl⟩

/-- The union of a list of chains, chain `j` on states `j * W + i`. -/
def union (W : ℕ) (chs : List Chain) : NFAData where
  transitions := chs.zipIdx.flatMap fun p => p.1.trans (p.2 * W)
  initial := chs.zipIdx.map fun p => p.2 * W
  final := chs.zipIdx.map fun p => p.2 * W + p.1.len

theorem Lang.cons_loop {S₀ : List ℕ} {steps : List (List ℕ × List ℕ)} {u : List ℕ} {a : ℕ}
    (h : Lang S₀ steps u) (ha : a ∈ S₀) : Lang S₀ steps (a :: u) := by
  cases steps with
  | nil =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact h b hb
  | cons st rest =>
    obtain ⟨C, S⟩ := st
    obtain ⟨u₁, b, u₂, rfl, h1, h2, h3⟩ := h
    refine ⟨a :: u₁, b, u₂, rfl, ?_, h2, h3⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact h1 c hc

theorem Chain.steps_drop (ch : Chain) {i : ℕ} (hi : i < ch.len) :
    ch.steps.drop i = (ch.advAt i, ch.loopAt (i + 1)) :: ch.steps.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi]
  simp [Chain.advAt, Chain.loopAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem Chain.steps_drop_len (ch : Chain) : ch.steps.drop ch.len = [] := by
  simp [Chain.len]

/-- Disjointness of the state blocks of the chains. -/
theorem block_eq {W j j' i i' : ℕ} (hi : i < W) (hi' : i' < W) (h : j * W + i = j' * W + i') :
    j = j' ∧ i = i' := by
  have hW : 0 < W := by omega
  have h1 : (j * W + i) / W = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hi, Nat.zero_add]
  have h2 : (j' * W + i') / W = j' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hi', Nat.zero_add]
  have hj : j = j' := by rw [← h1, ← h2, h]
  subst hj
  exact ⟨rfl, by omega⟩

section Union

variable {W : ℕ} {chs : List Chain}

theorem mem_union_trans (p a q : ℕ) :
    (p, a, q) ∈ (union W chs).transitions ↔
      ∃ j, ∃ h : j < chs.length, (p, a, q) ∈ chs[j].trans (j * W) := by
  simp only [union, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨ch, j⟩, hj, hm⟩
    simp only at hj hm
    have hjl : j < chs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hj
      exact absurd hj (by simp)
    rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hj
    subst hj
    exact ⟨j, hjl, hm⟩
  · rintro ⟨j, hj, hm⟩
    exact ⟨(chs[j], j), by simp [List.getElem?_eq_getElem hj], hm⟩

theorem run_union_sound (hW : ∀ ch ∈ chs, ch.len < W) {j : ℕ} (hj : j < chs.length)
    {i : ℕ} (hi : i ≤ chs[j].len) {u : List ℕ} {t : ℕ}
    (hr : (union W chs).Run (j * W + i) u t) (ht : t ∈ (union W chs).final) :
    Lang (chs[j].loopAt i) (chs[j].steps.drop i) u := by
  have hWj := hW _ (List.getElem_mem hj)
  generalize hs : j * W + i = s at hr
  induction hr generalizing i with
  | nil s =>
    subst hs
    simp only [union, List.mem_map, List.mem_zipIdx_iff_getElem?] at ht
    obtain ⟨⟨ch, j'⟩, hj', he⟩ := ht
    simp only at hj' he
    have hj'l : j' < chs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hj'
      exact absurd hj' (by simp)
    rw [List.getElem?_eq_getElem hj'l, Option.some.injEq] at hj'
    subst hj'
    have hW' := hW _ (List.getElem_mem hj'l)
    obtain ⟨rfl, rfl⟩ := block_eq (by omega) (by omega) he
    rw [Chain.steps_drop_len]
    intro a ha
    simp at ha
  | cons htr hrest ih =>
    rename_i s₀ a s₁ t' w'
    subst hs
    obtain ⟨j', hj', hm⟩ := (mem_union_trans _ _ _).mp htr
    have hW' := hW _ (List.getElem_mem hj')
    rw [Chain.mem_trans] at hm
    rcases hm with ⟨i', hi', he, rfl, ha⟩ | ⟨i', hi', he, rfl, ha⟩
    · obtain ⟨rfl, rfl⟩ := block_eq (by omega) (by omega) he
      exact (ih hi ht rfl).cons_loop ha
    · obtain ⟨rfl, rfl⟩ := block_eq (by omega) (by omega) he
      have := ih (i := i + 1) (by omega) ht (by omega)
      rw [Chain.steps_drop _ hi']
      exact ⟨[], a, w', rfl, by simp, ha, this⟩

theorem run_union_complete {j : ℕ} (hj : j < chs.length) :
    ∀ (i : ℕ), i ≤ chs[j].len → ∀ u, Lang (chs[j].loopAt i) (chs[j].steps.drop i) u →
      (union W chs).Run (j * W + i) u (j * W + chs[j].len) := by
  intro i hi
  induction h : chs[j].len - i generalizing i with
  | zero =>
    have hi' : i = chs[j].len := by omega
    subst hi'
    intro u hu
    rw [Chain.steps_drop_len] at hu
    induction u with
    | nil => exact .nil _
    | cons a u ihu =>
      refine .cons ((mem_union_trans _ _ _).mpr ⟨j, hj, ?_⟩)
        (ihu (fun b hb => hu b (by simp [hb])))
      rw [Chain.mem_trans]
      exact Or.inl ⟨chs[j].len, le_rfl, rfl, rfl, hu a (by simp)⟩
  | succ d ihd =>
    intro u hu
    have hlt : i < chs[j].len := by omega
    rw [Chain.steps_drop _ hlt] at hu
    obtain ⟨u₁, a, u₂, rfl, h1, h2, h3⟩ := hu
    have hrest := ihd (i + 1) (by omega) (by omega) u₂ h3
    induction u₁ with
    | nil =>
      refine Run.cons (t := j * W + i + 1) ((mem_union_trans _ _ _).mpr ⟨j, hj, ?_⟩) ?_
      · rw [Chain.mem_trans]
        exact Or.inr ⟨i, hlt, rfl, rfl, h2⟩
      · simpa [Nat.add_assoc] using hrest
    | cons b u₁ ihu =>
      refine .cons ((mem_union_trans _ _ _).mpr ⟨j, hj, ?_⟩)
        (ihu (fun c hc => h1 c (by simp [hc])))
      rw [Chain.mem_trans]
      exact Or.inl ⟨i, hi, rfl, rfl, h1 b (by simp)⟩

/-- **Language of a union of chains.** -/
theorem mem_union_language (hW : ∀ ch ∈ chs, ch.len < W) (u : List ℕ) :
    u ∈ (union W chs).language ↔ ∃ ch ∈ chs, Lang ch.init ch.steps u := by
  rw [mem_language_iff]
  constructor
  · rintro ⟨s, hs, t, ht, hr⟩
    simp only [union, List.mem_map, List.mem_zipIdx_iff_getElem?] at hs
    obtain ⟨⟨ch, j⟩, hj, rfl⟩ := hs
    simp only at hj ⊢
    have hjl : j < chs.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hj
      exact absurd hj (by simp)
    rw [List.getElem?_eq_getElem hjl, Option.some.injEq] at hj
    subst hj
    have := run_union_sound hW hjl (i := 0) (Nat.zero_le _) (by simpa using hr) ht
    exact ⟨chs[j], List.getElem_mem hjl, by simpa [Chain.loopAt] using this⟩
  · rintro ⟨ch, hch, hu⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hch
    refine ⟨j * W, ?_, j * W + chs[j].len, ?_, ?_⟩
    · simp only [union, List.mem_map, List.mem_zipIdx_iff_getElem?]
      exact ⟨(chs[j], j), by simp [List.getElem?_eq_getElem hj], rfl⟩
    · simp only [union, List.mem_map, List.mem_zipIdx_iff_getElem?]
      exact ⟨(chs[j], j), by simp [List.getElem?_eq_getElem hj], rfl⟩
    · have := run_union_complete (W := W) hj 0 (Nat.zero_le _) u (by simpa [Chain.loopAt] using hu)
      simpa using this

/-- Letters of a chain. -/
def Chain.Letters (ch : Chain) (P : ℕ → Prop) : Prop :=
  (∀ a ∈ ch.init, P a) ∧ ∀ st ∈ ch.steps, (∀ a ∈ st.1, P a) ∧ ∀ a ∈ st.2, P a

theorem union_overAlphabet {n : ℕ} (h : ∀ ch ∈ chs, ch.Letters (· < n)) :
    (union W chs).OverAlphabet n := by
  rintro ⟨p, a, q⟩ ht
  obtain ⟨j, hj, hm⟩ := (mem_union_trans _ _ _).mp ht
  have hl := h _ (List.getElem_mem hj)
  rw [Chain.mem_trans] at hm
  rcases hm with ⟨i, hi, -, -, ha⟩ | ⟨i, hi, -, -, ha⟩
  · rcases i with _ | i
    · exact hl.1 a ha
    · have hi' : i < chs[j].steps.length := by unfold Chain.len at hi; omega
      simp only [Chain.loopAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        Option.getD_some] at ha
      exact (hl.2 _ (List.getElem_mem hi')).2 a ha
  · have hi' : i < chs[j].steps.length := hi
    simp only [Chain.advAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      Option.getD_some] at ha
    exact (hl.2 _ (List.getElem_mem hi')).1 a ha

end Union

end Chains
