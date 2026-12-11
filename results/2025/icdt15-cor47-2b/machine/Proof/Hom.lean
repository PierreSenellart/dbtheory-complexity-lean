import Proof.Raw

/-!
# Homomorphisms, containment, and association lists
-/

namespace Proof

open Problem

/-- `h` maps the atoms `body` into the facts `D` and `head` to `a`. -/
def HomL (body : List RFact) (head : List ℕ) (D : List RFact) (a : List ℕ) (h : ℕ → ℕ) : Prop :=
  (∀ α ∈ body, (α.1, α.2.map h) ∈ D) ∧ head.map h = a

theorem HomL.comp {b1 b2 D : List RFact} {h1 h2 a : List ℕ} {f g : ℕ → ℕ}
    (hf : HomL b1 h1 b2 h2 f) (hg : HomL b2 h2 D a g) : HomL b1 h1 D a (g ∘ f) := by
  refine ⟨fun α hα => ?_, ?_⟩
  · have := hg.1 _ (hf.1 α hα)
    simpa [List.map_map] using this
  · rw [← List.map_map, hf.2, hg.2]

theorem eval_iff (q : CQ) (d : DataExample) :
    d.2 ∈ q.eval d.1 ↔ ∃ h, HomL q.body q.head (rawEx d).1 (rawEx d).2 h := by
  simp only [CQ.eval, Set.mem_ofPred_eq, HomL, mem_rawEx, rawEx_snd]

/-- Chandra–Merlin: containment is a homomorphism between canonical examples. -/
theorem contained_iff (q1 q2 : CQ) :
    Contained q1 q2 ↔ ∃ h, HomL q2.body q2.head q1.body q1.head h := by
  constructor
  · intro hc
    have h1 : q1.head ∈ q1.eval q1.body.toFinset :=
      ⟨id, fun α hα => by simpa using hα, by simp⟩
    obtain ⟨h, hb, hh⟩ := hc _ h1
    exact ⟨h, fun α hα => by simpa using hb α hα, hh⟩
  · rintro ⟨h, hb, hh⟩ I a ⟨g, gb, gh⟩
    refine ⟨g ∘ h, fun α hα => ?_, ?_⟩
    · have := gb _ (hb α hα)
      simpa [List.map_map] using this
    · rw [← List.map_map, hh, gh]

theorem contained_trans {q1 q2 q3 : CQ} (h12 : Contained q1 q2) (h23 : Contained q2 q3) :
    Contained q1 q3 := fun I => (h12 I).trans (h23 I)

theorem codLE_of {q q1 q2 : CQ} (hq1 : Contained q q1) (h12 : Contained q1 q2) :
    CodLE q q1 q2 := by
  intro x hx
  rw [Set.mem_symmDiff] at hx ⊢
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (hq1 x.1 h1) h2
  · exact Or.inr ⟨h12 x.1 h1, h2⟩

theorem contained_of_codLE {q q1 q2 : CQ} (h : CodLE q q1 q2) (hq2 : Contained q q2) :
    Contained q1 q2 := by
  intro I a ha
  by_cases hq : a ∈ q.eval I
  · exact hq2 I hq
  · have hx : ((I, a) : DataExample) ∈ symmDiff q.den q1.den :=
      Set.mem_symmDiff.2 (Or.inr ⟨ha, hq⟩)
    rcases Set.mem_symmDiff.1 (h hx) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hq
    · exact h1

/-! ### Association lists -/

theorem functional_iff {K : Type} [DecidableEq K] (S : List (K × ℕ)) :
    functional S = true ↔ ∀ p ∈ S, ∀ p' ∈ S, p.1 = p'.1 → p.2 = p'.2 := by
  simp only [functional, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h p hp p' hp' he
    rcases h p hp p' hp' with h | h
    · exact absurd he h
    · exact h
  · intro h p hp p' hp'
    by_cases he : p.1 = p'.1
    · exact Or.inr (h p hp p' hp' he)
    · exact Or.inl he

theorem lk_of_mem {K : Type} [DecidableEq K] {S : List (K × ℕ)} (hS : functional S = true)
    {k : K} {v : ℕ} (hkv : (k, v) ∈ S) : lk S k = v := by
  rw [functional_iff] at hS
  unfold lk
  have hne : (S.filter fun p => decide (p.1 = k)) ≠ [] := by
    intro h
    have : (k, v) ∈ S.filter fun p => decide (p.1 = k) := List.mem_filter.2 ⟨hkv, by simp⟩
    rw [h] at this
    simp at this
  obtain ⟨p, l, hpl⟩ := List.exists_cons_of_ne_nil hne
  rw [hpl]
  have hp : p ∈ S.filter fun p => decide (p.1 = k) := by rw [hpl]; exact List.mem_cons_self
  rw [List.mem_filter] at hp
  simp only [List.map_cons, List.headD_cons]
  exact hS p hp.1 _ hkv (by simpa using hp.2)

theorem lk_of_not_mem {K : Type} [DecidableEq K] {S : List (K × ℕ)} {k : K}
    (h : ∀ v, (k, v) ∉ S) : lk S k = 0 := by
  unfold lk
  have : (S.filter fun p => decide (p.1 = k)) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨k', v⟩ hp
    simp only [decide_eq_true_eq]
    rintro rfl
    exact h v hp
  rw [this]
  rfl

theorem functional_congr {K : Type} [DecidableEq K] {S1 S2 : List (K × ℕ)}
    (h : ∀ a, a ∈ S1 ↔ a ∈ S2) : functional S1 = functional S2 := by
  apply Bool.eq_iff_iff.2
  simp only [functional_iff, h]

theorem lk_congr {K : Type} [DecidableEq K] {S1 S2 : List (K × ℕ)}
    (h : ∀ a, a ∈ S1 ↔ a ∈ S2) (hf : functional S1 = true) : lk S1 = lk S2 := by
  have hf2 : functional S2 = true := (functional_congr h) ▸ hf
  funext k
  by_cases hk : ∃ v, (k, v) ∈ S1
  · obtain ⟨v, hv⟩ := hk
    rw [lk_of_mem hf hv, lk_of_mem hf2 ((h _).1 hv)]
  · push Not at hk
    rw [lk_of_not_mem hk, lk_of_not_mem fun v hv => hk v ((h _).2 hv)]

/-- Building an association list from a function. -/
theorem functional_graph {K : Type} [DecidableEq K] (l : List K) (g : K → ℕ) :
    functional (l.map fun k => (k, g k)) = true := by
  rw [functional_iff]
  simp only [List.mem_map]
  rintro _ ⟨k, -, rfl⟩ _ ⟨k', -, rfl⟩ (rfl : k = k')
  rfl

theorem lk_graph {K : Type} [DecidableEq K] {l : List K} (g : K → ℕ) {k : K} (hk : k ∈ l) :
    lk (l.map fun k => (k, g k)) k = g k :=
  lk_of_mem (functional_graph l g) (List.mem_map.2 ⟨k, hk, rfl⟩)

end Proof
