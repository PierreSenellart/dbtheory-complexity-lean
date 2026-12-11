import Problem

/-!
# Semantic core: ⪯^cod-generalizations and direct products

Following Theorem 4.4 and Corollary 4.5 of the paper: a ⪯^cod-generalization for `(q, E)` exists
iff the CQ whose canonical example is the direct product `e_q × Π E⁺` is safe and fits `E⁻`.
-/

namespace ProofQR

open Problem

/-- A structure given by a list of facts and a distinguished tuple. -/
abbrev Ex : Type := List Fact × List ℕ

/-- A homomorphism from the list structure `(body, head)` to the structure `(T, t)`. -/
def Hm (body : List Fact) (head : List ℕ) (T : Fact → Prop) (t : List ℕ) : Prop :=
  ∃ h : ℕ → ℕ, head.map h = t ∧ ∀ f ∈ body, T (f.1, f.2.map h)

theorem answers_iff_hm (q : CQ) (I : DB) (a : List ℕ) :
    Answers q I a ↔ Hm q.body q.head (· ∈ I) a := Iff.rfl

theorem Hm.trans {b₁ b₂ : List Fact} {h₁ t₂ t : List ℕ} {T : Fact → Prop}
    (H₁ : Hm b₁ h₁ (· ∈ b₂) t₂) (H₂ : Hm b₂ t₂ T t) : Hm b₁ h₁ T t := by
  obtain ⟨g₁, hg₁, hb₁⟩ := H₁
  obtain ⟨g₂, hg₂, hb₂⟩ := H₂
  refine ⟨g₂ ∘ g₁, ?_, ?_⟩
  · rw [← List.map_map, hg₁, hg₂]
  · intro f hf
    have := hb₂ _ (hb₁ f hf)
    simpa [List.map_map] using this

theorem Hm.mono {b : List Fact} {h t : List ℕ} {T T' : Fact → Prop} (hT : ∀ f, T f → T' f)
    (H : Hm b h T t) : Hm b h T' t := by
  obtain ⟨g, hg, hb⟩ := H
  exact ⟨g, hg, fun f hf => hT _ (hb f hf)⟩

/-! ### Binary products -/

/-- Pairing two tuples componentwise, with `Nat.pair`. -/
def zipP (l₁ l₂ : List ℕ) : List ℕ := (l₁.zip l₂).map fun q => Nat.pair q.1 q.2

/-- The direct product of two structures. -/
def prod2 (X e : Ex) : Ex :=
  (X.1.flatMap (fun f => e.1.flatMap (fun g =>
    if decide (f.1 = g.1 ∧ f.2.length = g.2.length) then [(f.1, zipP f.2 g.2)] else [])),
   zipP X.2 e.2)

theorem length_zipP (l₁ l₂ : List ℕ) : (zipP l₁ l₂).length = min l₁.length l₂.length := by
  simp [zipP]

theorem zipP_map (g₁ g₂ : ℕ → ℕ) (l : List ℕ) :
    zipP (l.map g₁) (l.map g₂) = l.map fun v => Nat.pair (g₁ v) (g₂ v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [zipP, List.map_cons, List.zip_cons_cons] at ih ⊢; rw [ih]

theorem map_fst_zipP : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
    (zipP l₁ l₂).map (fun v => v.unpair.1) = l₁
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, h => by
    simp only [zipP, List.zip_cons_cons, List.map_cons, Nat.unpair_pair] at h ⊢
    have := map_fst_zipP l₁ l₂ (by simpa using h)
    simp only [zipP] at this
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem map_snd_zipP : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
    (zipP l₁ l₂).map (fun v => v.unpair.2) = l₂
  | [], [], _ => rfl
  | a :: l₁, b :: l₂, h => by
    simp only [zipP, List.zip_cons_cons, List.map_cons, Nat.unpair_pair] at h ⊢
    have := map_snd_zipP l₁ l₂ (by simpa using h)
    simp only [zipP] at this
    rw [this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem mem_prod2 {X e : Ex} {f : Fact} :
    f ∈ (prod2 X e).1 ↔ ∃ a ∈ X.1, ∃ g ∈ e.1, a.1 = g.1 ∧ a.2.length = g.2.length ∧
      f = (a.1, zipP a.2 g.2) := by
  simp only [prod2, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, g, hg, hf⟩
    by_cases hc : a.1 = g.1 ∧ a.2.length = g.2.length
    · simp only [hc, and_self, decide_true, ↓reduceIte, List.mem_singleton] at hf
      exact ⟨a, ha, g, hg, hc.1, hc.2, by rw [hf, hc.1]⟩
    · simp [hc] at hf
  · rintro ⟨a, ha, g, hg, h1, h2, rfl⟩
    exact ⟨a, ha, g, hg, by simp [h1, h2]⟩

theorem length_prod2 (X e : Ex) (h : e.2.length = X.2.length) :
    (prod2 X e).2.length = X.2.length := by
  simp [prod2, length_zipP, h]

theorem prod2_proj₁ (X e : Ex) (h : e.2.length = X.2.length) :
    Hm (prod2 X e).1 (prod2 X e).2 (· ∈ X.1) X.2 := by
  refine ⟨fun v => v.unpair.1, map_fst_zipP _ _ h.symm, fun f hf => ?_⟩
  obtain ⟨a, ha, g, _, _, h2, rfl⟩ := mem_prod2.mp hf
  simpa [map_fst_zipP _ _ h2] using ha

theorem prod2_proj₂ (X e : Ex) (h : e.2.length = X.2.length) :
    Hm (prod2 X e).1 (prod2 X e).2 (· ∈ e.1) e.2 := by
  refine ⟨fun v => v.unpair.2, map_snd_zipP _ _ h.symm, fun f hf => ?_⟩
  obtain ⟨a, _, g, hg, h1, h2, rfl⟩ := mem_prod2.mp hf
  simpa [map_snd_zipP _ _ h2, h1] using hg

theorem prod2_univ {b : List Fact} {hd : List ℕ} {X e : Ex}
    (H₁ : Hm b hd (· ∈ X.1) X.2) (H₂ : Hm b hd (· ∈ e.1) e.2) :
    Hm b hd (· ∈ (prod2 X e).1) (prod2 X e).2 := by
  obtain ⟨g₁, hg₁, hb₁⟩ := H₁
  obtain ⟨g₂, hg₂, hb₂⟩ := H₂
  refine ⟨fun v => Nat.pair (g₁ v) (g₂ v), ?_, fun f hf => ?_⟩
  · simp only [prod2, ← hg₁, ← hg₂, zipP_map]
  · refine mem_prod2.mpr ⟨_, hb₁ f hf, _, hb₂ f hf, rfl, by simp, ?_⟩
    simp [zipP_map]

/-! ### Iterated products -/

theorem foldl_len (L : List Ex) (X : Ex) (hL : ∀ e ∈ L, e.2.length = X.2.length) :
    (L.foldl prod2 X).2.length = X.2.length := by
  induction L generalizing X with
  | nil => rfl
  | cons e L ih =>
    have he := hL e (by simp)
    simp only [List.foldl_cons]
    rw [ih (prod2 X e) (fun e' he' => by rw [length_prod2 X e he]; exact hL e' (by simp [he']))]
    exact length_prod2 X e he

theorem foldl_proj (L : List Ex) (X : Ex) (hL : ∀ e ∈ L, e.2.length = X.2.length) :
    Hm (L.foldl prod2 X).1 (L.foldl prod2 X).2 (· ∈ X.1) X.2 ∧
      ∀ e ∈ L, Hm (L.foldl prod2 X).1 (L.foldl prod2 X).2 (· ∈ e.1) e.2 := by
  induction L generalizing X with
  | nil => exact ⟨⟨id, by simp, fun f hf => by simpa using hf⟩, by simp⟩
  | cons e L ih =>
    have he := hL e (by simp)
    have ih' := ih (prod2 X e)
      (fun e' he' => by rw [length_prod2 X e he]; exact hL e' (by simp [he']))
    simp only [List.foldl_cons]
    refine ⟨ih'.1.trans (prod2_proj₁ X e he), ?_⟩
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact ih'.1.trans (prod2_proj₂ X e' he)
    · exact ih'.2 e' he'

theorem foldl_univ {b : List Fact} {hd : List ℕ} (L : List Ex) (X : Ex)
    (H₀ : Hm b hd (· ∈ X.1) X.2) (H : ∀ e ∈ L, Hm b hd (· ∈ e.1) e.2) :
    Hm b hd (· ∈ (L.foldl prod2 X).1) (L.foldl prod2 X).2 := by
  induction L generalizing X with
  | nil => exact H₀
  | cons e L ih =>
    exact ih (prod2 X e) (prod2_univ H₀ (H e (by simp))) (fun e' he' => H e' (by simp [he']))

theorem foldl_sig (L : List Ex) (X : Ex) :
    ∀ f ∈ (L.foldl prod2 X).1, ∃ a ∈ X.1, f.1 = a.1 ∧ f.2.length = a.2.length := by
  induction L generalizing X with
  | nil => exact fun f hf => ⟨f, hf, rfl, rfl⟩
  | cons e L ih =>
    intro f hf
    obtain ⟨a, ha, h1, h2⟩ := ih (prod2 X e) f hf
    obtain ⟨a', ha', g, _, _, h2', rfl⟩ := mem_prod2.mp ha
    exact ⟨a', ha', h1, by rw [h2]; simp [length_zipP, h2']⟩

/-! ### Safety -/

/-- Every distinguished element occurs in some fact. -/
def Safe (P : Ex) : Prop := ∀ a ∈ P.2, ∃ f ∈ P.1, a ∈ f.2

theorem Safe.of_hm {b : List Fact} {hd : List ℕ} {P : Ex} (H : Hm b hd (· ∈ P.1) P.2)
    (hs : ∀ x ∈ hd, ∃ α ∈ b, x ∈ α.2) : Safe P := by
  obtain ⟨h, hh, hb⟩ := H
  intro a ha
  rw [← hh, List.mem_map] at ha
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨α, hα, hxα⟩ := hs x hx
  exact ⟨_, hb α hα, List.mem_map.mpr ⟨x, hxα, rfl⟩⟩

/-! ### The characterization -/

/-- A list structure represents a data example. -/
def Rep (s : Ex) (d : DataExample) : Prop := s.2 = d.2 ∧ ∀ f, f ∈ s.1 ↔ f ∈ d.1

theorem symmDiff_subset_of {α : Type*} {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    symmDiff A B ⊆ symmDiff A C := by
  intro e he
  rcases (Set.mem_symmDiff.mp he) with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · exact absurd (hAB hA) hB
  · exact Set.mem_symmDiff.mpr (Or.inr ⟨hBC hB, hA⟩)

section Main

variable (x : Instance) (posL : List Ex)

/-- The product of the canonical example of the input query with the positive examples. -/
def prodP : Ex := posL.foldl prod2 (x.query.body, x.query.head)

/-- The CQ whose canonical example is `prodP`. -/
def prodQ : CQ := ⟨(prodP x posL).2, (prodP x posL).1⟩

variable {x posL}

theorem gen_iff (hwf : x.WellFormed) (hpos₁ : ∀ s ∈ posL, ∃ d ∈ x.pos, Rep s d)
    (hpos₂ : ∀ d ∈ x.pos, ∃ s ∈ posL, Rep s d) :
    (∃ q', x.IsCodGeneralization q') ↔
      Safe (prodP x posL) ∧ ∀ d ∈ x.neg, ¬ Answers (prodQ x posL) d.1 d.2 := by
  set q := x.query with hq
  set P := prodP x posL with hP
  have hlen : ∀ s ∈ posL, s.2.length = (q.body, q.head).2.length := by
    intro s hs
    obtain ⟨d, hd, hrep⟩ := hpos₁ s hs
    rw [hrep.1, hwf.2.2 d (Finset.mem_union_left _ hd)]
    rfl
  obtain ⟨hproj₀, hprojE⟩ := foldl_proj posL (q.body, q.head) hlen
  -- every candidate maps to the product
  have hcand : ∀ q', x.GenCandidate q' → Hm q'.body q'.head (· ∈ P.1) P.2 := by
    intro q' ⟨_, hfit, hcont⟩
    apply foldl_univ
    · have hover : DB.Over x.schema q.body.toFinset := by
        intro f hf
        exact Or.inl ⟨f, List.mem_toFinset.mp hf, rfl⟩
      have hans : Answers q q.body.toFinset q.head :=
        ⟨id, by simp, fun α hα => by simpa using hα⟩
      exact Hm.mono (fun f hf => List.mem_toFinset.mp hf) (hcont _ hover _ hans)
    · intro s hs
      obtain ⟨d, hd, hrep⟩ := hpos₁ s hs
      have := hfit.1 d hd
      rw [answers_iff_hm] at this
      rw [hrep.1]
      exact this.mono fun f hf => (hrep.2 f).mpr hf
  -- the product query contains `q`
  have hcontP : Contained x.schema q (prodQ x posL) := by
    intro I _ a ha
    exact hproj₀.trans ha
  have hfitP : ∀ d ∈ x.pos, Answers (prodQ x posL) d.1 d.2 := by
    intro d hd
    obtain ⟨s, hs, hrep⟩ := hpos₂ d hd
    have := hprojE s hs
    rw [hrep.1] at this
    exact this.mono fun f hf => (hrep.2 f).mp hf
  have hcandP : x.GenCandidate (prodQ x posL) ↔
      Safe P ∧ ∀ d ∈ x.neg, ¬ Answers (prodQ x posL) d.1 d.2 := by
    constructor
    · rintro ⟨⟨_, _, hsafe⟩, ⟨_, hneg⟩, _⟩
      exact ⟨hsafe, hneg⟩
    · rintro ⟨hsafe, hneg⟩
      refine ⟨⟨?_, ?_, hsafe⟩, ⟨hfitP, hneg⟩, hcontP⟩
      · exact foldl_len posL _ hlen
      · intro f hf
        obtain ⟨a, ha, h1, h2⟩ := foldl_sig posL (q.body, q.head) f hf
        exact Or.inl ⟨a, ha, by rw [h1, h2]⟩
  rw [← hcandP]
  constructor
  · rintro ⟨q', hq', -⟩
    refine hcandP.mpr ⟨Safe.of_hm (hcand q' hq') hq'.1.2.2, fun d hd hans => ?_⟩
    exact hq'.2.1.2 d hd ((hcand q' hq').trans hans)
  · intro hP'
    refine ⟨prodQ x posL, hP', ?_⟩
    rintro ⟨q'', hq'', -, hlt⟩
    apply hlt
    apply symmDiff_subset_of
    · rintro e ⟨hov, hl, ha⟩
      exact ⟨hov, hl, hcontP _ hov _ ha⟩
    · rintro e ⟨hov, hl, ha⟩
      exact ⟨hov, hl, (hcand q'' hq'').trans ha⟩

end Main

end ProofQR
