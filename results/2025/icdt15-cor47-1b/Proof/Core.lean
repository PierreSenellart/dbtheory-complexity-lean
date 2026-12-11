import Problem

/-!
# The mathematical core: ⪯^cod-generalizations and the product query

Following ten Cate, Kolaitis, Lutz (Theorem 4.4 and Corollary 4.5, via the
most-specific fitting CQ of [CDFL23]): a ⪯^cod-generalization for `(q, E)` exists iff
the product of the canonical example `e_q` with the positive examples is (the canonical
example of) a safe CQ fitting the negative examples.
-/

namespace Proof

open Problem

/-- Injective encoding of product elements (lists of values) as variables. -/
def enc (l : List ℕ) : ℕ := Encodable.encode l

/-- Decoding of `enc`. -/
def dec (v : ℕ) : List ℕ := (Encodable.decode (α := List ℕ) v).getD []

@[simp] theorem dec_enc (l : List ℕ) : dec (enc l) = l := by
  simp [dec, enc]

theorem enc_injective : Function.Injective enc := by
  intro a b h
  have := congrArg dec h
  simpa using this

/-- Column `t` of a list of tuples. -/
def col (ls : List (List ℕ)) (t : ℕ) : List ℕ := ls.map fun l => l.getD t 0

/-- `fs` is a choice of one fact per positive example, matching the atom `α`. -/
def Match (α : Fact) (fs : List Fact) (ps : List DataExample) : Prop :=
  List.Forall₂ (fun f e => f ∈ e.1 ∧ f.1 = α.1 ∧ f.2.length = α.2.length) fs ps

/-- The product fact of an atom `α` and a matching choice `fs` of facts. -/
def prodFact (α : Fact) (fs : List Fact) : Fact :=
  (α.1, (List.range α.2.length).map fun t => enc (col (α.2 :: fs.map Prod.snd) t))

/-- The atoms of the product query. -/
noncomputable def prodAtoms (q : CQ) (ps : List DataExample) : List Fact :=
  q.body.flatMap fun α =>
    ((ps.map fun e => e.1.toList.filter
        (fun f => f.1 = α.1 ∧ f.2.length = α.2.length)).sections).map (prodFact α)

theorem mem_prodAtoms {q : CQ} {ps : List DataExample} {β : Fact} :
    β ∈ prodAtoms q ps ↔ ∃ α ∈ q.body, ∃ fs, Match α fs ps ∧ β = prodFact α fs := by
  simp only [prodAtoms, List.mem_flatMap, List.mem_map, List.mem_sections,
    List.forall₂_map_right_iff, Match, List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
  constructor
  · rintro ⟨α, hα, fs, hfs, rfl⟩
    exact ⟨α, hα, fs, hfs, rfl⟩
  · rintro ⟨α, hα, fs, hfs, rfl⟩
    exact ⟨α, hα, fs, hfs, rfl⟩

/-- The head of the product query. -/
def prodHead (q : CQ) (ps : List DataExample) : List ℕ :=
  (List.range q.head.length).map fun i => enc (col (q.head :: ps.map Prod.snd) i)

/-- The product query: its canonical example is `e_q × Π E⁺`. -/
noncomputable def qstar (q : CQ) (ps : List DataExample) : CQ :=
  ⟨prodHead q ps, prodAtoms q ps⟩

/-- Safety of a CQ. -/
def SafeQ (q : CQ) : Prop := ∀ x ∈ q.head, ∃ α ∈ q.body, x ∈ α.2

theorem range_map_getD (l : List ℕ) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h2]

theorem getD_col {ls : List (List ℕ)} {t j : ℕ} (hj : j < ls.length) :
    (col ls t).getD j 0 = (ls[j]).getD t 0 := by
  simp [col, List.getElem?_eq_getElem hj]

/-- (L1) The product query answers every positive example. -/
theorem answers_qstar_pos (q : CQ) (ps : List DataExample) (j : ℕ) (hj : j < ps.length)
    (hlen : (ps[j]).2.length = q.head.length) :
    Answers (qstar q ps) (ps[j]).1 (ps[j]).2 := by
  refine ⟨fun v => (dec v).getD (j + 1) 0, ?_, ?_⟩
  · simp only [qstar, prodHead, List.map_map]
    have : ∀ i, ((fun v => (dec v).getD (j + 1) 0) ∘
        fun i => enc (col (q.head :: ps.map Prod.snd) i)) i = (ps[j]).2.getD i 0 := by
      intro i
      simp only [Function.comp, dec_enc]
      rw [getD_col (by simpa using hj)]
      simp
    rw [List.map_congr_left (fun i _ => this i), ← hlen, range_map_getD]
  · intro β hβ
    obtain ⟨α, -, fs, hfs, rfl⟩ := mem_prodAtoms.mp hβ
    have hl := hfs.length_eq
    have hfj : fs[j]'(hl ▸ hj) ∈ (ps[j]).1 ∧ (fs[j]'(hl ▸ hj)).1 = α.1 ∧
        (fs[j]'(hl ▸ hj)).2.length = α.2.length := by
      have := List.forall₂_iff_get.mp hfs
      exact this.2 j (hl ▸ hj) hj
    obtain ⟨hmem, hsym, hln⟩ := hfj
    have : (α.1, ((List.range α.2.length).map fun t =>
        enc (col (α.2 :: fs.map Prod.snd) t)).map fun v => (dec v).getD (j + 1) 0) =
        fs[j]'(hl ▸ hj) := by
      rw [List.map_map]
      have h2 : ∀ t, ((fun v => (dec v).getD (j + 1) 0) ∘
          fun t => enc (col (α.2 :: fs.map Prod.snd) t)) t = (fs[j]'(hl ▸ hj)).2.getD t 0 := by
        intro t
        simp only [Function.comp, dec_enc]
        rw [getD_col (by simp; omega)]
        simp
      rw [List.map_congr_left (fun t _ => h2 t), ← hln, range_map_getD, ← hsym]
    simp only [prodFact]
    rw [this]
    exact hmem

/-- (L2) `q` is contained in the product query, on all instances. -/
theorem answers_qstar_of_answers (q : CQ) (ps : List DataExample) (I : DB) (a : List ℕ)
    (h : Answers q I a) : Answers (qstar q ps) I a := by
  obtain ⟨h, hhead, hbody⟩ := h
  refine ⟨fun v => h ((dec v).getD 0 0), ?_, ?_⟩
  · simp only [qstar, prodHead, List.map_map]
    have : ∀ i, ((fun v => h ((dec v).getD 0 0)) ∘
        fun i => enc (col (q.head :: ps.map Prod.snd) i)) i = h (q.head.getD i 0) := by
      intro i
      simp only [Function.comp, dec_enc]
      rw [getD_col (by simp)]
      simp
    rw [List.map_congr_left (fun i _ => this i), ← hhead]
    conv_rhs => rw [← range_map_getD q.head]
    simp
  · intro β hβ
    obtain ⟨α, hα, fs, -, rfl⟩ := mem_prodAtoms.mp hβ
    have : ((List.range α.2.length).map fun t =>
        enc (col (α.2 :: fs.map Prod.snd) t)).map (fun v => h ((dec v).getD 0 0)) =
        α.2.map h := by
      rw [List.map_map]
      have h2 : ∀ t, ((fun v => h ((dec v).getD 0 0)) ∘
          fun t => enc (col (α.2 :: fs.map Prod.snd) t)) t = h (α.2.getD t 0) := by
        intro t
        simp only [Function.comp, dec_enc]
        rw [getD_col (by simp)]
        simp
      rw [List.map_congr_left (fun t _ => h2 t)]
      conv_rhs => rw [← range_map_getD α.2]
      simp
    simp only [prodFact]
    rw [this]
    exact hbody α hα

/-- (L4) Composition of homomorphisms (Chandra–Merlin, easy direction). -/
theorem answers_trans {q₁ q₂ : CQ} {I : DB} {a : List ℕ}
    (h₁ : Answers q₁ q₂.body.toFinset q₂.head) (h₂ : Answers q₂ I a) : Answers q₁ I a := by
  obtain ⟨g, hg, hgb⟩ := h₁
  obtain ⟨h, hh, hhb⟩ := h₂
  refine ⟨h ∘ g, ?_, ?_⟩
  · rw [← List.map_map, hg, hh]
  · intro β hβ
    have := hgb β hβ
    rw [List.mem_toFinset] at this
    have := hhb _ this
    simpa [List.map_map] using this

theorem exists_hs {q' : CQ} :
    ∀ ps : List DataExample, (∀ e ∈ ps, Answers q' e.1 e.2) →
      ∃ hs : List (ℕ → ℕ), List.Forall₂ (fun h (e : DataExample) => q'.head.map h = e.2 ∧
        ∀ β ∈ q'.body, (β.1, β.2.map h) ∈ e.1) hs ps
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | e :: ps, H => by
    obtain ⟨h, hh⟩ := H e (by simp)
    obtain ⟨hs, hhs⟩ := exists_hs ps (fun e' he' => H e' (by simp [he']))
    exact ⟨h :: hs, List.Forall₂.cons hh hhs⟩

/-- (L3) A CQ answering `e_q` and all positive examples maps into the product. -/
theorem answers_into_qstar {q q' : CQ} {ps : List DataExample}
    (h0 : Answers q' q.body.toFinset q.head) (hpos : ∀ e ∈ ps, Answers q' e.1 e.2) :
    ∃ g : ℕ → ℕ, q'.head.map g = (qstar q ps).head ∧
      ∀ β ∈ q'.body, (β.1, β.2.map g) ∈ (qstar q ps).body := by
  obtain ⟨h0, hh0, hb0⟩ := h0
  obtain ⟨hs, hhs⟩ := exists_hs ps hpos
  have hlen := hhs.length_eq
  refine ⟨fun x => enc ((h0 :: hs).map fun h => h x), ?_, ?_⟩
  · have hk : q'.head.length = q.head.length := by rw [← hh0]; simp
    simp only [qstar, prodHead]
    apply List.ext_getElem
    · simp [hk]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      congr 1
      apply List.ext_getElem
      · simp [col, hlen]
      · intro j hj1 hj2
        simp only [List.getElem_map, col]
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [← hh0]
          simp [List.getElem?_eq_getElem (by simpa using h1 : i < q'.head.length)]
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_map]
          have hj : j < hs.length := by simpa using hj1
          have := (List.forall₂_iff_get.mp hhs).2 j hj (hlen ▸ hj)
          simp only [List.get_eq_getElem] at this
          rw [← this.1]
          simp [List.getElem?_eq_getElem (by simpa using h1 : i < q'.head.length)]
  · intro β hβ
    have hα : (β.1, β.2.map h0) ∈ q.body := by
      have := hb0 β hβ
      simpa using this
    refine mem_prodAtoms.mpr ⟨_, hα, hs.map fun h => (β.1, β.2.map h), ?_, ?_⟩
    · simp only [Match, List.forall₂_map_left_iff]
      refine hhs.imp ?_
      rintro h e ⟨-, hb⟩
      exact ⟨hb β hβ, by simp⟩
    · simp only [prodFact, List.length_map]
      congr 1
      apply List.ext_getElem
      · simp
      · intro t h1 h2
        simp only [List.getElem_map, List.getElem_range]
        congr 1
        apply List.ext_getElem
        · simp [col]
        · intro j hj1 hj2
          simp only [col, List.map_cons, List.map_map]
          have h1' : t < β.2.length := by simpa using h1
          cases j with
          | zero => simp [List.getElem?_eq_getElem h1']
          | succ j =>
            simp [List.getElem?_eq_getElem h1']

/-- A CQ is answered by its own canonical example. -/
theorem answers_self (q : CQ) : Answers q q.body.toFinset q.head :=
  ⟨id, by simp, fun α hα => by simpa using hα⟩

theorem over_body (x : Instance) : DB.Over x.schema x.query.body.toFinset := by
  intro f hf
  rw [List.mem_toFinset] at hf
  exact Or.inl ⟨f, hf, rfl⟩

/-- **The characterization.** For any list `ps` enumerating the positive examples, the
input is a yes-instance iff it has at most `b` examples, is well formed, and the product
query is safe and fits the negative examples. -/
theorem isYes_iff (b : Param) (x : Instance) (ps : List DataExample)
    (hps : ∀ e, e ∈ ps ↔ e ∈ x.pos) :
    IsYes b x ↔ x.pos.card + x.neg.card ≤ b ∧ x.WellFormed ∧
      SafeQ (qstar x.query ps) ∧ ∀ e ∈ x.neg, ¬ Answers (qstar x.query ps) e.1 e.2 := by
  constructor
  · rintro ⟨hb, hwf, q', ⟨hcq, ⟨hfp, hfn⟩, hcont⟩, -⟩
    refine ⟨hb, hwf, ?_, ?_⟩
    · have h0 := hcont _ (over_body x) _ (answers_self x.query)
      obtain ⟨g, hg, hgb⟩ := answers_into_qstar h0 (fun e he => hfp e ((hps e).mp he))
      intro v hv
      rw [← hg, List.mem_map] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      obtain ⟨β, hβ, hyβ⟩ := hcq.2.2 y hy
      exact ⟨_, hgb β hβ, List.mem_map_of_mem hyβ⟩
    · intro e he hans
      have h0 := hcont _ (over_body x) _ (answers_self x.query)
      obtain ⟨g, hg, hgb⟩ := answers_into_qstar h0 (fun e he => hfp e ((hps e).mp he))
      refine hfn e he (answers_trans ⟨g, hg, fun β hβ => ?_⟩ hans)
      rw [List.mem_toFinset]
      exact hgb β hβ
  · rintro ⟨hb, hwf, hsafe, hneg⟩
    have hcand : x.GenCandidate (qstar x.query ps) := by
      refine ⟨⟨?_, ?_, hsafe⟩, ⟨?_, hneg⟩, ?_⟩
      · simp [qstar, prodHead, Instance.arity]
      · intro β hβ
        obtain ⟨α, hα, fs, -, rfl⟩ := mem_prodAtoms.mp hβ
        exact Or.inl ⟨α, hα, by simp [prodFact]⟩
      · intro e he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hps e).mpr he)
        exact answers_qstar_pos _ _ j hj
          (hwf.2.2 _ (Finset.mem_union_left _ ((hps _).mp (List.getElem_mem hj))))
      · intro I _ a ha
        exact answers_qstar_of_answers _ _ _ _ ha
    refine ⟨hb, hwf, qstar x.query ps, hcand, ?_⟩
    rintro ⟨q'', ⟨-, ⟨hfp, -⟩, hcont⟩, -, hnot⟩
    apply hnot
    intro e he
    have h0 := hcont _ (over_body x) _ (answers_self x.query)
    obtain ⟨g, hg, hgb⟩ := answers_into_qstar h0 (fun e he => hfp e ((hps e).mp he))
    rw [Set.mem_symmDiff] at he ⊢
    rcases he with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · exact absurd ⟨he1.1, he1.2.1, answers_qstar_of_answers _ _ _ _ he1.2.2⟩ he2
    · refine Or.inr ⟨⟨he1.1, he1.2.1, answers_trans ⟨g, hg, fun β hβ => ?_⟩ he1.2.2⟩, he2⟩
      rw [List.mem_toFinset]
      exact hgb β hβ

end Proof

namespace Proof

open Problem

/-! ### Column forms -/

theorem safeQ_qstar_iff (q : CQ) (ps : List DataExample) :
    SafeQ (qstar q ps) ↔ ∀ i < q.head.length, ∃ α ∈ q.body, ∃ fs, Match α fs ps ∧
      ∃ t < α.2.length, col (α.2 :: fs.map Prod.snd) t = col (q.head :: ps.map Prod.snd) i := by
  unfold SafeQ
  simp only [qstar, prodHead, List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · intro h i hi
    obtain ⟨β, hβ, hv⟩ := h _ i hi rfl
    obtain ⟨α, hα, fs, hfs, rfl⟩ := mem_prodAtoms.mp hβ
    simp only [prodFact, List.mem_map, List.mem_range] at hv
    obtain ⟨t, ht, e⟩ := hv
    exact ⟨α, hα, fs, hfs, t, ht, enc_injective e⟩
  · rintro h v i hi rfl
    obtain ⟨α, hα, fs, hfs, t, ht, e⟩ := h i hi
    refine ⟨prodFact α fs, mem_prodAtoms.mpr ⟨α, hα, fs, hfs, rfl⟩, ?_⟩
    simp only [prodFact, List.mem_map, List.mem_range]
    exact ⟨t, ht, by rw [e]⟩

theorem answers_qstar_iff (q : CQ) (ps : List DataExample) (I : DB) (a : List ℕ) :
    Answers (qstar q ps) I a ↔ a.length = q.head.length ∧
      ∃ H : List ℕ → ℕ, (∀ i < q.head.length, H (col (q.head :: ps.map Prod.snd) i) = a.getD i 0) ∧
        ∀ α ∈ q.body, ∀ fs, Match α fs ps →
          (α.1, (List.range α.2.length).map fun t => H (col (α.2 :: fs.map Prod.snd) t)) ∈ I := by
  constructor
  · rintro ⟨h, hh, hb⟩
    have hl : a.length = q.head.length := by rw [← hh]; simp [qstar, prodHead]
    refine ⟨hl, h ∘ enc, fun i hi => ?_, fun α hα fs hfs => ?_⟩
    · rw [← hh]
      simp only [qstar, prodHead, List.map_map]
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      simp
    · have := hb _ (mem_prodAtoms.mpr ⟨α, hα, fs, hfs, rfl⟩)
      simp only [prodFact, List.map_map] at this
      exact this
  · rintro ⟨hl, H, hh, hb⟩
    refine ⟨fun v => H (dec v), ?_, fun β hβ => ?_⟩
    · apply List.ext_getElem
      · simp [qstar, prodHead, hl]
      · intro i h1 h2
        have hi : i < q.head.length := by simpa [qstar, prodHead] using h1
        simp only [qstar, prodHead, List.getElem_map, List.getElem_range, dec_enc]
        rw [hh i hi, List.getD_eq_getElem _ _ h2]
    · obtain ⟨α, hα, fs, hfs, rfl⟩ := mem_prodAtoms.mp hβ
      have := hb α hα fs hfs
      simp only [prodFact, List.map_map]
      convert this using 3
      funext t
      simp

/-- Lists matching `List.ofFn P` are `List.ofFn F` for a matching family `F`. -/
theorem match_ofFn {m : ℕ} (α : Fact) (P : Fin m → DataExample) (fs : List Fact) :
    Match α fs (List.ofFn P) ↔ ∃ F : Fin m → Fact, fs = List.ofFn F ∧
      ∀ j, F j ∈ (P j).1 ∧ (F j).1 = α.1 ∧ (F j).2.length = α.2.length := by
  unfold Match
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hl, h⟩
    simp only [List.length_ofFn] at hl
    refine ⟨fun j => fs.get ⟨j, by omega⟩, ?_, fun j => ?_⟩
    · apply List.ext_get
      · simp [hl]
      · intro n h1 h2; simp
    · have := h j (by omega) (by simp)
      simpa using this
  · rintro ⟨F, rfl, hF⟩
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    simpa using hF ⟨i, by simpa using h1⟩

theorem col_ofFn {m : ℕ} (l : List ℕ) (L : Fin m → List ℕ) (t : ℕ) :
    col (l :: (List.ofFn L)) t = l.getD t 0 :: List.ofFn fun j => (L j).getD t 0 := by
  simp [col, List.map_ofFn]
  rfl

end Proof
