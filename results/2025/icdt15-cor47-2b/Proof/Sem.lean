import Problem

/-!
# Semantics of ⪯^cod-generalizations

Pure (logic-free) facts about the concrete problem of `Problem.lean`:

* `contained_iff_hom`: the Chandra–Merlin theorem in the form needed here;
* `isCodGeneralization_iff`: Theorem 4.4(1) of the paper combined with the product
  characterization of most-specific fitting CQs: `q'` is a ⪯^cod-generalization for `(q, E)`
  iff it is a candidate, fits `E`, contains `q`, and the direct product of the canonical
  example of `q` with the positive examples maps homomorphically to the canonical example of
  `q'` (`ProdHom`).
-/

namespace Problem

open Classical

/-- A homomorphism from the CQ `q₂` to the CQ `q₁` (between their canonical examples): a
renaming of variables sending every atom of `q₂` to an atom of `q₁` and the head of `q₂` to
the head of `q₁`. -/
def CQHom (q₂ q₁ : CQ) : Prop :=
  ∃ g : ℕ → ℕ, (∀ β ∈ q₂.body, (β.1, β.2.map g) ∈ q₁.body) ∧ q₂.head.map g = q₁.head

theorem CQHom.trans {q₁ q₂ q₃ : CQ} (h₁ : CQHom q₁ q₂) (h₂ : CQHom q₂ q₃) : CQHom q₁ q₃ := by
  obtain ⟨g₁, hb₁, hh₁⟩ := h₁
  obtain ⟨g₂, hb₂, hh₂⟩ := h₂
  refine ⟨g₂ ∘ g₁, fun β hβ => ?_, ?_⟩
  · have := hb₂ _ (hb₁ β hβ)
    simpa [List.map_map] using this
  · rw [← List.map_map, hh₁, hh₂]

/-- The canonical database of a CQ: its atoms, read as facts. -/
def CQ.canon (q : CQ) : DB := q.body.toFinset

theorem head_mem_eval_canon (q : CQ) : q.head ∈ q.eval q.canon :=
  ⟨id, fun α hα => by simpa [CQ.canon] using hα, by simp⟩

/-- Chandra–Merlin: `q₁ ⊆ q₂` iff there is a homomorphism from `q₂` to `q₁`. -/
theorem contained_iff_hom {q₁ q₂ : CQ} : Contained q₁ q₂ ↔ CQHom q₂ q₁ := by
  constructor
  · intro h
    obtain ⟨g, hb, hh⟩ := h q₁.canon (head_mem_eval_canon q₁)
    exact ⟨g, fun β hβ => by simpa [CQ.canon] using hb β hβ, hh⟩
  · rintro ⟨g, hb, hh⟩ I a ⟨h, hI, rfl⟩
    refine ⟨h ∘ g, fun β hβ => ?_, ?_⟩
    · have := hI _ (hb β hβ)
      simpa [List.map_map] using this
    · rw [← List.map_map, hh]

theorem den_subset_of_contained {q₁ q₂ : CQ} (h : Contained q₁ q₂) : q₁.den ⊆ q₂.den :=
  fun e he => h e.1 he

theorem safe_of_hom {q₂ q₁ : CQ} (h : CQHom q₂ q₁) (hs : q₂.Safe) : q₁.Safe := by
  obtain ⟨g, hb, hh⟩ := h
  intro y hy
  rw [← hh, List.mem_map] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨β, hβ, hzβ⟩ := hs z hz
  exact ⟨_, hb β hβ, List.mem_map_of_mem hzβ⟩

/-! ## The product -/

variable {n : ℕ}

/-- The arguments of the product of an atom `α` with facts `fs i` (of the same relation
symbol): the `k`-th argument is the tuple of the `k`-th arguments. -/
def prodArgs (α : Atom) (fs : Fin n → Fact) : List (ℕ × (Fin n → ℕ)) :=
  (List.range α.2.length).map fun k => (α.2.getD k 0, fun i => (fs i).2.getD k 0)

/-- The answer tuple of the product of the canonical example of `q` with the examples
`ex i`. -/
def prodHead (q : CQ) (ex : Fin n → DataExample) : List (ℕ × (Fin n → ℕ)) :=
  (List.range q.head.length).map fun m => (q.head.getD m 0, fun i => (ex i).2.getD m 0)

/-- A homomorphism from the direct product of the canonical example of `q` with the examples
`ex i` to the canonical example of `q'`. Product elements are pairs (a variable of `q`, a
tuple of values of the examples). -/
def ProdHom (q : CQ) (ex : Fin n → DataExample) (q' : CQ) : Prop :=
  ∃ g : ℕ × (Fin n → ℕ) → ℕ,
    (∀ α ∈ q.body, ∀ fs : Fin n → Fact, (∀ i, fs i ∈ (ex i).1) →
      (∀ i, relSym (fs i) = relSym α) → (α.1, (prodArgs α fs).map g) ∈ q'.body) ∧
    (prodHead q ex).map g = q'.head

/-- Injective coding of product elements as numbers. -/
def penc (p : ℕ × (Fin n → ℕ)) : ℕ := Nat.pair p.1 (Encodable.encode (List.ofFn p.2))

theorem penc_injective : Function.Injective (penc (n := n)) := by
  rintro ⟨a, v⟩ ⟨b, w⟩ h
  unfold penc at h
  have h1 := Nat.pair_eq_pair.mp h
  have h2 : List.ofFn v = List.ofFn w := Encodable.encode_injective h1.2
  simp only [Prod.mk.injEq]
  exact ⟨h1.1, List.ofFn_injective h2⟩

/-- The facts of the examples that may be multiplied with the atom `α`. -/
noncomputable def factChoices (ex : Fin n → DataExample) (α : Atom) : Finset (Fin n → Fact) :=
  Fintype.piFinset fun i => (ex i).1.filter fun f => relSym f = relSym α

theorem mem_factChoices {ex : Fin n → DataExample} {α : Atom} {fs : Fin n → Fact} :
    fs ∈ factChoices ex α ↔ ∀ i, fs i ∈ (ex i).1 ∧ relSym (fs i) = relSym α := by
  simp [factChoices, Fintype.mem_piFinset]

/-- The product of the canonical example of `q` with the examples `ex i`, as a CQ. -/
noncomputable def prodCQ (q : CQ) (ex : Fin n → DataExample) : CQ where
  head := (prodHead q ex).map penc
  body := q.body.flatMap fun α =>
    (factChoices ex α).toList.map fun fs => (α.1, (prodArgs α fs).map penc)

theorem mem_prodCQ_body {q : CQ} {ex : Fin n → DataExample} {β : Atom} :
    β ∈ (prodCQ q ex).body ↔ ∃ α ∈ q.body, ∃ fs : Fin n → Fact,
      (∀ i, fs i ∈ (ex i).1 ∧ relSym (fs i) = relSym α) ∧
        β = (α.1, (prodArgs α fs).map penc) := by
  simp only [prodCQ, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_factChoices]
  constructor
  · rintro ⟨α, hα, fs, hfs, rfl⟩
    exact ⟨α, hα, fs, hfs, rfl⟩
  · rintro ⟨α, hα, fs, hfs, rfl⟩
    exact ⟨α, hα, fs, hfs, rfl⟩

theorem prodHom_iff_hom (q : CQ) (ex : Fin n → DataExample) (q' : CQ) :
    ProdHom q ex q' ↔ CQHom (prodCQ q ex) q' := by
  constructor
  · rintro ⟨g, hb, hh⟩
    refine ⟨g ∘ Function.invFun penc, fun β hβ => ?_, ?_⟩
    · obtain ⟨α, hα, fs, hfs, rfl⟩ := mem_prodCQ_body.mp hβ
      have := hb α hα fs (fun i => (hfs i).1) (fun i => (hfs i).2)
      simpa [List.map_map, Function.comp_def,
        Function.leftInverse_invFun penc_injective _] using this
    · simpa [prodCQ, List.map_map, Function.comp_def,
        Function.leftInverse_invFun penc_injective _] using hh
  · rintro ⟨g, hb, hh⟩
    refine ⟨g ∘ penc, fun α hα fs hfs hrs => ?_, ?_⟩
    · have := hb _ (mem_prodCQ_body.mpr ⟨α, hα, fs, fun i => ⟨hfs i, hrs i⟩, rfl⟩)
      simpa [List.map_map] using this
    · simpa [prodCQ, List.map_map] using hh

theorem length_eq_of_relSym {f g : ℕ × List ℕ} (h : relSym f = relSym g) :
    f.2.length = g.2.length := by
  simp only [relSym, Prod.mk.injEq] at h
  exact h.2

theorem name_eq_of_relSym {f g : ℕ × List ℕ} (h : relSym f = relSym g) : f.1 = g.1 := by
  simp only [relSym, Prod.mk.injEq] at h
  exact h.1

theorem range_map_getD (l : List ℕ) (m : ℕ) (hm : l.length = m) :
    (List.range m).map (fun k => l.getD k 0) = l := by
  subst hm
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- A CQ `q''` that fits the positive examples and contains `q` maps homomorphically to the
product. -/
theorem hom_to_prod {q q'' : CQ} {ex : Fin n → DataExample}
    (hfit : ∀ i, (ex i).2 ∈ q''.eval (ex i).1) (hc : Contained q q'') :
    CQHom q'' (prodCQ q ex) := by
  choose g hgb hgh using hfit
  obtain ⟨g₀, hb₀, hh₀⟩ := contained_iff_hom.mp hc
  refine ⟨fun z => penc (g₀ z, fun i => g i z), fun β hβ => ?_, ?_⟩
  · refine mem_prodCQ_body.mpr ⟨(β.1, β.2.map g₀), hb₀ β hβ, fun i => (β.1, β.2.map (g i)),
      fun i => ⟨hgb i β hβ, by simp [relSym]⟩, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    apply List.ext_getElem (by simp [prodArgs])
    intro k h1 h2
    simp only [List.length_map] at h1
    simp only [prodArgs, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
    congr 2
    · simp
    · funext i
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
      simp
  · simp only [prodCQ]
    have hlen : q.head.length = q''.head.length := by rw [← hh₀, List.length_map]
    apply List.ext_getElem (by simp [prodHead, hlen])
    intro m h1 h2
    simp only [List.length_map] at h1
    simp only [prodHead, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 2
    · simp only [← hh₀, List.getElem_map]
    · funext i
      rw [List.getD_eq_getElem _ _ (by rw [← hgh i]; simpa using h1)]
      simp only [← hgh i, List.getElem_map]

/-- The product maps homomorphically to the canonical example of `q`. -/
theorem prod_hom_to_q (q : CQ) (ex : Fin n → DataExample) : CQHom (prodCQ q ex) q := by
  refine ⟨fun y => (Function.invFun (penc (n := n)) y).1, ?_, ?_⟩
  intro β hβ
  · obtain ⟨α, hα, fs, hfs, rfl⟩ := mem_prodCQ_body.mp hβ
    simp only [List.map_map, Function.comp_def, Function.leftInverse_invFun penc_injective _]
    convert hα using 1
    simp only [prodArgs, List.map_map, Function.comp_def]
    rw [range_map_getD α.2 _ rfl]
  · simp only [prodCQ, prodHead, List.map_map, Function.comp_def,
      Function.leftInverse_invFun penc_injective _]
    exact range_map_getD q.head _ rfl

/-- The product fits each example `ex i` (as a positive example). -/
theorem prod_fits (q : CQ) (ex : Fin n → DataExample) (q' : CQ) (hq' : CQHom q' (prodCQ q ex))
    (hfit : ∀ i, (ex i).2 ∈ q'.eval (ex i).1) (i : Fin n) :
    (ex i).2 ∈ (prodCQ q ex).eval (ex i).1 := by
  refine ⟨fun y => (Function.invFun (penc (n := n)) y).2 i, fun β hβ => ?_, ?_⟩
  · obtain ⟨α, hα, fs, hfs, rfl⟩ := mem_prodCQ_body.mp hβ
    simp only [List.map_map, Function.comp_def, Function.leftInverse_invFun penc_injective _]
    convert (hfs i).1 using 1
    have hl := length_eq_of_relSym (hfs i).2
    simp only [prodArgs, List.map_map, Function.comp_def]
    rw [range_map_getD (fs i).2 _ hl, ← name_eq_of_relSym (hfs i).2]
  · obtain ⟨G, -, hG⟩ := hq'
    obtain ⟨h, -, hh⟩ := hfit i
    -- the head of the product is the image of the head of `q'`
    have key : (prodCQ q ex).head = (prodCQ q ex).head := rfl
    simp only [prodCQ, prodHead, List.map_map, Function.comp_def,
      Function.leftInverse_invFun penc_injective _]
    have hlen : (ex i).2.length = q.head.length := by
      have h1 := congrArg List.length hG
      have h2 := congrArg List.length hh
      simp only [prodCQ, prodHead, List.length_map, List.length_range] at h1 h2
      omega
    exact range_map_getD (ex i).2 _ hlen

/-! ## The characterization -/

theorem eval_of_fits_pos {q : CQ} {E : Examples} (h : Fits q E) {e : DataExample}
    (he : e ∈ E.pos) : e.2 ∈ q.eval e.1 := h.1 e he

theorem codLE_of_contained {q q₁ q₂ : CQ} (h₁ : Contained q q₁) (h₂ : Contained q q₂)
    (h : Contained q₁ q₂) : CodLE q q₁ q₂ := by
  intro e he
  have d₁ := den_subset_of_contained h₁
  have d₂ := den_subset_of_contained h₂
  have d := den_subset_of_contained h
  rcases he with ⟨hq, hq1⟩ | ⟨hq1, hq⟩
  · exact absurd (d₁ hq) hq1
  · exact Or.inr ⟨d hq1, hq⟩

/-- **Characterization of ⪯^cod-generalizations** (Theorem 4.4(1) with the product
characterization of most-specific fitting CQs). The examples `ex i` enumerate `E⁺`, possibly
with repetitions. -/
theorem isCodGeneralization_iff (q : CQ) (E : Examples) (q' : CQ) (ex : Fin n → DataExample)
    (hex : ∀ e, e ∈ E.pos ↔ ∃ i, ex i = e) :
    IsCodGeneralization q E q' ↔
      Candidate q E q' ∧ Fits q' E ∧ Contained q q' ∧ ProdHom q ex q' := by
  have hexi : ∀ i, ex i ∈ E.pos := fun i => (hex _).mpr ⟨i, rfl⟩
  constructor
  · rintro ⟨hcand, ⟨hfit, hc⟩, hmin⟩
    refine ⟨hcand, hfit, hc, ?_⟩
    rw [prodHom_iff_hom]
    by_contra hno
    apply hmin
    have hq'P : CQHom q' (prodCQ q ex) :=
      hom_to_prod (fun i => hfit.1 _ (hexi i)) hc
    have hPq : CQHom (prodCQ q ex) q := prod_hom_to_q q ex
    have hcP : Contained q (prodCQ q ex) := contained_iff_hom.mpr hPq
    have hPq' : Contained (prodCQ q ex) q' := contained_iff_hom.mpr hq'P
    refine ⟨prodCQ q ex, ⟨safe_of_hom hq'P hcand.1, ?_, ?_⟩, ⟨⟨?_, ?_⟩, hcP⟩, ?_, ?_⟩
    · simp [CQ.arity, prodCQ, prodHead]
    · rintro s ⟨β, hβ, rfl⟩
      obtain ⟨α, hα, fs, -, rfl⟩ := mem_prodCQ_body.mp hβ
      left
      exact ⟨α, hα, by simp [relSym, prodArgs]⟩
    · intro e he
      obtain ⟨i, rfl⟩ := (hex e).mp he
      exact prod_fits q ex q' hq'P (fun i => hfit.1 _ (hexi i)) i
    · intro e he hP
      exact hfit.2 e he (hPq' e.1 hP)
    · exact codLE_of_contained hcP hc hPq'
    · intro hle
      have hn : ¬ Contained q' (prodCQ q ex) := fun h => hno (contained_iff_hom.mp h)
      simp only [Contained, Set.subset_def, not_forall] at hn
      obtain ⟨I, t, ht, htP⟩ := hn
      have hq : (I, t) ∉ q.den := fun h => htP (hcP I h)
      have : (I, t) ∈ symmDiff q.den q'.den := Or.inr ⟨ht, hq⟩
      rcases hle this with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hq h1
      · exact htP h1
  · rintro ⟨hcand, hfit, hc, hP⟩
    refine ⟨hcand, ⟨hfit, hc⟩, ?_⟩
    rintro ⟨q'', -, ⟨hfit'', hc''⟩, -, hlt⟩
    apply hlt
    have h1 : CQHom q'' (prodCQ q ex) := hom_to_prod (fun i => hfit''.1 _ (hexi i)) hc''
    have h2 : CQHom (prodCQ q ex) q' := (prodHom_iff_hom q ex q').mp hP
    exact codLE_of_contained hc hc'' (contained_iff_hom.mpr (h1.trans h2))

end Problem

namespace Problem

theorem prodHom_zero (q : CQ) (ex : Fin 0 → DataExample) (q' : CQ) :
    ProdHom q ex q' ↔ CQHom q q' := by
  have hfun : ∀ v w : Fin 0 → ℕ, v = w := fun v w => funext fun i => i.elim0
  have key : ∀ (g : ℕ → ℕ) (l : List ℕ), (List.range l.length).map
      (fun k => g (l.getD k 0)) = l.map g := by
    intro g l
    rw [← range_map_getD l l.length rfl, List.map_map]
    simp only [range_map_getD l l.length rfl, List.length_map]
    rfl
  constructor
  · rintro ⟨g, hb, hh⟩
    refine ⟨fun z => g (z, Fin.elim0), fun β hβ => ?_, ?_⟩
    · have := hb β hβ Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
      convert this using 2
      simp only [prodArgs, List.map_map, Function.comp_def]
      rw [← key]
      congr 1
      funext k
      congr 2
      exact hfun _ _
    · rw [← hh, prodHead, List.map_map, ← key]
      congr 1
      funext m
      simp only [Function.comp_apply]
      congr 2
      exact hfun _ _
  · rintro ⟨g, hb, hh⟩
    refine ⟨fun p => g p.1, fun α hα fs _ _ => ?_, ?_⟩
    · have := hb α hα
      convert this using 2
      simp only [prodArgs, List.map_map, Function.comp_def]
      exact key g α.2
    · rw [← hh, prodHead, List.map_map]
      exact key g q.head

end Problem
