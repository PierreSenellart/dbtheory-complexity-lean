import Proof.Concrete

/-!
# The problem read on structures

For a structure `B` of the vocabulary `Spec.L`, the facts of an example element `e` are read as
atoms with values in `B` (`FactsB`), and its tuple as a list of elements (`RepTupB`). `AbsYes B`
restates `IsYes'` on these data, and `Rep B x` makes `IsYes' x` and `AbsYes B` equivalent.
-/

namespace EDF
open Problem Spec FirstOrder Language

section Defs
variable {B : Type} [L.Structure B]

/-- The fact element `a` carries the atom `f`, whose values are elements. -/
def RepFactB (a : B) (f : GAtom B) : Prop :=
  (∃ n, rk n = f.1 ∧ EFSym a n) ∧ (∀ n, EFSym a n → rk n = f.1) ∧
  (∀ i w, f.2[i]? = some w → ∃ n, rk n = i ∧ EFArg a n w) ∧
  (∀ n w, EFArg a n w → f.2[rk n]? = some w)

/-- The example element `e` carries the tuple `t`. -/
def RepTupB (e : B) (t : List B) : Prop :=
  (∀ i w, t[i]? = some w → ∃ n, rk n = i ∧ EFTup e n w) ∧
  (∀ n w, EFTup e n w → t[rk n]? = some w)

/-- The atoms of the facts of the example element `e`. -/
def FactsB (e : B) : Set (GAtom B) := {f | ∃ a, EFFactOf a e ∧ RepFactB a f}

/-- Positive example elements. -/
def IsPosB (e : B) : Prop := EFEx e ∧ ¬ EFQuery e ∧ EFPos e

/-- Negative example elements. -/
def IsNegB (e : B) : Prop := EFEx e ∧ ¬ EFQuery e ∧ ¬ EFPos e

variable (B) in
/-- The distance bound of a structure. -/
noncomputable def boundB : ℕ := Nat.card {b : B // EFBnd b}

end Defs

open Classical in
/-- **The problem on structures**: a core `C₁` of the query example, and a core `Q` whose
variables are the elements (the variables of the query) or fresh numbers, at distance at most
the bound, using relation symbols and arities of the instance, and fitting the examples. -/
def AbsYes (B : Type) [L.Structure B] : Prop :=
  ∃ (q0 : B) (t0 : List B) (C₁ : Finset (GAtom B)) (Q : Finset (GAtom (B ⊕ ℕ))),
    EFEx q0 ∧ EFQuery q0 ∧ RepTupB q0 t0 ∧
    (↑C₁ ⊆ FactsB q0) ∧ GHomTo (FactsB q0) t0 ↑C₁ t0 ∧ GIsCore (↑C₁ : Set (GAtom B)) t0 ∧
    GIsCore (↑Q : Set (GAtom (B ⊕ ℕ))) (t0.map Sum.inl) ∧
    (∀ v ∈ t0, Sum.inl v ∈ gadom (↑Q : Set (GAtom (B ⊕ ℕ)))) ∧
    (∀ f ∈ Q, ∃ (e : B) (g : GAtom B), EFEx e ∧ g ∈ FactsB e ∧ g.1 = f.1 ∧ g.2.length = f.2.length) ∧
    (symmDiff (C₁.image (gmap Sum.inl)) Q).card ≤ boundB B ∧
    (∀ (e : B) (t : List B), IsPosB e → RepTupB e t → GHomTo (↑Q : Set (GAtom (B ⊕ ℕ))) (t0.map Sum.inl)
      (FactsB e) t) ∧
    (∀ (e : B) (t : List B), IsNegB e → RepTupB e t → ¬ GHomTo (↑Q : Set (GAtom (B ⊕ ℕ))) (t0.map Sum.inl)
      (FactsB e) t)

section Defs2
variable {B : Type} [L.Structure B]

theorem repFactB_unique {a : B} {f f' : GAtom B} (h : RepFactB a f) (h' : RepFactB a f') :
    f = f' := by
  obtain ⟨⟨n, hn, hs⟩, -, h3, h4⟩ := h
  obtain ⟨-, h2', h3', h4'⟩ := h'
  refine Prod.ext (by rw [← hn, h2' n hs]) (List.ext_getElem? fun i => ?_)
  cases hfi : f.2[i]? with
  | some w =>
    obtain ⟨m, rfl, hm⟩ := h3 _ _ hfi
    exact (h4' _ _ hm).symm
  | none =>
    cases hfi' : f'.2[i]? with
    | none => rfl
    | some w =>
      obtain ⟨m, rfl, hm⟩ := h3' _ _ hfi'
      rw [h4 _ _ hm] at hfi
      cases hfi

theorem repTupB_unique {e : B} {t t' : List B} (h : RepTupB e t) (h' : RepTupB e t') :
    t = t' := by
  obtain ⟨h3, h4⟩ := h
  obtain ⟨h3', h4'⟩ := h'
  refine List.ext_getElem? fun i => ?_
  cases hfi : t[i]? with
  | some w =>
    obtain ⟨m, rfl, hm⟩ := h3 _ _ hfi
    exact (h4' _ _ hm).symm
  | none =>
    cases hfi' : t'[i]? with
    | none => rfl
    | some w =>
      obtain ⟨m, rfl, hm⟩ := h3' _ _ hfi'
      rw [h4 _ _ hm] at hfi
      cases hfi

theorem repFactB_of_repFact {a : B} {g : Atom} {val : ℕ → B} (h : RepFact a g val) :
    RepFactB a (gmap val g) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i w hi => ?_, fun n w hw => ?_⟩
  · simp only [gmap_snd, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨v, hv, rfl⟩ := hi
    exact h3 i v hv
  · obtain ⟨v, hv, rfl⟩ := h4 n w hw
    simp [hv]

theorem repTupB_of_repTup {e : B} {t : List ℕ} {val : ℕ → B} (h : RepTup e t val) :
    RepTupB e (t.map val) := by
  obtain ⟨h3, h4⟩ := h
  refine ⟨fun i w hi => ?_, fun n w hw => ?_⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨v, hv, rfl⟩ := hi
    exact h3 i v hv
  · obtain ⟨v, hv, rfl⟩ := h4 n w hw
    simp [hv]

end Defs2

/-! ### The examples of a represented instance -/

section Rep
variable {B : Type} [L.Structure B]

theorem gvals_eq_vals (D : DataExample) :
    gvals (↑D.facts.toFinset : Set Atom) D.tuple = ↑(vals D) := by
  ext v
  simp [gvals, gadom, vals, adom]

theorem factsB_of_repEx {e : B} {D : DataExample} {val : ℕ → B} (h : RepEx e D val) :
    FactsB e = gmap val '' (↑D.facts.toFinset : Set Atom) := by
  ext f
  constructor
  · rintro ⟨a, ha, hf⟩
    obtain ⟨g, hg, hr⟩ := h.2.1 a ha
    exact ⟨g, by simpa using hg, repFactB_unique (repFactB_of_repFact hr) hf⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨a, ha, hr⟩ := h.1 g (by simpa using hg)
    exact ⟨a, ha, repFactB_of_repFact hr⟩

theorem repTupB_iff_of_repEx {e : B} {D : DataExample} {val : ℕ → B} (h : RepEx e D val)
    {t : List B} : RepTupB e t ↔ t = D.tuple.map val :=
  ⟨fun ht => repTupB_unique ht (repTupB_of_repTup h.2.2.1),
    fun ht => ht ▸ repTupB_of_repTup h.2.2.1⟩

theorem injOn_of_repEx {e : B} {D : DataExample} {val : ℕ → B} (h : RepEx e D val) :
    Set.InjOn val (gvals (↑D.facts.toFinset : Set Atom) D.tuple) := by
  rw [gvals_eq_vals]; exact h.2.2.2

end Rep

/-! ### The bridge -/

section Bridge
variable {B : Type} [L.Structure B] [Finite B]

open Classical in
theorem isYes'_iff_absYes {x : Instance} (hx : Rep B x) : IsYes' x ↔ AbsYes B := by
  obtain ⟨hwf, -, hbnd, exE, valE, hex, hrep⟩ := id hx
  have h0 : 0 < (exs x).length := by simp [exs]
  have hq0 := hrep 0 h0
  have hD0 : (exs x)[0] = ⟨x.query.body, x.query.answer⟩ := rfl
  have hR0 : RepEx (exE 0) ⟨x.query.body, x.query.answer⟩ (valE 0) := hD0 ▸ hq0.2.2
  have hF0 : FactsB (exE 0) = gmap (valE 0) '' (↑x.query.canon : Set Atom) :=
    factsB_of_repEx hR0
  have hT0 : RepTupB (exE 0) (x.query.answer.map (valE 0)) := repTupB_of_repTup hR0.2.2.1
  set D0 : DataExample := ⟨x.query.body, x.query.answer⟩ with hD0def
  have hinj0 : Set.InjOn (valE 0) ↑(vals D0) := hR0.2.2.2
  have hcanon : x.query.canon = D0.facts.toFinset := rfl
  have hgv0 : gvals (↑x.query.canon : Set Atom) x.query.answer = ↑(vals D0) :=
    gvals_eq_vals D0
  have : Nonempty B := ⟨exE 0⟩
  have : Fintype B := Fintype.ofFinite B
  -- examples, by index
  have hexk : ∀ e, EFEx e → ∃ k, ∃ hk : k < (exs x).length, exE k = e := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := (hex e).1 he
    exact ⟨k, hk, rfl⟩
  have hbound : boundB B = x.bound := hbnd
  constructor
  · rintro ⟨-, C₁, Q, hC₁, hQc, hsafe, hatoms, hcard, hpos, hneg⟩
    have hC₁' := (isCoreOf_iff _ _ _).1 hC₁
    have hC₁sub : ∀ v ∈ gvals (↑C₁ : Set Atom) x.query.answer, v ∈ (↑(vals D0) : Set ℕ) := by
      intro v hv
      rcases hv with ⟨f, hf, hv⟩ | hv
      · rw [← hgv0]; exact Or.inl ⟨f, hC₁'.1 hf, hv⟩
      · rw [← hgv0]; exact Or.inr hv
    let σ : ℕ → B ⊕ ℕ := fun v => if v ∈ vals D0 then Sum.inl (valE 0 v) else Sum.inr v
    have hσinj : Function.Injective σ := by
      intro v w h
      by_cases hv : v ∈ vals D0 <;> by_cases hw : w ∈ vals D0 <;>
        simp only [σ, hv, hw, ite_true, ite_false, reduceCtorEq, Sum.inl.injEq,
          Sum.inr.injEq] at h
      · exact hinj0 hv hw h
      · exact h
    have hσ0 : ∀ v ∈ vals D0, σ v = Sum.inl (valE 0 v) := fun v hv => by simp [σ, hv]
    have hans : x.query.answer.map σ = (x.query.answer.map (valE 0)).map Sum.inl := by
      rw [List.map_map]
      apply List.map_congr_left
      intro v hv
      exact hσ0 v (by rw [← Finset.mem_coe, ← hgv0]; exact Or.inr hv)
    refine ⟨exE 0, x.query.answer.map (valE 0), C₁.image (gmap (valE 0)),
      Q.image (gmap σ), (hex _).2 ⟨0, h0, rfl⟩, hq0.1.2 rfl, hT0, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · rw [Finset.coe_image, hF0]
      exact Set.image_mono (Finset.coe_subset.2 hC₁'.1)
    · rw [Finset.coe_image, hF0, ghomTo_rename (by rw [hgv0]; exact hinj0)
        (hinj0.mono hC₁sub)]
      exact hC₁'.2.2.1
    · rw [Finset.coe_image, gisCore_rename (hinj0.mono hC₁sub)]
      exact hC₁'.2.1
    · rw [Finset.coe_image, ← hans, gisCore_rename hσinj.injOn]
      exact (isCore_iff _ _).1 hQc
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      rw [Finset.coe_image, gadom_image]
      refine ⟨u, (mem_adom_iff _ _).1 (hsafe u hu), hσ0 u ?_⟩
      rw [← Finset.mem_coe, ← hgv0]; exact Or.inr hu
    · intro f' hf'
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
      obtain ⟨hover, hsym⟩ := hatoms f hf
      obtain ⟨D, hD, g, hg, hgf⟩ := mem_symbols_iff.1 hsym
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hD
      have hRk := (hrep k hk).2.2
      refine ⟨exE k, gmap (valE k) g, (hex _).2 ⟨k, hk, rfl⟩, ?_, by simp [hgf], ?_⟩
      · rw [factsB_of_repEx hRk]
        exact ⟨g, by simpa using hg, rfl⟩
      · have h1 := atomOver_iff.1 (wf_atomOver hwf (List.getElem_mem hk) hg)
        have h2 := atomOver_iff.1 hover
        rw [hgf, h2] at h1
        simp only [gmap_snd, List.length_map]
        simpa using h1.symm
    · rw [hbound]
      have : (C₁.image (gmap (valE 0))).image (gmap Sum.inl) = C₁.image (gmap σ) := by
        rw [Finset.image_image]
        apply Finset.image_congr
        intro f hf
        simp only [Function.comp, gmap_gmap]
        simp only [gmap, Prod.mk.injEq, true_and]
        apply List.map_congr_left
        intro v hv
        exact (hσ0 v (hC₁sub v (Or.inl ⟨f, hf, hv⟩))).symm
      rw [this, ← Finset.image_symmDiff _ _ (fun f g h => gmap_injOn hσinj.injOn
          (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) h),
        Finset.card_image_of_injective _ (fun f g h => gmap_injOn hσinj.injOn
          (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) h)]
      exact hcard
    · rintro e t ⟨hee, heq, hep⟩ ht
      obtain ⟨k, hk, rfl⟩ := hexk e hee
      have hk0 : k ≠ 0 := fun h => heq ((hrep k hk).1.2 h)
      have hkp : k ≤ x.pos.length := ((hrep k hk).2.1 hk0).1 hep
      have hRk := (hrep k hk).2.2
      rw [(repTupB_iff_of_repEx hRk).1 ht, factsB_of_repEx hRk, Finset.coe_image, ← hans,
        ghomTo_rename hσinj.injOn (injOn_of_repEx hRk)]
      exact hpos _ (mem_pos_iff.2 ⟨k, hk, hk0, hkp, rfl⟩)
    · rintro e t ⟨hee, heq, hep⟩ ht
      obtain ⟨k, hk, rfl⟩ := hexk e hee
      have hk0 : k ≠ 0 := fun h => heq ((hrep k hk).1.2 h)
      have hkp : ¬ k ≤ x.pos.length := fun h => hep (((hrep k hk).2.1 hk0).2 h)
      have hRk := (hrep k hk).2.2
      rw [(repTupB_iff_of_repEx hRk).1 ht, factsB_of_repEx hRk, Finset.coe_image, ← hans,
        ghomTo_rename hσinj.injOn (injOn_of_repEx hRk)]
      exact hneg _ (mem_neg_iff.2 ⟨k, hk, hk0, hkp, rfl⟩)
  · rintro ⟨q0, t0, C₁', Q', hq0e, hq0q, ht0, hC₁sub, hC₁hom, hC₁core, hQcore, hsafe, hatoms,
      hcard, hpos, hneg⟩
    obtain ⟨k0, hk0, rfl⟩ := hexk q0 hq0e
    obtain rfl : k0 = 0 := (hrep k0 hk0).1.1 hq0q
    obtain rfl : t0 = x.query.answer.map (valE 0) := repTupB_unique ht0 hT0
    refine ⟨hwf, ?_⟩
    -- pulling back `C₁'`
    let C₁ := x.query.canon.filter (fun f => gmap (valE 0) f ∈ C₁')
    have hC₁img : gmap (valE 0) '' (↑C₁ : Set Atom) = ↑C₁' := by
      ext f
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (Finset.mem_filter.1 hg).2
      · intro hf
        have := hC₁sub hf
        rw [hF0] at this
        obtain ⟨g, hg, rfl⟩ := this
        exact ⟨g, Finset.mem_filter.2 ⟨hg, hf⟩, rfl⟩
    have hC₁sub' : C₁ ⊆ x.query.canon := Finset.filter_subset _ _
    have hC₁vals : ∀ v ∈ gvals (↑C₁ : Set Atom) x.query.answer, v ∈ (↑(vals D0) : Set ℕ) := by
      intro v hv
      rcases hv with ⟨f, hf, hv⟩ | hv
      · rw [← hgv0]; exact Or.inl ⟨f, hC₁sub' hf, hv⟩
      · rw [← hgv0]; exact Or.inr hv
    -- an injective renaming of `B ⊕ ℕ` into `ℕ` undoing `valE 0`
    let N₀ := (vals D0).sup id + 1
    have hN₀ : ∀ v ∈ vals D0, v < N₀ := fun v hv =>
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)
    let code : B → ℕ := fun b => (Fintype.equivFin B b : ℕ)
    have hcode : Function.Injective code := fun a b h =>
      (Fintype.equivFin B).injective (Fin.ext h)
    let ι : B ⊕ ℕ → ℕ := fun z => match z with
      | Sum.inl b => if ∃ v ∈ vals D0, valE 0 v = b then
          Function.invFunOn (valE 0) ↑(vals D0) b else N₀ + 2 * code b + 1
      | Sum.inr n => N₀ + 2 * n
    have hι0 : ∀ v ∈ vals D0, ι (Sum.inl (valE 0 v)) = v := by
      intro v hv
      simp only [ι, ite_eq_left (⟨v, hv, rfl⟩ : ∃ w ∈ vals D0, valE 0 w = valE 0 v)]
      exact hinj0.leftInvOn_invFunOn hv
    have hιinl : ∀ b, (∃ v ∈ vals D0, valE 0 v = b ∧ ι (Sum.inl b) = v) ∨
        ((¬ ∃ v ∈ vals D0, valE 0 v = b) ∧ ι (Sum.inl b) = N₀ + 2 * code b + 1) := by
      intro b
      by_cases hb : ∃ v ∈ vals D0, valE 0 v = b
      · obtain ⟨v, hv, rfl⟩ := hb
        exact Or.inl ⟨v, hv, rfl, hι0 v hv⟩
      · refine Or.inr ⟨hb, ?_⟩
        simp only [ι, hb, ite_false]
    have hιinj : Function.Injective ι := by
      intro z z' h
      rcases z with b | n <;> rcases z' with b' | n'
      · rcases hιinl b with ⟨v, hv, rfl, e⟩ | ⟨hb, e⟩ <;>
          rcases hιinl b' with ⟨v', hv', rfl, e'⟩ | ⟨hb', e'⟩ <;> rw [e, e'] at h
        · rw [h]
        · have := hN₀ v hv; omega
        · have := hN₀ v' hv'; omega
        · rw [hcode (by omega : code b = code b')]
      · have e' : ι (Sum.inr n') = N₀ + 2 * n' := rfl
        rcases hιinl b with ⟨v, hv, rfl, e⟩ | ⟨hb, e⟩ <;> rw [e, e'] at h
        · have := hN₀ v hv; omega
        · omega
      · have e : ι (Sum.inr n) = N₀ + 2 * n := rfl
        rcases hιinl b' with ⟨v', hv', rfl, e'⟩ | ⟨hb', e'⟩ <;> rw [e, e'] at h
        · have := hN₀ v' hv'; omega
        · omega
      · have e : ι (Sum.inr n) = N₀ + 2 * n := rfl
        have e' : ι (Sum.inr n') = N₀ + 2 * n' := rfl
        rw [e, e'] at h
        rw [(by omega : n = n')]
    have hans : ((x.query.answer.map (valE 0)).map Sum.inl).map ι = x.query.answer := by
      rw [List.map_map, List.map_map]
      conv_rhs => rw [← List.map_id x.query.answer]
      apply List.map_congr_left
      intro v hv
      exact hι0 v (by rw [← Finset.mem_coe, ← hgv0]; exact Or.inr hv)
    let Q := Q'.image (gmap ι)
    have hQcoe : (↑Q : Set Atom) = gmap ι '' (↑Q' : Set (GAtom (B ⊕ ℕ))) := Finset.coe_image
    refine ⟨C₁, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isCoreOf_iff]
      refine ⟨Finset.coe_subset.2 hC₁sub', ?_, ?_, ghomTo_of_subset _ (Finset.coe_subset.2 hC₁sub')⟩
      · rw [← gisCore_rename (hinj0.mono hC₁vals), hC₁img]
        exact hC₁core
      · rw [← ghomTo_rename (σ := valE 0) (τ := valE 0) (by rw [hgv0]; exact hinj0)
          (hinj0.mono hC₁vals), hC₁img, ← hF0]
        exact hC₁hom
    · rw [isCore_iff, hQcoe, ← hans, gisCore_rename hιinj.injOn]
      exact hQcore
    · intro v hv
      rw [mem_adom_iff, hQcoe, gadom_image]
      have hv0 : v ∈ vals D0 := by rw [← Finset.mem_coe, ← hgv0]; exact Or.inr hv
      exact ⟨_, hsafe _ (List.mem_map_of_mem hv), hι0 v hv0⟩
    · intro f hf
      obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 hf
      obtain ⟨e, g, hee, hg, hg1, hg2⟩ := hatoms f' hf'
      obtain ⟨k, hk, rfl⟩ := hexk e hee
      have hRk := (hrep k hk).2.2
      rw [factsB_of_repEx hRk] at hg
      obtain ⟨g₀, hg₀, rfl⟩ := hg
      have hg₀' : g₀ ∈ ((exs x)[k]).facts := by simpa using hg₀
      have hover := atomOver_iff.1 (wf_atomOver hwf (List.getElem_mem hk) hg₀')
      simp only [gmap_fst, gmap_snd, List.length_map] at hg1 hg2
      refine ⟨atomOver_iff.2 ?_, mem_symbols_iff.2 ⟨_, List.getElem_mem hk, g₀, hg₀', ?_⟩⟩
      · simp only [gmap_fst, gmap_snd, List.length_map]
        rw [← hg1, hover, hg2]
      · simp [hg1]
    · rw [← hbound]
      have hC₁eq : C₁ = (C₁'.image (gmap Sum.inl)).image (gmap ι) := by
        rw [Finset.image_image]
        ext f
        constructor
        · intro hf
          refine Finset.mem_image.2 ⟨gmap (valE 0) f, (Finset.mem_filter.1 hf).2, ?_⟩
          simp only [Function.comp, gmap_gmap]
          conv_rhs => rw [← gmap_id' f]
          simp only [gmap, Prod.mk.injEq, true_and]
          apply List.map_congr_left
          intro v hv
          exact hι0 v (hC₁vals v (Or.inl ⟨f, hf, hv⟩))
        · intro hf
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
          rw [← Finset.mem_coe, ← hC₁img] at hg
          obtain ⟨f₀, hf₀, rfl⟩ := hg
          have : (gmap ι ∘ gmap Sum.inl) (gmap (valE 0) f₀) = f₀ := by
            simp only [Function.comp, gmap_gmap]
            conv_rhs => rw [← gmap_id' f₀]
            simp only [gmap, Prod.mk.injEq, true_and]
            apply List.map_congr_left
            intro v hv
            exact hι0 v (hC₁vals v (Or.inl ⟨f₀, hf₀, hv⟩))
          rw [this]; exact hf₀
      have hinjg : Function.Injective (gmap ι) := fun f g h => gmap_injOn hιinj.injOn
        (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _) h
      rw [hC₁eq, ← Finset.image_symmDiff _ _ hinjg, Finset.card_image_of_injective _ hinjg]
      exact hcard
    · refine ⟨fun e he => ?_, fun e he hh => ?_⟩
      · obtain ⟨k, hk, hk0, hkp, rfl⟩ := mem_pos_iff.1 he
        have hRk := (hrep k hk).2.2
        have h := hpos (exE k) _ ⟨(hex _).2 ⟨k, hk, rfl⟩, fun h => hk0 ((hrep k hk).1.1 h),
          ((hrep k hk).2.1 hk0).2 hkp⟩ (repTupB_of_repTup hRk.2.2.1)
        rw [factsB_of_repEx hRk, ghomTo_rename_right (injOn_of_repEx hRk),
          ← ghomTo_rename_left (σ := ι) hιinj.injOn, hans, ← hQcoe] at h
        exact h
      · obtain ⟨k, hk, hk0, hkp, rfl⟩ := mem_neg_iff.1 he
        have hRk := (hrep k hk).2.2
        refine hneg (exE k) _ ⟨(hex _).2 ⟨k, hk, rfl⟩, fun h => hk0 ((hrep k hk).1.1 h),
          fun h => hkp (((hrep k hk).2.1 hk0).1 h)⟩ (repTupB_of_repTup hRk.2.2.1) ?_
        rw [factsB_of_repEx hRk, ghomTo_rename_right (injOn_of_repEx hRk),
          ← ghomTo_rename_left (σ := ι) hιinj.injOn, hans, ← hQcoe]
        exact hh

end Bridge

end EDF
