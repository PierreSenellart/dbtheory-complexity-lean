import Problem

/-!
# The characterization of yes-instances by a direct product

Theorem 4.4(1) and Corollary 4.5 of the paper, made concrete: a `⪯^cod`-generalization for
`(q, E)` exists iff the input is well-formed, the canonical CQ of the direct product of the
canonical example `e_q` with the positive examples is safe, and no negative example receives a
homomorphism from that product. The witness is the canonical CQ of the product.

Products are taken over an arbitrary family of examples, whose facts are given as sets
(`Proof.SEx`): what matters is only the set of factors.
-/

namespace Proof

open Problem

/-- A data example whose facts are a set. -/
structure SEx where
  facts : Set Atom
  tuple : List ℕ

/-- The set-example of a data example. -/
def toSEx (e : DataExample) : SEx := ⟨{α | α ∈ e.facts}, e.tuple⟩

/-- `q` answers the set-example `e`. -/
def AnswersS (q : CQ) (e : SEx) : Prop :=
  ∃ h : ℕ → ℕ, (∀ α ∈ q.body, (α.1, α.2.map h) ∈ e.facts) ∧ q.head.map h = e.tuple

theorem answers_iff (q : CQ) (e : DataExample) : Answers q e ↔ AnswersS q (toSEx e) := Iff.rfl

/-- The canonical example of a CQ. -/
def canon (q : CQ) : SEx := ⟨{α | α ∈ q.body}, q.head⟩

theorem answersS_trans {q₁ q₂ : CQ} {e : SEx} (h₁ : AnswersS q₁ (canon q₂))
    (h₂ : AnswersS q₂ e) : AnswersS q₁ e := by
  obtain ⟨g, hg, hgh⟩ := h₁
  obtain ⟨h, hh, hhh⟩ := h₂
  refine ⟨h ∘ g, fun α hα => ?_, ?_⟩
  · have := hh _ (hg α hα)
    simpa [List.map_map] using this
  · rw [← List.map_map, hgh]; exact hhh

theorem answersS_self (q : CQ) : AnswersS q (canon q) :=
  ⟨id, fun α hα => by simpa [canon] using hα, by simp [canon]⟩

variable {ι : Type}

/-- A choice of one fact per factor, all with relation symbol `R` and arity `m`. -/
def IsChoice (F : ι → SEx) (R m : ℕ) (c : ι → Atom) : Prop :=
  ∀ i, c i ∈ (F i).facts ∧ (c i).1 = R ∧ (c i).2.length = m

/-- The `p`-th argument of a choice, as an element of the product. -/
def argOf (c : ι → Atom) (p : ℕ) : ι → ℕ := fun i => (c i).2.getD p 0

/-- The `p`-th entry of the product tuple. -/
def tupOf (F : ι → SEx) (p : ℕ) : ι → ℕ := fun i => (F i).tuple.getD p 0

/-- The product of the family `F` (with tuples of length `k`) maps homomorphically to `e`. -/
def ProdHom (F : ι → SEx) (k : ℕ) (e : SEx) : Prop :=
  ∃ h : (ι → ℕ) → ℕ,
    (∀ R m c, IsChoice F R m c → (R, List.ofFn fun p : Fin m => h (argOf c p)) ∈ e.facts) ∧
    List.ofFn (fun p : Fin k => h (tupOf F p)) = e.tuple

/-- Every entry of the product tuple occurs in some fact of the product. -/
def ProdSafe (F : ι → SEx) (k : ℕ) : Prop :=
  ∀ p < k, ∃ R m c, IsChoice F R m c ∧ ∃ p' < m, argOf c p' = tupOf F p

/-! ### Invariance under the set of factors -/

section Inv

variable {κ : Type}

theorem prodHom_of_map (F : ι → SEx) (G : κ → SEx) (τ : ι → κ) (hτ : ∀ i, G (τ i) = F i)
    (k : ℕ) (e : SEx) (h : ProdHom F k e) : ProdHom G k e := by
  obtain ⟨h, hf, ht⟩ := h
  refine ⟨fun v => h (v ∘ τ), fun R m c hc => ?_, ?_⟩
  · have hc' : IsChoice F R m (c ∘ τ) := fun i => by
      have := hc (τ i); rw [hτ] at this; exact this
    exact hf R m _ hc'
  · rw [← ht]
    congr 1
    funext p
    show h (tupOf G p ∘ τ) = h (tupOf F p)
    congr 1
    funext i
    simp [tupOf, hτ]

theorem prodSafe_of_map (F : ι → SEx) (G : κ → SEx) (σ : κ → ι) (hσ : ∀ j, F (σ j) = G j)
    (k : ℕ) (h : ProdSafe F k) : ProdSafe G k := by
  intro p hp
  obtain ⟨R, m, c, hc, p', hp', he⟩ := h p hp
  refine ⟨R, m, c ∘ σ, fun j => ?_, p', hp', ?_⟩
  · have := hc (σ j); rw [hσ] at this; exact this
  · funext j
    have := congrFun he (σ j)
    simp only [argOf, tupOf, hσ] at this ⊢
    exact this

/-- Two families with the same factors have the same products. -/
theorem prodHom_congr (F : ι → SEx) (G : κ → SEx) (h₁ : ∀ i, ∃ j, G j = F i)
    (h₂ : ∀ j, ∃ i, F i = G j) (k : ℕ) (e : SEx) : ProdHom F k e ↔ ProdHom G k e :=
  ⟨prodHom_of_map F G (fun i => (h₁ i).choose) (fun i => (h₁ i).choose_spec) k e,
    prodHom_of_map G F (fun j => (h₂ j).choose) (fun j => (h₂ j).choose_spec) k e⟩

theorem prodSafe_congr (F : ι → SEx) (G : κ → SEx) (h₁ : ∀ i, ∃ j, G j = F i)
    (h₂ : ∀ j, ∃ i, F i = G j) (k : ℕ) : ProdSafe F k ↔ ProdSafe G k :=
  ⟨prodSafe_of_map F G (fun j => (h₂ j).choose) (fun j => (h₂ j).choose_spec) k,
    prodSafe_of_map G F (fun i => (h₁ i).choose) (fun i => (h₁ i).choose_spec) k⟩

end Inv

/-! ### The canonical CQ of the product -/

section Product

variable [Fintype ι] (F : ι → SEx) (k : ℕ)

/-- An injective naming of the elements of the product. -/
noncomputable def enc : (ι → ℕ) → ℕ := (Countable.exists_injective_nat (ι → ℕ)).choose

theorem enc_injective : Function.Injective (enc (ι := ι)) :=
  (Countable.exists_injective_nat (ι → ℕ)).choose_spec

/-- The facts of the product, named through `enc`. -/
def prodFacts : Set Atom :=
  {β | ∃ R m c, IsChoice F R m c ∧ β = (R, List.ofFn fun p : Fin m => enc (argOf c p))}

theorem prodFacts_finite (i₀ : ι) (hF : ∀ i, (F i).facts.Finite) : (prodFacts F).Finite := by
  have hpi : (Set.univ.pi fun i => (F i).facts).Finite := Set.Finite.pi hF
  refine (hpi.image fun c => ((c i₀).1,
    List.ofFn fun p : Fin (c i₀).2.length => enc (argOf c p))).subset ?_
  rintro β ⟨R, m, c, hc, rfl⟩
  refine ⟨c, fun i _ => (hc i).1, ?_⟩
  obtain ⟨_, h1, h2⟩ := hc i₀
  subst h1 h2
  rfl

/-- The canonical CQ of the product. -/
noncomputable def prodCQ (i₀ : ι) (hF : ∀ i, (F i).facts.Finite) : CQ :=
  ⟨List.ofFn fun p : Fin k => enc (tupOf F p), (prodFacts_finite F i₀ hF).toFinset.toList⟩

variable {F k} {i₀ : ι}

theorem mem_prodCQ_body (hF : ∀ i, (F i).facts.Finite) (β : Atom) :
    β ∈ (prodCQ F k i₀ hF).body ↔ β ∈ prodFacts F := by
  simp [prodCQ]

theorem canon_prodCQ (hF : ∀ i, (F i).facts.Finite) :
    canon (prodCQ F k i₀ hF) = ⟨prodFacts F, List.ofFn fun p : Fin k => enc (tupOf F p)⟩ := by
  simp only [canon, mem_prodCQ_body]
  rfl

/-- **The universal property of the product.** -/
theorem answersS_prod_iff (hF : ∀ i, (F i).facts.Finite) (q : CQ) (hq : q.head.length = k)
    (hk : ∀ i, (F i).tuple.length = k) :
    (∀ i, AnswersS q (F i)) ↔ AnswersS q (canon (prodCQ F k i₀ hF)) := by
  rw [canon_prodCQ]
  constructor
  · intro h
    choose g hg hgt using h
    refine ⟨fun v => enc fun i => g i v, fun α hα => ?_, ?_⟩
    · refine ⟨α.1, α.2.length, fun i => (α.1, α.2.map (g i)), fun i => ⟨hg i α hα, rfl,
        by simp⟩, ?_⟩
      refine Prod.ext rfl ?_
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp only [List.getElem_map, List.getElem_ofFn]
      congr 1
      funext i
      simp only [argOf]
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
      simp
    · apply List.ext_getElem (by simp [hq])
      intro n h1 h2
      simp only [List.getElem_map, List.getElem_ofFn]
      congr 1
      funext i
      simp only [tupOf]
      have hn : n < (F i).tuple.length := by rw [hk]; simpa [hq] using h1
      rw [List.getD_eq_getElem _ _ hn]
      simp only [← hgt i, List.getElem_map]
  · rintro ⟨H, hH, hHt⟩ i
    let dec : ℕ → ι → ℕ := Function.invFun enc
    have hdec : ∀ g, dec (enc g) = g := Function.leftInverse_invFun enc_injective
    refine ⟨fun v => dec (H v) i, fun α hα => ?_, ?_⟩
    · obtain ⟨R, m, c, hc, he⟩ := hH α hα
      have h1 : α.1 = R := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only at h2
      have hlen : α.2.length = m := by simpa using congrArg List.length h2
      have : (α.1, α.2.map fun v => dec (H v) i) = c i := by
        refine Prod.ext (by rw [h1, (hc i).2.1]) ?_
        apply List.ext_getElem (by simp [hlen, (hc i).2.2])
        intro n hn1 hn2
        simp only [List.getElem_map]
        have hn1 : n < α.2.length := by simpa using hn1
        have h3 : H α.2[n] = enc (argOf c n) := by
          have := List.getElem_of_eq h2 (by simpa using hn1)
          simpa using this
        rw [h3, hdec]
        simp [argOf, List.getElem?_eq_getElem hn2]
      rw [this]; exact (hc i).1
    · apply List.ext_getElem (by simp [hq, hk])
      intro n h1 h2
      simp only [List.getElem_map]
      have h1 : n < q.head.length := by simpa using h1
      have h3 : H q.head[n] = enc (tupOf F n) := by
        have := List.getElem_of_eq hHt (by simpa using h1)
        simpa using this
      rw [h3, hdec]
      simp [tupOf, List.getElem?_eq_getElem h2]

/-- A homomorphism of the product to `e` is an answer of its canonical CQ on `e`. -/
theorem prodHom_iff (hF : ∀ i, (F i).facts.Finite) (e : SEx) :
    ProdHom F k e ↔ AnswersS (prodCQ F k i₀ hF) e := by
  let dec : ℕ → ι → ℕ := Function.invFun enc
  have hdec : ∀ g, dec (enc g) = g := Function.leftInverse_invFun enc_injective
  constructor
  · rintro ⟨h, hf, ht⟩
    refine ⟨fun v => h (dec v), fun β hβ => ?_, ?_⟩
    · rw [mem_prodCQ_body] at hβ
      obtain ⟨R, m, c, hc, rfl⟩ := hβ
      simpa [List.map_ofFn, Function.comp_def, hdec] using hf R m c hc
    · simpa [prodCQ, List.map_ofFn, Function.comp_def, hdec] using ht
  · rintro ⟨h, hf, ht⟩
    refine ⟨fun g => h (enc g), fun R m c hc => ?_, ?_⟩
    · have := hf (R, List.ofFn fun p : Fin m => enc (argOf c p))
        ((mem_prodCQ_body hF _).mpr ⟨R, m, c, hc, rfl⟩)
      simpa [List.map_ofFn, Function.comp_def] using this
    · simpa [prodCQ, List.map_ofFn, Function.comp_def] using ht

theorem prodCQ_safe_iff (hF : ∀ i, (F i).facts.Finite) :
    (prodCQ F k i₀ hF).Safe ↔ ProdSafe F k := by
  constructor
  · intro h p hp
    have hv : enc (tupOf F p) ∈ (prodCQ F k i₀ hF).head := by
      simp only [prodCQ, List.mem_ofFn]
      exact ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨β, hβ, hvβ⟩ := h _ hv
    rw [mem_prodCQ_body] at hβ
    obtain ⟨R, m, c, hc, rfl⟩ := hβ
    simp only [List.mem_ofFn] at hvβ
    obtain ⟨p', hp'⟩ := hvβ
    exact ⟨R, m, c, hc, p', p'.2, enc_injective hp'⟩
  · intro h v hv
    simp only [prodCQ, List.mem_ofFn] at hv
    obtain ⟨⟨p, hp⟩, rfl⟩ := hv
    obtain ⟨R, m, c, hc, p', hp', he⟩ := h p hp
    refine ⟨(R, List.ofFn fun p : Fin m => enc (argOf c p)),
      (mem_prodCQ_body hF _).mpr ⟨R, m, c, hc, rfl⟩, ?_⟩
    simp only [List.mem_ofFn]
    exact ⟨⟨p', hp'⟩, by simp [he]⟩

end Product

/-! ### The characterization -/

section Char

variable (x : Instance)

/-- The canonical example of the input query, as a data example. -/
def eq (x : Instance) : DataExample := ⟨x.query.body, x.query.head⟩

/-- The factors of the product: `e_q` and the positive examples. -/
def factors (x : Instance) : Option (Fin x.pos.length) → SEx
  | none => toSEx (eq x)
  | some i => toSEx x.pos[i]

theorem factors_finite (x : Instance) : ∀ i, (factors x i).facts.Finite := by
  rintro (_ | i) <;> exact List.finite_toSet _

/-- The arity of the input. -/
def arity (x : Instance) : ℕ := x.query.head.length

theorem eq_overSchema : x.ExampleOverSchema (eq x) := fun α hα =>
  ⟨α, by simp [Instance.allAtoms, eq] at hα ⊢; exact Or.inl hα, rfl, rfl⟩

theorem answers_eq : Answers x.query (eq x) :=
  ⟨id, fun α hα => by simpa [eq] using hα, by simp [eq]⟩

theorem canon_eq : toSEx (eq x) = canon x.query := rfl

/-- Condition (i) makes a CQ answer all the factors. -/
theorem genCond_answers {q' : CQ} (h : x.GenCond q') : ∀ i, AnswersS q' (factors x i) := by
  rintro (_ | i)
  · exact (h.2.2 ⟨eq_overSchema x, answers_eq x⟩).2
  · exact h.2.1.1 _ (List.getElem_mem _)

theorem factors_tuple (hw : x.WellFormed) : ∀ i, (factors x i).tuple.length = arity x := by
  rintro (_ | i)
  · rfl
  · exact hw.2.2.1 _ (List.getElem_mem _)

/-- **Theorem 4.4(1) with Corollary 4.5**: the yes-instances, characterized through the
product of `e_q` with the positive examples. -/
theorem isYes_iff :
    IsYes x ↔ x.WellFormed ∧ ProdSafe (factors x) (arity x) ∧
      ∀ e ∈ x.neg, ¬ProdHom (factors x) (arity x) (toSEx e) := by
  have hF := factors_finite x
  let q := prodCQ (factors x) (arity x) none hF
  constructor
  · rintro ⟨hw, q', hgen, hmin⟩
    have hq'k : q'.head.length = arity x := hgen.1.1
    have hpa : AnswersS q' (canon q) :=
      (answersS_prod_iff hF q' hq'k (factors_tuple x hw)).mp (genCond_answers x hgen)
    refine ⟨hw, ?_, fun e he hhom => ?_⟩
    · rw [← prodCQ_safe_iff (i₀ := none) hF]
      obtain ⟨H, hH, hHt⟩ := hpa
      intro w hw'
      have hw2 : w ∈ q'.head.map H := by rw [hHt]; exact hw'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw2
      obtain ⟨α, hα, hvα⟩ := hgen.1.2.1 v hv
      exact ⟨(α.1, α.2.map H), (hH α hα : _), List.mem_map.mpr ⟨v, hvα, rfl⟩⟩
    · have := (prodHom_iff (i₀ := none) hF (toSEx e)).mp hhom
      exact hgen.2.1.2 e he (answersS_trans hpa this)
  · rintro ⟨hw, hsafe, hneg⟩
    have hqk : q.head.length = arity x := by simp [q, prodCQ]
    have hself : ∀ i, AnswersS q (factors x i) :=
      (answersS_prod_iff hF q hqk (factors_tuple x hw)).mpr (answersS_self q)
    have hcont : x.Contained x.query q := by
      rintro e ⟨he, hans⟩
      exact ⟨he, answersS_trans (hself none) ((answers_iff _ _).mp hans)⟩
    refine ⟨hw, q, ⟨⟨hqk, (prodCQ_safe_iff hF).mpr hsafe, ?_⟩, ⟨?_, ?_⟩, hcont⟩, ?_⟩
    · intro β hβ
      rw [mem_prodCQ_body] at hβ
      obtain ⟨R, m, c, hc, rfl⟩ := hβ
      obtain ⟨h1, h2, h3⟩ := hc none
      refine ⟨c none, ?_, h2, by simp [h3]⟩
      simp only [Instance.allAtoms, List.mem_append]
      exact Or.inl (Or.inl h1)
    · intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact hself (some ⟨i, hi⟩)
    · intro e he hans
      exact hneg e he ((prodHom_iff (i₀ := none) hF (toSEx e)).mpr hans)
    · rintro ⟨q'', hgen, hlt, hnot⟩
      apply hnot
      have hpa : AnswersS q'' (canon q) :=
        (answersS_prod_iff hF q'' hgen.1.1 (factors_tuple x hw)).mp (genCond_answers x hgen)
      have hsub : x.denot q ⊆ x.denot q'' := fun e ⟨he, hans⟩ =>
        ⟨he, answersS_trans hpa ((answers_iff _ _).mp hans)⟩
      intro e he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (hcont h1) h2
      · exact Or.inr ⟨hsub h1, h2⟩

end Char

end Proof
