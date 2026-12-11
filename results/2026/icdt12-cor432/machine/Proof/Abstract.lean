import Problem

/-!
# Abstract derivations for (semi-positive) Datalog satisfiability

For a program `Q`, a finite set `C` of constants containing those of `Q`, and a finite domain
`D ⊇ C` with enough further elements, a tuple `a` (over `C`) is in `Q(J)` for some finite
instance `J` over `Σ` iff it has an *abstract derivation*: a derivation tree whose nodes carry
assignments into `D` and a set `P` of facts over `D` (the facts that are true around the node),
where only the facts over the values of the derived tuple and `C` are shared between a node and
its parent.
-/

namespace ProofDL

open Problem

/-! ### Syntax helpers -/

/-- The terms of a literal. -/
def Literal.terms : Literal → List Term
  | .edb _ ts => ts
  | .idb _ ts => ts
  | .eq s t => [s, t]
  | .negEdb _ ts => ts
  | .neq s t => [s, t]

/-- The constants of the program `Q` are in `C`. -/
def ConstsIn (Q : Program) (C : Finset ℕ) : Prop :=
  ∀ r ∈ Q.rules, ∀ l ∈ r.body, ∀ c, Term.const c ∈ Literal.terms l → c ∈ C

/-- Apply a map to the constants of a fact. -/
def Fact.map (ρ : ℕ → ℕ) (f : Fact) : Fact := (f.1, f.2.map ρ)

/-- A well-formed fact over the domain `D`. -/
def InD (sch : Schema) (D : Finset ℕ) (f : Fact) : Prop :=
  FactWellFormed sch f ∧ ∀ c ∈ f.2, c ∈ D

/-- `P` and `P'` agree on the well-formed facts over `D` whose constants satisfy `H`. -/
def Agree (sch : Schema) (D : Finset ℕ) (H : ℕ → Prop) (P P' : Finset Fact) : Prop :=
  ∀ f, InD sch D f → (∀ c ∈ f.2, H c) → (f ∈ P ↔ f ∈ P')

/-- Abstract derivations. `AbsDer S a Pg`: the fact `S(a)` has an abstract derivation whose
root set of facts agrees with `Pg` (if given) on the facts over `a` and `C`. -/
inductive AbsDer (sch : Schema) (Q : Program) (C D : Finset ℕ) :
    IdbSym → List ℕ → Option (Finset Fact) → Prop
  | mk (r : Rule) (hr : r ∈ Q.rules) (ν : ℕ → ℕ) (hν : ∀ v ∈ r.vars, ν v ∈ D)
      (P : Finset Fact) (hP : ∀ f ∈ P, InD sch D f)
      (hlit : ∀ l ∈ r.body, l.HoldsExt (↑P : Set Fact) ν)
      (hprem : ∀ S ts, Literal.idb S ts ∈ r.body →
        AbsDer sch Q C D S (ts.map (Term.eval ν)) (some P))
      (Pg : Option (Finset Fact))
      (hag : ∀ Pg' ∈ Pg, Agree sch D (fun c => c ∈ r.headVars.map ν ∨ c ∈ C) Pg' P) :
      AbsDer sch Q C D r.headSym (r.headVars.map ν) Pg

/-! ### Basic lemmas -/

theorem Term.vars_subset_of_mem {l : Literal} {t : Term} (ht : t ∈ Literal.terms l) :
    ∀ v ∈ t.vars, v ∈ l.vars := by
  intro v hv
  cases l with
  | edb R ts => simp only [Problem.Literal.vars, List.mem_flatMap]; exact ⟨t, ht, hv⟩
  | idb S ts => simp only [Problem.Literal.vars, List.mem_flatMap]; exact ⟨t, ht, hv⟩
  | negEdb R ts => simp only [Problem.Literal.vars, List.mem_flatMap]; exact ⟨t, ht, hv⟩
  | eq s u =>
    simp only [Literal.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [Problem.Literal.vars, List.mem_append]
    rcases ht with rfl | rfl <;> simp [hv]
  | neq s u =>
    simp only [Literal.terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [Problem.Literal.vars, List.mem_append]
    rcases ht with rfl | rfl <;> simp [hv]

theorem Rule.mem_vars_of_body {r : Rule} {l : Literal} (hl : l ∈ r.body) {v : ℕ}
    (hv : v ∈ l.vars) : v ∈ r.vars := by
  simp only [Rule.vars, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨l, hl, hv⟩

theorem Rule.mem_vars_of_head {r : Rule} {v : ℕ} (hv : v ∈ r.headVars) : v ∈ r.vars := by
  simp only [Rule.vars, List.mem_append]
  exact Or.inl hv

/-- The value of a term of a rule body is the value of a variable of the rule or a constant. -/
theorem eval_cases {r : Rule} {l : Literal} (hl : l ∈ r.body) {t : Term}
    (ht : t ∈ Literal.terms l) (ν : ℕ → ℕ) :
    (∃ v ∈ r.vars, t.eval ν = ν v ∧ t = .var v) ∨ (∃ c, t = .const c ∧ t.eval ν = c) := by
  cases t with
  | var v =>
    left
    refine ⟨v, Rule.mem_vars_of_body hl (Term.vars_subset_of_mem ht v ?_), rfl, rfl⟩
    simp [Problem.Term.vars]
  | const c => right; exact ⟨c, rfl, rfl⟩

theorem eval_comp_of_fix {ρ ν : ℕ → ℕ} {t : Term}
    (hfix : ∀ c, t = .const c → ρ c = c) : t.eval (ρ ∘ ν) = ρ (t.eval ν) := by
  cases t with
  | var v => rfl
  | const c => simp [Problem.Term.eval, hfix c rfl]

/-- Injectivity of `map` on lists over a set where the function is injective. -/
theorem list_map_injOn {ι : ℕ → ℕ} {W : Set ℕ} (hι : Set.InjOn ι W) :
    ∀ {l₁ l₂ : List ℕ}, (∀ x ∈ l₁, x ∈ W) → (∀ x ∈ l₂, x ∈ W) → l₁.map ι = l₂.map ι →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hab : a = b := hι (h₁ a (by simp)) (h₂ b (by simp)) h.1
    rw [hab, list_map_injOn hι (fun x hx => h₁ x (by simp [hx]))
      (fun x hx => h₂ x (by simp [hx])) h.2]

theorem Fact.map_injOn {ι : ℕ → ℕ} {W : Set ℕ} (hι : Set.InjOn ι W) {f g : Fact}
    (hf : ∀ c ∈ f.2, c ∈ W) (hg : ∀ c ∈ g.2, c ∈ W) (h : Fact.map ι f = Fact.map ι g) :
    f = g := by
  obtain ⟨R, l⟩ := f
  obtain ⟨R', l'⟩ := g
  simp only [Fact.map, Prod.mk.injEq] at h
  rw [h.1, list_map_injOn hι (l₁ := l) (l₂ := l') hf hg h.2]

theorem FactWellFormed.map {sch : Schema} {f : Fact} (h : FactWellFormed sch f) (ρ : ℕ → ℕ) :
    FactWellFormed sch (Fact.map ρ f) := by
  obtain ⟨k, hk, hl⟩ := h
  exact ⟨k, hk, by simp [Fact.map, hl]⟩

theorem AbsDer.forget {sch Q C D S a P} (h : AbsDer sch Q C D S a (some P)) :
    AbsDer sch Q C D S a none := by
  cases h with
  | mk r hr ν hν P' hP hlit hprem _ hag =>
    exact .mk r hr ν hν P' hP hlit hprem none (by simp)

theorem AbsDer.mem_D {sch Q C D S a Pg} (h : AbsDer sch Q C D S a Pg) : ∀ c ∈ a, c ∈ D := by
  cases h with
  | mk r hr ν hν P hP hlit hprem _ hag =>
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨v, hv, rfl⟩ := hc
    exact hν v (Rule.mem_vars_of_head hv)


/-! ### Extending an injection into the fresh part of the domain -/

theorem exists_extend {ι : ℕ → ℕ} {H W' C D F : Finset ℕ} (hHW : H ⊆ W') (hCH : C ⊆ H)
    (hinj : Set.InjOn ι ↑H) (hιD : ∀ w ∈ H, ι w ∈ D) (hfix : ∀ c ∈ C, ι c = c)
    (hFD : F ⊆ D) (hFC : Disjoint F C) (hcard : (W' \ C).card ≤ F.card) :
    ∃ ι' : ℕ → ℕ, (∀ w ∈ H, ι' w = ι w) ∧ Set.InjOn ι' ↑W' ∧ ∀ w ∈ W', ι' w ∈ D := by
  classical
  set R := W' \ H with hR
  set A := F \ H.image ι with hA
  have h1 : (F ∩ H.image ι) ⊆ (H \ C).image ι := by
    intro y hy
    simp only [Finset.mem_inter, Finset.mem_image] at hy
    obtain ⟨hyF, h, hh, rfl⟩ := hy
    refine Finset.mem_image.mpr ⟨h, Finset.mem_sdiff.mpr ⟨hh, fun hc => ?_⟩, rfl⟩
    rw [hfix h hc] at hyF
    exact Finset.disjoint_left.mp hFC hyF hc
  have h2 := Finset.card_le_card h1
  have h3 : ((H \ C).image ι).card ≤ (H \ C).card := Finset.card_image_le
  have h4 := Finset.card_sdiff_add_card_inter F (H.image ι)
  have h5 : R ∪ (H \ C) ⊆ W' \ C := by
    intro x hx
    simp only [hR, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · exact ⟨hx1, fun hc => hx2 (hCH hc)⟩
    · exact ⟨hHW hx1, hx2⟩
  have h6 : Disjoint R (H \ C) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [hR, Finset.mem_sdiff] at hx1 hx2
    exact hx1.2 hx2.1
  have h7 := Finset.card_le_card h5
  rw [Finset.card_union_of_disjoint h6] at h7
  have hRA : R.card ≤ A.card := by
    have : (F ∩ H.image ι).card ≤ (H \ C).card := h2.trans h3
    rw [hA]; omega
  obtain ⟨e⟩ : Nonempty (R ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hRA)
  refine ⟨fun w => if w ∈ H then ι w else if h : w ∈ R then (e ⟨w, h⟩ : ℕ) else ι w,
    fun w hw => by simp [hw], ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · simp only [hxH, hyH, ↓reduceIte] at hxy
      exact hinj hxH hyH hxy
    · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hy, hyH⟩
      simp only [hxH, hyH, hyR, ↓reduceIte, ↓reduceDIte] at hxy
      have := (e ⟨y, hyR⟩).2
      rw [← hxy, hA, Finset.mem_sdiff] at this
      exact absurd (Finset.mem_image_of_mem ι hxH) this.2
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hx, hxH⟩
      simp only [hxH, hyH, hxR, ↓reduceIte, ↓reduceDIte] at hxy
      have := (e ⟨x, hxR⟩).2
      rw [hxy, hA, Finset.mem_sdiff] at this
      exact absurd (Finset.mem_image_of_mem ι hyH) this.2
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hx, hxH⟩
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hy, hyH⟩
      simp only [hxH, hyH, hxR, hyR, ↓reduceIte, ↓reduceDIte] at hxy
      have := e.injective (Subtype.ext hxy)
      simpa using this
  · intro w hw
    by_cases hwH : w ∈ H
    · simp only [hwH, ↓reduceIte]; exact hιD w hwH
    · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hw, hwH⟩
      simp only [hwH, hwR, ↓reduceIte, ↓reduceDIte]
      have : (e ⟨w, hwR⟩ : ℕ) ∈ F \ H.image ι := (e ⟨w, hwR⟩).2
      exact hFD (Finset.mem_sdiff.mp this).1


/-! ### Completeness: concrete derivations give abstract ones -/

/-- The facts of `J` over `W`, renamed by `ι`. -/
noncomputable def Pof (J : Finset Fact) (ι : ℕ → ℕ) (W : Finset ℕ) : Finset Fact := by
  classical
  exact (J.filter (fun g => ∀ c ∈ g.2, c ∈ W)).image (Fact.map ι)

theorem mem_Pof {J : Finset Fact} {ι : ℕ → ℕ} {W : Finset ℕ} {f : Fact} :
    f ∈ Pof J ι W ↔ ∃ g ∈ J, (∀ c ∈ g.2, c ∈ W) ∧ Fact.map ι g = f := by
  classical
  simp only [Pof, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem Fact.map_congr {ι ι' : ℕ → ℕ} {g : Fact} (h : ∀ c ∈ g.2, ι c = ι' c) :
    Fact.map ι g = Fact.map ι' g := by
  obtain ⟨R, l⟩ := g
  simp only [Fact.map, Prod.mk.injEq, true_and]
  exact List.map_congr_left h

theorem mem_of_map_mem {ι : ℕ → ℕ} {W H C : Finset ℕ} (hinj : Set.InjOn ι ↑W) (hHW : H ⊆ W)
    (hfix : ∀ c ∈ C, ι c = c) (hCW : C ⊆ W) {c : ℕ} (hc : c ∈ W)
    (h : ι c ∈ H.image ι ∨ ι c ∈ C) (hCH : C ⊆ H) : c ∈ H := by
  rcases h with h | h
  · obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp h
    rw [← hinj (hHW hd) hc hdc]; exact hd
  · have : c = ι c := hinj hc (hCW h) (by rw [hfix _ h])
    rw [this]; exact hCH h

variable {sch : Schema} {Q : Program} {C D F : Finset ℕ}

theorem complete (hC : ConstsIn Q C) (hFD : F ⊆ D) (hFC : Disjoint F C)
    (hK : ∀ r ∈ Q.rules, r.vars.toFinset.card ≤ F.card)
    (J : Finset Fact) (hJ : ∀ f ∈ J, FactWellFormed sch f) {S : IdbSym} {b : List ℕ}
    (h : Derives Q ↑J S b) :
    ∀ (ι : ℕ → ℕ) (W : Finset ℕ), (∀ c ∈ b, c ∈ W) → C ⊆ W → Set.InjOn ι ↑W →
      (∀ c ∈ C, ι c = c) → (∀ w ∈ W, ι w ∈ D) →
      AbsDer sch Q C D S (b.map ι) (some (Pof J ι W)) := by
  induction h with
  | rule r hr ν hidb hext ih =>
    intro ι W hbW hCW hinj hfix hιD
    classical
    set H : Finset ℕ := (r.headVars.map ν).toFinset ∪ C with hH
    set W' : Finset ℕ := (r.vars.map ν).toFinset ∪ C with hW'
    have hCH : C ⊆ H := Finset.subset_union_right
    have hHW' : H ⊆ W' := by
      intro x hx
      simp only [hH, hW', Finset.mem_union, List.mem_toFinset, List.mem_map] at hx ⊢
      rcases hx with ⟨v, hv, rfl⟩ | hx
      · exact Or.inl ⟨v, Rule.mem_vars_of_head hv, rfl⟩
      · exact Or.inr hx
    have hHW : H ⊆ W := by
      intro x hx
      simp only [hH, Finset.mem_union, List.mem_toFinset] at hx
      rcases hx with hx | hx
      · exact hbW x hx
      · exact hCW hx
    have hcard : (W' \ C).card ≤ F.card := by
      refine le_trans (Finset.card_le_card ?_) ((Finset.card_image_le (s := r.vars.toFinset)
        (f := ν)).trans (hK r hr))
      intro x hx
      simp only [hW', Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_map]
        at hx
      simp only [Finset.mem_image, List.mem_toFinset]
      rcases hx with ⟨⟨v, hv, rfl⟩ | hx, hxC⟩
      · exact ⟨v, hv, rfl⟩
      · exact absurd hx hxC
    obtain ⟨ι', hι'H, hinj', hι'D⟩ := exists_extend hHW' hCH (hinj.mono hHW)
      (fun w hw => hιD w (hHW hw)) hfix hFD hFC hcard
    have hfix' : ∀ c ∈ C, ι' c = c := fun c hc => by rw [hι'H c (hCH hc), hfix c hc]
    have hvarW' : ∀ v ∈ r.vars, ν v ∈ W' := fun v hv => by
      simp only [hW', Finset.mem_union, List.mem_toFinset, List.mem_map]
      exact Or.inl ⟨v, hv, rfl⟩
    have heval : ∀ l ∈ r.body, ∀ t ∈ Literal.terms l, t.eval ν ∈ W' := by
      intro l hl t ht
      rcases eval_cases hl ht ν with ⟨v, hv, he, -⟩ | ⟨c, rfl, he⟩
      · rw [he]; exact hvarW' v hv
      · rw [he]; exact Finset.mem_union_right _ (hC r hr l hl c ht)
    have hevalι : ∀ l ∈ r.body, ∀ t ∈ Literal.terms l, t.eval (ι' ∘ ν) = ι' (t.eval ν) := by
      intro l hl t ht
      exact eval_comp_of_fix fun c hc => hfix' c (hC r hr l hl c (hc ▸ ht))
    have hmapι : ∀ l ∈ r.body, ∀ ts : List Term, (∀ t ∈ ts, t ∈ Literal.terms l) →
        ts.map (Term.eval (ι' ∘ ν)) = (ts.map (Term.eval ν)).map ι' := by
      intro l hl ts hts
      rw [List.map_map]
      exact List.map_congr_left fun t ht => hevalι l hl t (hts t ht)
    have hmemW' : ∀ l ∈ r.body, ∀ ts : List Term, (∀ t ∈ ts, t ∈ Literal.terms l) →
        ∀ c ∈ ts.map (Term.eval ν), c ∈ W' := by
      intro l hl ts hts c hc
      simp only [List.mem_map] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      exact heval l hl t (hts t ht)
    have hhead : r.headVars.map (ι' ∘ ν) = (r.headVars.map ν).map ι := by
      rw [List.map_map]
      refine List.map_congr_left fun v hv => ?_
      simp only [Function.comp_apply]
      exact hι'H _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hv)))
    rw [← hhead]
    refine AbsDer.mk r hr (ι' ∘ ν) (fun v hv => hι'D _ (hvarW' v hv)) (Pof J ι' W') ?_ ?_ ?_
      _ ?_
    · intro f hf
      obtain ⟨g, hgJ, hgW, rfl⟩ := mem_Pof.mp hf
      refine ⟨FactWellFormed.map (hJ g hgJ) ι', fun c hc => ?_⟩
      simp only [Fact.map, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact hι'D d (hgW d hd)
    · intro l hl
      cases l with
      | edb R ts =>
        have h1 := hext _ hl
        simp only [Problem.Literal.HoldsExt, Finset.mem_coe] at h1 ⊢
        refine mem_Pof.mpr ⟨_, h1, hmemW' _ hl ts (fun t ht => ht), ?_⟩
        simp only [Fact.map, hmapι _ hl ts (fun t ht => ht)]
      | idb S ts => trivial
      | eq s t =>
        have h1 := hext _ hl
        simp only [Problem.Literal.HoldsExt] at h1 ⊢
        rw [hevalι _ hl s (by simp [Literal.terms]), hevalι _ hl t (by simp [Literal.terms]), h1]
      | negEdb R ts =>
        have h1 := hext _ hl
        simp only [Problem.Literal.HoldsExt, Finset.mem_coe] at h1 ⊢
        intro hmem
        obtain ⟨g, hgJ, hgW, hg⟩ := mem_Pof.mp hmem
        rw [hmapι _ hl ts (fun t ht => ht)] at hg
        have := Fact.map_injOn (f := g) (g := (R, ts.map (Term.eval ν))) hinj' hgW
          (hmemW' _ hl ts (fun t ht => ht)) hg
        exact h1 (this ▸ hgJ)
      | neq s t =>
        have h1 := hext _ hl
        simp only [Problem.Literal.HoldsExt] at h1 ⊢
        rw [hevalι _ hl s (by simp [Literal.terms]), hevalι _ hl t (by simp [Literal.terms])]
        exact fun he => h1 (hinj' (heval _ hl s (by simp [Literal.terms]))
          (heval _ hl t (by simp [Literal.terms])) he)
    · intro S ts hl
      have := ih S ts hl ι' W' (hmemW' _ hl ts (fun t ht => ht)) Finset.subset_union_right
        hinj' hfix' hι'D
      rwa [hmapι _ hl ts (fun t ht => ht)]
    · intro Pg' hPg'
      simp only [Option.mem_def, Option.some.injEq] at hPg'
      subst hPg'
      intro f _ hfH
      have hfH' : ∀ c ∈ f.2, c ∈ H.image ι ∨ c ∈ C := by
        intro c hc
        rcases hfH c hc with h | h
        · left
          rw [hhead] at h
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
          exact Finset.mem_image_of_mem ι (Finset.mem_union_left _ (List.mem_toFinset.mpr hd))
        · exact Or.inr h
      have hfH'' : ∀ c ∈ f.2, c ∈ H.image ι' ∨ c ∈ C := by
        intro c hc
        rcases hfH' c hc with h | h
        · left
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
          exact Finset.mem_image.mpr ⟨d, hd, hι'H d hd⟩
        · exact Or.inr h
      constructor
      · intro hf
        obtain ⟨g, hgJ, hgW, rfl⟩ := mem_Pof.mp hf
        have hgH : ∀ c ∈ g.2, c ∈ H := fun c hc =>
          mem_of_map_mem hinj hHW hfix hCW (hgW c hc)
            (hfH' _ (by simp only [Fact.map, List.mem_map]; exact ⟨c, hc, rfl⟩)) hCH
        refine mem_Pof.mpr ⟨g, hgJ, fun c hc => hHW' (hgH c hc), ?_⟩
        exact Fact.map_congr fun c hc => hι'H c (hgH c hc)
      · intro hf
        obtain ⟨g, hgJ, hgW, rfl⟩ := mem_Pof.mp hf
        have hgH : ∀ c ∈ g.2, c ∈ H := fun c hc =>
          mem_of_map_mem hinj' hHW' hfix' (fun x hx => hHW' (hCH hx)) (hgW c hc)
            (hfH'' _ (by simp only [Fact.map, List.mem_map]; exact ⟨c, hc, rfl⟩)) hCH
        refine mem_Pof.mpr ⟨g, hgJ, fun c hc => hHW (hgH c hc), ?_⟩
        exact (Fact.map_congr fun c hc => hι'H c (hgH c hc)).symm


/-! ### Soundness: abstract derivations give concrete ones -/

theorem exists_preimage {ρ : ℕ → ℕ} {T : Finset ℕ} {f : Fact}
    (hf : ∀ c ∈ f.2, c ∈ T.image ρ) : ∃ g : Fact, Fact.map ρ g = f ∧ ∀ c ∈ g.2, c ∈ T := by
  classical
  refine ⟨(f.1, f.2.map (Function.invFunOn ρ ↑T)), ?_, ?_⟩
  · obtain ⟨R, l⟩ := f
    simp only [Fact.map, List.map_map, Prod.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp (hf c hc)
    exact Function.invFunOn_eq ⟨d, Finset.mem_coe.mpr hd, hdc⟩
  · intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    obtain ⟨e, he, hed⟩ := Finset.mem_image.mp (hf d hd)
    exact Finset.mem_coe.mp (Function.invFunOn_mem ⟨e, Finset.mem_coe.mpr he, hed⟩)

theorem FactWellFormed.of_map {sch : Schema} {ρ : ℕ → ℕ} {g : Fact}
    (h : FactWellFormed sch (Fact.map ρ g)) : FactWellFormed sch g := by
  obtain ⟨k, hk, hl⟩ := h
  exact ⟨k, hk, by simpa [Fact.map] using hl⟩

theorem lt_sup_succ {s : Finset ℕ} {y : ℕ} (hy : y ∈ s) : y < s.sup id + 1 :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hy)

theorem sound (hC : ConstsIn Q C) (hCD : C ⊆ D) {S : IdbSym} {a : List ℕ}
    {Pg : Option (Finset Fact)} (h : AbsDer sch Q C D S a Pg) :
    ∀ (ρ : ℕ → ℕ), Set.InjOn ρ ↑D → (∀ c ∈ C, ρ c = c) → ∀ Y : Finset ℕ,
    ∃ (E : Finset ℕ) (J0 : Finset Fact),
      Disjoint E Y ∧ Disjoint E (D.image ρ) ∧
      (∀ f ∈ J0, FactWellFormed sch f ∧ ∀ c ∈ f.2, c ∈ a.map ρ ∨ c ∈ C ∨ c ∈ E) ∧
      (∀ P ∈ Pg, ∀ f, InD sch D f → (∀ c ∈ f.2, c ∈ a ∨ c ∈ C) →
        (f ∈ P ↔ Fact.map ρ f ∈ J0)) ∧
      (∀ J' : Set Fact, (∀ f : Fact, (∀ c ∈ f.2, c ∈ a.map ρ ∨ c ∈ C ∨ c ∈ E) →
        (f ∈ J' ↔ f ∈ J0)) → Derives Q J' S (a.map ρ)) := by
  induction h with
  | mk r hr ν hν P hP hlit hprem Pg hag ih =>
  intro ρ hρ hfix Y
  classical
  set X : Finset ℕ := (r.vars.map ν).toFinset ∪ C with hX
  set H : Finset ℕ := (r.headVars.map ν).toFinset ∪ C with hH
  have hXD : X ⊆ D := by
    intro x hx
    simp only [hX, Finset.mem_union, List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨v, hv, rfl⟩ | hx
    · exact hν v hv
    · exact hCD hx
  have hHX : H ⊆ X := by
    intro x hx
    simp only [hH, hX, Finset.mem_union, List.mem_toFinset, List.mem_map] at hx ⊢
    rcases hx with ⟨v, hv, rfl⟩ | hx
    · exact Or.inl ⟨v, Rule.mem_vars_of_head hv, rfl⟩
    · exact Or.inr hx
  have hCH : C ⊆ H := Finset.subset_union_right
  set N0 := (Y ∪ D.image ρ).sup id + 1 with hN0
  set ρ' : ℕ → ℕ := fun w => if w ∈ H then ρ w else N0 + w with hρ'
  have hρ'H : ∀ w ∈ H, ρ' w = ρ w := fun w hw => by simp [hρ', hw]
  have hρ'big : ∀ w, w ∉ H → N0 ≤ ρ' w := fun w hw => by simp [hρ', hw]
  have hsmall : ∀ y ∈ Y ∪ D.image ρ, y < N0 := fun y hy => lt_sup_succ hy
  have hinj' : Set.InjOn ρ' ↑D := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · rw [hρ'H x hxH, hρ'H y hyH] at hxy; exact hρ hx hy hxy
    · have h1 := hsmall (ρ x) (Finset.mem_union_right _ (Finset.mem_image_of_mem ρ hx))
      have h2 := hρ'big y hyH
      rw [hρ'H x hxH] at hxy; omega
    · have h1 := hsmall (ρ y) (Finset.mem_union_right _ (Finset.mem_image_of_mem ρ hy))
      have h2 := hρ'big x hxH
      rw [hρ'H y hyH] at hxy; omega
    · simp only [hρ', hxH, hyH, ↓reduceIte] at hxy; omega
  have hfix' : ∀ c ∈ C, ρ' c = c := fun c hc => by rw [hρ'H c (hCH hc), hfix c hc]
  -- values of terms
  have hvarX : ∀ v ∈ r.vars, ν v ∈ X := fun v hv => by
    simp only [hX, Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact Or.inl ⟨v, hv, rfl⟩
  have heval : ∀ l ∈ r.body, ∀ t ∈ Literal.terms l, t.eval ν ∈ X := by
    intro l hl t ht
    rcases eval_cases hl ht ν with ⟨v, hv, he, -⟩ | ⟨c, rfl, he⟩
    · rw [he]; exact hvarX v hv
    · rw [he]; exact Finset.mem_union_right _ (hC r hr l hl c ht)
  have hevalρ : ∀ l ∈ r.body, ∀ t ∈ Literal.terms l, t.eval (ρ' ∘ ν) = ρ' (t.eval ν) := by
    intro l hl t ht
    exact eval_comp_of_fix fun c hc => hfix' c (hC r hr l hl c (hc ▸ ht))
  have hmapρ : ∀ l ∈ r.body, ∀ ts : List Term, (∀ t ∈ ts, t ∈ Literal.terms l) →
      ts.map (Term.eval (ρ' ∘ ν)) = (ts.map (Term.eval ν)).map ρ' := by
    intro l hl ts hts
    rw [List.map_map]
    exact List.map_congr_left fun t ht => hevalρ l hl t (hts t ht)
  have hmemX : ∀ l ∈ r.body, ∀ ts : List Term, (∀ t ∈ ts, t ∈ Literal.terms l) →
      ∀ c ∈ ts.map (Term.eval ν), c ∈ X := by
    intro l hl ts hts c hc
    simp only [List.mem_map] at hc
    obtain ⟨t, ht, rfl⟩ := hc
    exact heval l hl t (hts t ht)
  -- the facts of `P` over `X`, renamed
  set Jstar : Finset Fact := (P.filter (fun g => ∀ c ∈ g.2, c ∈ X)).image (Fact.map ρ')
    with hJstar
  have mem_Jstar : ∀ f, f ∈ Jstar ↔ ∃ g ∈ P, (∀ c ∈ g.2, c ∈ X) ∧ Fact.map ρ' g = f := by
    intro f
    simp only [hJstar, Finset.mem_image, Finset.mem_filter, and_assoc]
  have hρ'C : ∀ c ∈ C, c ∈ D.image ρ' := fun c hc =>
    Finset.mem_image.mpr ⟨c, hCD hc, hfix' c hc⟩
  have hXimg : X.image ρ' ⊆ D.image ρ' := Finset.image_subset_image hXD
  -- a fact of `J2` over the renamed domain comes from `P`
  have pull : ∀ (T : Finset ℕ), T ⊆ X → ∀ f, FactWellFormed sch f →
      (∀ c ∈ f.2, c ∈ T.image ρ') →
      ∃ g, Fact.map ρ' g = f ∧ (∀ c ∈ g.2, c ∈ T) ∧ InD sch D g := by
    intro T hT f hf hfT
    obtain ⟨g, hgf, hgT⟩ := exists_preimage hfT
    exact ⟨g, hgf, hgT, FactWellFormed.of_map (hgf ▸ hf), fun c hc => hXD (hT (hgT c hc))⟩
  -- the accumulated premises
  have inner : ∀ L : List Literal, (∀ l ∈ L, l ∈ r.body) →
      ∃ (E' : Finset ℕ) (J' : Finset Fact),
        Disjoint E' (Y ∪ D.image ρ ∪ D.image ρ') ∧
        (∀ f ∈ J', FactWellFormed sch f ∧ ∀ c ∈ f.2, c ∈ X.image ρ' ∨ c ∈ E') ∧
        (∀ f ∈ J', (∀ c ∈ f.2, c ∈ D.image ρ') → f ∈ Jstar) ∧
        (∀ S ts, Literal.idb S ts ∈ L → ∀ J'' : Set Fact,
          (∀ f : Fact, (∀ c ∈ f.2, c ∈ X.image ρ' ∨ c ∈ E') → (f ∈ J'' ↔ f ∈ Jstar ∨ f ∈ J')) →
          Derives Q J'' S ((ts.map (Term.eval ν)).map ρ')) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
    | cons l L ihL =>
      intro hL
      obtain ⟨E1, J1, hE1, hJ1, hJ1s, hD1⟩ := ihL (fun l hl => hL l (by simp [hl]))
      have hlb : l ∈ r.body := hL l (by simp)
      have keep : (∀ S ts, Literal.idb S ts ≠ l) →
          ∃ (E' : Finset ℕ) (J' : Finset Fact),
          Disjoint E' (Y ∪ D.image ρ ∪ D.image ρ') ∧
          (∀ f ∈ J', FactWellFormed sch f ∧ ∀ c ∈ f.2, c ∈ X.image ρ' ∨ c ∈ E') ∧
          (∀ f ∈ J', (∀ c ∈ f.2, c ∈ D.image ρ') → f ∈ Jstar) ∧
          (∀ S ts, Literal.idb S ts ∈ l :: L → ∀ J'' : Set Fact,
            (∀ f : Fact, (∀ c ∈ f.2, c ∈ X.image ρ' ∨ c ∈ E') →
              (f ∈ J'' ↔ f ∈ Jstar ∨ f ∈ J')) →
            Derives Q J'' S ((ts.map (Term.eval ν)).map ρ')) := by
        intro hne
        refine ⟨E1, J1, hE1, hJ1, hJ1s, fun S ts hmem => ?_⟩
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h (hne S ts)
        · exact hD1 S ts h
      cases l with
      | edb R ts => exact keep (by intros; simp)
      | eq s t => exact keep (by intros; simp)
      | negEdb R ts => exact keep (by intros; simp)
      | neq s t => exact keep (by intros; simp)
      | idb S0 ts0 =>
        set a0 := ts0.map (Term.eval ν) with ha0
        have ha0X : ∀ c ∈ a0, c ∈ X := hmemX _ hlb ts0 (fun t ht => ht)
        obtain ⟨E2, J2, hE2Y, hE2D, hJ2, hag2, hder2⟩ :=
          ih S0 ts0 hlb ρ' hinj' hfix' (Y ∪ D.image ρ ∪ D.image ρ' ∪ E1)
        have hag2' := hag2 P rfl
        set T0 : Finset ℕ := a0.toFinset ∪ C with hT0
        have hT0X : T0 ⊆ X := by
          intro x hx
          simp only [hT0, Finset.mem_union, List.mem_toFinset] at hx
          rcases hx with hx | hx
          · exact ha0X x hx
          · exact Finset.mem_union_right _ hx
        -- constants of `J2` that are in the renamed domain are renamed from `T0`
        have hJ2T : ∀ f ∈ J2, ∀ c ∈ f.2, c ∈ D.image ρ' → c ∈ T0.image ρ' := by
          intro f hf c hc hcD
          rcases (hJ2 f hf).2 c hc with h | h | h
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
            exact Finset.mem_image_of_mem ρ'
              (Finset.mem_union_left _ (List.mem_toFinset.mpr hd))
          · exact Finset.mem_image.mpr ⟨c, Finset.mem_union_right _ h, hfix' c h⟩
          · exact absurd hcD (Finset.disjoint_left.mp hE2D h)
        have F1 : ∀ f ∈ J2, (∀ c ∈ f.2, c ∈ D.image ρ') → f ∈ Jstar := by
          intro f hf hfD
          obtain ⟨g, hgf, hgT, hgD⟩ := pull T0 hT0X f (hJ2 f hf).1
            (fun c hc => hJ2T f hf c hc (hfD c hc))
          have hgP : g ∈ P := (hag2' g hgD (fun c hc => by
            have := hgT c hc
            simp only [hT0, Finset.mem_union, List.mem_toFinset] at this
            exact this)).mpr (hgf ▸ hf)
          exact (mem_Jstar f).mpr ⟨g, hgP, fun c hc => hT0X (hgT c hc), hgf⟩
        -- a fact of `Jstar` over the constants of `J2` is in `J2`
        have F2 : ∀ f ∈ Jstar, (∀ c ∈ f.2, c ∈ a0.map ρ' ∨ c ∈ C ∨ c ∈ E2) → f ∈ J2 := by
          intro f hf hfZ
          obtain ⟨g, hgP, hgX, rfl⟩ := (mem_Jstar f).mp hf
          have hgT : ∀ c ∈ g.2, c ∈ a0 ∨ c ∈ C := by
            intro c hc
            have hcm : ρ' c ∈ (Fact.map ρ' g).2 := by
              simp only [Fact.map, List.mem_map]; exact ⟨c, hc, rfl⟩
            rcases hfZ _ hcm with h | h | h
            · obtain ⟨d, hd, hdc⟩ := List.mem_map.mp h
              left
              rw [← hinj' (hXD (ha0X d hd)) (hXD (hgX c hc)) hdc]; exact hd
            · right
              have : c = ρ' c := hinj' (hXD (hgX c hc)) (hCD h) (by rw [hfix' _ h])
              rw [this]; exact h
            · exact absurd (Finset.mem_image_of_mem ρ' (hXD (hgX c hc)))
                (Finset.disjoint_left.mp hE2D h)
          exact (hag2' g (hP g hgP) hgT).mp hgP
        -- constants of facts of `J2` are not in `E1`, nor those of `J1` in `E2`
        have hE12 : Disjoint E1 E2 := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact Finset.disjoint_left.mp hE2Y hx2 (Finset.mem_union_right _ hx1)
        have hE1D : Disjoint E1 (D.image ρ') :=
          Finset.disjoint_of_subset_right Finset.subset_union_right hE1
        refine ⟨E1 ∪ E2, J1 ∪ J2, ?_, ?_, ?_, ?_⟩
        · refine Finset.disjoint_union_left.mpr ⟨hE1, ?_⟩
          exact Finset.disjoint_of_subset_right Finset.subset_union_left hE2Y
        · intro f hf
          rcases Finset.mem_union.mp hf with hf | hf
          · refine ⟨(hJ1 f hf).1, fun c hc => ?_⟩
            rcases (hJ1 f hf).2 c hc with h | h
            · exact Or.inl h
            · exact Or.inr (Finset.mem_union_left _ h)
          · refine ⟨(hJ2 f hf).1, fun c hc => ?_⟩
            rcases (hJ2 f hf).2 c hc with h | h | h
            · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
              exact Or.inl (Finset.mem_image_of_mem ρ' (ha0X d hd))
            · exact Or.inl (Finset.mem_image.mpr ⟨c, Finset.mem_union_right _ h, hfix' c h⟩)
            · exact Or.inr (Finset.mem_union_right _ h)
        · intro f hf hfD
          rcases Finset.mem_union.mp hf with hf | hf
          · exact hJ1s f hf hfD
          · exact F1 f hf hfD
        · intro S ts hmem J'' hJ''
          rcases List.mem_cons.mp hmem with h | h
          · -- the new premise
            simp only [Literal.idb.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine hder2 J'' fun f hfZ => ?_
            have hfZ' : ∀ c ∈ f.2, c ∈ X.image ρ' ∨ c ∈ E1 ∪ E2 := by
              intro c hc
              rcases hfZ c hc with h | h | h
              · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
                exact Or.inl (Finset.mem_image_of_mem ρ' (ha0X d hd))
              · exact Or.inl (Finset.mem_image.mpr ⟨c, Finset.mem_union_right _ h, hfix' c h⟩)
              · exact Or.inr (Finset.mem_union_right _ h)
            rw [hJ'' f hfZ', Finset.mem_union]
            constructor
            · rintro (hf | hf | hf)
              · exact F2 f hf hfZ
              · -- a fact of `J1` over the constants of `J2`
                refine F2 f (hJ1s f hf fun c hc => ?_) hfZ
                rcases (hJ1 f hf).2 c hc with h | h
                · exact hXimg h
                · exfalso
                  rcases hfZ c hc with h' | h' | h'
                  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h'
                    exact Finset.disjoint_left.mp hE1D h
                      (Finset.mem_image_of_mem ρ' (hXD (ha0X d hd)))
                  · exact Finset.disjoint_left.mp hE1D h (hρ'C c h')
                  · exact Finset.disjoint_left.mp hE12 h h'
              · exact hf
            · intro hf; exact Or.inr (Or.inr hf)
          · -- an old premise
            refine hD1 S ts h J'' fun f hfZ => ?_
            have hfZ' : ∀ c ∈ f.2, c ∈ X.image ρ' ∨ c ∈ E1 ∪ E2 := by
              intro c hc
              rcases hfZ c hc with h | h
              · exact Or.inl h
              · exact Or.inr (Finset.mem_union_left _ h)
            rw [hJ'' f hfZ', Finset.mem_union]
            constructor
            · rintro (hf | hf | hf)
              · exact Or.inl hf
              · exact Or.inr hf
              · refine Or.inl (F1 f hf fun c hc => ?_)
                rcases hfZ c hc with h | h
                · exact hXimg h
                · exfalso
                  rcases (hJ2 f hf).2 c hc with h' | h' | h'
                  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h'
                    exact Finset.disjoint_left.mp hE1D h
                      (Finset.mem_image_of_mem ρ' (hXD (ha0X d hd)))
                  · exact Finset.disjoint_left.mp hE1D h (hρ'C c h')
                  · exact Finset.disjoint_left.mp hE12 h h'
            · rintro (hf | hf)
              · exact Or.inl hf
              · exact Or.inr (Or.inl hf)
  obtain ⟨E', J', hE', hJ', hJ's, hD'⟩ := inner r.body (fun l hl => hl)
  -- the conclusion
  set a := r.headVars.map ν with ha
  have hhead : a.map ρ = r.headVars.map (ρ' ∘ ν) := by
    rw [ha, List.map_map]
    refine List.map_congr_left fun v hv => ?_
    simp only [Function.comp_apply]
    exact (hρ'H _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hv)))).symm
  set E := (X \ H).image ρ' ∪ E' with hE
  have hXZ : ∀ c ∈ X.image ρ', c ∈ a.map ρ ∨ c ∈ C ∨ c ∈ E := by
    intro c hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    by_cases hwH : w ∈ H
    · rw [hρ'H w hwH]
      simp only [hH, Finset.mem_union, List.mem_toFinset] at hwH
      rcases hwH with hwH | hwH
      · exact Or.inl (List.mem_map_of_mem hwH)
      · exact Or.inr (Or.inl (by rw [hfix w hwH]; exact hwH))
    · exact Or.inr (Or.inr (Finset.mem_union_left _
        (Finset.mem_image_of_mem ρ' (Finset.mem_sdiff.mpr ⟨hw, hwH⟩))))
  refine ⟨E, Jstar ∪ J', ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hxY
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have := hρ'big w (Finset.mem_sdiff.mp hw).2
      have := hsmall _ (Finset.mem_union_left _ hxY)
      omega
    · exact Finset.disjoint_of_subset_right
        (Finset.subset_union_left.trans Finset.subset_union_left) hE'
  · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hxY
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have := hρ'big w (Finset.mem_sdiff.mp hw).2
      have := hsmall _ (Finset.mem_union_right _ hxY)
      omega
    · exact Finset.disjoint_of_subset_right
        (Finset.subset_union_right.trans Finset.subset_union_left) hE'
  · intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨g, hgP, hgX, rfl⟩ := (mem_Jstar f).mp hf
      refine ⟨FactWellFormed.map (hP g hgP).1 ρ', fun c hc => ?_⟩
      simp only [Fact.map, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact hXZ _ (Finset.mem_image_of_mem ρ' (hgX d hd))
    · refine ⟨(hJ' f hf).1, fun c hc => ?_⟩
      rcases (hJ' f hf).2 c hc with h | h
      · exact hXZ c h
      · exact Or.inr (Or.inr (Finset.mem_union_right _ h))
  · intro P' hP' f hfD hfH
    have hfH' : ∀ c ∈ f.2, c ∈ H := fun c hc => by
      simp only [hH, Finset.mem_union, List.mem_toFinset]; exact hfH c hc
    rw [hag P' hP' f hfD hfH, Fact.map_congr (ι' := ρ') (fun c hc => (hρ'H c (hfH' c hc)).symm)]
    have back : Fact.map ρ' f ∈ Jstar → f ∈ P := by
      intro hm
      obtain ⟨g, hgP, hgX, hg⟩ := (mem_Jstar _).mp hm
      have := Fact.map_injOn hinj' (fun c hc => hXD (hgX c hc)) hfD.2 hg
      exact this ▸ hgP
    constructor
    · intro hfP
      exact Finset.mem_union_left _ ((mem_Jstar _).mpr ⟨f, hfP, fun c hc => hHX (hfH' c hc), rfl⟩)
    · intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact back hm
      · refine back (hJ's _ hm fun c hc => ?_)
        simp only [Fact.map, List.mem_map] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        exact Finset.mem_image_of_mem ρ' (hfD.2 d hd)
  · intro J'' hJ''
    have hagree : ∀ f : Fact, (∀ c ∈ f.2, c ∈ X.image ρ' ∨ c ∈ E') →
        (f ∈ J'' ↔ f ∈ Jstar ∨ f ∈ J') := by
      intro f hf
      rw [hJ'' f fun c hc => ?_, Finset.mem_union]
      rcases hf c hc with h | h
      · exact hXZ c h
      · exact Or.inr (Or.inr (Finset.mem_union_right _ h))
    have hZ : ∀ f : Fact, (∀ c ∈ f.2, c ∈ X.image ρ') → (f ∈ J'' ↔ f ∈ Jstar ∨ f ∈ J') :=
      fun f hf => hagree f fun c hc => Or.inl (hf c hc)
    rw [hhead]
    refine Derives.rule r hr (ρ' ∘ ν) (fun S ts hl => ?_) (fun l hl => ?_)
    · rw [hmapρ _ hl ts (fun t ht => ht)]
      exact hD' S ts hl J'' hagree
    · have notin : ∀ g : Fact, (∀ c ∈ g.2, c ∈ X) → g ∉ P → Fact.map ρ' g ∉ J'' := by
        intro g hgX hgP hm
        have hgX' : ∀ c ∈ (Fact.map ρ' g).2, c ∈ X.image ρ' := by
          intro c hc
          simp only [Fact.map, List.mem_map] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          exact Finset.mem_image_of_mem ρ' (hgX d hd)
        have back : Fact.map ρ' g ∈ Jstar → False := by
          intro hm'
          obtain ⟨g', hg'P, hg'X, hg'⟩ := (mem_Jstar _).mp hm'
          have := Fact.map_injOn hinj' (fun c hc => hXD (hg'X c hc))
            (fun c hc => hXD (hgX c hc)) hg'
          exact hgP (this ▸ hg'P)
        rcases (hZ _ hgX').mp hm with hm | hm
        · exact back hm
        · exact back (hJ's _ hm fun c hc => hXimg (hgX' c hc))
      cases l with
      | edb R ts =>
        have h1 := hlit _ hl
        simp only [Problem.Literal.HoldsExt, Finset.mem_coe] at h1 ⊢
        have hgX := hmemX _ hl ts (fun t ht => ht)
        rw [hmapρ _ hl ts (fun t ht => ht)]
        refine (hZ _ fun c hc => ?_).mpr (Or.inl ((mem_Jstar _).mpr ⟨_, h1, hgX, rfl⟩))
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        exact Finset.mem_image_of_mem ρ' (hgX d hd)
      | idb S ts => trivial
      | eq s t =>
        have h1 := hlit _ hl
        simp only [Problem.Literal.HoldsExt] at h1 ⊢
        rw [hevalρ _ hl s (by simp [Literal.terms]), hevalρ _ hl t (by simp [Literal.terms]), h1]
      | negEdb R ts =>
        have h1 := hlit _ hl
        simp only [Problem.Literal.HoldsExt, Finset.mem_coe] at h1 ⊢
        rw [hmapρ _ hl ts (fun t ht => ht)]
        exact notin _ (hmemX _ hl ts (fun t ht => ht)) h1
      | neq s t =>
        have h1 := hlit _ hl
        simp only [Problem.Literal.HoldsExt] at h1 ⊢
        rw [hevalρ _ hl s (by simp [Literal.terms]), hevalρ _ hl t (by simp [Literal.terms])]
        exact fun he => h1 (hinj' (hXD (heval _ hl s (by simp [Literal.terms])))
          (hXD (heval _ hl t (by simp [Literal.terms]))) he)


/-! ### Main equivalences -/

/-- A repair exists iff some finite instance over `Σ` has `a` in the answer. -/
theorem repair_iff (sch : Schema) (Q : Program) (I : Finset Fact)
    (hI : ∀ f ∈ I, FactWellFormed sch f) (a : List ℕ) :
    (∃ U : Update, U.IsRepair sch Q I a) ↔
      ∃ J : Finset Fact, (∀ f ∈ J, FactWellFormed sch f) ∧ Derives Q ↑J Q.ans a := by
  classical
  constructor
  · rintro ⟨U, ⟨hins, hdel⟩, hans⟩
    refine ⟨U.apply I, fun f hf => ?_, hans⟩
    simp only [Update.apply, Finset.mem_sdiff, Finset.mem_union] at hf
    rcases hf.1 with h | h
    · exact hI f h
    · exact (hins f h).1
  · rintro ⟨J, hJ, hans⟩
    refine ⟨⟨J \ I, I \ J⟩, ⟨fun f hf => ?_, Finset.sdiff_subset⟩, ?_⟩
    · simp only [Finset.mem_sdiff] at hf
      exact ⟨hJ f hf.1, hf.2⟩
    · have : Update.apply I ⟨J \ I, I \ J⟩ = J := by
        ext f
        simp only [Update.apply, Finset.mem_sdiff, Finset.mem_union]
        by_cases h1 : f ∈ I <;> by_cases h2 : f ∈ J <;> simp [h1, h2]
      rw [InAnswer, this]
      exact hans

/-- **Abstract derivations characterize satisfiability.** -/
theorem exists_iff_absDer (hC : ConstsIn Q C) (hCD : C ⊆ D) (hFD : F ⊆ D) (hFC : Disjoint F C)
    (hK : ∀ r ∈ Q.rules, r.vars.toFinset.card ≤ F.card) (S : IdbSym) (a : List ℕ)
    (ha : ∀ c ∈ a, c ∈ C) :
    (∃ J : Finset Fact, (∀ f ∈ J, FactWellFormed sch f) ∧ Derives Q ↑J S a) ↔
      AbsDer sch Q C D S a none := by
  classical
  constructor
  · rintro ⟨J, hJ, h⟩
    have := complete (sch := sch) hC hFD hFC hK J hJ h id (a.toFinset ∪ C)
      (fun c hc => Finset.mem_union_left _ (List.mem_toFinset.mpr hc)) Finset.subset_union_right
      (Set.injOn_id _) (fun _ _ => rfl) (fun w hw => by
        simp only [Finset.mem_union, List.mem_toFinset] at hw
        rcases hw with hw | hw
        · exact hCD (ha w hw)
        · exact hCD hw)
    rw [List.map_id] at this
    exact this.forget
  · intro h
    obtain ⟨E, J0, -, -, hJ0, -, hder⟩ := sound hC hCD h id (Set.injOn_id _) (fun _ _ => rfl) ∅
    refine ⟨J0, fun f hf => (hJ0 f hf).1, ?_⟩
    have := hder ↑J0 (fun f _ => Iff.rfl)
    rwa [List.map_id] at this

end ProofDL
