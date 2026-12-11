import Problem

/-!
# The semantics of ⪯^edit-dist-generalization-existence

A ⪯^edit-dist-generalization exists iff some candidate CQ `q'` fits `E` and
contains `q` (the edit distance is a natural number, so a minimum exists).
Following the paper (proof of Theorem 5.17 of the full version), this is
fitting existence for `E` extended with the canonical example of `q` as an
additional positive example, which we characterize through the direct product of
the positive examples (and `e_q`): a fitting CQ exists iff

* (a) every distinguished element of the product occurs in a fact of the product
  (safety), and
* (b) the product maps homomorphically to no negative example.

The product is taken over an arbitrary finite family `ex : ι → DataExample`
covering `e_q` and the positive examples.
-/

namespace Gen

open Problem

theorem isYes_iff (x : Instance) :
    IsYes x ↔ x.WellFormed ∧ ∃ q', x.Candidate q' ∧ x.FitsAbove q' := by
  constructor
  · rintro ⟨hw, q', hc, hf, -⟩
    exact ⟨hw, q', hc, hf⟩
  · rintro ⟨hw, hex⟩
    classical
    let P : ℕ → Prop := fun n => ∃ q', x.Candidate q' ∧ x.FitsAbove q' ∧ editDist x.query q' = n
    have hP : ∃ n, P n := let ⟨q', hc, hf⟩ := hex; ⟨_, q', hc, hf, rfl⟩
    obtain ⟨q', hc, hf, hd⟩ := Nat.find_spec hP
    refine ⟨hw, q', hc, hf, ?_⟩
    rintro ⟨q'', hc'', hf'', hlt⟩
    exact Nat.find_min hP (hd ▸ hlt) ⟨q'', hc'', hf'', rfl⟩

/-! ### Homomorphisms -/

theorem atom_map_id (a : Atom) : a.map id = a := by
  cases a; simp [Atom.map]

theorem atom_map_comp (a : Atom) (f g : ℕ → ℕ) : (a.map f).map g = a.map (g ∘ f) := by
  cases a; simp [Atom.map]

theorem isHom_comp {e₁ e₂ e₃ : FinExample} {f g : ℕ → ℕ} (hf : IsHom e₁ e₂ f)
    (hg : IsHom e₂ e₃ g) : IsHom e₁ e₃ (g ∘ f) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [← atom_map_comp]; exact hg.1 _ (hf.1 a ha)
  · rw [← List.map_map, hf.2, hg.2]

/-- The canonical example of `q`, as a data example. -/
def qex (q : CQ) : DataExample := ⟨q.body, q.head⟩

theorem qex_toFin (q : CQ) : (qex q).toFin = q.canonical := rfl

theorem answers_qex (q : CQ) : q.Answers (qex q) :=
  ⟨id, fun f hf => by rw [atom_map_id]; exact hf, by simp [qex, CQ.canonical, DataExample.toFin]⟩

/-! ### The product -/

section Product

variable {ι : Type} (ex : ι → DataExample) (i0 : ι)

/-- A choice of one fact per factor, all with the relation symbol and arity of
the fact chosen at `i0`: a fact of the product. -/
def Valid (c : ι → Atom) : Prop :=
  (∀ i, c i ∈ (ex i).facts) ∧ ∀ i, (c i).rel = (c i0).rel ∧ (c i).args.length = (c i0).args.length

/-- Column `p` of a choice: an element of the product. -/
def col (c : ι → Atom) (p : ℕ) : ι → ℕ := fun i => (c i).args.getD p 0

/-- The arguments of the product fact of a choice. -/
def cols (c : ι → Atom) : List (ι → ℕ) := (List.range (c i0).args.length).map (col c)

/-- Column `j` of the tuples: a distinguished element of the product. -/
def tcol (j : ℕ) : ι → ℕ := fun i => (ex i).tuple.getD j 0

/-- The distinguished tuple of the product. -/
def tcols : List (ι → ℕ) := (List.range (ex i0).tuple.length).map (tcol ex)

/-- `h` is a homomorphism from the product to `e`. -/
def ProdHom (h : (ι → ℕ) → ℕ) (e : DataExample) : Prop :=
  (∀ c, Valid ex i0 c → (⟨(c i0).rel, (cols i0 c).map h⟩ : Atom) ∈ e.facts) ∧
    (tcols ex i0).map h = e.tuple

/-- Condition (a): every distinguished element of the product occurs in a fact. -/
def CondA : Prop :=
  ∀ j < (ex i0).tuple.length, ∃ c, Valid ex i0 c ∧ ∃ p < (c i0).args.length, col c p = tcol ex j

theorem length_cols (c : ι → Atom) : (cols i0 c).length = (c i0).args.length := by
  simp [cols]

theorem cols_map_eq {c : ι → Atom} (hc : Valid ex i0 c) (i : ι) :
    (cols i0 c).map (fun v => v i) = (c i).args := by
  apply List.ext_getElem
  · simp [cols, (hc.2 i).2]
  · intro n h1 h2
    simp [cols, col, List.getElem?_eq_getElem h2]

theorem tcols_map_eq (i : ι) (hi : (ex i).tuple.length = (ex i0).tuple.length) :
    (tcols ex i0).map (fun v => v i) = (ex i).tuple := by
  apply List.ext_getElem
  · simp [tcols, hi]
  · intro n h1 h2
    simp [tcols, tcol, List.getElem?_eq_getElem h2]

/-- The choice of the images of an atom under a family of maps. -/
def imgChoice (g : ι → ℕ → ℕ) (α : Atom) : ι → Atom := fun i => α.map (g i)

theorem cols_imgChoice (g : ι → ℕ → ℕ) (α : Atom) :
    cols i0 (imgChoice g α) = α.args.map (fun v i => g i v) := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < α.args.length
  · simp only [cols, imgChoice, Atom.map, List.getElem?_map, List.length_map,
      List.getElem?_range hn, List.getElem?_eq_getElem hn, Option.map_some]
    congr 1
    funext i
    simp [col, imgChoice, Atom.map, List.getElem?_eq_getElem hn]
  · simp [cols, imgChoice, Atom.map, hn]

theorem tcols_eq_map (g : ι → ℕ → ℕ) (head : List ℕ)
    (hg : ∀ i, head.map (g i) = (ex i).tuple) :
    tcols ex i0 = head.map (fun v i => g i v) := by
  apply List.ext_getElem?
  intro n
  have hl : (ex i0).tuple.length = head.length := by rw [← hg i0, List.length_map]
  by_cases hn : n < head.length
  · simp only [tcols, List.getElem?_map, hl, List.getElem?_range hn,
      List.getElem?_eq_getElem hn, Option.map_some]
    congr 1
    funext i
    simp [tcol, ← hg i, List.getElem?_eq_getElem hn]
  · simp [tcols, hl, hn]

end Product

/-! ### The characterization -/

section Main

variable {ι : Type} [Finite ι] (ex : ι → DataExample) (i0 : ι)

theorem finite_valid : {c : ι → Atom | Valid ex i0 c}.Finite := by
  have : {c : ι → Atom | Valid ex i0 c} ⊆ Set.pi Set.univ (fun i => {a | a ∈ (ex i).facts}) :=
    fun c hc i _ => hc.1 i
  exact Set.Finite.subset (Set.Finite.pi fun i => (ex i).facts.finite_toSet) this

/-- **The characterization.** For a well-formed instance and a family of
examples consisting of `e_q` (at `i0`) and the positive examples, a candidate
CQ that fits and contains `q` exists iff (a) holds and the product maps to no
negative example. -/
theorem exists_fit_iff (x : Instance) (hw : x.WellFormed)
    (h0 : ex i0 = qex x.query)
    (hcov : ∀ i, ex i = qex x.query ∨ ex i ∈ x.pos)
    (hcov' : ∀ e ∈ x.pos, ∃ i, ex i = e) :
    (∃ q', x.Candidate q' ∧ x.FitsAbove q') ↔
      CondA ex i0 ∧ ∀ e ∈ x.neg, ¬ ∃ h, ProdHom ex i0 h e := by
  classical
  obtain ⟨hsafe, hnd, har, hlen⟩ := hw
  have hlenI : ∀ i, (ex i).tuple.length = (ex i0).tuple.length := by
    intro i
    rw [h0]
    rcases hcov i with h | h
    · rw [h]
    · exact hlen _ (List.mem_append_left _ h)
  constructor
  · rintro ⟨q', ⟨hqs, hqnd, hql, hqsig⟩, ⟨hfp, hfn⟩, hcont⟩
    have hg : ∀ i, ∃ g, IsHom q'.canonical (ex i).toFin g := by
      intro i
      rcases hcov i with h | h
      · rw [h]; exact hcont _ (answers_qex x.query)
      · exact hfp _ h
    choose g hg using hg
    have hfact : ∀ α ∈ q'.body, Valid ex i0 (imgChoice g α) := by
      intro α hα
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := (hg i).1 α (List.mem_toFinset.mpr hα)
        exact List.mem_toFinset.mp this
      · simp [imgChoice, Atom.map]
    have htc : tcols ex i0 = q'.head.map (fun v i => g i v) :=
      tcols_eq_map ex i0 g q'.head fun i => (hg i).2
    refine ⟨fun j hj => ?_, fun e he => ?_⟩
    · have hj' : j < q'.head.length := by
        have := congrArg List.length htc
        simp [tcols] at this
        omega
      obtain ⟨α, hα, hy⟩ := hqs _ (List.getElem_mem hj')
      obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem hy
      refine ⟨imgChoice g α, hfact α hα, p, by simpa [imgChoice, Atom.map] using hp, ?_⟩
      funext i
      have h1 : col (imgChoice g α) p i = g i α.args[p] := by
        simp [col, imgChoice, Atom.map, List.getElem?_eq_getElem hp]
      have h2 : tcol ex j i = g i q'.head[j] := by
        have := congrArg (fun l => l[j]?) ((hg i).2)
        simp only [CQ.canonical, DataExample.toFin, List.getElem?_map,
          List.getElem?_eq_getElem hj', Option.map_some] at this
        simp [tcol, ← this]
      rw [h1, h2, hpe]
    · rintro ⟨h, hh1, hh2⟩
      apply hfn e he
      refine ⟨fun v => h (fun i => g i v), fun f hf => ?_, ?_⟩
      · have hf' := List.mem_toFinset.mp hf
        have := hh1 _ (hfact f hf')
        rw [cols_imgChoice, List.map_map] at this
        apply List.mem_toFinset.mpr
        simpa [imgChoice, Atom.map, Function.comp_def] using this
      · change q'.head.map _ = e.tuple
        rw [← hh2, htc, List.map_map]
        rfl
  · rintro ⟨hA, hB⟩
    obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (ι → ℕ)
    let dec : ℕ → ι → ℕ := Function.invFun enc
    have hdec : ∀ v, dec (enc v) = v := Function.leftInverse_invFun henc
    let prodAtom : (ι → Atom) → Atom := fun c => ⟨(c i0).rel, (cols i0 c).map enc⟩
    let body : List Atom := ((finite_valid ex i0).toFinset.image prodAtom).toList
    have hbody : ∀ α, α ∈ body ↔ ∃ c, Valid ex i0 c ∧ prodAtom c = α := by
      intro α
      simp [body]
    let q' : CQ := ⟨(tcols ex i0).map enc, body⟩
    -- the projections
    have hproj : ∀ i, IsHom q'.canonical (ex i).toFin (fun n => dec n i) := by
      intro i
      refine ⟨fun f hf => ?_, ?_⟩
      · obtain ⟨c, hc, rfl⟩ := (hbody f).mp (List.mem_toFinset.mp hf)
        apply List.mem_toFinset.mpr
        have : (prodAtom c).map (fun n => dec n i) = c i := by
          simp only [prodAtom, Atom.map, List.map_map, Function.comp_def, hdec]
          rw [cols_map_eq ex i0 hc i, ← (hc.2 i).1]
        rw [this]
        exact hc.1 i
      · simp only [q', CQ.canonical, DataExample.toFin, List.map_map, Function.comp_def, hdec]
        exact tcols_map_eq ex i0 i (hlenI i)
    refine ⟨q', ⟨?_, ?_, ?_, ?_⟩, ⟨fun e he => ?_, fun e he => ?_⟩, ?_⟩
    · -- safety
      intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      obtain ⟨c, hc, p, hp, hcp⟩ := hA j (List.mem_range.mp hj)
      refine ⟨prodAtom c, (hbody _).mpr ⟨c, hc, rfl⟩, ?_⟩
      simp only [prodAtom, cols]
      exact List.mem_map.mpr ⟨col c p, List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩,
        by rw [hcp]⟩
    · -- distinct answer variables
      simp only [q', tcols, List.map_map]
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
      have hab' : tcol ex a = tcol ex b := henc hab
      have := congrFun hab' i0
      simp only [tcol, h0, qex] at this
      have ha' : a < x.query.head.length := by
        have := List.mem_range.mp ha; rw [h0] at this; exact this
      have hb' : b < x.query.head.length := by
        have := List.mem_range.mp hb; rw [h0] at this; exact this
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at this
      exact (List.Nodup.getElem_inj_iff hnd).mp this
    · simp [q', tcols, h0, qex]
    · intro α hα
      obtain ⟨c, hc, rfl⟩ := (hbody α).mp hα
      have hm : c i0 ∈ x.query.body := by
        have := hc.1 i0; rw [h0] at this; exact this
      refine Or.inl ⟨c i0, hm, ?_⟩
      simp [Atom.sig, prodAtom, length_cols]
    · obtain ⟨i, rfl⟩ := hcov' e he
      exact ⟨_, hproj i⟩
    · rintro ⟨g, hg1, hg2⟩
      refine hB e he ⟨g ∘ enc, fun c hc => ?_, ?_⟩
      · have := hg1 (prodAtom c) (List.mem_toFinset.mpr ((hbody _).mpr ⟨c, hc, rfl⟩))
        have := List.mem_toFinset.mp this
        simpa [prodAtom, Atom.map, List.map_map] using this
      · change _ = e.toFin.tuple
        rw [← hg2]
        simp [q', CQ.canonical, List.map_map]
    · intro e ⟨f, hf⟩
      have h0' : (ex i0).toFin = x.query.canonical := by rw [h0]; rfl
      have := hproj i0
      rw [h0'] at this
      exact ⟨_, isHom_comp this hf⟩

end Main

end Gen
