import Proof.Fold

/-!
# Fitting existence through the product of the positive examples

`key`: a candidate CQ fitting `E` exists iff every value of the distinguished tuple of the product
of the positive examples occurs in a fact of the product, and no negative example admits a
homomorphism from the expansion `qstar` of the product in which each answer variable is a fresh
copy of the corresponding element (needed because candidates have repetition-free answer
variables). Such a homomorphism is described by `GoodH`.
-/

open Problem

namespace Proof

/-! ### The instance described by a raw instance -/

theorem mem_cook_pos {r : RInst} {e : DataExample} : e ∈ (cook r).pos ↔ ∃ ρ ∈ r.2.1, toEx ρ = e := by
  simp [cook]

theorem mem_cook_neg {r : RInst} {e : DataExample} : e ∈ (cook r).neg ↔ ∃ ρ ∈ r.2.2, toEx ρ = e := by
  simp [cook]

theorem cook_atoms {r : RInst} {α : Atom} : α ∈ (cook r).Atoms ↔ α ∈ allAtoms r := by
  simp only [Instance.Atoms, cook, Set.mem_ofPred_eq, allAtoms, List.mem_append, List.mem_flatMap,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro (h | ⟨e, ⟨ρ, hρ, rfl⟩, h⟩ | ⟨e, ⟨ρ, hρ, rfl⟩, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨ρ, hρ, by simpa [toEx] using h⟩)
    · exact Or.inr ⟨ρ, hρ, by simpa [toEx] using h⟩
  · rintro ((h | ⟨ρ, hρ, h⟩) | ⟨ρ, hρ, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨_, ⟨ρ, hρ, rfl⟩, by simpa [toEx] using h⟩)
    · exact Or.inr (Or.inr ⟨_, ⟨ρ, hρ, rfl⟩, by simpa [toEx] using h⟩)

theorem answers_toEx {q : CQ} {ρ : REx} : q.Answers (toEx ρ).facts (toEx ρ).tuple ↔
    ∃ h : ℕ → ℕ, (∀ α ∈ q.body, α.map h ∈ ρ.1) ∧ q.head.map h = ρ.2 := by
  simp [CQ.Answers, toEx]

/-! ### The distinguished tuple of the product -/

theorem length_piT (n : ℕ) (r : RInst) : (piT n r).length = r.1.head.length := by
  simp [piT]

theorem getElem_piT (n : ℕ) (r : RInst) (i : ℕ) (hi : i < (piT n r).length) :
    (piT n r)[i] = (r.2.1.take n).map (fun e => e.2.getD i 0) := by
  simp [piT, List.getElem_zipIdx]

theorem getD_piT (n : ℕ) (r : RInst) (i : ℕ) (hi : i < r.1.head.length) :
    (piT n r).getD i [] = (r.2.1.take n).map (fun e => e.2.getD i 0) := by
  have hi' : i < (piT n r).length := by rwa [length_piT]
  rw [List.getD_eq_getElem _ _ hi', getElem_piT]

theorem mem_piT {n : ℕ} {r : RInst} {c : List ℕ} : c ∈ piT n r ↔
    ∃ i < r.1.head.length, c = (r.2.1.take n).map (fun e => e.2.getD i 0) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rwa [length_piT] at hi, getElem_piT n r i hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rwa [length_piT], getElem_piT n r i _⟩

/-! ### Homomorphisms from the expansion of the product -/

/-- A homomorphism, given on the elements of the product by `h`, from the expansion of the product
facts `Pi` into the raw example `ρ`. -/
def GoodH (h : List ℕ → ℕ) (pi : List (List ℕ)) (ρ : REx) (Pi : List PF) : Prop :=
  ∀ f ∈ Pi, ∀ w : List ℕ, List.Forall₂ (fun v c => v ∈ Sset h pi ρ.2 c) w f.2 →
    (⟨f.1, w⟩ : Atom) ∈ ρ.1

theorem forall₂_map_eq {R : ℕ → List ℕ → Prop} {g : ℕ → ℕ} {φ : List ℕ → ℕ}
    (hR : ∀ v c, R v c → g v = φ c) : ∀ {w cs}, List.Forall₂ R w cs → w.map g = cs.map φ
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [hR _ _ h, forall₂_map_eq hR t]

theorem forall₂_lift {R S : ℕ → List ℕ → Prop} {g : ℕ → ℕ}
    (hR : ∀ v c, R v c → ∃ u, S u c ∧ g u = v) :
    ∀ {w cs}, List.Forall₂ R w cs → ∃ us, List.Forall₂ S us cs ∧ us.map g = w
  | _, _, .nil => ⟨[], .nil, rfl⟩
  | _, _, .cons h t => by
    obtain ⟨u, hu, rfl⟩ := hR _ _ h
    obtain ⟨us, hus, rfl⟩ := forall₂_lift hR t
    exact ⟨u :: us, .cons hu hus, rfl⟩

/-! ### Forward direction -/

theorem key_forward (n : ℕ) (r : RInst) (hn : r.2.1.length ≤ n) (hwf : (cook r).WellFormed)
    (q' : CQ) (hc : (cook r).Candidate q') (hf : q'.Fits (cook r).pos (cook r).neg) :
    (∀ c ∈ piT n r, ∃ f ∈ prodFacts n r, c ∈ f.2) ∧
      ∀ ρ ∈ r.2.2, ∀ h, ¬ GoodH h (piT n r) ρ (prodFacts n r) := by
  obtain ⟨hsafe', hnodup', hlen', hatoms'⟩ := hc
  obtain ⟨hpos, hneg⟩ := hf
  have hlen : q'.head.length = r.1.head.length := hlen'
  have htake : r.2.1.take n = r.2.1 := List.take_of_length_le hn
  have hH : ∀ l, ∃ H : ℕ → ℕ, l < r.2.1.length →
      (∀ α ∈ q'.body, α.map H ∈ (r.2.1.getD l ([], [])).1) ∧
        q'.head.map H = (r.2.1.getD l ([], [])).2 := by
    intro l
    by_cases hl : l < r.2.1.length
    · have hmem : toEx (r.2.1.getD l ([], [])) ∈ (cook r).pos :=
        mem_cook_pos.2 ⟨_, by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl, rfl⟩
      obtain ⟨H, h1, h2⟩ := answers_toEx.1 (hpos _ hmem)
      exact ⟨H, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨id, fun h => absurd h hl⟩
  choose H hH using hH
  let elt : ℕ → List ℕ := fun v => (List.range r.2.1.length).map (fun l => H l v)
  have hprod : ∀ α ∈ q'.body, (α.rel, α.args.map elt) ∈ prodFacts n r := by
    intro α hα
    rw [prodFacts_eq, htake]
    apply fold_I4
    · obtain ⟨β, hβ, h1, h2⟩ := hatoms' α hα
      rw [mem_units]
      refine ⟨β, cook_atoms.1 hβ, ?_⟩
      simp only [List.map_const', h1, h2]
    · intro l hl; exact (hH l hl).1 α hα
  have helt : ∀ i (hi : i < q'.head.length),
      elt (q'.head[i]) = (r.2.1.take n).map (fun e => e.2.getD i 0) := by
    intro i hi
    rw [htake]
    apply List.ext_getElem (by simp [elt])
    intro l h1 h2
    have hl : l < r.2.1.length := by simpa [elt] using h1
    have := congrArg (fun t => t.getD i 0) (hH l hl).2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some] at this
    simp only [elt, List.getElem_map, List.getElem_range, this, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hl, Option.getD_some]
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_piT.1 hc
    have hi' : i < q'.head.length := by omega
    obtain ⟨α, hα, hy⟩ := hsafe' _ (List.getElem_mem hi')
    exact ⟨_, hprod α hα, by rw [← helt i hi']; exact List.mem_map_of_mem hy⟩
  · intro ρ hρ h hgood
    have hρlen : ρ.2.length = r.1.head.length :=
      hwf.2.2.2.1 (toEx ρ) (mem_cook_neg.2 ⟨ρ, hρ, rfl⟩)
    classical
    let g : ℕ → ℕ := fun v => if v ∈ q'.head then ρ.2.getD (q'.head.idxOf v) 0 else h (elt v)
    apply hneg (toEx ρ) (mem_cook_neg.2 ⟨ρ, hρ, rfl⟩)
    refine answers_toEx.2 ⟨g, ?_, ?_⟩
    · intro α hα
      have := hgood _ (hprod α hα) (α.args.map g) (by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        intro v hv
        by_cases hvh : v ∈ q'.head
        · have hi : q'.head.idxOf v < q'.head.length := List.idxOf_lt_length_iff.2 hvh
          have hv' : q'.head[q'.head.idxOf v] = v := List.getElem_idxOf hi
          have hgv : g v = ρ.2.getD (q'.head.idxOf v) 0 := if_pos hvh
          rw [hgv]
          apply List.mem_cons_of_mem
          rw [List.mem_map]
          set i := q'.head.idxOf v
          have hi1 : i < (piT n r).length := by rw [length_piT]; omega
          have hi2 : i < ρ.2.length := by omega
          refine ⟨((piT n r)[i], ρ.2[i]), ?_, ?_⟩
          · rw [List.mem_filter]
            refine ⟨?_, ?_⟩
            · rw [List.mem_iff_getElem]
              exact ⟨i, by simp; omega, by simp⟩
            · simp only [decide_eq_true_eq]
              rw [getElem_piT, ← helt i hi, hv']
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        · have hgv : g v = h (elt v) := if_neg hvh
          rw [hgv]
          exact List.mem_cons_self)
      simpa [Atom.map] using this
    · apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      have hi : i < q'.head.length := by simpa using h1
      simp only [List.getElem_map, g, if_pos (List.getElem_mem hi),
        List.Nodup.idxOf_getElem hnodup' i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
        Option.getD_some]

/-! ### The expansion of the product as a CQ -/

noncomputable def encV (c : List ℕ) : ℕ := 2 * Encodable.encode c + 1

/-- The variables standing for the product element `c`: its own variable and the fresh copies
`2 i` of the answer variables `i` with `πᵢ = c`. -/
noncomputable def Pv (pi : List (List ℕ)) (k : ℕ) (c : List ℕ) : List ℕ :=
  encV c :: ((List.range k).filter (fun i => pi.getD i [] = c)).map (2 * ·)

/-- The CQ obtained from the product facts `Pi`: answer variables `0, 2, …, 2 (k - 1)`, and all
atoms `R(w)` with each `wⱼ` a variable standing for `cⱼ`, for every product fact `R(c)`. -/
noncomputable def qstar (pi : List (List ℕ)) (k : ℕ) (Pi : List PF) : CQ :=
  ⟨(List.range k).map (2 * ·),
    Pi.flatMap (fun f => (f.2.map (Pv pi k)).sections.map (fun w => (⟨f.1, w⟩ : Atom)))⟩

theorem mem_qstar_body {pi : List (List ℕ)} {k : ℕ} {Pi : List PF} {α : Atom} :
    α ∈ (qstar pi k Pi).body ↔
      ∃ f ∈ Pi, ∃ w, List.Forall₂ (fun v c => v ∈ Pv pi k c) w f.2 ∧ α = ⟨f.1, w⟩ := by
  simp only [qstar, List.mem_flatMap, List.mem_map, List.mem_sections,
    List.forall₂_map_right_iff]
  constructor
  · rintro ⟨f, hf, w, hw, rfl⟩; exact ⟨f, hf, w, hw, rfl⟩
  · rintro ⟨f, hf, w, hw, rfl⟩; exact ⟨f, hf, w, hw, rfl⟩

theorem encV_mod (c : List ℕ) : encV c % 2 = 1 := by unfold encV; omega
theorem encV_div (c : List ℕ) : encV c / 2 = Encodable.encode c := by unfold encV; omega

/-! ### Backward direction -/

theorem key_backward (n : ℕ) (r : RInst) (hn : r.2.1.length ≤ n) (hwf : (cook r).WellFormed)
    (hsafe : ∀ c ∈ piT n r, ∃ f ∈ prodFacts n r, c ∈ f.2)
    (hnone : ∀ ρ ∈ r.2.2, ∀ h, ¬ GoodH h (piT n r) ρ (prodFacts n r)) :
    ∃ q', (cook r).Candidate q' ∧ q'.Fits (cook r).pos (cook r).neg := by
  classical
  set k := r.1.head.length with hk
  set pi := piT n r with hpi
  set Pi := prodFacts n r with hPi
  have htake : r.2.1.take n = r.2.1 := List.take_of_length_le hn
  have hpilen : pi.length = k := length_piT n r
  refine ⟨qstar pi k Pi, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- safety
    intro x hx
    simp only [qstar, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' : i < pi.length := by omega
    obtain ⟨f, hf, hcf⟩ := hsafe _ (List.getElem_mem hi')
    let w := f.2.map (fun c' => if c' = pi[i] then 2 * i else encV c')
    refine ⟨⟨f.1, w⟩, mem_qstar_body.2 ⟨f, hf, w, ?_, rfl⟩, ?_⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_same]
      intro c' _
      by_cases hc' : c' = pi[i]
      · simp only [hc', if_true]
        apply List.mem_cons_of_mem
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨i, ⟨hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']⟩, rfl⟩
      · simp only [hc', if_false]
        exact List.mem_cons_self
    · simp only [w, List.mem_map]
      exact ⟨_, hcf, by simp⟩
  · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · simp [qstar, cook, hk]
  · intro α hα
    obtain ⟨f, hf, w, hw, rfl⟩ := mem_qstar_body.1 hα
    obtain ⟨u, hu, h1, h2⟩ := fold_I1 (units r) _ f hf
    obtain ⟨β, hβ, rfl⟩ := (mem_units r).1 hu
    refine ⟨β, cook_atoms.2 hβ, h1, ?_⟩
    rw [hw.length_eq]
    simpa using h2
  · -- positive examples
    intro e he
    obtain ⟨ρ, hρ, rfl⟩ := mem_cook_pos.1 he
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hρ
    have hρlen : (r.2.1[l]).2.length = k :=
      hwf.2.2.1 (toEx r.2.1[l]) (mem_cook_pos.2 ⟨_, hρ, rfl⟩)
    let g : ℕ → ℕ := fun v => if v % 2 = 0 then (r.2.1[l]).2.getD (v / 2) 0 else
      ((Encodable.decode (α := List ℕ) (v / 2)).getD []).getD l 0
    have hg2 : ∀ i, g (2 * i) = (r.2.1[l]).2.getD i 0 := by
      intro i; simp [g]
    have hgV : ∀ c, g (encV c) = c.getD l 0 := by
      intro c; simp [g, encV_mod, encV_div, Encodable.encodek]
    refine answers_toEx.2 ⟨g, ?_, ?_⟩
    · intro α hα
      obtain ⟨f, hf, w, hw, rfl⟩ := mem_qstar_body.1 hα
      have hmap : w.map g = f.2.map (fun c => c.getD l 0) := by
        refine forall₂_map_eq ?_ hw
        intro v c hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hgV c
        · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
          obtain ⟨i, ⟨hi, hic⟩, rfl⟩ := hv
          rw [hg2, ← hic]
          have hi' : i < pi.length := by omega
          rw [hpi, getD_piT n r i (by omega), htake]
          simp [List.getD_eq_getElem?_getD, hl]
      have := fold_I3 (units r) (units_nil r) (r.2.1.take n) f hf l (by simp; omega)
      rw [htake] at this
      simpa [Atom.map, hmap, List.getD_eq_getElem?_getD, hl] using this
    · apply List.ext_getElem (by simp [qstar]; omega)
      intro i h1 h2
      simp only [qstar, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
        hg2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  · -- negative examples
    intro e he hans
    obtain ⟨ρ, hρ, rfl⟩ := mem_cook_neg.1 he
    obtain ⟨g, hgα, hghead⟩ := answers_toEx.1 hans
    have hρlen : ρ.2.length = k := hwf.2.2.2.1 (toEx ρ) (mem_cook_neg.2 ⟨_, hρ, rfl⟩)
    have hg2 : ∀ i (hi : i < k), g (2 * i) = ρ.2[i]'(by omega) := by
      intro i hi
      have := congrArg (fun t => t[i]?) hghead
      simp only [qstar, List.map_map, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Function.comp_apply, List.getElem?_eq_getElem (by omega : i < ρ.2.length),
        Option.some.injEq] at this
      exact this
    apply hnone ρ hρ (fun c => g (encV c))
    intro f hf w hw
    obtain ⟨us, hus, rfl⟩ := forall₂_lift (S := fun u c => u ∈ Pv pi k c) (g := g) (by
      intro v c hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨encV c, List.mem_cons_self, rfl⟩
      · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
        obtain ⟨p, ⟨hp, hpc⟩, rfl⟩ := hv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        simp only [List.length_zip] at hi
        have hi1 : i < pi.length := by omega
        have hi2 : i < ρ.2.length := by omega
        refine ⟨2 * i, ?_, ?_⟩
        · apply List.mem_cons_of_mem
          simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
          refine ⟨i, ⟨by omega, ?_⟩, rfl⟩
          simp only [List.getElem_zip] at hpc
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some, hpc]
        · simp only [List.getElem_zip]
          exact hg2 i (by omega)) hw
    have := hgα ⟨f.1, us⟩ (mem_qstar_body.2 ⟨f, hf, us, hus, rfl⟩)
    simpa [Atom.map] using this

theorem key (n : ℕ) (r : RInst) (hn : r.2.1.length ≤ n) (hwf : (cook r).WellFormed) :
    (∃ q', (cook r).Candidate q' ∧ q'.Fits (cook r).pos (cook r).neg) ↔
      (∀ c ∈ piT n r, ∃ f ∈ prodFacts n r, c ∈ f.2) ∧
        ∀ ρ ∈ r.2.2, ∀ h, ¬ GoodH h (piT n r) ρ (prodFacts n r) :=
  ⟨fun ⟨q', hc, hf⟩ => key_forward n r hn hwf q' hc hf,
    fun ⟨h1, h2⟩ => key_backward n r hn hwf h1 h2⟩

end Proof
