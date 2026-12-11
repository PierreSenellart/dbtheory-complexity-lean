import Proof.CQ

/-!
# Strong minimality of the hard queries (Part A)

The queries produced by the reduction have the shape of Proposition 3.3 of the
paper, strengthened as there:

  `δ() = x' —K→ y' ∧ ⋀_j x —L_j→ y`

with `K = # K₀ #` and `L_j = M_j ∪ {@_j}` for fresh letters `#` and `@_j`. We prove
(Proposition 3.10) that `δ` is strongly minimal iff some word of `K₀` has no
infix lying in every `L_j`.
-/

namespace Proof

open Problem

/-- The hypotheses on the hard query. -/
structure HardQuery where
  x' : ℕ
  y' : ℕ
  x : ℕ
  y : ℕ
  NK : NFAData
  es : List AtomData
  hash : ℕ
  K0 : Set (List ℕ)
  c : Fin es.length → ℕ
  hdist : x' ≠ y' ∧ x' ≠ x ∧ x' ≠ y ∧ y' ≠ x ∧ y' ≠ y ∧ x ≠ y
  hne : 0 < es.length
  hsrc : ∀ k, (es.get k).src = x
  htgt : ∀ k, (es.get k).tgt = y
  hK : ∀ w, w ∈ NK.lang ↔ ∃ v ∈ K0, w = hash :: (v ++ [hash])
  hK0 : ∀ v ∈ K0, hash ∉ v ∧ ∀ k, c k ∉ v
  hcinj : Function.Injective c
  hchash : ∀ k, c k ≠ hash
  hc : ∀ k, [c k] ∈ (es.get k).lang.lang
  hM : ∀ k w, w ∈ (es.get k).lang.lang → w ≠ [c k] → w ≠ [] ∧ hash ∉ w ∧ ∀ k', c k' ∉ w

namespace HardQuery

variable (H : HardQuery)

/-- The CRPQ. -/
def γ : CRPQData := ⟨[], ⟨H.x', H.NK, H.y'⟩ :: H.es⟩

/-- The query as a UCRPQ. -/
def Γ : UCRPQData := ⟨[H.γ]⟩

/-- The word `# v #`. -/
def W (v : List ℕ) : List ℕ := H.hash :: (v ++ [H.hash])

@[simp] theorem length_W (v : List ℕ) : (H.W v).length = v.length + 2 := by simp [W]

theorem numAtoms_Γ : H.Γ.numAtoms = H.es.length + 1 := by
  simp [Γ, γ, UCRPQData.numAtoms, CRPQData.numAtoms]

theorem atoms_length : H.γ.atoms.length = H.es.length + 1 := rfl

theorem get_zero : H.γ.atoms.get (0 : Fin (H.es.length + 1)) = ⟨H.x', H.NK, H.y'⟩ := rfl

theorem get_succ (k : Fin H.es.length) : H.γ.atoms.get k.succ = H.es.get k := rfl

theorem vars_cases {v : ℕ} (hv : v ∈ H.γ.vars) : v = H.x' ∨ v = H.y' ∨ v = H.x ∨ v = H.y := by
  rcases hv with hv | ⟨e, he, hv⟩
  · simp [γ] at hv
  · simp only [γ, List.mem_cons] at he
    rcases he with rfl | he
    · rcases hv with rfl | rfl <;> simp
    · obtain ⟨k, rfl⟩ := List.get_of_mem he
      rcases hv with rfl | rfl
      · rw [H.hsrc]; simp
      · rw [H.htgt]; simp

theorem x'_mem : H.x' ∈ H.γ.vars := Or.inr ⟨_, List.mem_cons_self .., Or.inl rfl⟩
theorem y'_mem : H.y' ∈ H.γ.vars := Or.inr ⟨_, List.mem_cons_self .., Or.inr rfl⟩
theorem x_mem : H.x ∈ H.γ.vars :=
  Or.inr ⟨H.es.get ⟨0, H.hne⟩, List.mem_cons_of_mem _ (List.get_mem _ _), Or.inl (H.hsrc _).symm⟩
theorem y_mem : H.y ∈ H.γ.vars :=
  Or.inr ⟨H.es.get ⟨0, H.hne⟩, List.mem_cons_of_mem _ (List.get_mem _ _), Or.inr (H.htgt _).symm⟩

/-- Words of `K` have length at least 2 and `#` only at the ends. -/
theorem hash_pos {v : List ℕ} (hv : H.hash ∉ v) {i : ℕ} (hi : i < (H.W v).length)
    (h : (H.W v)[i] = H.hash) : i = 0 ∨ i = v.length + 1 := by
  rcases i with _ | i
  · exact Or.inl rfl
  · right
    simp only [W, List.getElem_cons_succ] at h
    simp only [length_W] at hi
    by_contra hne
    have hi' : i < v.length := by omega
    rw [List.getElem_append_left hi'] at h
    exact hv (h ▸ List.getElem_mem hi')

theorem getElem_W (v : List ℕ) (k : ℕ) (hk : k < v.length) :
    (H.W v)[k + 1]'(by simp; omega) = v[k] := by
  simp [W, List.getElem_append_left hk]

/-- A `#`-free nonempty piece of `# v #` is an infix of `v`. -/
theorem infix_of_piece {v F : List ℕ} (hv : H.hash ∉ v) {s : ℕ} (hF : F ≠ [])
    (hlen : s + F.length ≤ (H.W v).length)
    (hget : ∀ i (hi : i < F.length), F[i] = (H.W v).getD (s + i) 0) (hF' : H.hash ∉ F) :
    F <:+: v := by
  have hn := List.length_pos_iff.mpr hF
  simp only [length_W] at hlen
  have hs : 1 ≤ s := by
    by_contra h0
    have h0 : s = 0 := by omega
    have := hget 0 hn
    simp [h0, W] at this
    exact hF' (this ▸ List.getElem_mem hn)
  have hs2 : s + F.length ≤ v.length + 1 := by
    by_contra hc
    have hi : v.length + 1 - s < F.length := by omega
    have := hget _ hi
    rw [show s + (v.length + 1 - s) = v.length + 1 by omega] at this
    simp [W] at this
    exact hF' (this ▸ List.getElem_mem hi)
  have : F = (v.drop (s - 1)).take F.length := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      rw [hget i h1]
      simp only [List.getElem_take, List.getElem_drop, W]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [show s + i = (s - 1 + i) + 1 by omega, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp at h2; omega)]
  rw [this]
  exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

/-! ### Facts on an arbitrary expansion -/

/-- Data of an expansion of the hard CRPQ. -/
structure ExpData (ξ : CQ) where
  w : Fin (H.es.length + 1) → List ℕ
  g : ℕ → ℕ
  p : Fin (H.es.length + 1) → ℕ → ℕ
  v : List ℕ
  hv : v ∈ H.K0
  hw0 : w 0 = H.W v
  hwk : ∀ k : Fin H.es.length, w k.succ ∈ (H.es.get k).lang.lang
  hp0 : p 0 0 = g H.x' ∧ p 0 (w 0).length = g H.y'
  hpk : ∀ k : Fin H.es.length, p k.succ 0 = g H.x ∧ p k.succ (w k.succ).length = g H.y
  hint : ∀ j i, 0 < i → i < (w j).length → ∀ u ∈ H.γ.vars, p j i ≠ g u
  hinj : ∀ j i j' i', 0 < i → i < (w j).length → 0 < i' → i' < (w j').length →
      p j i = p j' i' → j = j' ∧ i = i'
  hg : ∀ u ∈ H.γ.vars, ∀ u' ∈ H.γ.vars, g u = g u' ↔ u = u'
  hout : ξ.out = []
  hatoms : ∀ e, e ∈ ξ.atoms ↔ ∃ j, ∃ i, ∃ h : i < (w j).length, e = (p j i, (w j)[i], p j (i + 1))

theorem w_ne_nil_of_lang {k : Fin H.es.length} {w : List ℕ} (h : w ∈ (H.es.get k).lang.lang) :
    w ≠ [] := by
  by_cases hc : w = [H.c k]
  · simp [hc]
  · exact (H.hM k w h hc).1

/-- Every expansion of the hard CRPQ comes with its data. -/
noncomputable def expData {ξ : CQ} (hξ : IsExpansionOfCRPQ H.γ ξ) : H.ExpData ξ := by
  choose w g p hw hp hint hinj heqv hout hatoms using hξ
  have hw0 := (H.hK (w (0 : Fin (H.es.length + 1)))).1 (hw (0 : Fin (H.es.length + 1)))
  let v := hw0.choose
  have hne : ∀ j, w j ≠ [] := by
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [hw0.choose_spec.2]; simp [W]
    · exact H.w_ne_nil_of_lang (hw k.succ)
  exact
  { w := w, g := g, p := p, v := v, hv := hw0.choose_spec.1, hw0 := hw0.choose_spec.2
    hwk := fun k => hw k.succ
    hp0 := hp (0 : Fin (H.es.length + 1))
    hpk := fun k => by
      have := hp k.succ
      rw [show (H.γ.atoms.get k.succ) = H.es.get k from rfl, H.hsrc, H.htgt] at this
      exact this
    hint := hint, hinj := hinj
    hg := fun u hu u' hu' => (heqv u hu u' hu').trans
      ⟨eqvGen_empty (fun a b ⟨j, hj, _⟩ => hne j hj), fun h => h ▸ Relation.EqvGen.refl _⟩
    hout := by rw [hout]; rfl
    hatoms := fun e => by
      have := Set.ext_iff.1 hatoms e
      exact this }

variable {H}

namespace ExpData

variable {ξ : CQ} (D : H.ExpData ξ)

theorem mem_atoms {j : Fin (H.es.length + 1)} {i : ℕ} (h : i < (D.w j).length) :
    (D.p j i, (D.w j)[i], D.p j (i + 1)) ∈ ξ.atoms :=
  (D.hatoms _).2 ⟨j, i, h, rfl⟩

theorem len_w0 : (D.w 0).length = D.v.length + 2 := by rw [D.hw0, length_W]

/-- The `K`-path of an expansion is a simple path. -/
def P : CQ := ⟨[], (Finset.range (D.w 0).length).image
  fun i => (D.p 0 i, (D.w 0).getD i 0, D.p 0 (i + 1))⟩

theorem isSimplePath : IsSimplePath D.P (D.p 0) (fun i => (D.w 0).getD i 0) (D.w 0).length := by
  have hL := D.len_w0
  refine ⟨rfl, by omega, ?_, ?_⟩
  · -- injectivity of the vertices of the path
    have hx'y' : D.g H.x' ≠ D.g H.y' := fun h =>
      H.hdist.1 ((D.hg _ H.x'_mem _ H.y'_mem).1 h)
    intro i j hi hj hij
    rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rfl
    · rcases lt_or_eq_of_le hj with hj' | rfl
      · exact absurd (D.hp0.1 ▸ hij).symm (D.hint 0 j hj0 hj' _ H.x'_mem)
      · rw [D.hp0.1, D.hp0.2] at hij; exact absurd hij hx'y'
    · rcases lt_or_eq_of_le hi with hi' | rfl
      · exact absurd (D.hp0.1 ▸ hij) (D.hint 0 i hi0 hi' _ H.x'_mem)
      · rw [D.hp0.1, D.hp0.2] at hij; exact absurd hij.symm hx'y'
    · rcases lt_or_eq_of_le hi with hi' | rfl <;> rcases lt_or_eq_of_le hj with hj' | rfl
      · exact (D.hinj 0 i 0 j hi0 hi' hj0 hj' hij).2
      · exact absurd (D.hp0.2 ▸ hij) (D.hint 0 i hi0 hi' _ H.y'_mem)
      · exact absurd (D.hp0.2 ▸ hij).symm (D.hint 0 j hj0 hj' _ H.y'_mem)
      · rfl
  · intro e
    simp only [P, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩

theorem P_sub : D.P.atoms ⊆ ξ.atoms := by
  intro e he
  simp only [P, Finset.mem_image, Finset.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  rw [List.getD_eq_getElem _ _ hi]
  exact D.mem_atoms hi

end ExpData

variable (H)

/-! ### Canonical expansions -/

section Canon

variable (u0 : List ℕ) (u : Fin H.es.length → List ℕ)

/-- The words of a canonical expansion. -/
def cw : Fin (H.es.length + 1) → List ℕ := Fin.cases u0 u

/-- The vertices of a canonical expansion: `i + 2` along the `K`-path, `0` and `1` for
`x` and `y`, and fresh numbers beyond `|u0| + 2` inside the other paths. -/
def cp : Fin (H.es.length + 1) → ℕ → ℕ :=
  Fin.cases (fun i => i + 2)
    (fun k i => if i = 0 then 0 else if i = (u k).length then 1 else u0.length + 3 + Nat.pair k i)

/-- The variable map of a canonical expansion. -/
def cg (n : ℕ) : ℕ :=
  if n = H.x' then 2 else if n = H.y' then u0.length + 2 else if n = H.x then 0 else 1

/-- The canonical expansion with the given words. -/
def canon : CQ :=
  ⟨[], Finset.univ.biUnion fun j : Fin (H.es.length + 1) =>
    (Finset.range (H.cw u0 u j).length).image
      fun i => (H.cp u0 u j i, (H.cw u0 u j).getD i 0, H.cp u0 u j (i + 1))⟩

theorem mem_canon (e : ℕ × ℕ × ℕ) :
    e ∈ (H.canon u0 u).atoms ↔ ∃ j, ∃ i, ∃ h : i < (H.cw u0 u j).length,
      e = (H.cp u0 u j i, (H.cw u0 u j)[i], H.cp u0 u j (i + 1)) := by
  simp only [canon, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨j, i, hi, rfl⟩
    exact ⟨j, i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨j, i, hi, rfl⟩
    exact ⟨j, i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩

theorem mem_canon' (e : ℕ × ℕ × ℕ) (hu : ∀ k, u k ≠ []) :
    e ∈ (H.canon u0 u).atoms ↔ (∃ i, ∃ h : i < u0.length, e = (i + 2, u0[i], i + 3)) ∨
      ∃ k, ∃ i, ∃ h : i < (u k).length,
        e = (H.cp u0 u k.succ i, (u k)[i], H.cp u0 u k.succ (i + 1)) := by
  rw [mem_canon]
  constructor
  · rintro ⟨j, i, hi, rfl⟩
    induction j using Fin.cases with
    | zero => exact Or.inl ⟨i, hi, rfl⟩
    | succ k => exact Or.inr ⟨k, i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨k, i, hi, rfl⟩)
    · exact ⟨0, i, hi, rfl⟩
    · exact ⟨k.succ, i, hi, rfl⟩

theorem cp_succ_zero (k : Fin H.es.length) : H.cp u0 u k.succ 0 = 0 := by simp [cp]

theorem cp_succ_last (k : Fin H.es.length) (hu : u k ≠ []) :
    H.cp u0 u k.succ (u k).length = 1 := by
  have : (u k).length ≠ 0 := by simpa using hu
  simp [cp, this]

theorem cg_x' : H.cg u0 H.x' = 2 := by simp [cg]
theorem cg_y' : H.cg u0 H.y' = u0.length + 2 := by simp [cg, H.hdist.1.symm]
theorem cg_x : H.cg u0 H.x = 0 := by
  simp [cg, H.hdist.2.1.symm, H.hdist.2.2.2.1.symm]
theorem cg_y : H.cg u0 H.y = 1 := by
  simp [cg, H.hdist.2.2.1.symm, H.hdist.2.2.2.2.1.symm, H.hdist.2.2.2.2.2.symm]

/-- **Canonical expansions are expansions.** -/
theorem canon_isExpansion (h0 : u0 ∈ H.NK.lang) (h0ne : u0 ≠ [])
    (hu : ∀ k, u k ∈ (H.es.get k).lang.lang) (hune : ∀ k, u k ≠ []) :
    IsExpansionOfCRPQ H.γ (H.canon u0 u) := by
  have hL : 0 < u0.length := List.length_pos_iff.mpr h0ne
  have hgv : ∀ v ∈ H.γ.vars, H.cg u0 v = 2 ∨ H.cg u0 v = u0.length + 2 ∨
      H.cg u0 v = 0 ∨ H.cg u0 v = 1 := by
    intro v hv
    rcases H.vars_cases hv with rfl | rfl | rfl | rfl
    · simp [cg_x']
    · simp [cg_y']
    · simp [cg_x]
    · simp [cg_y]
  refine ⟨H.cw u0 u, H.cg u0, H.cp u0 u, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro j
    induction j using Fin.cases with
    | zero => exact h0
    | succ k => exact hu k
  · intro j
    induction j using Fin.cases with
    | zero =>
      change 0 + 2 = H.cg u0 H.x' ∧ u0.length + 2 = H.cg u0 H.y'
      rw [cg_x', cg_y']; simp
    | succ k =>
      change H.cp u0 u k.succ 0 = H.cg u0 (H.es.get k).src ∧
        H.cp u0 u k.succ (u k).length = H.cg u0 (H.es.get k).tgt
      rw [H.hsrc, H.htgt, cg_x, cg_y, cp_succ_zero, cp_succ_last _ _ _ _ (hune k)]
      simp
  · intro j i hi0 hi v hv
    induction j using Fin.cases with
    | zero =>
      change i < u0.length at hi
      change i + 2 ≠ _
      rcases hgv v hv with h | h | h | h <;> rw [h] <;> omega
    | succ k =>
      change i < (u k).length at hi
      have : H.cp u0 u k.succ i = u0.length + 3 + Nat.pair k i := by
        simp [cp, hi0.ne', hi.ne]
      rw [this]
      rcases hgv v hv with h | h | h | h <;> rw [h] <;> omega
  · intro j i j' i' hi0 hi hi0' hi'
    induction j using Fin.cases with
    | zero =>
      change i < u0.length at hi
      induction j' using Fin.cases with
      | zero => intro h; exact ⟨rfl, by change i + 2 = i' + 2 at h; omega⟩
      | succ k' =>
        change i' < (u k').length at hi'
        intro h
        change i + 2 = H.cp u0 u k'.succ i' at h
        simp [cp, hi0'.ne', hi'.ne] at h
        omega
    | succ k =>
      change i < (u k).length at hi
      have hk : H.cp u0 u k.succ i = u0.length + 3 + Nat.pair k i := by
        simp [cp, hi0.ne', hi.ne]
      induction j' using Fin.cases with
      | zero =>
        intro h
        change H.cp u0 u k.succ i = i' + 2 at h
        change i' < u0.length at hi'
        rw [hk] at h; omega
      | succ k' =>
        change i' < (u k').length at hi'
        intro h
        have hk' : H.cp u0 u k'.succ i' = u0.length + 3 + Nat.pair k' i' := by
          simp [cp, hi0'.ne', hi'.ne]
        rw [hk, hk'] at h
        have := Nat.pair_eq_pair.1 (by omega : Nat.pair k i = Nat.pair k' i')
        exact ⟨by rw [Fin.ext this.1], this.2⟩
  · intro a ha b hb
    have hne : ∀ j : Fin (H.es.length + 1), H.cw u0 u j ≠ [] := by
      intro j
      induction j using Fin.cases with
      | zero => exact h0ne
      | succ k => exact hune k
    refine (iff_congr Iff.rfl ⟨eqvGen_empty (fun a b ⟨j, hj, _⟩ => hne j hj),
      fun h => h ▸ Relation.EqvGen.refl _⟩).2 ?_
    constructor
    · intro h
      rcases H.vars_cases ha with rfl | rfl | rfl | rfl <;>
        rcases H.vars_cases hb with rfl | rfl | rfl | rfl <;>
        simp only [cg_x', cg_y', cg_x, cg_y] at h <;> first | rfl | omega
    · rintro rfl; rfl
  · ext e
    rw [Finset.mem_coe, mem_canon]
    rfl

end Canon

/-! ### Strongly minimal implies a word of `K₀` without common infix -/

theorem expansion_of_isExpansion {ξ : CQ} (h : IsExpansion H.Γ ξ) : IsExpansionOfCRPQ H.γ ξ := by
  obtain ⟨γ', hγ', hξ⟩ := h
  simp only [Γ, List.mem_singleton] at hγ'
  exact hγ' ▸ hξ

theorem isExpansion_of {ξ : CQ} (h : IsExpansionOfCRPQ H.γ ξ) : IsExpansion H.Γ ξ :=
  ⟨H.γ, by simp [Γ], h⟩

theorem sm_imp (hsm : StronglyMinimal H.Γ) :
    ∃ v ∈ H.K0, ∀ f, f <:+: v → ¬ ∀ k, f ∈ (H.es.get k).lang.lang := by
  obtain ⟨ξ, ⟨hexp, hmin⟩, c, hcore, hseg⟩ := hsm
  let D := H.expData (H.expansion_of_isExpansion hexp)
  refine ⟨D.v, D.hv, ?_⟩
  rintro f ⟨α, β, hαβ⟩ hall
  have k0 : Fin H.es.length := ⟨0, H.hne⟩
  have hfne : f ≠ [] := H.w_ne_nil_of_lang (hall k0)
  set W0 := D.w 0 with hW0
  set L := W0.length
  have hL : L = D.v.length + 2 := D.len_w0
  set s := α.length + 1
  have hvlen : D.v.length = α.length + f.length + β.length := by rw [← hαβ]; simp; omega
  -- `f` sits at position `s` of `W0`
  have hpos : ∀ i (hi : i < f.length), W0[s + i]'(by omega) = f[i] := by
    intro i hi
    have e1 : W0[s + i]'(by omega) = (H.W D.v)[s + i]'(by simp; omega) :=
      List.getElem_of_eq (by rw [hW0, D.hw0]) _
    rw [e1]
    simp only [s, show α.length + 1 + i = (α.length + i) + 1 by omega]
    rw [getElem_W _ _ _ (by omega)]
    simp only [← hαβ]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    congr 1; omega
  -- the auxiliary expansion
  let u : Fin H.es.length → List ℕ := fun _ => f
  have hexp'' := H.canon_isExpansion W0 u (by rw [hW0, D.hw0, H.hK]; exact ⟨D.v, D.hv, rfl⟩)
    (by rw [hW0, D.hw0]; simp [W]) hall (fun _ => hfne)
  -- the retraction of the auxiliary expansion onto the `K`-path of `ξ`
  let φ : ℕ → ℕ := fun n =>
    if n = 0 then D.p 0 s else if n = 1 then D.p 0 (s + f.length)
    else if n ≤ L + 2 then D.p 0 (n - 2) else D.p 0 (s + (Nat.unpair (n - (L + 3))).2)
  have hφ : ∀ (k : Fin H.es.length) (i : ℕ), i ≤ f.length → φ (H.cp W0 u k.succ i) = D.p 0 (s + i) := by
    intro k i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [cp, φ]
    rcases lt_or_eq_of_le hi with hi' | rfl
    · have : H.cp W0 u k.succ i = L + 3 + Nat.pair k i := by
        simp [cp, hi0.ne', hi'.ne, u, L]
      rw [this]
      simp only [φ]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    · rw [cp_succ_last _ _ _ _ hfne]; simp [φ]
  have hφP : IsHom φ (H.canon W0 u) D.P := by
    refine ⟨fun e he => ?_, rfl⟩
    rcases (H.mem_canon' W0 u e (fun _ => hfne)).1 he with ⟨i, hi, rfl⟩ | ⟨k, i, hi, rfl⟩
    · refine (D.isSimplePath.atoms _).2 ⟨i, hi, ?_⟩
      simp only [φ]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), List.getD_eq_getElem _ _ hi]
      simp
    · change i < f.length at hi
      have hL' : (D.w 0).length = D.v.length + 2 := D.len_w0
      refine (D.isSimplePath.atoms _).2 ⟨s + i, by omega, ?_⟩
      rw [hφ k i hi.le, hφ k (i + 1) hi, List.getD_eq_getElem _ _ (by omega)]
      simp only [Prod.mk.injEq, true_and, and_true]
      exact ⟨(hpos i hi).symm, by ring_nf⟩
  have hξ''ξ : HomTo (H.canon W0 u) ξ :=
    ⟨φ, fun e he => D.P_sub (hφP.1 e he), by rw [D.hout]; rfl⟩
  have hξξ'' := (hmin _ (H.isExpansion_of hexp'') hξ''ξ).2
  have hret : HomTo ξ D.P := hξξ''.trans ⟨φ, hφP⟩
  have h1 := numSegments_core_of_path D.isSimplePath D.P_sub D.hout hret hcore
  rw [hseg, numAtoms_Γ] at h1
  have := H.hne
  omega

/-! ### A word of `K₀` without common infix gives strong minimality -/

section Witness

variable {v : List ℕ} (hv : v ∈ H.K0)

/-- The witness expansion: `# v #` on `K`, `@_j` on `L_j`. -/
def ξv (v : List ℕ) : CQ := H.canon (H.W v) fun k => [H.c k]

/-- Its `K`-path. -/
def Pv (v : List ℕ) : CQ := ⟨[], (Finset.range (H.W v).length).image
  fun i => (i + 2, (H.W v).getD i 0, i + 3)⟩

theorem Pv_path (v : List ℕ) :
    IsSimplePath (H.Pv v) (· + 2) (fun i => (H.W v).getD i 0) (H.W v).length := by
  refine ⟨rfl, by simp, fun i j _ _ h => by omega, fun e => ?_⟩
  simp only [Pv, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩

theorem mem_ξv (e : ℕ × ℕ × ℕ) : e ∈ (H.ξv v).atoms ↔
    e ∈ (H.Pv v).atoms ∨ ∃ k, e = (0, H.c k, 1) := by
  rw [ξv, mem_canon' _ _ _ _ (fun _ => by simp)]
  simp only [Pv, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨k, i, hi, rfl⟩)
    · exact Or.inl ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩
    · simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      refine Or.inr ⟨k, ?_⟩
      have := H.cp_succ_last (H.W v) (fun k => [H.c k]) k (by simp)
      simp only [List.length_singleton] at this
      simp [this, cp_succ_zero]
  · rintro (⟨i, hi, rfl⟩ | ⟨k, rfl⟩)
    · exact Or.inl ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]⟩
    · refine Or.inr ⟨k, 0, by simp, ?_⟩
      have := H.cp_succ_last (H.W v) (fun k => [H.c k]) k (by simp)
      simp only [List.length_singleton] at this
      simp [this, cp_succ_zero]

include hv

theorem W_not_c (k : Fin H.es.length) : H.c k ∉ H.W v := by
  simp [W, H.hchash k, (H.hK0 v hv).2 k]

theorem getD_W_ne_c {i : ℕ} (hi : i < (H.W v).length) (k : Fin H.es.length) :
    (H.W v).getD i 0 ≠ H.c k := by
  intro h
  rw [List.getD_eq_getElem _ _ hi] at h
  exact H.W_not_c hv k (h ▸ List.getElem_mem hi)

theorem cLabel {a b : ℕ} {k : Fin H.es.length} (h : (a, H.c k, b) ∈ (H.ξv v).atoms) :
    a = 0 ∧ b = 1 := by
  rcases (H.mem_ξv _).1 h with hp | ⟨k', he⟩
  · obtain ⟨i, hi, he⟩ := ((H.Pv_path v).atoms _).1 hp
    simp only [Prod.mk.injEq] at he
    exact absurd he.2.1.symm (H.getD_W_ne_c hv hi k)
  · simp only [Prod.mk.injEq] at he
    exact ⟨he.1, he.2.2⟩

omit hv in
theorem nonc_path {a ℓ b : ℕ} (h : (a, ℓ, b) ∈ (H.ξv v).atoms) (hℓ : ∀ k, ℓ ≠ H.c k) :
    (a, ℓ, b) ∈ (H.Pv v).atoms := by
  rcases (H.mem_ξv _).1 h with hp | ⟨k', he⟩
  · exact hp
  · simp only [Prod.mk.injEq] at he
    exact absurd he.2.1 (hℓ k')

omit hv in
theorem from0 {ℓ b : ℕ} (h : (0, ℓ, b) ∈ (H.ξv v).atoms) : ∃ k, ℓ = H.c k := by
  rcases (H.mem_ξv _).1 h with hp | ⟨k', he⟩
  · obtain ⟨i, hi, he⟩ := ((H.Pv_path v).atoms _).1 hp
    simp only [Prod.mk.injEq] at he
    omega
  · simp only [Prod.mk.injEq] at he
    exact ⟨k', he.2.1⟩

omit hv in
/-- A walk in the witness expansion along a word without letters `c k` runs along the
`K`-path. -/
theorem walkξ {u : ℕ → ℕ} {ws : List ℕ} (hn : ws ≠ []) (hws : ∀ k, H.c k ∉ ws)
    (hw : ∀ i (hi : i < ws.length), (u i, ws[i], u (i + 1)) ∈ (H.ξv v).atoms) :
    ∃ i0, i0 + ws.length ≤ (H.W v).length ∧ (∀ i ≤ ws.length, u i = i0 + i + 2) ∧
      ∀ m (hm : m < ws.length), ws[m] = (H.W v).getD (i0 + m) 0 := by
  have hP : ∀ i < ws.length, (u i, ws.getD i 0, u (i + 1)) ∈ (H.Pv v).atoms := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact H.nonc_path (hw i hi) (fun k hk => hws k (hk ▸ List.getElem_mem hi))
  have hn0 : 0 < ws.length := List.length_pos_iff.mpr hn
  obtain ⟨i0, hi0, he⟩ := ((H.Pv_path v).atoms _).1 (hP 0 hn0)
  simp only [Prod.mk.injEq] at he
  have hwalk := (H.Pv_path v).walk (u := u) (w := fun i => ws.getD i 0) (n := ws.length)
    (i0 := i0) he.1 hi0.le hP
  refine ⟨i0, (hwalk _ le_rfl).2.1, fun i hi => by rw [(hwalk i hi).1], fun m hm => ?_⟩
  have := (hwalk _ le_rfl).2.2 m hm
  rwa [List.getD_eq_getElem _ _ hm] at this

/-- The `K`-word of an expansion mapping to the witness is `# v #`, read from the start. -/
theorem K_word {ξ' : CQ} (D' : H.ExpData ξ') {f : ℕ → ℕ} (hf : IsHom f ξ' (H.ξv v)) :
    D'.w 0 = H.W v ∧ ∀ i ≤ (H.W v).length, f (D'.p 0 i) = i + 2 := by
  have hws : ∀ k, H.c k ∉ D'.w 0 := by rw [D'.hw0]; exact fun k => H.W_not_c D'.hv k
  have hne : D'.w 0 ≠ [] := by rw [D'.hw0]; simp [W]
  obtain ⟨i0, hlen, hu, hlet⟩ := H.walkξ (u := fun i => f (D'.p 0 i)) hne hws
    (fun i hi => hf.1 _ (D'.mem_atoms hi))
  have hL' := D'.len_w0
  have hL := H.length_W v
  have h0 := hlet 0 (by omega)
  have hi0 : i0 < (H.W v).length := by omega
  have e0 : (D'.w 0)[0]'(by omega) = H.hash := (List.getElem_of_eq D'.hw0 _).trans (by simp [W])
  rw [e0, add_zero, List.getD_eq_getElem _ _ hi0] at h0
  rcases H.hash_pos (H.hK0 v hv).1 hi0 h0.symm with h | h
  · subst h
    have hlast := hlet ((D'.w 0).length - 1) (by omega)
    have e1 : (D'.w 0)[(D'.w 0).length - 1] = H.hash := by
      have : (D'.w 0)[(D'.w 0).length - 1]'(by omega) = (H.W D'.v)[D'.v.length + 1]'(by simp) :=
        List.getElem_of_eq D'.hw0 _ |>.trans (by congr 1; omega)
      rw [this]; simp [W]
    rw [e1, zero_add, List.getD_eq_getElem _ _ (by omega)] at hlast
    rcases H.hash_pos (H.hK0 v hv).1 (by omega) hlast.symm with h | h
    · omega
    · have hlen' : (D'.w 0).length = (H.W v).length := by omega
      refine ⟨List.ext_getElem hlen' fun m h1 h2 => ?_, fun i hi => by rw [hu i (by omega)]; ring⟩
      rw [hlet m h1, zero_add, List.getD_eq_getElem _ _ h2]
  · omega

theorem ξv_exp : IsExpansionOfCRPQ H.γ (H.ξv v) :=
  H.canon_isExpansion _ _ ((H.hK _).2 ⟨v, hv, rfl⟩) (by simp [W]) H.hc (fun _ => by simp)

/-- **The witness is hom-minimal.** -/
theorem ξv_homMin (hno : ∀ f, f <:+: v → ¬ ∀ k, f ∈ (H.es.get k).lang.lang) :
    IsHomMinimalExpansion H.Γ (H.ξv v) := by
  refine ⟨H.isExpansion_of (H.ξv_exp hv), fun ξ' hξ' ⟨f, hf⟩ => ⟨⟨f, hf⟩, ?_⟩⟩
  let D' := H.expData (H.expansion_of_isExpansion hξ')
  obtain ⟨hw0, hpath⟩ := H.K_word hv D' hf
  have hL := H.length_W v
  have hcase : ∀ k : Fin H.es.length, D'.w k.succ = [H.c k] := by
    by_contra hall
    obtain ⟨k1, hk1⟩ := not_forall.1 hall
    have hM1 := H.hM k1 _ (D'.hwk k1) hk1
    have hn1 : 0 < (D'.w k1.succ).length := List.length_pos_iff.mpr hM1.1
    have hallM : ∀ k : Fin H.es.length, D'.w k.succ ≠ [H.c k] := by
      intro k hk
      have hat := hf.1 _ (D'.mem_atoms (j := k.succ) (i := 0) (by rw [hk]; simp))
      have e1 : (D'.w k.succ)[0]'(by rw [hk]; simp) = H.c k := by simp [hk]
      have e2 : D'.p k.succ (0 + 1) = D'.g H.y := by
        have := (D'.hpk k).2; rw [hk] at this; simpa using this
      rw [e1, e2, (D'.hpk k).1] at hat
      have hS := (H.cLabel hv hat).1
      have hat1 := hf.1 _ (D'.mem_atoms (j := k1.succ) (i := 0) hn1)
      rw [(D'.hpk k1).1, hS] at hat1
      obtain ⟨k', hk'⟩ := H.from0 hat1
      exact hM1.2.2 k' (hk' ▸ List.getElem_mem _)
    have hwalk : ∀ k : Fin H.es.length, ∃ i0, i0 + (D'.w k.succ).length ≤ (H.W v).length ∧
        (∀ i ≤ (D'.w k.succ).length, f (D'.p k.succ i) = i0 + i + 2) ∧
        ∀ m (hm : m < (D'.w k.succ).length), (D'.w k.succ)[m] = (H.W v).getD (i0 + m) 0 :=
      fun k => H.walkξ (u := fun i => f (D'.p k.succ i))
        (H.hM k _ (D'.hwk k) (hallM k)).1 (H.hM k _ (D'.hwk k) (hallM k)).2.2
        (fun i hi => hf.1 _ (D'.mem_atoms hi))
    obtain ⟨i1, hlen1, hu1, hlet1⟩ := hwalk k1
    have heq : ∀ k : Fin H.es.length, D'.w k.succ = D'.w k1.succ := by
      intro k
      obtain ⟨i0, hlen0, hu0, hlet0⟩ := hwalk k
      have h0 := hu0 0 (by omega)
      have h0' := hu1 0 (by omega)
      rw [(D'.hpk k).1] at h0
      rw [(D'.hpk k1).1] at h0'
      have hii : i0 = i1 := by omega
      subst hii
      have h2 := hu0 _ le_rfl
      have h2' := hu1 _ le_rfl
      rw [(D'.hpk k).2] at h2
      rw [(D'.hpk k1).2] at h2'
      have hlen : (D'.w k.succ).length = (D'.w k1.succ).length := by omega
      exact List.ext_getElem hlen fun m h1 h2 => by rw [hlet0 m h1, hlet1 m h2]
    have hinf : D'.w k1.succ <:+: v :=
      H.infix_of_piece (H.hK0 v hv).1 hM1.1 hlen1 (fun i hi => hlet1 i hi) hM1.2.1
    exact hno _ hinf (fun k => heq k ▸ D'.hwk k)
  -- the inverse homomorphism
  let ψ : ℕ → ℕ := fun n => if n = 0 then D'.g H.x else if n = 1 then D'.g H.y else D'.p 0 (n - 2)
  refine ⟨ψ, fun e he => ?_, by rw [D'.hout]; rfl⟩
  rcases (H.mem_ξv e).1 he with hp | ⟨k, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := ((H.Pv_path v).atoms _).1 hp
    have hi' : i < (D'.w 0).length := by rw [hw0]; exact hi
    have := D'.mem_atoms hi'
    simp only [ψ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    convert this using 2
    rw [List.getD_eq_getElem _ _ hi, (List.getElem_of_eq hw0 hi').symm]
  · have hk := hcase k
    have := D'.mem_atoms (j := k.succ) (i := 0) (by rw [hk]; simp)
    have e1 : (D'.w k.succ)[0]'(by rw [hk]; simp) = H.c k := by simp [hk]
    have e2 : D'.p k.succ (0 + 1) = D'.g H.y := by
      have := (D'.hpk k).2; rw [hk] at this; simpa using this
    rw [e1, e2, (D'.hpk k).1] at this
    simpa [ψ] using this

/-- **The witness is its own core.** -/
theorem ξv_core : IsCoreOf (H.ξv v) (H.ξv v) := by
  refine ⟨rfl, subset_rfl, ⟨HomTo.refl _, HomTo.refl _⟩, fun c' hout hsub ⟨_, ⟨h, hh⟩⟩ => ?_⟩
  have hL := H.length_W v
  have hh' : IsHom h (H.ξv v) (H.ξv v) := ⟨fun e he => hsub (hh.1 e he), by simp [ξv, canon]⟩
  -- `h` fixes the `K`-path
  obtain ⟨i0, hlen, hu, -⟩ := H.walkξ (u := fun i => h (i + 2)) (ws := H.W v) (by simp [W])
    (fun k => H.W_not_c hv k) (fun i hi => by
      have := hh'.1 _ ((H.mem_ξv _).2 (Or.inl (((H.Pv_path v).atoms _).2 ⟨i, hi, rfl⟩)))
      rwa [List.getD_eq_getElem _ _ hi] at this)
  have hi0 : i0 = 0 := by omega
  subst hi0
  have k0 : Fin H.es.length := ⟨0, H.hne⟩
  have h01 := H.cLabel hv (hh'.1 _ ((H.mem_ξv _).2 (Or.inr ⟨k0, rfl⟩)))
  have hsub' : (H.ξv v).atoms ⊆ c'.atoms := by
    intro e he
    have := hh.1 e he
    rcases (H.mem_ξv e).1 he with hp | ⟨k, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := ((H.Pv_path v).atoms _).1 hp
      have e1 := hu i (by omega)
      have e2 := hu (i + 1) (by omega)
      simp only at e1 e2 this
      rw [e1, show i + 1 + 2 = i + 3 by ring, e2] at this
      simpa [add_comm, add_left_comm] using this
    · simpa [h01.1, h01.2] using this
  exact Finset.card_le_card hsub'

omit hv in
theorem eqvGen_closed {α : Type*} {r : α → α → Prop} {S : Set α}
    (h : ∀ a b, r a b → (a ∈ S ↔ b ∈ S)) {a b : α} (hab : Relation.EqvGen r a b) :
    a ∈ S ↔ b ∈ S := by
  induction hab with
  | rel x y hxy => exact h x y hxy
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

omit hv in
theorem ξv_tgt_ne_zero {e : ℕ × ℕ × ℕ} (he : e ∈ (H.ξv v).atoms) : e.2.2 ≠ 0 := by
  rcases (H.mem_ξv e).1 he with hp | ⟨k, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := ((H.Pv_path v).atoms _).1 hp
    simp
  · simp

omit hv in
theorem ξv_not_internal_one : ¬ (H.ξv v).Internal 1 := by
  rintro ⟨-, -, h⟩
  have : (H.ξv v).atoms.filter (fun e => e.1 = 1) = ∅ := by
    ext e
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro he
    rcases (H.mem_ξv e).1 he with hp | ⟨k, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := ((H.Pv_path v).atoms _).1 hp
      simp
    · simp
  unfold CQ.outDeg at h
  rw [this] at h
  simp at h

omit hv in
theorem ξv_internal (i : ℕ) (hi : i + 1 < (H.W v).length) : (H.ξv v).Internal (i + 3) := by
  refine ⟨by simp [ξv, canon], ?_, ?_⟩
  · unfold CQ.inDeg
    rw [Finset.card_eq_one]
    refine ⟨(i + 2, (H.W v).getD i 0, i + 3), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, ht⟩
      rcases (H.mem_ξv e).1 he with hp | ⟨k, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ((H.Pv_path v).atoms _).1 hp
        simp only at ht
        have : j = i := by omega
        subst this; rfl
      · simp at ht
    · rintro rfl
      exact ⟨(H.mem_ξv _).2 (Or.inl (((H.Pv_path v).atoms _).2 ⟨i, by omega, rfl⟩)), rfl⟩
  · unfold CQ.outDeg
    rw [Finset.card_eq_one]
    refine ⟨(i + 3, (H.W v).getD (i + 1) 0, i + 4), ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, ht⟩
      rcases (H.mem_ξv e).1 he with hp | ⟨k, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ((H.Pv_path v).atoms _).1 hp
        simp only at ht
        have : j = i + 1 := by omega
        subst this; rfl
      · simp at ht
    · rintro rfl
      exact ⟨(H.mem_ξv _).2 (Or.inl (((H.Pv_path v).atoms _).2 ⟨i + 1, hi, rfl⟩)), rfl⟩

omit hv in
/-- **The witness has `1 + p` segments**: its `K`-path, and each atom `x —@_j→ y`. -/
theorem ξv_numSegments : (H.ξv v).numSegments = H.es.length + 1 := by
  have hL := H.length_W v
  let Pset : Set (ℕ × ℕ × ℕ) := ↑(H.Pv v).atoms
  have hPξ : ∀ e ∈ Pset, e ∈ (H.ξv v).atoms := fun e he => (H.mem_ξv e).2 (Or.inl he)
  have hclP : ∀ a b, (H.ξv v).Consecutive a b → (a ∈ Pset ↔ b ∈ Pset) := by
    rintro a b ⟨ha, hb, hab, hint⟩
    constructor
    · intro haP
      rcases (H.mem_ξv b).1 hb with hp | ⟨k, rfl⟩
      · exact hp
      · obtain ⟨i, hi, rfl⟩ := ((H.Pv_path v).atoms _).1 haP
        simp at hab
    · intro hbP
      rcases (H.mem_ξv a).1 ha with hp | ⟨k, rfl⟩
      · exact hp
      · exact absurd hint (H.ξv_not_internal_one)
  have hclc : ∀ k, ∀ a b, (H.ξv v).Consecutive a b →
      (a ∈ ({(0, H.c k, 1)} : Set _) ↔ b ∈ ({(0, H.c k, 1)} : Set _)) := by
    rintro k a b ⟨ha, hb, hab, hint⟩
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact absurd hint (H.ξv_not_internal_one)
    · rintro rfl; exact absurd hab (H.ξv_tgt_ne_zero ha)
  have hchain : ∀ i < (H.W v).length, Relation.EqvGen (H.ξv v).Consecutive
      (2, (H.W v).getD 0 0, 3) (i + 2, (H.W v).getD i 0, i + 3) := by
    intro i
    induction i with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ i ih =>
      intro hi
      refine Relation.EqvGen.trans _ _ _ (ih (by omega)) (Relation.EqvGen.rel _ _ ?_)
      exact ⟨hPξ _ (((H.Pv_path v).atoms _).2 ⟨i, by omega, rfl⟩),
        hPξ _ (((H.Pv_path v).atoms _).2 ⟨i + 1, hi, rfl⟩), rfl, H.ξv_internal i hi⟩
  have hsegP : ∀ e ∈ Pset, (H.ξv v).segmentOf e = Pset := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := ((H.Pv_path v).atoms _).1 he
    ext e'
    simp only [CQ.segmentOf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h⟩
      exact (eqvGen_closed hclP h).1 he
    · intro he'
      obtain ⟨j, hj, rfl⟩ := ((H.Pv_path v).atoms _).1 he'
      exact ⟨hPξ _ he', (Relation.EqvGen.symm _ _ (hchain i hi)).trans _ _ _ (hchain j hj)⟩
  have hsegc : ∀ k, (H.ξv v).segmentOf (0, H.c k, 1) = {(0, H.c k, 1)} := by
    intro k
    ext e'
    simp only [CQ.segmentOf, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h⟩
      exact (eqvGen_closed (hclc k) h).1 rfl
    · rintro rfl
      exact ⟨(H.mem_ξv _).2 (Or.inr ⟨k, rfl⟩), Relation.EqvGen.refl _⟩
  have hset : {S : Set (ℕ × ℕ × ℕ) | ∃ e ∈ (H.ξv v).atoms, S = (H.ξv v).segmentOf e} =
      insert Pset (Set.range fun k : Fin H.es.length => ({(0, H.c k, 1)} : Set _)) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases (H.mem_ξv e).1 he with hp | ⟨k, rfl⟩
      · exact Or.inl (hsegP e hp)
      · exact Or.inr ⟨k, (hsegc k).symm⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · have h0 : (2, (H.W v).getD 0 0, 3) ∈ Pset :=
          ((H.Pv_path v).atoms _).2 ⟨0, by omega, rfl⟩
        exact ⟨_, hPξ _ h0, (hsegP _ h0).symm⟩
      · exact ⟨_, (H.mem_ξv _).2 (Or.inr ⟨k, rfl⟩), (hsegc k).symm⟩
  unfold CQ.numSegments
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_range_of_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  · intro k k' hk
    simp only at hk
    have : (0, H.c k, 1) ∈ ({(0, H.c k', 1)} : Set (ℕ × ℕ × ℕ)) := by rw [← hk]; rfl
    simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and, and_true] at this
    exact H.hcinj this
  · rintro ⟨k, hk⟩
    have h0 : (2, (H.W v).getD 0 0, 3) ∈ Pset := ((H.Pv_path v).atoms _).2 ⟨0, by omega, rfl⟩
    rw [← hk] at h0
    simp at h0

end Witness

/-- **Proposition 3.10, the query part**: the hard query is strongly minimal iff some
word of `K₀` has no infix lying in every `L_j`. -/
theorem stronglyMinimal_iff :
    StronglyMinimal H.Γ ↔ ∃ v ∈ H.K0, ∀ f, f <:+: v → ¬ ∀ k, f ∈ (H.es.get k).lang.lang :=
  ⟨H.sm_imp, fun ⟨v, hv, hno⟩ => ⟨H.ξv v, H.ξv_homMin hv hno, H.ξv v, H.ξv_core hv, by
    rw [ξv_numSegments, numAtoms_Γ]⟩⟩

end HardQuery

end Proof
