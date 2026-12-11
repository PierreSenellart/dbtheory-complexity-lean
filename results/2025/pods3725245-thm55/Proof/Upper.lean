import Proof.Gadget

/-!
# From a vertex cover to a contingency set

Given a vertex cover `Cv`, the contingency set removes the last fact of `π_u` for `u ∈ Cv`,
and in each gadget `z = (u, v)` four facts: if `u ∈ Cv`, the `x`-facts `p₂ → q₁`, `p₄ → q₅`
and the first facts of `D₃`, `B₆`; otherwise the first fact of `B₁` and the last facts of
`C₂`, `C₄`, `A₄`.
-/

namespace Proof

open Problem Spec Classical

variable {n : ℕ} {L : Set (List (Fin n))} (lg : Legs L)

theorem lenα_pos : 0 < lg.α.length := List.length_pos_of_ne_nil lg.hα
theorem lenβ_pos : 0 < lg.β.length := List.length_pos_of_ne_nil lg.hβ
theorem lenγ_pos : 0 < lg.γ.length := List.length_pos_of_ne_nil lg.hγ
theorem lenδ_pos : 0 < lg.δ.length := List.length_pos_of_ne_nil lg.hδ

/-- Index `0`. -/
def i0 : Fin (Mx lg) := ⟨0, by unfold Mx; omega⟩
/-- Index of the last letter of `α`. -/
def iA : Fin (Mx lg) := ⟨lg.α.length - 1, by unfold Mx; omega⟩
/-- Index `|α|`. -/
def iA' : Fin (Mx lg) := ⟨lg.α.length, by unfold Mx; omega⟩
/-- Index of the last letter of `γ`. -/
def iC : Fin (Mx lg) := ⟨lg.γ.length - 1, by unfold Mx; omega⟩

theorem α_last : lg.α[lg.α.length - 1]? = some (lg.α.getLast lg.hα) := by
  rw [List.getLast_eq_getElem]; simp [lenα_pos lg]

theorem γ_last : lg.γ[lg.γ.length - 1]? = some (lg.γ.getLast lg.hγ) := by
  rw [List.getLast_eq_getElem]; simp [lenγ_pos lg]

theorem β_head : lg.β[0]? = some (lg.β.head lg.hβ) := by
  rw [List.head_eq_getElem]; simp [lenβ_pos lg]

theorem δ_head : lg.δ[0]? = some (lg.δ.head lg.hδ) := by
  rw [List.head_eq_getElem]; simp [lenδ_pos lg]

variable {A : Type} (Ed : A → A → Prop)

/-- The last fact of `π_u`. -/
def vfact (u : A) : Fct lg A :=
  ((.vtx (iA lg), ![u, u]), lg.α.getLast lg.hα, (.vtx (iA' lg), ![u, u]))

/-- The four facts removed in gadget `z` when its first vertex is in the cover. -/
def gT (z : Fin 2 → A) : Fin 4 → Fct lg A :=
  ![((.tl 0, z), lg.x, (.hd 0, z)),
    ((.hd 1, z), lg.δ.head lg.hδ, (.ol 2 (i0 lg), z)),
    ((.tl 1, z), lg.x, (.hd 2, z)),
    ((.hd 3, z), lg.β.head lg.hβ, (.ol 5 (i0 lg), z))]

/-- The four facts removed in gadget `z` when its first vertex is not in the cover. -/
def gF (z : Fin 2 → A) : Fin 4 → Fct lg A :=
  ![((.hd 0, z), lg.β.head lg.hβ, (.ol 0 (i0 lg), z)),
    ((.il 1 (iC lg), z), lg.γ.getLast lg.hγ, (.tl 0, z)),
    ((.il 3 (iC lg), z), lg.γ.getLast lg.hγ, (.tl 1, z)),
    ((.il 2 (iA lg), z), lg.α.getLast lg.hα, (.tl 1, z))]

/-- The selected shape pairs. -/
def selList : Bool → List (Shape × Shape)
  | true => [(.tl 0, .hd 0), (.hd 1, .ol 2), (.tl 1, .hd 2), (.hd 3, .ol 5)]
  | false => [(.hd 0, .ol 0), (.il 1, .tl 0), (.il 3, .tl 1), (.il 2, .tl 1)]

open Classical in
/-- The contingency set built from a vertex cover. -/
noncomputable def Sset [Fintype A] (Cv : A → Prop) : Finset (Fct lg A) :=
  (Finset.univ.filter Cv).image (vfact lg) ∪
    (Finset.univ.filter fun z : Fin 2 → A => Ed (z 0) (z 1)).biUnion
      fun z => Finset.univ.image (if Cv (z 0) then gT lg z else gF lg z)

theorem tuple_eq {z z' : Fin 2 → A} (h0 : z' 0 = z 0) (h1 : z' 1 = z 1) : z = z' := by
  funext i; fin_cases i <;> simp [h0, h1]

theorem ρt_eq_Q {t : Tag (Mx lg)} (h : ρt lg t = .Q) : ∃ hh, t = .hd hh := by
  cases t <;> simp [ρt] at h ⊢
  split_ifs at h

theorem ρt_eq_P {t : Tag (Mx lg)} (h : ρt lg t = .P) :
    (∃ i, t = .vtx i ∧ lg.α.length ≤ i.val) ∨ ∃ p, t = .tl p := by
  cases t <;> simp [ρt] at h ⊢
  exact h

theorem ρt_eq_post {t : Tag (Mx lg)} {k : Bool} {j : ℕ} (h : ρt lg t = .post k j) :
    ∃ l jj, t = .ol l jj ∧ outKind l = k ∧ jj.val = j := by
  cases t <;> simp [ρt] at h ⊢
  · split_ifs at h
  · exact h

theorem ρt_eq_pre {t : Tag (Mx lg)} {k : Bool} {i : ℕ} (h : ρt lg t = .pre k i) :
    (∃ ii, t = .vtx ii ∧ ii.val < lg.α.length ∧ k = true ∧ ii.val = i) ∨
      ∃ l ii, t = .il l ii ∧ inKind l = k ∧ ii.val = i := by
  cases t <;> simp [ρt] at h ⊢
  · split_ifs at h with h'
    simp at h
    exact ⟨h', h.1, h.2⟩
  · exact h

section Mem

variable [Fintype A] (Cv : A → Prop)

theorem vfact_mem (u : A) (hu : Cv u) : vfact lg u ∈ Sset lg Ed Cv := by
  classical
  unfold Sset
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨u, by simpa using hu, rfl⟩

theorem gfact_mem (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) (i : Fin 4) :
    (if Cv (z 0) then gT lg z i else gF lg z i) ∈ Sset lg Ed Cv := by
  classical
  unfold Sset
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨z, by simpa using hz, Finset.mem_image.mpr ⟨i, by simp, ?_⟩⟩
  split_ifs <;> rfl

theorem last_il {l : Fin 4} {ii : Fin (Mx lg)} {a : Fin n} {p : Fin 2}
    (h : TF lg (.il l ii) a (.tl p)) (hk : inKind l = false) :
    ii = iC lg ∧ a = lg.γ.getLast lg.hγ := by
  obtain ⟨-, h2, h3⟩ := h
  simp only [inW, hk] at h2 h3
  simp only [Bool.false_eq_true, ↓reduceIte] at h2 h3
  have hii : ii = iC lg := Fin.ext (by simp [iC]; omega)
  refine ⟨hii, ?_⟩
  subst hii
  have := γ_last lg
  simp only [iC] at h3
  rw [this] at h3
  exact (Option.some.inj h3).symm

theorem last_ilA {l : Fin 4} {ii : Fin (Mx lg)} {a : Fin n} {p : Fin 2}
    (h : TF lg (.il l ii) a (.tl p)) (hk : inKind l = true) :
    ii = iA lg ∧ a = lg.α.getLast lg.hα := by
  obtain ⟨-, h2, h3⟩ := h
  simp only [inW, hk] at h2 h3
  simp only [↓reduceIte] at h2 h3
  have hii : ii = iA lg := Fin.ext (by simp [iA]; omega)
  refine ⟨hii, ?_⟩
  subst hii
  have := α_last lg
  simp only [iA] at h3
  rw [this] at h3
  exact (Option.some.inj h3).symm

theorem first_ol {h : Fin 4} {l : Fin 6} {jj : Fin (Mx lg)} {a : Fin n}
    (hT : TF lg (.hd h) a (.ol l jj)) :
    jj = i0 lg ∧ a = (if outKind l then lg.β.head lg.hβ else lg.δ.head lg.hδ) := by
  obtain ⟨-, h2, h3⟩ := hT
  refine ⟨Fin.ext (by simp [i0, h2]), ?_⟩
  cases hk : outKind l <;> simp only [outW, hk] at h3 <;> simp only [Bool.false_eq_true,
    ↓reduceIte] at h3 ⊢
  · rw [δ_head lg] at h3; exact (Option.some.inj h3).symm
  · rw [β_head lg] at h3; exact (Option.some.inj h3).symm

omit [Fintype A] in
theorem connE {t1 t2 : Tag (Mx lg)} {z1 z2 : Fin 2 → A} (h1 : t2.shape ≠ .vtx)
    (h2 : ∀ i, t1 ≠ .vtx i) (hC : ConnP Ed t1 t2 z1 z2) : z1 = z2 ∧ Ed (z2 0) (z2 1) := by
  have : z2 0 = z1 0 ∧ z2 1 = z1 1 ∧ Ed (z1 0) (z1 1) := by
    cases t1 <;> cases t2 <;> simp [Tag.shape] at h1 h2 <;> exact hC
  obtain ⟨e0, e1, hEd⟩ := this
  exact ⟨tuple_eq e0 e1, by rw [e0, e1]; exact hEd⟩

/-- A fact of the database whose shape pair is selected (for the option given by its
target tuple) is in the contingency set. -/
theorem mem_of_sel (t1 : Tag (Mx lg)) (z1 : Fin 2 → A) (a : Fin n) (t2 : Tag (Mx lg))
    (z2 : Fin 2 → A) (hGE : GE lg Ed (t1, z1) a (t2, z2)) (opt : Bool)
    (hopt : opt = true ↔ Cv (z2 0))
    (hsel : (t1.shape, t2.shape) ∈ selList opt) :
    ((t1, z1), a, (t2, z2)) ∈ Sset lg Ed Cv := by
  obtain ⟨hTF, hC⟩ := hGE
  have hsh : t2.shape ≠ .vtx ∧ ∀ i, t1 ≠ .vtx i := by
    cases opt <;> simp only [selList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hsel <;>
    rcases hsel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    refine ⟨by rw [h2]; decide, fun i hi => ?_⟩ <;> subst hi <;> simp [Tag.shape] at h1
  obtain ⟨rfl, hEd⟩ := connE lg Ed hsh.1 hsh.2 hC
  have key : ∀ i, ((t1, z1), a, (t2, z1)) = (if Cv (z1 0) then gT lg z1 i else gF lg z1 i) →
      ((t1, z1), a, (t2, z1)) ∈ Sset lg Ed Cv := by
    intro i hi
    rw [hi]
    exact gfact_mem lg Ed Cv z1 hEd i
  cases opt
  · have hc : ¬ Cv (z1 0) := fun h => by simpa using hopt.mpr h
    simp only [selList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hsel
    rcases hsel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      obtain ⟨hj, ha⟩ := first_ol lg hTF
      subst hj ha
      exact key 0 (by simp [hc, gF, outKind])
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      obtain ⟨hj, ha⟩ := last_il lg hTF (by decide)
      subst hj ha
      exact key 1 (by simp [hc, gF])
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      obtain ⟨hj, ha⟩ := last_il lg hTF (by decide)
      subst hj ha
      exact key 2 (by simp [hc, gF])
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      obtain ⟨hj, ha⟩ := last_ilA lg hTF (by decide)
      subst hj ha
      exact key 3 (by simp [hc, gF])
  · have hc : Cv (z1 0) := hopt.mp rfl
    simp only [selList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hsel
    rcases hsel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      have ha : a = lg.x := hTF.2
      subst ha
      exact key 0 (by simp [hc, gT])
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      obtain ⟨hj, ha⟩ := first_ol lg hTF
      subst hj ha
      exact key 1 (by simp [hc, gT, outKind])
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      have ha : a = lg.x := hTF.2
      subst ha
      exact key 2 (by simp [hc, gT])
    · cases t1 <;> simp [Tag.shape] at h1
      cases t2 <;> simp [Tag.shape] at h2
      subst h1 h2
      obtain ⟨hj, ha⟩ := first_ol lg hTF
      subst hj ha
      exact key 3 (by simp [hc, gT, outKind])

theorem sel_decide : ∀ (l : Fin 4) (h : Fin 4) (l' : Fin 6) (opt : Bool),
    XE (inTail l) h → outHead l' = h → ¬(inKind l = true ∧ outKind l' = false) →
    (Shape.il l, Shape.tl (inTail l)) ∈ selList opt ∨
      (Shape.tl (inTail l), Shape.hd h) ∈ selList opt ∨
      (Shape.hd h, Shape.ol l') ∈ selList opt := by
  decide

omit [Fintype A] in
theorem vfact_eq {i1 i2 : Fin (Mx lg)} {z1 z2 : Fin 2 → A} {a : Fin n}
    (hTF : TF lg (.vtx i1) a (.vtx i2)) (hi2 : i2.val = lg.α.length)
    (hC : ConnP Ed (.vtx i1) (.vtx i2) z1 z2) :
    ((.vtx i1, z1), a, (.vtx i2, z2)) = vfact lg (z2 0) := by
  obtain ⟨h1, h2⟩ := hTF
  obtain ⟨e0, e1, e2⟩ := hC
  have hi1 : i1 = iA lg := Fin.ext (by simp [iA]; omega)
  subst hi1
  have ha : a = lg.α.getLast lg.hα := by
    have := α_last lg
    simp only [iA] at h2
    rw [this] at h2
    exact (Option.some.inj h2).symm
  subst ha
  have hi2' : i2 = iA' lg := Fin.ext (by simp [iA']; omega)
  subst hi2'
  have hz : z1 = z2 := tuple_eq e0 e1
  subst hz
  have hz1 : z1 = ![z1 0, z1 0] := by funext j; fin_cases j <;> simp [e2]
  simp only [vfact]
  rw [← hz1]

theorem nbt (hcov : ∀ x y, Ed x y → Cv x ∨ Cv y) :
    NoBadTriple lg (fun u a v => GE lg Ed u a v ∧ (u, a, v) ∉ Sset lg Ed Cv)
      (fun u => ρt lg u.1) := by
  intro m1 a m2 b m3 c m4 k i k' h1 h2 h3 hρ1 hlen hρ2 hρ3 hρ4
  obtain ⟨t1, z1⟩ := m1
  obtain ⟨t2, z2⟩ := m2
  obtain ⟨t3, z3⟩ := m3
  obtain ⟨t4, z4⟩ := m4
  simp only at hρ1 hρ2 hρ3 hρ4
  by_contra hne
  obtain ⟨hh, rfl⟩ := ρt_eq_Q lg hρ3
  obtain ⟨l', jj, rfl, rfl, hjj⟩ := ρt_eq_post lg hρ4
  obtain ⟨⟨hTF3, hC3⟩, hS3⟩ := h3
  obtain ⟨rfl, hEd3⟩ := connE lg Ed (by simp [Tag.shape]) (by simp) hC3
  rcases ρt_eq_P lg hρ2 with ⟨i2, rfl, hi2⟩ | ⟨p, rfl⟩
  · rcases ρt_eq_pre lg hρ1 with ⟨i1, rfl, hi1, rfl, -⟩ | ⟨l, i1, rfl, -, -⟩
    swap
    · exact h1.1.1.elim
    obtain ⟨⟨hTF1, hC1⟩, hS1⟩ := h1
    obtain ⟨⟨hTF2, hC2⟩, hS2⟩ := h2
    have hTF2' := hTF2
    simp only [TF] at hTF2' hTF3
    simp only [ConnP] at hC2
    have hout : outKind l' = true := by
      by_contra hk; exact hne ⟨rfl, by simpa using hk⟩
    by_cases hu : Cv (z2 0)
    · apply hS1
      rw [vfact_eq lg Ed hTF1 hTF2'.1 hC1]
      exact vfact_mem lg Ed Cv _ hu
    · rcases hTF2'.2.1 with rfl | rfl
      · have hl' : l' = 0 := by
          exact (by decide : ∀ l : Fin 6, outHead l = 0 → outKind l = true → l = 0) l'
            hTF3.1 hout
        subst hl'
        simp only [↓reduceIte] at hC2
        refine hS3 (mem_of_sel lg Ed Cv _ _ _ _ _ ⟨hTF3, hC3⟩ false ?_
          (by simp [Tag.shape, selList]))
        show false = true ↔ Cv (z3 0)
        rw [hC2.2.1]; simpa using hu
      · have hl' : l' = 5 := by
          exact (by decide : ∀ l : Fin 6, outHead l = 3 → outKind l = true → l = 5) l'
            hTF3.1 hout
        subst hl'
        simp only [show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte] at hC2
        have hc : Cv (z3 0) := by
          rcases hcov _ _ hEd3 with h | h
          · exact h
          · simp only at h; rw [hC2.2.1] at h; exact absurd h hu
        refine hS3 (mem_of_sel lg Ed Cv _ _ _ _ _ ⟨hTF3, hC3⟩ true ?_
          (by simp [Tag.shape, selList]))
        simpa using hc
  · rcases ρt_eq_pre lg hρ1 with ⟨i1, rfl, -, -, -⟩ | ⟨l, i1, rfl, rfl, -⟩
    · exact h1.1.1.elim
    obtain ⟨⟨hTF1, hC1⟩, hS1⟩ := h1
    obtain ⟨⟨hTF2, hC2⟩, hS2⟩ := h2
    obtain ⟨rfl, -⟩ := connE lg Ed (by simp [Tag.shape]) (by simp) hC1
    obtain ⟨rfl, -⟩ := connE lg Ed (by simp [Tag.shape]) (by simp) hC2
    have hp : inTail l = p := hTF1.1
    subst hp
    have hsel := sel_decide l hh l' (decide (Cv (z1 0))) hTF2.1 hTF3.1 hne
    have hopt : decide (Cv (z1 0)) = true ↔ Cv (z1 0) := by simp
    rcases hsel with hs | hs | hs
    · exact hS1 (mem_of_sel lg Ed Cv _ _ _ _ _ ⟨hTF1, hC1⟩ _ hopt hs)
    · exact hS2 (mem_of_sel lg Ed Cv _ _ _ _ _ ⟨hTF2, hC2⟩ _ hopt hs)
    · exact hS3 (mem_of_sel lg Ed Cv _ _ _ _ _ ⟨hTF3, hC3⟩ _ hopt hs)

omit [Fintype A] in
theorem vfact_GE (u : A) : GE lg Ed (vfact lg u).1 (vfact lg u).2.1 (vfact lg u).2.2 := by
  refine ⟨⟨by simp [iA, iA']; have := lenα_pos lg; omega, α_last lg⟩, ?_⟩
  simp [vfact, ConnP]

omit [Fintype A] in
theorem gT_GE (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) (i : Fin 4) :
    GE lg Ed (gT lg z i).1 (gT lg z i).2.1 (gT lg z i).2.2 := by
  fin_cases i <;> refine ⟨?_, by simp [gT, ConnP, hz]⟩ <;>
    simp [gT, TF, XE, i0, outHead, outKind, outW, β_head, δ_head]

omit [Fintype A] in
theorem gF_GE (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) (i : Fin 4) :
    GE lg Ed (gF lg z i).1 (gF lg z i).2.1 (gF lg z i).2.2 := by
  have hα := lenα_pos lg
  have hγ := lenγ_pos lg
  fin_cases i <;> refine ⟨?_, by simp [gF, ConnP, hz]⟩
  · simp [gF, TF, i0, outHead, outKind, outW, β_head]
  · simp [gF, TF, iC, inKind, inTail, inW]
    exact ⟨by omega, by simpa [iC] using γ_last lg⟩
  · simp [gF, TF, iC, inKind, inTail, inW]
    exact ⟨by omega, by simpa [iC] using γ_last lg⟩
  · simp [gF, TF, iA, inKind, inTail, inW]
    exact ⟨by omega, by simpa [iA] using α_last lg⟩

theorem Sset_GE (f : Fct lg A) (hf : f ∈ Sset lg Ed Cv) : GE lg Ed f.1 f.2.1 f.2.2 := by
  unfold Sset at hf
  rcases Finset.mem_union.mp hf with h | h
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h
    exact vfact_GE lg Ed u
  · obtain ⟨z, hz, hz'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz'
    have hz : Ed (z 0) (z 1) := by simpa using hz
    split_ifs
    · exact gT_GE lg Ed z hz i
    · exact gF_GE lg Ed z hz i

theorem Sset_card :
    (Sset lg Ed Cv).card ≤ (Finset.univ.filter Cv).card +
      4 * (Finset.univ.filter fun z : Fin 2 → A => Ed (z 0) (z 1)).card := by
  unfold Sset
  refine (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le ?_)
  refine (Finset.card_biUnion_le).trans ?_
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  exact Finset.card_image_le.trans (by simp)

/-- The upper bound: a vertex cover of size at most `m` yields a contingency set of size
at most `m + 4·|Ed|`. -/
theorem upper (hL : Reduced L) (hcov : ∀ x y, Ed x y → Cv x ∨ Cv y) (m : ℕ)
    (hcard : (Finset.univ.filter Cv).card ≤ m) :
    ResAtMostIn L (GE lg Ed)
      (m + 4 * (Finset.univ.filter fun z : Fin 2 → A => Ed (z 0) (z 1)).card) := by
  refine ⟨↑(Sset lg Ed Cv), fun t ht => Sset_GE lg Ed Cv t ht, ?_, ?_⟩
  · rw [Set.ncard_coe_finset]
    exact (Sset_card lg Ed Cv).trans (by omega)
  · have := not_satisfiesIn (lg := lg) hL
      (E := fun u a v => GE lg Ed u a v ∧ (u, a, v) ∉ Sset lg Ed Cv) (ρ := fun u => ρt lg u.1)
      (fun u a v h => ρ_hom lg Ed u a v h.1) (nbt lg Ed Cv hcov)
    simpa using this

end Mem

end Proof
