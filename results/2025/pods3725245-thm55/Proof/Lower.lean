import Proof.Upper

/-!
# From a contingency set to a vertex cover

In each gadget `z` there are four pairwise disjoint `L`-walks made of facts owned by `z`,
and five pairwise disjoint `L`-walks whose facts are owned by `z` or belong to `π_{z 0}`
or `π_{z 1}`. A contingency set therefore has at least four facts owned by each gadget, and
five if it has no fact on `π_{z 0}` nor on `π_{z 1}`.
-/

namespace Proof

open Problem Spec Classical

variable {n : ℕ} {L : Set (List (Fin n))} (lg : Legs L)
variable {A : Type} (Ed : A → A → Prop)

/-- Walks from `u` to `v`. -/
def WB {N : Type} (E : N → Fin n → N → Prop) : N → N → List (Fin n) → Prop
  | u, v, [] => u = v
  | u, v, a :: w => ∃ u', E u a u' ∧ WB E u' v w

theorem WB.append {N : Type} {E : N → Fin n → N → Prop} :
    ∀ {u v : N} {w1 w2 : List (Fin n)}, WB E u v w1 → WalkIn E v w2 → WalkIn E u (w1 ++ w2)
  | _, _, [], _, h, h2 => by subst h; exact h2
  | _, _, _ :: _, _, ⟨u', hE, hW⟩, h2 => ⟨u', hE, WB.append hW h2⟩

/-- The database without the facts of `C`. -/
def Ew (C : Set (Fct lg A)) (u : Nd lg A) (a : Fin n) (v : Nd lg A) : Prop :=
  GE lg Ed u a v ∧ (u, a, v) ∉ C

theorem len_lt_Mx_in (k : Bool) : (inW lg k).length < Mx lg := by
  cases k <;> simp [inW, Mx] <;> omega

theorem len_lt_Mx_out (k : Bool) : (outW lg k).length < Mx lg := by
  cases k <;> simp [outW, Mx] <;> omega

theorem len_pos_in (k : Bool) : 0 < (inW lg k).length := by
  cases k <;> simp [inW, lenα_pos, lenγ_pos]

theorem len_pos_out (k : Bool) : 0 < (outW lg k).length := by
  cases k <;> simp [outW, lenβ_pos, lenδ_pos]

theorem getElem?_some {l : List (Fin n)} {i : ℕ} (h : i < l.length) : l[i]? = some l[i] := by
  simp [h]

/-- In-leg walks. -/
theorem inLeg_walk (C : Set (Fct lg A)) (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) (l : Fin 4)
    (hC : ∀ f : Fct lg A, f.1.1.shape = .il l → f.1.2 = z → GE lg Ed f.1 f.2.1 f.2.2 →
      f ∉ C) :
    WB (Ew lg Ed C) (.il l (i0 lg), z) (.tl (inTail l), z) (inW lg (inKind l)) := by
  have hM := len_lt_Mx_in lg (inKind l)
  have aux : ∀ d i (hi : i + d + 1 = (inW lg (inKind l)).length),
      WB (Ew lg Ed C) (.il l ⟨i, by omega⟩, z) (.tl (inTail l), z) ((inW lg (inKind l)).drop i) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlt : i < (inW lg (inKind l)).length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.drop_eq_nil_of_le (by omega)]
      have hGE : GE lg Ed (.il l ⟨i, by omega⟩, z) (inW lg (inKind l))[i] (.tl (inTail l), z) :=
        ⟨⟨rfl, by simp; omega, getElem?_some hlt⟩, ⟨rfl, rfl, hz⟩⟩
      exact ⟨_, ⟨hGE, hC _ rfl rfl hGE⟩, rfl⟩
    | succ d ih =>
      intro i hi
      have hlt : i < (inW lg (inKind l)).length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      have hGE : GE lg Ed (.il l ⟨i, by omega⟩, z) (inW lg (inKind l))[i] (.il l ⟨i + 1, by omega⟩, z) :=
        ⟨⟨rfl, rfl, by simp; omega, getElem?_some hlt⟩, ⟨rfl, rfl, hz⟩⟩
      exact ⟨_, ⟨hGE, hC _ rfl rfl hGE⟩, ih (i + 1) (by omega)⟩
  have := aux ((inW lg (inKind l)).length - 1) 0 (by have := len_pos_in lg (inKind l); omega)
  simpa [i0] using this

/-- Out-leg walks. -/
theorem outLeg_walk (C : Set (Fct lg A)) (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) (l : Fin 6)
    (hC : ∀ f : Fct lg A, f.2.2.1.shape = .ol l → f.2.2.2 = z → GE lg Ed f.1 f.2.1 f.2.2 →
      f ∉ C) :
    WalkIn (Ew lg Ed C) (.hd (outHead l), z) (outW lg (outKind l)) := by
  have hM := len_lt_Mx_out lg (outKind l)
  have aux : ∀ d j (hj : j + d + 1 = (outW lg (outKind l)).length),
      WalkIn (Ew lg Ed C) (.ol l ⟨j, by omega⟩, z) ((outW lg (outKind l)).drop (j + 1)) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      rw [List.drop_eq_nil_of_le (by omega)]
      trivial
    | succ d ih =>
      intro j hj
      have hlt : j + 1 < (outW lg (outKind l)).length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      have hGE : GE lg Ed (.ol l ⟨j, by omega⟩, z) (outW lg (outKind l))[j + 1] (.ol l ⟨j + 1, by omega⟩, z) :=
        ⟨⟨rfl, rfl, getElem?_some hlt⟩, ⟨rfl, rfl, hz⟩⟩
      exact ⟨_, ⟨hGE, hC _ rfl rfl hGE⟩, ih (j + 1) (by omega)⟩
  have hpos := len_pos_out lg (outKind l)
  have h0 := aux ((outW lg (outKind l)).length - 1) 0 (by omega)
  have e := List.drop_eq_getElem_cons hpos
  rw [List.drop_zero] at e
  rw [e]
  have hGE : GE lg Ed (.hd (outHead l), z) (outW lg (outKind l))[0] (.ol l ⟨0, by omega⟩, z) :=
    ⟨⟨rfl, rfl, getElem?_some hpos⟩, ⟨rfl, rfl, hz⟩⟩
  exact ⟨_, ⟨hGE, hC _ rfl rfl hGE⟩, h0⟩

/-- Vertex walks `π_u`. -/
theorem vtx_walk (C : Set (Fct lg A)) (u : A)
    (hC : ∀ f : Fct lg A, f.2.2.1.shape = .vtx → f.2.2.2 0 = u → GE lg Ed f.1 f.2.1 f.2.2 →
      f ∉ C) :
    WB (Ew lg Ed C) (.vtx (i0 lg), ![u, u]) (.vtx (iA' lg), ![u, u]) lg.α := by
  have hM : lg.α.length < Mx lg := by simp [Mx]; omega
  have aux : ∀ d i (hi : i + d + 1 = lg.α.length),
      WB (Ew lg Ed C) (.vtx ⟨i, by omega⟩, ![u, u]) (.vtx (iA' lg), ![u, u]) (lg.α.drop i) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlt : i < lg.α.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.drop_eq_nil_of_le (by omega)]
      have hGE : GE lg Ed (.vtx ⟨i, by omega⟩, ![u, u]) lg.α[i] (.vtx (iA' lg), ![u, u]) :=
        ⟨⟨by simp [iA']; omega, getElem?_some hlt⟩, by simp [ConnP]⟩
      exact ⟨_, ⟨hGE, hC _ rfl rfl hGE⟩, rfl⟩
    | succ d ih =>
      intro i hi
      have hlt : i < lg.α.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      have hGE : GE lg Ed (.vtx ⟨i, by omega⟩, ![u, u]) lg.α[i]
          (.vtx ⟨i + 1, by omega⟩, ![u, u]) :=
        ⟨⟨rfl, getElem?_some hlt⟩, by simp [ConnP]⟩
      exact ⟨_, ⟨hGE, hC _ rfl rfl hGE⟩, ih (i + 1) (by omega)⟩
  have := aux (lg.α.length - 1) 0 (by have := lenα_pos lg; omega)
  simpa [i0] using this

/-! ## Facts adjacent to legs -/

theorem from_il {l : Fin 4} {i : Fin (Mx lg)} {z : Fin 2 → A} {a : Fin n}
    {t2 : Tag (Mx lg)} {z2 : Fin 2 → A} (h : GE lg Ed (.il l i, z) a (t2, z2)) :
    z2 = z ∧ (t2.shape = .il l ∨ t2.shape = .tl (inTail l)) := by
  obtain ⟨hTF, hC⟩ := h
  cases t2 <;> simp only [TF] at hTF <;> try exact hTF.elim
  · obtain ⟨e0, e1, -⟩ := hC
    exact ⟨(tuple_eq e0 e1).symm, Or.inr (by simp [Tag.shape, hTF.1])⟩
  · obtain ⟨e0, e1, -⟩ := hC
    exact ⟨(tuple_eq e0 e1).symm, Or.inl (by simp [Tag.shape, hTF.1])⟩

theorem to_ol {l : Fin 6} {j : Fin (Mx lg)} {z : Fin 2 → A} {a : Fin n}
    {t1 : Tag (Mx lg)} {z1 : Fin 2 → A} (h : GE lg Ed (t1, z1) a (.ol l j, z)) :
    t1.shape = .hd (outHead l) ∨ t1.shape = .ol l := by
  obtain ⟨hTF, -⟩ := h
  cases t1 <;> simp only [TF] at hTF <;> try exact hTF.elim
  · exact Or.inl (by simp [Tag.shape, hTF.1])
  · exact Or.inr (by simp [Tag.shape, hTF.1])

/-- The keys of a gadget walk `in-leg l, x-fact to head h, out-leg l'`. -/
def Kg (l h : Fin 4) (l' : Fin 6) : Finset (Shape × Shape) :=
  {(.il l, .il l), (.il l, .tl (inTail l)), (.tl (inTail l), .hd h), (.hd h, .ol l'),
    (.ol l', .ol l')}

/-- The keys of the gadget facts of a vertex walk to head `h` and out-leg `l'`. -/
def Kv (h : Fin 4) (l' : Fin 6) : Finset (Shape × Shape) :=
  {(.vtx, .hd h), (.hd h, .ol l'), (.ol l', .ol l')}

theorem word_mem (k : Bool) : inW lg k ++ lg.x :: outW lg k ∈ L := by
  cases k
  · exact lg.hγδ
  · exact lg.hαβ

/-- Every gadget walk of type `(α, β)` or `(γ, δ)` is hit by a contingency set. -/
theorem hit_gadget (C : Set (Fct lg A)) (hsat : ¬ SatisfiesIn L (Ew lg Ed C))
    (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) (l h : Fin 4) (l' : Fin 6)
    (hx : XE (inTail l) h) (hh : outHead l' = h) (hk : inKind l = outKind l') :
    ∃ f ∈ C, owner lg f = .inr z ∧ key lg f ∈ Kg l h l' := by
  by_contra hcon
  push Not at hcon
  apply hsat
  refine ⟨inW lg (inKind l) ++ lg.x :: outW lg (outKind l'), by rw [hk]; exact word_mem lg _,
    Or.inr ⟨_, WB.append (inLeg_walk lg Ed C z hz l ?_) ?_⟩⟩
  · rintro ⟨⟨t1, z1⟩, a, ⟨t2, z2⟩⟩ hs rfl hGE hmem
    cases t1 <;> simp [Tag.shape] at hs
    subst hs
    obtain ⟨rfl, hsh⟩ := from_il lg Ed hGE
    refine hcon _ hmem ?_ ?_
    · cases t2 <;> simp [Tag.shape] at hsh <;> rfl
    · show (Shape.il _, t2.shape) ∈ _
      rcases hsh with hsh | hsh <;> rw [hsh] <;> simp [Kg]
  · have hGE : GE lg Ed (.tl (inTail l), z) lg.x (.hd h, z) := ⟨⟨hx, rfl⟩, ⟨rfl, rfl, hz⟩⟩
    refine ⟨_, ⟨hGE, fun hmem => hcon _ hmem rfl (by simp [key, Tag.shape, Kg])⟩, ?_⟩
    rw [← hh]
    refine outLeg_walk lg Ed C z hz l' ?_
    rintro ⟨⟨t1, z1⟩, a, ⟨t2, z2⟩⟩ hs rfl hGE' hmem
    cases t2 <;> simp [Tag.shape] at hs
    subst hs
    have hsh := to_ol lg Ed hGE'
    refine hcon _ hmem rfl ?_
    show (t1.shape, Shape.ol _) ∈ _
    rcases hsh with hsh | hsh <;> rw [hsh] <;> simp [Kg, hh]

/-- A vertex walk `π_u x B` (with `u = z 0`, head `q₁`, or `u = z 1`, head `q₆`) is hit. -/
theorem hit_vertex (C : Set (Fct lg A)) (hsat : ¬ SatisfiesIn L (Ew lg Ed C))
    (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) (side : Fin 2) (h : Fin 4) (l' : Fin 6)
    (hside : (side = 0 ∧ h = 0) ∨ (side = 1 ∧ h = 3)) (hh : outHead l' = h)
    (hk : outKind l' = true) :
    ∃ f ∈ C, owner lg f = .inl (z side) ∨ (owner lg f = .inr z ∧ key lg f ∈ Kv h l') := by
  by_contra hcon
  push Not at hcon
  apply hsat
  refine ⟨lg.α ++ lg.x :: outW lg (outKind l'), by rw [hk]; exact lg.hαβ,
    Or.inr ⟨_, WB.append (vtx_walk lg Ed C (z side) ?_) ?_⟩⟩
  · rintro ⟨⟨t1, z1⟩, a, ⟨t2, z2⟩⟩ hs hu hGE hmem
    cases t2 <;> simp [Tag.shape] at hs
    exact (hcon _ hmem).1 (by simp only at hu; simp [owner, hu])
  · have hGE : GE lg Ed (.vtx (iA' lg), ![z side, z side]) lg.x (.hd h, z) := by
      refine ⟨⟨rfl, ?_, rfl⟩, ?_⟩
      · rcases hside with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
      · rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ConnP, hz]
    refine ⟨_, ⟨hGE, fun hmem => (hcon _ hmem).2 rfl (by simp [key, Tag.shape, Kv])⟩, ?_⟩
    rw [← hh]
    refine outLeg_walk lg Ed C z hz l' ?_
    rintro ⟨⟨t1, z1⟩, a, ⟨t2, z2⟩⟩ hs rfl hGE' hmem
    cases t2 <;> simp [Tag.shape] at hs
    subst hs
    have hsh := to_ol lg Ed hGE'
    refine (hcon _ hmem).2 rfl ?_
    show (t1.shape, Shape.ol _) ∈ _
    rcases hsh with hsh | hsh <;> rw [hsh] <;> simp [Kv, hh]

/-! ## Counting -/

theorem card_ge_of_keys {α β : Type} (s : Finset α) (kf : α → β) {m : ℕ}
    (Ks : Fin m → Finset β) (hdisj : ∀ i j, i ≠ j → Disjoint (Ks i) (Ks j))
    (h : ∀ i, ∃ f ∈ s, kf f ∈ Ks i) : m ≤ s.card := by
  choose g hg hk using h
  have := Finset.card_le_card_of_injOn g (s := (Finset.univ : Finset (Fin m))) (t := s)
    (fun i _ => hg i) (by
      intro i _ j _ hij
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj i j hne) (hk i) (hij ▸ hk j))
  simpa using this

/-- Keys of the first family. -/
def Ks4 : Fin 4 → Finset (Shape × Shape) := ![Kg 0 0 0, Kg 1 1 2, Kg 3 2 4, Kg 2 3 5]

/-- Keys of the second family. -/
def Ks5 : Fin 5 → Finset (Shape × Shape) :=
  ![Kv 0 0, Kg 1 0 1, Kg 3 1 2, Kg 2 2 3, Kv 3 5]

theorem Ks4_disj : ∀ i j, i ≠ j → Disjoint (Ks4 i) (Ks4 j) := by decide

theorem Ks5_disj : ∀ i j, i ≠ j → Disjoint (Ks5 i) (Ks5 j) := by decide

variable [Fintype A]

/-- The facts of `C` owned by `o`. -/
noncomputable def fib (C : Set (Fct lg A)) (o : A ⊕ (Fin 2 → A)) : Finset (Fct lg A) :=
  Finset.univ.filter fun f => f ∈ C ∧ owner lg f = o

theorem gadget_ge4 (C : Set (Fct lg A)) (hsat : ¬ SatisfiesIn L (Ew lg Ed C))
    (z : Fin 2 → A) (hz : Ed (z 0) (z 1)) : 4 ≤ (fib lg C (.inr z)).card := by
  refine card_ge_of_keys _ (key lg) Ks4 Ks4_disj fun i => ?_
  have hget : ∀ l h l', XE (inTail l) h → outHead l' = h → inKind l = outKind l' →
      ∃ f ∈ fib lg C (.inr z), key lg f ∈ Kg l h l' := by
    intro l h l' h1 h2 h3
    obtain ⟨f, hf, ho, hk⟩ := hit_gadget lg Ed C hsat z hz l h l' h1 h2 h3
    exact ⟨f, by simp [fib, hf, ho], hk⟩
  fin_cases i
  · exact hget 0 0 0 (by decide) (by decide) (by decide)
  · exact hget 1 1 2 (by decide) (by decide) (by decide)
  · exact hget 3 2 4 (by decide) (by decide) (by decide)
  · exact hget 2 3 5 (by decide) (by decide) (by decide)

theorem gadget_ge5 (C : Set (Fct lg A)) (hsat : ¬ SatisfiesIn L (Ew lg Ed C))
    (z : Fin 2 → A) (hz : Ed (z 0) (z 1))
    (hu : ∀ f ∈ C, owner lg f ≠ .inl (z 0)) (hv : ∀ f ∈ C, owner lg f ≠ .inl (z 1)) :
    5 ≤ (fib lg C (.inr z)).card := by
  refine card_ge_of_keys _ (key lg) Ks5 Ks5_disj fun i => ?_
  have hget : ∀ l h l', XE (inTail l) h → outHead l' = h → inKind l = outKind l' →
      ∃ f ∈ fib lg C (.inr z), key lg f ∈ Kg l h l' := by
    intro l h l' h1 h2 h3
    obtain ⟨f, hf, ho, hk⟩ := hit_gadget lg Ed C hsat z hz l h l' h1 h2 h3
    exact ⟨f, by simp [fib, hf, ho], hk⟩
  have hgetv : ∀ (side : Fin 2) h l', ((side = 0 ∧ h = 0) ∨ (side = 1 ∧ h = 3)) →
      outHead l' = h → outKind l' = true →
      ∃ f ∈ fib lg C (.inr z), key lg f ∈ Kv h l' := by
    intro side h l' h1 h2 h3
    obtain ⟨f, hf, ho | ⟨ho, hk⟩⟩ := hit_vertex lg Ed C hsat z hz side h l' h1 h2 h3
    · rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd ho (hu f hf)
      · exact absurd ho (hv f hf)
    · exact ⟨f, by simp [fib, hf, ho], hk⟩
  fin_cases i
  · exact hgetv 0 0 0 (by decide) (by decide) (by decide)
  · exact hget 1 0 1 (by decide) (by decide) (by decide)
  · exact hget 3 1 2 (by decide) (by decide) (by decide)
  · exact hget 2 2 3 (by decide) (by decide) (by decide)
  · exact hgetv 1 3 5 (by decide) (by decide) (by decide)

/-- Vertices whose path `π_u` has a fact in `C`. -/
def VF (C : Set (Fct lg A)) (u : A) : Prop := ∃ f ∈ C, owner lg f = .inl u

/-- Gadgets none of whose endpoint paths has a fact in `C`. -/
def Unc (C : Set (Fct lg A)) (z : Fin 2 → A) : Prop :=
  Ed (z 0) (z 1) ∧ ¬ VF lg C (z 0) ∧ ¬ VF lg C (z 1)

theorem gadget_pt (C : Set (Fct lg A)) (hsat : ¬ SatisfiesIn L (Ew lg Ed C))
    (z : Fin 2 → A) :
    4 * (if Ed (z 0) (z 1) then 1 else 0) + (if Unc lg Ed C z then 1 else 0) ≤
      (fib lg C (.inr z)).card := by
  by_cases hz : Ed (z 0) (z 1)
  · rw [if_pos hz]
    by_cases hUz : Unc lg Ed C z
    · rw [if_pos hUz]
      refine gadget_ge5 lg Ed C hsat z hz ?_ ?_
      · intro f hf ho; exact hUz.2.1 ⟨f, hf, ho⟩
      · intro f hf ho; exact hUz.2.2 ⟨f, hf, ho⟩
    · rw [if_neg hUz]
      exact gadget_ge4 lg Ed C hsat z hz
  · rw [if_neg hz, if_neg (fun h => hz h.1)]
    simp

/-- The lower bound: a contingency set of size at most `m + 4·|Ed|` yields a vertex cover
of size at most `m`. -/
theorem lower (C : Set (Fct lg A)) (m : ℕ)
    (hk : C.ncard ≤ m + 4 * (Finset.univ.filter fun z : Fin 2 → A => Ed (z 0) (z 1)).card)
    (hsat : ¬ SatisfiesIn L (Ew lg Ed C)) :
    ∃ Cv : A → Prop, (∀ x y, Ed x y → Cv x ∨ Cv y) ∧ (Finset.univ.filter Cv).card ≤ m := by
  let Cf : Finset (Fct lg A) := Finset.univ.filter fun f => f ∈ C
  have hCf : C.ncard = Cf.card := by
    rw [← Set.ncard_coe_finset]; congr; ext; simp [Cf]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Cf) (t := Finset.univ)
    (f := owner lg) (fun _ _ => Finset.mem_univ _)
  rw [Fintype.sum_sum_type] at hsum
  have hfib : ∀ o, (Cf.filter fun f => owner lg f = o) = fib lg C o := by
    intro o; ext f; simp [Cf, fib]
  simp only [hfib] at hsum
  -- vertex part
  have hV : (Finset.univ.filter (VF lg C)).card ≤ ∑ u : A, (fib lg C (.inl u)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with h
    · obtain ⟨f, hf, ho⟩ := h
      exact Finset.card_pos.mpr ⟨f, by simp [fib, hf, ho]⟩
    · exact Nat.zero_le _
  -- gadget part
  have hG : 4 * (Finset.univ.filter fun z : Fin 2 → A => Ed (z 0) (z 1)).card +
      (Finset.univ.filter (Unc lg Ed C)).card ≤
      ∑ z : Fin 2 → A, (fib lg C (.inr z)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => gadget_pt lg Ed C hsat z
  have htot : (Finset.univ.filter (VF lg C)).card + (Finset.univ.filter (Unc lg Ed C)).card
      ≤ m := by
    have := hCf ▸ hk
    omega
  refine ⟨fun x => VF lg C x ∨ ∃ y, Ed x y ∧ ¬ VF lg C x ∧ ¬ VF lg C y, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : VF lg C x
    · exact Or.inl (Or.inl hx)
    · by_cases hy : VF lg C y
      · exact Or.inr (Or.inl hy)
      · exact Or.inl (Or.inr ⟨y, hxy, hx, hy⟩)
  · have hsub : (Finset.univ.filter fun x => VF lg C x ∨ ∃ y, Ed x y ∧ ¬ VF lg C x ∧
        ¬ VF lg C y) ⊆
        Finset.univ.filter (VF lg C) ∪ (Finset.univ.filter (Unc lg Ed C)).image fun z => z 0 := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with hx | ⟨y, hxy, hx, hy⟩
      · exact Finset.mem_union_left _ (by simpa using hx)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨![x, y], ?_, rfl⟩)
        simp [Unc, hxy, hx, hy]
    refine (Finset.card_le_card (fun x hx => hsub (by simpa using hx))).trans
      ((Finset.card_union_le _ _).trans ?_)
    have := Finset.card_image_le (s := Finset.univ.filter (Unc lg Ed C)) (f := fun z => z 0)
    omega

end Proof
