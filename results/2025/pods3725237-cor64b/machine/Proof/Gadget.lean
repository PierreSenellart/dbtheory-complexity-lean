import Proof.Regex

/-!
# From language containment to minimization

For languages `L₁`, `L₂` avoiding the fresh letters `H`, `D` (and `C` for `L₁`), the Boolean
forest-shaped CRPQ

  `γ = (x —H L₁ D→ y) ∧ (x' —H (L₂ + C) D→ y')`

is equivalent to a (U)CRPQ with at most one atom per disjunct exactly when `L₁ ⊆ L₂`.
-/

namespace CRPQMin

open Problem

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! ### Databases made of disjoint paths -/

/-- The database made of one directed path per word, with the letters in `A` kept. -/
abbrev wordsDB (A : Finset ℕ) (ws : List (List ℕ)) : GraphDB A where
  V := Fin ws.length × Fin ((ws.map List.length).sum + 1)
  finite := inferInstance
  E := fun p a q => p.1 = q.1 ∧ q.2.val = p.2.val + 1 ∧ (ws.get p.1)[p.2.val]? = some a ∧ a ∈ A
  label_mem := fun _ _ _ h => h.2.2.2

theorem pathLabel_wordsDB {A : Finset ℕ} {ws : List (List ℕ)} {p q : (wordsDB A ws).V}
    {w : List ℕ} (h : PathLabel (wordsDB A ws) p w q) :
    p.1 = q.1 ∧ p.2.val + w.length = q.2.val ∧ ((ws.get p.1).drop p.2.val).take w.length = w := by
  induction h with
  | nil u => simp
  | @cons u v t a w he _ ih =>
    obtain ⟨h1, h2, h3, -⟩ := he
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨h1.trans i1, by simp; omega, ?_⟩
    have hlt : u.2.val < (ws.get u.1).length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at h3
      exact absurd h3 (by simp)
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h3
    rw [List.drop_eq_getElem_cons hlt, List.length_cons, List.take_succ_cons, h3, h1, ← h2, i3]

theorem sum_length_le {ws : List (List ℕ)} (k : Fin ws.length) :
    (ws.get k).length ≤ (ws.map List.length).sum := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem ws k))
  exact this

theorem pathLabel_wordsDB_of {A : Finset ℕ} {ws : List (List ℕ)} (k : Fin ws.length)
    (hA : ∀ a ∈ ws.get k, a ∈ A) :
    ∀ (i : ℕ) (v : List ℕ) (hi : i + v.length ≤ (ws.get k).length),
      ((ws.get k).drop i).take v.length = v →
      PathLabel (wordsDB A ws) (k, ⟨i, by have := sum_length_le k; omega⟩) v
        (k, ⟨i + v.length, by have := sum_length_le k; omega⟩)
  | i, [], _, _ => by simpa using PathLabel.nil (G := wordsDB A ws) _
  | i, a :: v, hi, h => by
    simp only [List.length_cons] at hi h
    have hlt : i < (ws.get k).length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.cons.injEq] at h
    have hrec := pathLabel_wordsDB_of k hA (i + 1) v (by omega) h.2
    have : i + 1 + v.length = i + (a :: v).length := by simp; omega
    simp only [this] at hrec
    refine PathLabel.cons (v := (k, ⟨i + 1, by have := sum_length_le k; omega⟩)) ?_ hrec
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [List.getElem?_eq_getElem hlt, h.1]
    · rw [← h.1]; exact hA _ (List.getElem_mem hlt)

theorem pathLabel_wordsDB_full {A : Finset ℕ} {ws : List (List ℕ)} (k : Fin ws.length)
    (hA : ∀ a ∈ ws.get k, a ∈ A) :
    PathLabel (wordsDB A ws) (k, ⟨0, by omega⟩) (ws.get k)
      (k, ⟨(ws.get k).length, by have := sum_length_le k; omega⟩) := by
  have := pathLabel_wordsDB_of k hA 0 (ws.get k) (by omega) (by simp)
  simpa using this

theorem isInfix_of_take_drop {W : List ℕ} {i : ℕ} {w : List ℕ} (h : (W.drop i).take w.length = w) :
    w <:+: W := by
  rw [← h]
  exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

/-! ### Words framed by `H … D` -/

theorem eq_of_append_cons {D : ℕ} :
    ∀ (x y b : List ℕ), D ∉ x → D ∉ y → x ++ D :: b = y ++ [D] → x = y
  | [], [], _, _, _, _ => rfl
  | [], c :: y, b, _, hy, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hy
  | c :: x, [], b, hx, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hx
  | c :: x, c' :: y, b, hx, hy, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, eq_of_append_cons x y b (fun h' => hx (List.mem_cons_of_mem _ h'))
      (fun h' => hy (List.mem_cons_of_mem _ h')) h.2]

theorem framed_infix {H D : ℕ} (hHD : H ≠ D) {x y : List ℕ} (hx : H ∉ x ∧ D ∉ x)
    (hy : H ∉ y ∧ D ∉ y) (h : [H] ++ x ++ [D] <:+: [H] ++ y ++ [D]) : x = y := by
  obtain ⟨a, b, hab⟩ := h
  cases a with
  | nil =>
    simp only [List.nil_append, List.singleton_append, List.cons_append, List.append_assoc,
      List.cons.injEq, true_and] at hab
    exact eq_of_append_cons x y b hx.2 hy.2 hab
  | cons c a =>
    simp only [List.cons_append, List.singleton_append, List.append_assoc, List.cons.injEq] at hab
    have : H ∈ y ++ [D] := by
      have h2 := hab.2
      simp only [List.nil_append] at h2
      rw [← h2]; simp
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with h | h
    · exact absurd h hy.1
    · exact absurd h hHD

/-! ### The queries -/

/-- `H R D`. -/
def wrap (H D : ℕ) (R : RegularExpression ℕ) : RegularExpression ℕ :=
  .comp (.comp (.char H) R) (.char D)

theorem mem_wrap {H D : ℕ} {R : RegularExpression ℕ} {v : List ℕ} :
    v ∈ (wrap H D R).matches' ↔ ∃ x ∈ R.matches', v = [H] ++ x ++ [D] := by
  unfold wrap
  simp only [mem_comp, mem_char]
  constructor
  · rintro ⟨_, ⟨_, rfl, x, hx, rfl⟩, _, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, rfl, x, hx, rfl⟩, _, rfl, rfl⟩

/-- The query of the reduction. -/
def gadgetQuery (H D C : ℕ) (R1 R2 : RegularExpression ℕ) : CRPQ :=
  ⟨[], [⟨0, wrap H D R1, 1⟩, ⟨2, wrap H D (.plus R2 (.char C)), 3⟩]⟩

/-- Its one-atom equivalent when `L₁ ⊆ L₂`. -/
def gadgetSmall (H D : ℕ) (R1 : RegularExpression ℕ) : CRPQ :=
  ⟨[], [⟨0, wrap H D R1, 1⟩]⟩

theorem not_hasUndirectedCycle_of_disjoint (es : List (ℕ × ℕ))
    (hloop : ∀ k : Fin es.length, (es.get k).1 ≠ (es.get k).2)
    (hdisj : ∀ k k' : Fin es.length, k ≠ k' → ∀ x, (x = (es.get k).1 ∨ x = (es.get k).2) →
      ¬ (x = (es.get k').1 ∨ x = (es.get k').2)) :
    ¬ HasUndirectedCycle es := by
  rintro ⟨n, hn, e, he, v, hv, hj⟩
  have hjoin : ∀ j : Fin n, (v j.castSucc = (es.get (e j)).1 ∨ v j.castSucc = (es.get (e j)).2) ∧
      (v j.succ = (es.get (e j)).1 ∨ v j.succ = (es.get (e j)).2) ∧ v j.castSucc ≠ v j.succ := by
    intro j
    have := hj j
    have hl := hloop (e j)
    unfold Joins at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Or.inl h1.symm, Or.inr h2.symm, fun h => hl (by rw [h1, h2, h])⟩
    · exact ⟨Or.inr h2.symm, Or.inl h1.symm, fun h => hl (by rw [h1, h2, h])⟩
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    have := (hjoin 0).2.2
    apply this
    have : (Fin.last 1) = (0 : Fin 1).succ := rfl
    rw [← this, ← hv]; rfl
  · have j0 : Fin n := ⟨0, by omega⟩
    have h01 : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := fun h => by
      have := he h; simp [Fin.ext_iff] at this
    have a := (hjoin ⟨0, by omega⟩).2.1
    have b := (hjoin ⟨1, by omega⟩).1
    have hsame : (⟨0, by omega⟩ : Fin n).succ = (⟨1, by omega⟩ : Fin n).castSucc := rfl
    rw [hsame] at a
    exact hdisj _ _ h01 _ a b

theorem gadgetQuery_forest (H D C : ℕ) (R1 R2 : RegularExpression ℕ) :
    (gadgetQuery H D C R1 R2).ForestShaped := by
  unfold CRPQ.ForestShaped
  apply not_hasUndirectedCycle_of_disjoint
  · intro k
    fin_cases k <;> simp [gadgetQuery, CRPQ.underlyingEdges]
  · intro k k' hkk' x
    fin_cases k <;> fin_cases k' <;> simp_all [gadgetQuery, CRPQ.underlyingEdges] <;> omega

section Gadget

variable {A : Finset ℕ} {H D C : ℕ} {R1 R2 : RegularExpression ℕ}

theorem overAlphabet_gadgetQuery (hH : H ∈ A) (hD : D ∈ A) (hC : C ∈ A)
    (h1 : ∀ a ∈ regLetters R1, a ∈ A) (h2 : ∀ a ∈ regLetters R2, a ∈ A) :
    (gadgetQuery H D C R1 R2).OverAlphabet A := by
  intro α hα a ha
  simp only [gadgetQuery, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl <;>
    simp only [wrap, regLetters, List.mem_append, List.mem_singleton] at ha <;> grind

theorem overAlphabet_gadgetSmall (hH : H ∈ A) (hD : D ∈ A)
    (h1 : ∀ a ∈ regLetters R1, a ∈ A) : (gadgetSmall H D R1).OverAlphabet A := by
  intro α hα a ha
  simp only [gadgetSmall, List.mem_singleton] at hα
  subst hα
  simp only [wrap, regLetters, List.mem_append, List.mem_singleton] at ha
  grind

theorem sat_singleton {γ : CRPQ} {G : GraphDB A} {u : List G.V} :
    UCRPQ.Sat [γ] G u ↔ γ.Sat G u := by simp [UCRPQ.Sat]

/-- **If `L₁ ⊆ L₂`, the query has a one-atom equivalent.** -/
theorem gadget_equiv (hsub : R1.matches' ≤ R2.matches') :
    UCRPQ.Equiv A [gadgetQuery H D C R1 R2] [gadgetSmall H D R1] := by
  constructor
  · intro G u h
    rw [sat_singleton] at h ⊢
    obtain ⟨f, hout, hat⟩ := h
    refine ⟨f, hout, fun α hα => ?_⟩
    simp only [gadgetSmall, List.mem_singleton] at hα
    subst hα
    exact hat _ (by simp [gadgetQuery])
  · intro G u h
    rw [sat_singleton] at h ⊢
    obtain ⟨f, hout, hat⟩ := h
    obtain ⟨s, t, hs, ht, w, hw, hp⟩ := hat ⟨0, wrap H D R1, 1⟩ (by simp [gadgetSmall])
    refine ⟨fun z => if z = 2 then f 0 else if z = 3 then f 1 else f z, ?_, ?_⟩
    · simpa [gadgetQuery, gadgetSmall] using hout
    · intro α hα
      simp only [gadgetQuery, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hα
      rcases hα with rfl | rfl
      · exact ⟨s, t, by simpa using hs, by simpa using ht, w, hw, hp⟩
      · refine ⟨s, t, by simpa using hs, by simpa using ht, w, ?_, hp⟩
        obtain ⟨x, hx, rfl⟩ := mem_wrap.1 hw
        exact mem_wrap.2 ⟨x, mem_plus.2 (Or.inl (hsub hx)), rfl⟩

/-- The empty database. -/
abbrev emptyDB (A : Finset ℕ) : GraphDB A := wordsDB A []

theorem not_sat_gadget_empty : ¬ (gadgetQuery H D C R1 R2).Sat (emptyDB A) [] := by
  rintro ⟨f, -, hat⟩
  obtain ⟨s, -⟩ := hat ⟨0, wrap H D R1, 1⟩ (by simp [gadgetQuery])
  exact Fin.elim0 s.1

/-- **If the query has an equivalent with at most one atom per disjunct, `L₁ ⊆ L₂`.** -/
theorem gadget_sub (hHD : H ≠ D) (hH : H ∈ A) (hD : D ∈ A) (hC : C ∈ A)
    (hA1 : ∀ a ∈ regLetters R1, a ∈ A)
    (hR1 : ∀ w ∈ R1.matches', H ∉ w ∧ D ∉ w ∧ C ∉ w) (hR2 : ∀ w ∈ R2.matches', H ∉ w ∧ D ∉ w)
    (hCH : C ≠ H) (hCD : C ≠ D)
    {Δ : UCRPQ} (hΔ : ∀ δ ∈ Δ, δ.numAtoms ≤ 1 ∧ δ.out = [])
    (heq : UCRPQ.Equiv A [gadgetQuery H D C R1 R2] Δ) : R1.matches' ≤ R2.matches' := by
  intro w hw
  by_contra hw2
  obtain ⟨hwH, hwD, hwC⟩ := hR1 w hw
  have hwA : ∀ a ∈ w, a ∈ A := fun a ha => hA1 a (mem_regLetters_of_mem R1 w hw a ha)
  -- the database of two paths `H w D` and `H C D`
  let ws : List (List ℕ) := [[H] ++ w ++ [D], [H] ++ [C] ++ [D]]
  let G := wordsDB A ws
  have hws0 : ∀ a ∈ ws.get ⟨0, by simp [ws]⟩, a ∈ A := by
    intro a ha
    change a ∈ [H] ++ w ++ [D] at ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (rfl | ha) | rfl
    · exact hH
    · exact hwA a ha
    · exact hD
  have hws1 : ∀ a ∈ ws.get ⟨1, by simp [ws]⟩, a ∈ A := by
    intro a ha
    change a ∈ [H] ++ [C] ++ [D] at ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (rfl | rfl) | rfl <;> assumption
  have hsat : (gadgetQuery H D C R1 R2).Sat G [] := by
    refine ⟨fun z => if z = 0 then some (⟨0, by simp [ws]⟩, ⟨0, by omega⟩)
      else if z = 1 then some (⟨0, by simp [ws]⟩, ⟨(ws.get ⟨0, by simp [ws]⟩).length,
        by have := sum_length_le (ws := ws) ⟨0, by simp [ws]⟩; omega⟩)
      else if z = 2 then some (⟨1, by simp [ws]⟩, ⟨0, by omega⟩)
      else if z = 3 then some (⟨1, by simp [ws]⟩, ⟨(ws.get ⟨1, by simp [ws]⟩).length,
        by have := sum_length_le (ws := ws) ⟨1, by simp [ws]⟩; omega⟩)
      else none, by simp [gadgetQuery], ?_⟩
    intro α hα
    simp only [gadgetQuery, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hα
    rcases hα with rfl | rfl
    · refine ⟨_, _, rfl, rfl, _, ?_, pathLabel_wordsDB_full _ hws0⟩
      exact mem_wrap.2 ⟨w, hw, rfl⟩
    · refine ⟨_, _, rfl, rfl, _, ?_, pathLabel_wordsDB_full _ hws1⟩
      exact mem_wrap.2 ⟨[C], mem_plus.2 (Or.inr (mem_char.2 rfl)), rfl⟩
  obtain ⟨δ, hδ, hδsat⟩ := heq.1 G [] (sat_singleton.2 hsat)
  obtain ⟨hδat, hδout⟩ := hΔ δ hδ
  obtain ⟨f, -, hat⟩ := hδsat
  rcases hδa : δ.atoms with _ | ⟨α, _ | ⟨β, rest⟩⟩
  · -- no atom: the empty database satisfies `δ`
    have : UCRPQ.Sat Δ (emptyDB A) [] :=
      ⟨δ, hδ, fun _ => none, by rw [hδout]; exact List.Forall₂.nil, by simp [hδa]⟩
    exact not_sat_gadget_empty (sat_singleton.1 (heq.2 _ _ this))
  · obtain ⟨s, t, hs, ht, v, hv, hp⟩ := hat α (by simp [hδa])
    obtain ⟨hst1, hst2, hst3⟩ := pathLabel_wordsDB hp
    have hvinf : v <:+: ws.get s.1 := isInfix_of_take_drop hst3
    have hvA : ∀ a ∈ v, a ∈ A := by
      intro a ha
      have ha' := hvinf.subset ha
      have : s.1 = ⟨0, by simp [ws]⟩ ∨ s.1 = ⟨1, by simp [ws]⟩ := by
        have := s.1.2
        simp only [ws, List.length_cons, List.length_nil] at this
        simp only [Fin.ext_iff]; omega
      rcases this with h | h <;> rw [h] at ha'
      · exact hws0 a ha'
      · exact hws1 a ha'
    -- the database of the single path `v`
    let G2 := wordsDB A [v]
    have hv0 : ∀ a ∈ [v].get ⟨0, by simp⟩, a ∈ A := by simpa using hvA
    have hsat2 : δ.Sat G2 [] := by
      refine ⟨fun z => if z = α.src then some (⟨0, by simp⟩, ⟨0, by omega⟩)
        else if z = α.tgt then some (⟨0, by simp⟩, ⟨v.length, by simp⟩) else none,
        by rw [hδout]; exact List.Forall₂.nil, ?_⟩
      intro β hβ
      rw [hδa, List.mem_singleton] at hβ
      subst hβ
      by_cases hsrc : β.tgt = β.src
      · have : s = t := by rw [← Option.some_inj, ← hs, ← ht, hsrc]
        have hv0' : v.length = 0 := by rw [this] at hst2; omega
        have : v = [] := List.eq_nil_of_length_eq_zero hv0'
        subst this
        refine ⟨_, _, if_pos rfl, by simp only [if_pos hsrc], [], hv, PathLabel.nil _⟩
      · refine ⟨_, _, if_pos rfl, by beta_reduce; rw [if_neg hsrc, if_pos rfl], v, hv, ?_⟩
        simpa using pathLabel_wordsDB_full (A := A) (ws := [v]) ⟨0, by simp⟩ hv0
    obtain ⟨g, -, hatg⟩ := sat_singleton.1 (heq.2 G2 [] ⟨δ, hδ, hsat2⟩)
    obtain ⟨s1, t1, -, -, v1, hv1, hp1⟩ := hatg ⟨0, wrap H D R1, 1⟩ (by simp [gadgetQuery])
    obtain ⟨s2, t2, -, -, v2, hv2, hp2⟩ := hatg ⟨2, wrap H D (.plus R2 (.char C)), 3⟩
      (by simp [gadgetQuery])
    have hget : ∀ k : Fin [v].length, [v].get k = v := by
      intro k
      match k with
      | ⟨0, _⟩ => rfl
      | ⟨_ + 1, h⟩ => exact absurd h (by simp)
    have hinf1 : v1 <:+: v := by
      have := isInfix_of_take_drop (pathLabel_wordsDB hp1).2.2
      rwa [hget] at this
    have hinf2 : v2 <:+: v := by
      have := isInfix_of_take_drop (pathLabel_wordsDB hp2).2.2
      rwa [hget] at this
    obtain ⟨y, hy, rfl⟩ := mem_wrap.1 hv1
    obtain ⟨x, hx, rfl⟩ := mem_wrap.1 hv2
    have hs1 : s.1 = ⟨0, by simp [ws]⟩ ∨ s.1 = ⟨1, by simp [ws]⟩ := by
      have := s.1.2
      simp only [ws, List.length_cons, List.length_nil] at this
      simp only [Fin.ext_iff]; omega
    rcases hs1 with h | h
    · rw [h] at hvinf
      have hxw : x = w := by
        refine framed_infix hHD ?_ ⟨hwH, hwD⟩ (hinf2.trans hvinf)
        rcases mem_plus.1 hx with hx | hx
        · exact ⟨(hR2 x hx).1, (hR2 x hx).2⟩
        · rw [mem_char.1 hx]; simp [Ne.symm hCH, Ne.symm hCD]
      subst hxw
      rcases mem_plus.1 hx with hx | hx
      · exact hw2 hx
      · rw [mem_char.1 hx] at hwC; simp at hwC
    · rw [h] at hvinf
      have hyC : y = [C] := by
        refine framed_infix hHD ⟨(hR1 y hy).1, (hR1 y hy).2.1⟩ (by simp [Ne.symm hCH, Ne.symm hCD])
          (hinf1.trans hvinf)
      have := (hR1 y hy).2.2
      rw [hyC] at this; simp at this
  · simp [CRPQ.numAtoms, hδa] at hδat

end Gadget

end CRPQMin
