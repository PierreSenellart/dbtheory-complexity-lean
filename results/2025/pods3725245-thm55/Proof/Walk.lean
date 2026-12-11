import Proof.Words
import Spec

/-!
# Walks in databases that map to the cross template

The *cross* template for stable legs `α, β, γ, δ` with body `x`: two in-legs (labelled `α`
and `γ`) ending at a node `P`, a fact `P →x→ Q`, and two out-legs (labelled `β` and `δ`)
starting at `Q`. A database that maps homomorphically to the cross, and in which no walk
passes through a consecutive triple `(last fact of an in-leg, x, first fact of an out-leg)`
unless the triple is of type `(α, δ)`, contains no `L`-walk.
-/

namespace Proof

open Problem Spec

variable {n : ℕ} {L : Set (List (Fin n))} (lg : Legs L)

/-- Nodes of the cross template: `pre k i` is position `i` on the in-leg `k`
(`true` for `α`, `false` for `γ`), `post k j` is the node after reading `j + 1` letters of
the out-leg `k` (`true` for `β`, `false` for `δ`). -/
inductive TN
  | pre (k : Bool) (i : ℕ)
  | P
  | Q
  | post (k : Bool) (j : ℕ)
  deriving DecidableEq

/-- In-leg words. -/
def inW (k : Bool) : List (Fin n) := if k then lg.α else lg.γ

/-- Out-leg words. -/
def outW (k : Bool) : List (Fin n) := if k then lg.β else lg.δ

/-- The facts of the cross template. -/
def TStep : TN → Fin n → TN → Prop
  | .pre k i, a, .pre k' i' =>
      k' = k ∧ i' = i + 1 ∧ i + 1 < (inW lg k).length ∧ (inW lg k)[i]? = some a
  | .pre k i, a, .P => i + 1 = (inW lg k).length ∧ (inW lg k)[i]? = some a
  | .P, a, .Q => a = lg.x
  | .Q, a, .post k j => j = 0 ∧ (outW lg k)[0]? = some a
  | .post k j, a, .post k' j' => k' = k ∧ j' = j + 1 ∧ (outW lg k)[j + 1]? = some a
  | _, _, _ => False

variable {N : Type} (E : N → Fin n → N → Prop) (ρ : N → TN)

/-- No walk passes through a triple `(last in-leg fact, x, first out-leg fact)` other than
one of type `(α, δ)`. -/
def NoBadTriple : Prop :=
  ∀ m1 a m2 b m3 c m4 k i k', E m1 a m2 → E m2 b m3 → E m3 c m4 →
    ρ m1 = .pre k i → i + 1 = (inW lg k).length → ρ m2 = .P → ρ m3 = .Q →
    ρ m4 = .post k' 0 → k = true ∧ k' = false

variable {lg E ρ}

private theorem drop_cons_of_getElem? {l : List (Fin n)} {i : ℕ} {a : Fin n}
    (h : l[i]? = some a) : l.drop i = a :: l.drop (i + 1) := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact List.drop_eq_getElem_cons hi

private theorem eq_cons_of_getElem?_zero {l : List (Fin n)} {a : Fin n}
    (h : l[0]? = some a) : l = a :: l.drop 1 := by
  simpa using drop_cons_of_getElem? h

theorem walk_post (hom : ∀ u a v, E u a v → TStep lg (ρ u) a (ρ v)) :
    ∀ (w : List (Fin n)) (m : N) (k : Bool) (j : ℕ), ρ m = .post k j → WalkIn E m w →
      w <+: (outW lg k).drop (j + 1)
  | [], _, _, _, _, _ => List.nil_prefix
  | a :: w, m, k, j, hm, ⟨v, hE, hW⟩ => by
    have hs := hom _ _ _ hE
    rw [hm] at hs
    generalize hv : ρ v = t at hs
    cases t with
    | post k' j' =>
      obtain ⟨hk, hj, ha⟩ := hs
      rw [hk, hj] at hv
      have ih := walk_post hom w v k (j + 1) hv hW
      rw [drop_cons_of_getElem? ha]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    | _ => exact hs.elim

theorem walk_Q (hom : ∀ u a v, E u a v → TStep lg (ρ u) a (ρ v)) :
    ∀ (w : List (Fin n)) (m : N), ρ m = .Q → WalkIn E m w → ∃ k, w <+: outW lg k
  | [], _, _, _ => ⟨true, List.nil_prefix⟩
  | a :: w, m, hm, ⟨v, hE, hW⟩ => by
    have hs := hom _ _ _ hE
    rw [hm] at hs
    generalize hv : ρ v = t at hs
    cases t with
    | post k j =>
      obtain ⟨rfl, ha⟩ := hs
      refine ⟨k, ?_⟩
      have ih := walk_post hom w v k 0 hv hW
      rw [eq_cons_of_getElem?_zero ha]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih⟩
    | _ => exact hs.elim

theorem walk_P (hom : ∀ u a v, E u a v → TStep lg (ρ u) a (ρ v)) :
    ∀ (w : List (Fin n)) (m : N), ρ m = .P → WalkIn E m w → ∃ k, w <+: lg.x :: outW lg k
  | [], _, _, _ => ⟨true, List.nil_prefix⟩
  | a :: w, m, hm, ⟨v, hE, hW⟩ => by
    have hs := hom _ _ _ hE
    rw [hm] at hs
    generalize hv : ρ v = t at hs
    cases t with
    | Q =>
      subst hs
      obtain ⟨k, hk⟩ := walk_Q hom w v hv hW
      exact ⟨k, List.cons_prefix_cons.mpr ⟨rfl, hk⟩⟩
    | _ => exact hs.elim

theorem walk_pre (hom : ∀ u a v, E u a v → TStep lg (ρ u) a (ρ v))
    (nbt : NoBadTriple lg E ρ) :
    ∀ (w : List (Fin n)) (m : N) (k : Bool) (i : ℕ), ρ m = .pre k i → WalkIn E m w →
      ∃ k', w <+: (inW lg k).drop i ++ lg.x :: outW lg k' ∧
        ((inW lg k).length - i + 2 ≤ w.length → k = true ∧ k' = false)
  | [], _, _, _, _, _ => ⟨true, List.nil_prefix, by simp⟩
  | a :: w, m, k, i, hm, ⟨v, hE, hW⟩ => by
    have hs := hom _ _ _ hE
    rw [hm] at hs
    generalize hv : ρ v = t at hs
    cases t with
    | pre k'' i'' =>
      obtain ⟨rfl, rfl, hlt, ha⟩ := hs
      obtain ⟨k', hk', hc⟩ := walk_pre hom nbt w v k'' (i + 1) hv hW
      refine ⟨k', ?_, fun h => hc (by simp at h ⊢; omega)⟩
      rw [drop_cons_of_getElem? ha, List.cons_append]
      exact List.cons_prefix_cons.mpr ⟨rfl, hk'⟩
    | P =>
      obtain ⟨hlen, ha⟩ := hs
      have hdrop : (inW lg k).drop i = [a] := by
        rw [drop_cons_of_getElem? ha, List.drop_eq_nil_of_le (by omega)]
      rw [hdrop]
      match w, hW with
      | [], _ => exact ⟨true, by simp, by intro h; simp at h⟩
      | b :: w', ⟨v2, hE2, hW2⟩ =>
        have hs2 := hom _ _ _ hE2
        rw [hv] at hs2
        generalize hv2 : ρ v2 = t2 at hs2
        cases t2 with
        | Q =>
          subst hs2
          match w', hW2 with
          | [], _ => exact ⟨true, by simp, by intro h; simp at h; omega⟩
          | c :: w'', ⟨v3, hE3, hW3⟩ =>
            have hs3 := hom _ _ _ hE3
            rw [hv2] at hs3
            generalize hv3 : ρ v3 = t3 at hs3
            cases t3 with
            | post k' j =>
              obtain ⟨rfl, hc⟩ := hs3
              have ih := walk_post hom w'' v3 k' 0 hv3 hW3
              have hbad := nbt m a v lg.x v2 c v3 k i k' hE hE2 hE3 hm hlen hv hv2 hv3
              refine ⟨k', ?_, fun _ => hbad⟩
              rw [eq_cons_of_getElem?_zero hc]
              simp only [List.singleton_append, List.cons_prefix_cons, true_and]
              exact ih
            | _ => exact hs3.elim
        | _ => exact hs2.elim
    | _ => exact hs.elim

private theorem not_mem_of_infix_lt (hL : Reduced L) {w v : List (Fin n)} (hv : v ∈ L)
    (h : w <:+: v) (hl : w.length < v.length) : w ∉ L :=
  not_mem_of_infix hL hv h hl

/-- Infixes of `β` are not in `L`. -/
private theorem not_mem_infix_β (hL : Reduced L) {w : List (Fin n)}
    (h : w <:+: lg.x :: lg.β) : w ∉ L := by
  have hα := List.length_pos_of_ne_nil lg.hα
  refine not_mem_of_infix_lt hL lg.hαβ (h.trans (List.suffix_append _ _).isInfix) ?_
  have := h.length_le
  simp at this ⊢
  omega

private theorem not_mem_infix_δ {w : List (Fin n)} (h : w <:+: lg.x :: lg.δ) : w ∉ L :=
  fun hw => lg.stable w hw (h.trans (List.suffix_append _ _).isInfix)

private theorem not_mem_out (hL : Reduced L) {w : List (Fin n)} (k : Bool)
    (h : w <:+: lg.x :: outW lg k) : w ∉ L := by
  cases k
  · exact not_mem_infix_δ h
  · exact not_mem_infix_β hL h

/-- The main walk lemma: no walk is labelled by a word of `L`. -/
theorem no_L_walk (hL : Reduced L) (hom : ∀ u a v, E u a v → TStep lg (ρ u) a (ρ v))
    (nbt : NoBadTriple lg E ρ) (m : N) (w : List (Fin n)) (hW : WalkIn E m w) : w ∉ L := by
  generalize hρ : ρ m = t
  cases t with
  | post k j =>
    have h := walk_post hom w m k j hρ hW
    exact not_mem_out hL k (h.isInfix.trans
      ((List.drop_suffix _ _).isInfix.trans (List.suffix_cons _ _).isInfix))
  | Q =>
    obtain ⟨k, h⟩ := walk_Q hom w m hρ hW
    exact not_mem_out hL k (h.isInfix.trans (List.suffix_cons _ _).isInfix)
  | P =>
    obtain ⟨k, h⟩ := walk_P hom w m hρ hW
    exact not_mem_out hL k h.isInfix
  | pre k i =>
    obtain ⟨k', h, hc⟩ := walk_pre hom nbt w m k i hρ hW
    have hsplit : inW lg k ++ lg.x :: outW lg k' =
        (inW lg k).take i ++ ((inW lg k).drop i ++ lg.x :: outW lg k') := by
      rw [← List.append_assoc, List.take_append_drop]
    have hinf : w <:+: inW lg k ++ lg.x :: outW lg k' :=
      h.isInfix.trans (hsplit ▸ (List.suffix_append _ _).isInfix)
    have hα := List.length_pos_of_ne_nil lg.hα
    have hβ := List.length_pos_of_ne_nil lg.hβ
    have hγ := List.length_pos_of_ne_nil lg.hγ
    have hδ := List.length_pos_of_ne_nil lg.hδ
    have hlw := h.length_le
    intro hw
    cases k <;> cases k'
    · -- γ x δ
      have heq := eq_of_infix_mem hL lg.hγδ hw (by simpa [inW, outW] using hinf)
      have := congrArg List.length heq
      simp [inW, outW] at hlw this
      have := (hc (by simp [inW]; omega)).1
      exact absurd this (by decide)
    · -- γ x β
      by_cases hlong : (inW lg false).length - i + 2 ≤ w.length
      · exact absurd (hc hlong).1 (by decide)
      · push Not at hlong
        have hpre : w <+: (inW lg false).drop i ++ [lg.x] := by
          have h' : w <+: ((inW lg false).drop i ++ [lg.x]) ++ outW lg true := by simpa using h
          refine List.prefix_of_prefix_length_le h' (List.prefix_append _ _) ?_
          simp [inW] at hlong ⊢
          omega
        have hinf2 : w <:+: lg.γ ++ lg.x :: lg.δ := by
          refine hpre.isInfix.trans ?_
          have : lg.γ ++ lg.x :: lg.δ = lg.γ.take i ++ (lg.γ.drop i ++ [lg.x]) ++ lg.δ := by
            simp only [List.append_assoc, List.singleton_append]
            rw [← List.append_assoc, List.take_append_drop]
          rw [this]
          exact List.infix_append _ _ _
        refine not_mem_of_infix_lt hL lg.hγδ hinf2 ?_ hw
        have := hpre.length_le
        simp [inW] at this ⊢
        omega
    · -- α x δ
      exact lg.stable w hw (by simpa [inW, outW] using hinf)
    · -- α x β
      have heq := eq_of_infix_mem hL lg.hαβ hw (by simpa [inW, outW] using hinf)
      have := congrArg List.length heq
      simp [inW, outW] at hlw this
      have := (hc (by simp [inW]; omega)).2
      exact absurd this (by decide)

/-- No `L`-walk at all, in the sense of `Spec.SatisfiesIn` (which also covers the empty
word). -/
theorem not_satisfiesIn (hL : Reduced L) (hom : ∀ u a v, E u a v → TStep lg (ρ u) a (ρ v))
    (nbt : NoBadTriple lg E ρ) : ¬ SatisfiesIn L E := by
  rintro ⟨w, hw, hnil | ⟨m, hm⟩⟩
  · subst hnil
    exact lg.stable [] hw List.nil_infix
  · exact no_L_walk hL hom nbt m w hm hw

end Proof
