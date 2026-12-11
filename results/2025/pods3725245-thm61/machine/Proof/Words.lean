import Proof.Gadgets

/-!
# Combinatorics on words: the case analysis of Section 6

Theorem 5.3 (four-legged languages, through Lemma 5.5), Lemma 6.6, and the case analysis of the
proof of Theorem 6.1, producing a gadget for `L` or for its reversal.
-/

namespace Res

open Problem

/-- The language has a gadget. -/
def HasG (Sig : Finset ℕ) (L : Finset (List ℕ)) : Prop := ∃ G : SG, G.Valid Sig L

/-! ### Infixes -/

theorem infix_mid {u A B : List ℕ} {x : ℕ} (h : u <:+: A ++ x :: B) :
    u <:+: A ∨ u <:+: B ∨ ∃ A1 B1, u = A1 ++ x :: B1 ∧ A1 <:+ A ∧ B1 <+: B := by
  obtain ⟨p, q, hpq⟩ := h
  rw [List.append_assoc] at hpq
  rcases List.append_eq_append_iff.1 hpq with ⟨a', hA, hu⟩ | ⟨c', hp, hx⟩
  · rcases List.append_eq_append_iff.1 hu with ⟨a'', ha', hq⟩ | ⟨c', hu', hxB⟩
    · left
      exact ⟨p, a'', by rw [hA, ha']; simp⟩
    · rcases c' with _ | ⟨c0, c''⟩
      · left
        simp only [List.append_nil] at hu'
        exact ⟨p, [], by rw [hA, hu']; simp⟩
      · simp only [List.cons_append, List.cons.injEq] at hxB
        obtain ⟨rfl, hB⟩ := hxB
        right; right
        exact ⟨a', c'', hu', ⟨p, hA.symm⟩, ⟨q, hB.symm⟩⟩
  · rcases c' with _ | ⟨c0, c''⟩
    · simp only [List.nil_append] at hx
      rcases u with _ | ⟨u0, u'⟩
      · left; exact List.nil_infix
      · simp only [List.cons_append, List.cons.injEq] at hx
        obtain ⟨rfl, hB⟩ := hx
        right; right
        exact ⟨[], u', by simp, List.nil_suffix, ⟨q, hB.symm⟩⟩
    · simp only [List.cons_append, List.cons.injEq] at hx
      obtain ⟨-, hB⟩ := hx
      right; left
      exact ⟨c'', q, by rw [hB]; simp⟩

theorem infix_drop_take {w l : List ℕ} (h : w <:+: l) : ∃ s t, (l.drop s).take t = w := by
  obtain ⟨p, q, rfl⟩ := h
  exact ⟨p.length, w.length, by simp⟩

/-- Infixes of a word whose infixes are not in the language. -/
theorem noinf_of_strict {L : Finset (List ℕ)} (red : IsReduced L) {u v : List ℕ} (hv : v ∈ L)
    (h : u <:+: v) (hl : u.length < v.length) : ∀ w, w <:+: u → w ∉ L :=
  fun w hw => not_mem_of_infix_lt red hv (hw.trans h) (by have := hw.length_le; omega)

/-! ### Four-legged languages (Theorem 5.3) -/

/-- Stable legs (Lemma 5.5). -/
theorem stable_legs {L : Finset (List ℕ)} (red : IsReduced L) (x : ℕ) (α β γ δ : List ℕ)
    (hα : α ≠ []) (hβ : β ≠ []) (hγ : γ ≠ []) (hδ : δ ≠ [])
    (h1 : α ++ x :: β ∈ L) (h2 : γ ++ x :: δ ∈ L) (h3 : α ++ x :: δ ∉ L) :
    ∃ α' β' γ' δ' : List ℕ, α' ≠ [] ∧ β' ≠ [] ∧ γ' ≠ [] ∧ δ' ≠ [] ∧
      α' ++ x :: β' ∈ L ∧ γ' ++ x :: δ' ∈ L ∧ (∀ w, w <:+: α' ++ x :: δ' → w ∉ L) ∧
      (∀ c, (c ∈ α' ∨ c ∈ β' ∨ c ∈ γ' ∨ c ∈ δ') → c ∈ α ∨ c ∈ β ∨ c ∈ γ ∨ c ∈ δ) := by
  by_cases hst : ∀ w, w <:+: α ++ x :: δ → w ∉ L
  · exact ⟨α, β, γ, δ, hα, hβ, hγ, hδ, h1, h2, hst, fun c hc => hc⟩
  push_neg at hst
  obtain ⟨η, hη, hηL⟩ := hst
  have hlα : α.length < (α ++ x :: β).length := by simp
  have hlδ : δ.length < (γ ++ x :: δ).length := by
    have := List.length_pos_of_ne_nil hγ; simp; omega
  rcases infix_mid hη with h | h | ⟨α1, δ1, rfl, ⟨α2, hα2⟩, ⟨δ2, hδ2⟩⟩
  · exact absurd hηL (noinf_of_strict red h1 ⟨[], x :: β, by simp⟩ hlα η h)
  · exact absurd hηL (noinf_of_strict red h2 ⟨γ ++ [x], [], by simp⟩ hlδ η h)
  · subst hα2 hδ2
    have hα1 : α1 ≠ [] := by
      rintro rfl
      apply not_mem_of_infix_lt red h2 (a := x :: δ1) ⟨γ, δ2, by simp⟩
        (by have := List.length_pos_of_ne_nil hγ; simp; omega) (by simpa using hηL)
    have hδ1 : δ1 ≠ [] := by
      rintro rfl
      apply not_mem_of_infix_lt red h1 (a := α1 ++ [x]) ⟨α2, β, by simp⟩
        (by have := List.length_pos_of_ne_nil hβ; simp; omega) (by simpa using hηL)
    by_cases hd2 : δ2 = []
    · subst hd2
      have ha2 : α2 ≠ [] := by
        rintro rfl
        simp at h3 hηL
        exact h3 hηL
      refine ⟨α1, δ1, α2 ++ α1, β, hα1, hδ1, by simp [hα1], hβ, hηL, by simpa using h1, ?_,
        fun c hc => ?_⟩
      · intro w hw
        apply not_mem_of_infix_lt red h1 (hw.trans ⟨α2, [], by simp⟩)
        have h5 := hw.length_le
        have h6 := List.length_pos_of_ne_nil ha2
        simp only [List.length_append, List.length_cons] at h5 ⊢; omega
      · simp only [List.mem_append] at hc ⊢; tauto
    · refine ⟨γ, δ1 ++ δ2, α1, δ1, hγ, by simp [hδ1], hα1, hδ1, h2, hηL, ?_, fun c hc => ?_⟩
      · intro w hw
        apply not_mem_of_infix_lt red h2 (hw.trans ⟨[], δ2, by simp⟩)
        have h5 := hw.length_le
        have h6 := List.length_pos_of_ne_nil hd2
        simp only [List.length_append, List.length_cons] at h5 ⊢; omega
      · simp only [List.mem_append] at hc ⊢; tauto

/-- **Theorem 5.3**: four-legged languages have gadgets. -/
theorem fourLegged {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L) (x : ℕ)
    (α β γ δ : List ℕ) (hα : α ≠ []) (hβ : β ≠ []) (hγ : γ ≠ []) (hδ : δ ≠ [])
    (hsig : ∀ c, (c = x ∨ c ∈ α ∨ c ∈ β ∨ c ∈ γ ∨ c ∈ δ) → c ∈ Sig)
    (h1 : α ++ x :: β ∈ L) (h2 : γ ++ x :: δ ∈ L) (h3 : α ++ x :: δ ∉ L) : HasG Sig L := by
  obtain ⟨α', β', γ', δ', hα', hβ', hγ', hδ', h1', h2', h3', hc⟩ :=
    stable_legs red x α β γ δ hα hβ hγ hδ h1 h2 h3
  have hsig' : ∀ c, (c = x ∨ c ∈ α' ∨ c ∈ β' ∨ c ∈ γ' ∨ c ∈ δ') → c ∈ Sig := by
    intro c h
    rcases h with h | h
    · exact hsig c (Or.inl h)
    · exact hsig c (Or.inr (hc c h))
  obtain ⟨a, al, rfl⟩ := List.exists_cons_of_ne_nil hα'
  obtain ⟨c, ga, rfl⟩ := List.exists_cons_of_ne_nil hγ'
  rcases List.eq_nil_or_concat δ' with rfl | ⟨de, d, rfl⟩
  · exact absurd rfl hδ'
  rw [List.concat_eq_append] at *
  by_cases hcase : ∀ w, w <:+: c :: ga ++ x :: β' → w ∉ L
  · -- Case 1
    rcases List.eq_nil_or_concat β' with rfl | ⟨be, b, rfl⟩
    · exact absurd rfl hβ'
    rw [List.concat_eq_append] at *
    refine gadget5 red a b c d x al be ga de ?_ (by simpa using h1') (by simpa using h2')
      (by simpa using h3') (by simpa using hcase)
    intro w hw ch hch
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    apply hsig' ch
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · -- Case 2
    push_neg at hcase
    obtain ⟨w, hw, hwL⟩ := hcase
    obtain ⟨b, be, rfl⟩ := List.exists_cons_of_ne_nil hβ'
    rcases List.eq_nil_or_concat (c :: ga) with h0 | ⟨g2, c2, hg⟩
    · simp at h0
    rw [List.concat_eq_append] at hg
    have h4 : ∃ s t, ((g2 ++ c2 :: x :: b :: be).drop s).take t ∈ L := by
      obtain ⟨s, t, hst⟩ := infix_drop_take hw
      refine ⟨s, t, ?_⟩
      rw [show g2 ++ c2 :: x :: b :: be = c :: ga ++ x :: b :: be by rw [hg]; simp, hst]
      exact hwL
    refine gadget6 red a b c c2 d x al be ga g2 de ?_ (by simpa using h1') (by simpa using h2')
      (by rw [show g2 ++ c2 :: x :: (de ++ [d]) = c :: ga ++ x :: (de ++ [d]) by rw [hg]; simp]
          simpa using h2')
      (by simpa using h3') h4
    intro w hw ch hch
    have hmem : ch ∈ c :: ga ↔ ch ∈ g2 ++ [c2] := by rw [hg]
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at hmem
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    apply hsig' ch
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hch) <;>
      (try simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false]) <;> tauto

/-! ### Lemma 6.6 -/

theorem lemma66 {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L) (a : ℕ)
    (γ δ : List ℕ) (hsig : ∀ c, (c = a ∨ c ∈ γ ∨ c ∈ δ) → c ∈ Sig)
    (h1 : a :: (γ ++ a :: δ) ∈ L) (h3 : ∀ w, w <:+: γ ++ a :: γ → w ∉ L) : HasG Sig L := by
  have hs : ∀ w ∈ [[a], γ, δ], ∀ ch ∈ w, ch ∈ Sig := by
    intro w hw ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hsig ch (Or.inl (by simpa using hch))
    · exact hsig ch (Or.inr (Or.inl hch))
    · exact hsig ch (Or.inr (Or.inr hch))
  rcases eq_or_ne γ [] with rfl | hγ <;> rcases eq_or_ne δ [] with rfl | hδ
  · exact gadget7e red a (fun w hw ch hch => hs w (by simp at hw ⊢; tauto) ch hch)
      (by simpa using h1)
  · exact gadget8e red a δ hδ (fun w hw ch hch => hs w (by simp at hw ⊢; tauto) ch hch)
      (by simpa using h1)
  · exact gadget7 red a γ hγ (fun w hw ch hch => hs w (by simp at hw ⊢; tauto) ch hch) h1 h3
  · exact gadget8 red a γ δ hγ hδ hs h1 h3

/-! ### The non-overlapping and overlapping cases -/

/-- Claims 6.12 and 6.13. -/
theorem nonoverlap {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L) (a : ℕ)
    (γ1 γ2 η : List ℕ) (hγ1 : γ1 ≠ []) (hγ2 : γ2 ≠ [])
    (hα : a :: (γ2 ++ η ++ γ1 ++ [a]) ∈ L) (hu : γ1 ++ a :: γ2 ∈ L)
    (hsig : ∀ c, (c ∈ a :: (γ2 ++ η ++ γ1 ++ [a]) ∨ c ∈ γ1 ++ a :: γ2) → c ∈ Sig) :
    HasG Sig L := by
  rcases List.eq_nil_or_concat γ1 with rfl | ⟨χ', x, rfl⟩
  · exact absurd rfl hγ1
  rw [List.concat_eq_append] at *
  by_cases hχ : χ' = []
  · subst hχ
    obtain ⟨y, χ'', rfl⟩ := List.exists_cons_of_ne_nil hγ2
    by_cases hχ'' : χ'' = []
    · subst hχ''
      refine gadget12 red a y x η ?_ (by simpa using hα) (by simpa using hu)
      intro w hw ch hch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      apply hsig ch
      rcases hw with rfl | rfl | rfl | rfl <;> simp_all
    · refine fourLegged red y [a] (χ'' ++ η ++ [x, a]) [x, a] χ'' (by simp) (by simp) (by simp)
        hχ'' (fun c hc => hsig c (by simp at hc ⊢; tauto)) (by simpa using hα) (by simpa using hu) ?_
      apply not_mem_of_infix_lt red hα ⟨[], η ++ [x, a], by simp⟩
      simp <;> omega
  · refine fourLegged red x χ' (a :: γ2) (a :: (γ2 ++ η ++ χ')) [a] hχ (by simp) (by simp)
      (by simp) (fun c hc => hsig c (by simp at hc ⊢; tauto)) (by simpa using hu)
      (by simpa using hα) ?_
    apply not_mem_of_infix_lt red hα ⟨a :: (γ2 ++ η), [], by simp⟩
    simp <;> omega

/-- Claims 6.9 to 6.11 (the overlapping case). -/
theorem overlap {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L) (a : ℕ)
    (η'' η η' : List ℕ) (hη : η ≠ [])
    (hα : a :: (η'' ++ η ++ η' ++ [a]) ∈ L) (hu : (η ++ η') ++ a :: (η'' ++ η) ∈ L)
    (hm : η'' = [] → η' = [] → ∀ β' a' γ' δ', η ++ a :: η = β' ++ a' :: (γ' ++ a' :: δ') →
      γ'.length = η.length → (η ++ a :: η).length ≤ η.length + 2)
    (hsig : ∀ c, (c ∈ a :: (η'' ++ η ++ η' ++ [a]) ∨ c ∈ (η ++ η') ++ a :: (η'' ++ η)) →
      c ∈ Sig) : HasG Sig L := by
  by_cases hη' : η' = []
  · subst hη'
    by_cases hη'' : η'' = []
    · subst hη''
      obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hη
      have := hm rfl rfl [] h (t ++ [a]) t (by simp) (by simp)
      simp only [List.length_append, List.length_cons] at this
      have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ht
      refine gadget9 red a h ?_ (by simpa using hα) (by simpa using hu)
      intro w hw ch hch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      apply hsig ch
      rcases hw with rfl | rfl <;> simp_all
    · obtain ⟨y, σ'', rfl⟩ := List.exists_cons_of_ne_nil hη''
      refine fourLegged red y [a] (σ'' ++ η ++ [a]) (η ++ [a]) (σ'' ++ η) (by simp) (by simp)
        (by simp) (by simp [hη]) (fun c hc => hsig c (by simp at hc ⊢; tauto))
        (by simpa using hα) (by simpa using hu) ?_
      apply not_mem_of_infix_lt red hα ⟨[], [a], by simp⟩
      simp
  · obtain ⟨x, σ', rfl⟩ := List.exists_cons_of_ne_nil hη'
    refine fourLegged red x η (σ' ++ a :: (η'' ++ η)) (a :: (η'' ++ η)) (σ' ++ [a]) hη (by simp)
      (by simp) (by simp) (fun c hc => hsig c (by simp at hc ⊢; tauto))
      (by simpa using hu) (by simpa using hα) ?_
    apply not_mem_of_infix_lt red hα ⟨a :: η'', [], by simp⟩
    simp <;> omega

/-! ### Maximal-gap words with `β = ε` -/

theorem mainB {Sig : Finset ℕ} {L : Finset (List ℕ)} (red : IsReduced L)
    (hS : ∀ w ∈ L, ∀ c ∈ w, c ∈ Sig) (a : ℕ) (γ δ : List ℕ)
    (hα : a :: (γ ++ a :: δ) ∈ L)
    (hmax : ∀ w ∈ L, ∀ β' a' γ' δ', w = β' ++ a' :: (γ' ++ a' :: δ') →
      γ'.length ≤ γ.length ∧ (γ'.length = γ.length → w.length ≤ γ.length + δ.length + 2)) :
    HasG Sig L := by
  have hSα : ∀ c, c ∈ a :: (γ ++ a :: δ) → c ∈ Sig := hS _ hα
  by_cases h66 : ∀ w, w <:+: γ ++ a :: γ → w ∉ L
  · exact lemma66 red a γ δ (fun c hc => hSα c (by simp; tauto)) hα h66
  push_neg at h66
  obtain ⟨u, hu, huL⟩ := h66
  have hSu : ∀ c, c ∈ u → c ∈ Sig := hS _ huL
  have hlenα : (a :: (γ ++ a :: δ)).length = γ.length + δ.length + 2 := by simp; omega
  rcases infix_mid hu with h | h | ⟨γ1, γ2, rfl, ⟨P1, hP1⟩, ⟨S2, hS2⟩⟩
  · exact absurd huL (noinf_of_strict red hα ⟨[a], a :: δ, by simp⟩ (by simp <;> omega) u h)
  · exact absurd huL (noinf_of_strict red hα ⟨[a], a :: δ, by simp⟩ (by simp <;> omega) u h)
  -- Claim 6.7
  have hγ1 : γ1 ≠ [] := by
    rintro rfl
    apply not_mem_of_infix_lt red hα (a := a :: γ2) ⟨[], S2 ++ a :: δ, by rw [← hS2]; simp⟩
      (by have := congrArg List.length hS2; simp at this ⊢; omega)
    simpa using huL
  have hγ2 : γ2 ≠ [] := by
    rintro rfl
    apply not_mem_of_infix_lt red hα (a := γ1 ++ [a]) ⟨a :: P1, δ, by rw [← hP1]; simp⟩
      (by have := congrArg List.length hP1; simp at this ⊢; omega)
    simpa using huL
  rcases eq_or_ne δ [] with rfl | hδ
  swap
  · -- Claim 6.8
    refine fourLegged red a γ1 γ2 (a :: γ) δ hγ1 hγ2 (by simp) hδ ?_ huL hα ?_
    · intro c hc
      rcases hc with rfl | hc | hc | hc | hc
      · exact hSα _ (by simp)
      · exact hSu c (by simp [hc])
      · exact hSu c (by simp [hc])
      · exact hSα c (by simp at hc ⊢; tauto)
      · exact hSα c (by simp [hc])
    · apply not_mem_of_infix_lt red hα ⟨a :: P1, [], by rw [← hP1]; simp⟩
      have := congrArg List.length hP1
      simp at this ⊢; omega
  -- δ = ε
  have hsigU : ∀ c, (c ∈ a :: (γ ++ [a]) ∨ c ∈ γ1 ++ a :: γ2) → c ∈ Sig := by
    intro c hc
    rcases hc with hc | hc
    · exact hSα c (by simpa using hc)
    · exact hSu c hc
  have hS2' : P1 ++ γ1 = γ2 ++ S2 := by rw [hP1, hS2]
  rcases List.append_eq_append_iff.1 hS2' with ⟨η, hg2, hg1⟩ | ⟨η, hp1, hs2⟩
  · subst hP1
    rcases eq_or_ne η [] with rfl | hη
    · -- non-overlapping, with an empty middle part
      simp only [List.append_nil] at hg2
      simp only [List.nil_append] at hg1
      subst hg1 hg2
      exact nonoverlap red a γ1 γ2 [] hγ1 hγ2 (by simpa using hα) huL
        (fun c hc => hsigU c (by simpa using hc))
    · -- overlapping
      subst hg1 hg2
      refine overlap red a P1 η S2 hη (by simpa using hα) huL ?_
        (fun c hc => hsigU c (by simpa using hc))
      intro h1 h2 β' a' γ' δ' he hl
      subst h1 h2
      have := (hmax _ (by simpa using huL) β' a' γ' δ' he).2 (by simpa using hl)
      simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega
  · -- non-overlapping
    subst hP1
    subst hp1 hs2
    exact nonoverlap red a γ1 γ2 η hγ1 hγ2 (by simpa using hα) huL
      (fun c hc => hsigU c (by simpa using hc))

/-! ### Maximal-gap words -/

theorem exists_maxgap (L : Finset (List ℕ)) (h : ∃ w ∈ L, HasRepeatedLetter w) :
    ∃ β a γ δ, β ++ a :: (γ ++ a :: δ) ∈ L ∧ ∀ w ∈ L, ∀ β' a' γ' δ',
      w = β' ++ a' :: (γ' ++ a' :: δ') → γ'.length ≤ γ.length ∧
        (γ'.length = γ.length → w.length ≤ (β ++ a :: (γ ++ a :: δ)).length) := by
  classical
  set B := L.sup List.length + 1 with hB
  have hlt : ∀ w ∈ L, w.length < B := fun w hw => by
    have := Finset.le_sup (f := List.length) hw; omega
  let T := (L ×ˢ Finset.range B).filter
    (fun p => ∃ β a γ δ, p.1 = β ++ a :: (γ ++ a :: δ) ∧ γ.length = p.2)
  have hmemT : ∀ w ∈ L, ∀ β a γ δ, w = β ++ a :: (γ ++ a :: δ) → (w, γ.length) ∈ T := by
    intro w hw β a γ δ he
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hw, Finset.mem_range.2 ?_⟩,
      β, a, γ, δ, he, rfl⟩
    have := hlt w hw
    have := congrArg List.length he
    simp at this; omega
  obtain ⟨w0, hw0, a0, β0, γ0, δ0, he0⟩ := h
  have hne : T.Nonempty := ⟨_, hmemT w0 hw0 β0 a0 γ0 δ0 (by rw [he0]; simp)⟩
  obtain ⟨p, hp, hpmax⟩ := T.exists_max_image (fun p => p.2 * B + p.1.length) hne
  obtain ⟨hpL, hex⟩ := Finset.mem_filter.1 hp
  obtain ⟨β, a, γ, δ, hpe, hpg⟩ := hex
  have hpL1 : p.1 ∈ L := (Finset.mem_product.1 hpL).1
  refine ⟨β, a, γ, δ, hpe ▸ hpL1, fun w hw β' a' γ' δ' he => ?_⟩
  have hk := hpmax _ (hmemT w hw β' a' γ' δ' he)
  simp only at hk
  have h1 := hlt w hw
  have h2 := hlt p.1 hpL1
  rw [← hpe]
  rw [hpg] at *
  generalize hX : γ'.length = X at *
  generalize hY : p.2 = Y at *
  have key : X ≤ Y := by
    by_contra hc
    have := Nat.mul_le_mul_right B (show Y + 1 ≤ X by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  refine ⟨key, fun hXY => ?_⟩
  subst hXY
  omega

/-! ### Reversal -/

theorem reduced_revL {L : Finset (List ℕ)} (red : IsReduced L) : IsReduced (revL L) := by
  intro α hα β hβ ⟨δ, γ, he, hne⟩
  rw [mem_revL] at hα hβ
  apply red _ hα _ hβ
  refine ⟨γ.reverse, δ.reverse, by rw [he]; simp, ?_⟩
  simpa [List.append_eq_nil_iff, and_comm] using hne

/-! ### The combinatorial core of Theorem 6.1 -/

theorem comb (P : Param) : HasG P.alphabet P.lang ∨ HasG P.alphabet (revL P.lang) := by
  have red := P.reduced
  have hS : ∀ w ∈ P.lang, ∀ c ∈ w, c ∈ P.alphabet := P.lang_sub
  obtain ⟨β, a, γ, δ, hw, hmax⟩ := exists_maxgap P.lang P.repeated
  by_cases hβ : β = []
  · subst hβ
    left
    refine mainB red hS a γ δ (by simpa using hw) (fun w hw' β' a' γ' δ' he => ?_)
    have := hmax w hw' β' a' γ' δ' he
    simp only [List.nil_append, List.length_cons, List.length_append] at this
    exact ⟨this.1, fun h => by have := this.2 h; omega⟩
  by_cases hδ : δ = []
  · subst hδ
    right
    have hS' : ∀ w ∈ revL P.lang, ∀ c ∈ w, c ∈ P.alphabet := by
      intro w hw c hc
      rw [mem_revL] at hw
      exact hS _ hw c (by simpa using hc)
    refine mainB (reduced_revL red) hS' a γ.reverse β.reverse ?_ ?_
    · rw [mem_revL]; simpa using hw
    · intro w hw' β' a' γ' δ' he
      rw [mem_revL] at hw'
      have := hmax w.reverse hw' δ'.reverse a' γ'.reverse β'.reverse (by rw [he]; simp)
      simp only [List.length_reverse, List.length_append, List.length_cons,
        List.length_nil] at this ⊢
      exact ⟨this.1, fun h => by have := this.2 h; omega⟩
  · left
    have hS1 := hS _ hw
    refine fourLegged red a (β ++ a :: γ) δ β (γ ++ a :: δ) (by simp) hδ hβ (by simp)
      (fun c hc => hS1 c (by simp at hc ⊢; tauto)) (by simpa using hw) (by simpa using hw) ?_
    intro hin
    have := (hmax _ hin β a (γ ++ a :: γ) δ (by simp)).1
    simp at this <;> omega

end Res
