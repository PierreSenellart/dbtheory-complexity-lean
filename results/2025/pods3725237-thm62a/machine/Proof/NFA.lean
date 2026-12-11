import Problem

/-!
# A small toolkit of NFAs

* `Proof.PMatch pat w`: the word `w` matches the *gapped pattern* `pat`, a list of segments
  `(S, T)`: `w = a₁ u₁ a₂ u₂ ⋯ aᵣ uᵣ` with `aᵢ ∈ Sᵢ` and `uᵢ ∈ Tᵢ*`.
* `Proof.patsNFA R pats`: an NFA recognizing the union of the patterns in `pats`, all of
  length at most `R`.
* `Proof.allNFA N`: an NFA recognizing all words over `{0, …, N - 1}`.
-/

namespace Proof

open Problem

/-- A word matches a gapped pattern. -/
inductive PMatch {α : Type} : List (List α × List α) → List α → Prop
  | nil : PMatch [] []
  | cons {S T : List α} {rest : List (List α × List α)} {a : α} {u v : List α} :
      a ∈ S → (∀ x ∈ u, x ∈ T) → PMatch rest v → PMatch ((S, T) :: rest) (a :: (u ++ v))

theorem pmatch_nil_iff {α : Type} {w : List α} : PMatch [] w ↔ w = [] := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .nil

theorem pmatch_cons_iff {α : Type} {S T : List α} {rest : List (List α × List α)} {w : List α} :
    PMatch ((S, T) :: rest) w ↔
      ∃ a u v, w = a :: (u ++ v) ∧ a ∈ S ∧ (∀ x ∈ u, x ∈ T) ∧ PMatch rest v := by
  constructor
  · rintro ⟨⟩
    rename_i a u v ha hu hv
    exact ⟨a, u, v, rfl, ha, hu, hv⟩
  · rintro ⟨a, u, v, rfl, ha, hu, hv⟩
    exact .cons ha hu hv

theorem PMatch.ne_nil {α : Type} {pat : List (List α × List α)} {w : List α}
    (h : PMatch pat w) (hp : pat ≠ []) : w ≠ [] := by
  cases h with
  | nil => exact absurd rfl hp
  | cons => simp

/-- Mapping a pattern and a word through an injective function. -/
theorem pmatch_map_iff {α β : Type} (f : α → β) (hf : Function.Injective f)
    (pat : List (List α × List α)) (w : List β) :
    PMatch (pat.map fun s => (s.1.map f, s.2.map f)) w ↔
      ∃ w', w = w'.map f ∧ PMatch pat w' := by
  induction pat generalizing w with
  | nil =>
    simp only [List.map_nil, pmatch_nil_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨w', rfl, h⟩
      simp [h]
  | cons s rest ih =>
    obtain ⟨S, T⟩ := s
    simp only [List.map_cons, pmatch_cons_iff, List.mem_map]
    constructor
    · rintro ⟨a, u, v, rfl, ⟨a', ha', rfl⟩, hu, hv⟩
      obtain ⟨v', rfl, hv'⟩ := (ih v).1 hv
      choose g hg using hu
      refine ⟨a' :: (u.attach.map (fun x => g x.1 x.2) ++ v'), ?_, a',
        u.attach.map (fun x => g x.1 x.2), v', rfl, ha', ?_, hv'⟩
      · simp only [List.map_cons, List.map_append, List.map_map, List.cons.injEq, true_and]
        congr 1
        conv_lhs => rw [← List.attach_map_subtype_val u]
        apply List.map_congr_left
        intro x _
        exact (hg x.1 x.2).2.symm
      · intro x hx
        simp only [List.mem_map, List.mem_attach, true_and] at hx
        obtain ⟨y, rfl⟩ := hx
        exact (hg y.1 y.2).1
    · rintro ⟨w', rfl, hw'⟩
      obtain ⟨a, u, v, rfl, ha, hu, hv⟩ := hw'
      refine ⟨f a, u.map f, v.map f, by simp, ⟨a, ha, rfl⟩, ?_, (ih _).2 ⟨v, rfl, hv⟩⟩
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hu y hy, rfl⟩

/-! ### The NFA of a single pattern, at an offset -/

/-- The transitions of the pattern `pat` with states `o, …, o + pat.length`. -/
def segTrans (o : ℕ) (pat : List (List ℕ × List ℕ)) : List (ℕ × ℕ × ℕ) :=
  pat.zipIdx.flatMap fun s =>
    s.1.1.map (fun a => (o + s.2, a, o + s.2 + 1)) ++ s.1.2.map (fun b => (o + s.2 + 1, b, o + s.2 + 1))

theorem mem_segTrans {o : ℕ} {pat : List (List ℕ × List ℕ)} {t : ℕ × ℕ × ℕ} :
    t ∈ segTrans o pat ↔ ∃ i, ∃ h : i < pat.length,
      (t.1 = o + i ∧ t.2.2 = o + i + 1 ∧ t.2.1 ∈ (pat[i]'h).1) ∨
      (t.1 = o + i + 1 ∧ t.2.2 = o + i + 1 ∧ t.2.1 ∈ (pat[i]'h).2) := by
  obtain ⟨t1, t2, t3⟩ := t
  simp only [segTrans, List.mem_flatMap, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s, i⟩, hs, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hs
    have hi : i < pat.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hs
    have hsi : pat[i] = s := by simpa [List.getElem?_eq_getElem hi] using hs
    refine ⟨i, hi, ?_⟩
    subst hsi
    rcases h with ⟨a, ha, rfl, rfl, rfl⟩ | ⟨b, hb, rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, ha⟩
    · exact Or.inr ⟨rfl, rfl, hb⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨(pat[i], i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    · rcases h with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, hb⟩
      · exact Or.inl ⟨t2, ha, rfl, rfl, rfl⟩
      · exact Or.inr ⟨t2, hb, rfl, rfl, rfl⟩

/-! ### The NFA of a union of patterns -/

/-- The NFA recognizing the union of the patterns `pats`, each of length at most `R`; the `p`-th
pattern uses the states `p * (R + 1) + i`, `i ≤ R`. -/
def patsNFA (R : ℕ) (pats : List (List (List ℕ × List ℕ))) : NFA where
  numStates := pats.length * (R + 1)
  initial := pats.zipIdx.map fun s => s.2 * (R + 1)
  final := pats.zipIdx.map fun s => s.2 * (R + 1) + s.1.length
  trans := pats.zipIdx.flatMap fun s => segTrans (s.2 * (R + 1)) s.1

theorem block_eq {R p p' i i' : ℕ} (hi : i ≤ R) (hi' : i' ≤ R)
    (h : p * (R + 1) + i = p' * (R + 1) + i') : p = p' ∧ i = i' := by
  have h1 : (p * (R + 1) + i) / (R + 1) = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  have h2 : (p' * (R + 1) + i') / (R + 1) = p' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  have hp : p = p' := by rw [← h1, ← h2, h]
  subst hp
  exact ⟨rfl, by omega⟩

theorem mem_patsNFA_trans {R : ℕ} {pats : List (List (List ℕ × List ℕ))} {t : ℕ × ℕ × ℕ} :
    t ∈ (patsNFA R pats).trans ↔ ∃ p, ∃ hp : p < pats.length,
      t ∈ segTrans (p * (R + 1)) (pats[p]'hp) := by
  simp only [patsNFA, List.mem_flatMap]
  constructor
  · rintro ⟨⟨s, p⟩, hs, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hs
    have hp : p < pats.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hs
    have hsp : pats[p] = s := by simpa [List.getElem?_eq_getElem hp] using hs
    exact ⟨p, hp, hsp ▸ h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨(pats[p], p), by rw [List.mem_zipIdx_iff_getElem?]; simp [hp], h⟩

/-- The language accepted from state `i` of a pattern: a word of `Tᵢ₋₁*` (nothing when `i = 0`)
followed by a word matching the rest of the pattern. -/
def FromState (pat : List (List ℕ × List ℕ)) (i : ℕ) (w : List ℕ) : Prop :=
  ∃ u v, w = u ++ v ∧ (i = 0 → u = []) ∧
    (∀ h : 0 < i, ∀ x ∈ u, x ∈ (pat[i - 1]?.getD ([], [])).2) ∧ PMatch (pat.drop i) v

theorem run_patsNFA_iff {R : ℕ} {pats : List (List (List ℕ × List ℕ))}
    (hR : ∀ pat ∈ pats, pat.length ≤ R) {p : ℕ} (hp : p < pats.length) :
    ∀ (w : List ℕ) (i : ℕ), i ≤ (pats[p]'hp).length →
      ((patsNFA R pats).Run (p * (R + 1) + i) w (p * (R + 1) + (pats[p]'hp).length) ↔
        FromState (pats[p]'hp) i w) := by
  set pat := pats[p]'hp with hpat
  have hlen : pat.length ≤ R := hR pat (List.getElem_mem hp)
  -- transitions from a state of block p belong to pattern p
  have htr : ∀ i a s', i ≤ R → ((p * (R + 1) + i, a, s') ∈ (patsNFA R pats).trans ↔
      ∃ j, ∃ h : j < pat.length,
        (i = j ∧ s' = p * (R + 1) + j + 1 ∧ a ∈ (pat[j]'h).1) ∨
        (i = j + 1 ∧ s' = p * (R + 1) + j + 1 ∧ a ∈ (pat[j]'h).2)) := by
    intro i a s' hi
    rw [mem_patsNFA_trans]
    constructor
    · rintro ⟨p', hp', h⟩
      rw [mem_segTrans] at h
      obtain ⟨j, hj, h⟩ := h
      have hj' : (pats[p']'hp').length ≤ R := hR _ (List.getElem_mem hp')
      rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · simp only at h1 h2 h3
        obtain ⟨rfl, hij⟩ := block_eq hi (by omega) h1
        subst hij
        exact ⟨_, hj, Or.inl ⟨rfl, h2, h3⟩⟩
      · simp only at h1 h2 h3
        obtain ⟨rfl, h⟩ := block_eq (i := i) (i' := j + 1) hi (by omega) (by omega)
        exact ⟨j, hj, Or.inr ⟨h, h2, h3⟩⟩
    · rintro ⟨j, hj, h⟩
      refine ⟨p, hp, ?_⟩
      rw [mem_segTrans]
      refine ⟨j, hj, ?_⟩
      rcases h with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
      · exact Or.inl ⟨rfl, rfl, h3⟩
      · exact Or.inr ⟨by simp; omega, rfl, h3⟩
  intro w
  induction w with
  | nil =>
    intro i hi
    simp only [NFA.Run, FromState]
    constructor
    · intro h
      have : i = pat.length := by omega
      subst this
      refine ⟨[], [], rfl, fun _ => rfl, fun _ x hx => by simp at hx, ?_⟩
      rw [List.drop_length]; exact .nil
    · rintro ⟨u, v, huv, -, -, hv⟩
      have hu : u = [] := (List.append_eq_nil_iff.mp huv.symm).1
      have hv' : v = [] := (List.append_eq_nil_iff.mp huv.symm).2
      subst hv'
      cases hdrop : pat.drop i with
      | nil =>
        have : pat.length ≤ i := List.drop_eq_nil_iff.mp hdrop
        omega
      | cons s rest =>
        rw [hdrop] at hv
        obtain ⟨S, T⟩ := s
        rw [pmatch_cons_iff] at hv
        obtain ⟨a, u, v, h, -⟩ := hv
        simp at h
  | cons a w ih =>
    intro i hi
    simp only [NFA.Run]
    constructor
    · rintro ⟨r, hr, hrun⟩
      rw [htr i a r (by omega)] at hr
      obtain ⟨j, hj, h⟩ := hr
      rcases h with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩
      · -- read the letter of segment `i`
        have := (ih (i + 1) (by omega)).1 (by simpa [Nat.add_assoc] using hrun)
        obtain ⟨u, v, rfl, -, hu, hv⟩ := this
        refine ⟨[], a :: (u ++ v), rfl, fun _ => rfl, fun _ x hx => by simp at hx, ?_⟩
        rw [List.drop_eq_getElem_cons hj]
        refine .cons ha ?_ hv
        intro x hx
        have := hu (by omega) x hx
        simpa [List.getElem?_eq_getElem hj] using this
      · -- loop in state `j + 1`
        have := (ih (j + 1) (by omega)).1 (by simpa [Nat.add_assoc] using hrun)
        obtain ⟨u, v, rfl, -, hu, hv⟩ := this
        refine ⟨a :: u, v, rfl, fun h => absurd h (by omega), ?_, hv⟩
        intro _ x hx
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hj, Option.getD_some] at hu ⊢
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hu (by omega) x hx
    · rintro ⟨u, v, huv, hu0, hu, hv⟩
      cases u with
      | nil =>
        simp only [List.nil_append] at huv
        subst huv
        cases hdrop : pat.drop i with
        | nil => rw [hdrop] at hv; cases hv
        | cons s rest =>
          rw [hdrop] at hv
          obtain ⟨S, T⟩ := s
          rw [pmatch_cons_iff] at hv
          obtain ⟨b, u', v', h, hb, hu', hv'⟩ := hv
          simp only [List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hi' : i < pat.length := by
            by_contra hc; push Not at hc; rw [List.drop_eq_nil_of_le hc] at hdrop; cases hdrop
          rw [List.drop_eq_getElem_cons hi'] at hdrop
          simp only [List.cons.injEq] at hdrop
          obtain ⟨hs, hrest⟩ := hdrop
          refine ⟨p * (R + 1) + i + 1, ?_, ?_⟩
          · rw [htr i a _ (by omega)]
            exact ⟨i, hi', Or.inl ⟨rfl, rfl, by rw [hs]; exact hb⟩⟩
          · have := (ih (i + 1) (by omega)).2 ⟨u', v', rfl, fun h => absurd h (by omega), ?_, ?_⟩
            · simpa [Nat.add_assoc] using this
            · intro _ x hx
              simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hi', Option.getD_some, hs]
              exact hu' x hx
            · rw [← List.drop_drop, List.drop_eq_getElem_cons hi']; simpa [hrest] using hv'
      | cons b u =>
        simp only [List.cons_append, List.cons.injEq] at huv
        obtain ⟨rfl, rfl⟩ := huv
        have hi0 : 0 < i := by
          rcases Nat.eq_zero_or_pos i with h | h
          · exact absurd (hu0 h) (by simp)
          · exact h
        have hj : i - 1 < pat.length := by omega
        refine ⟨p * (R + 1) + i, ?_, ?_⟩
        · rw [htr i a _ (by omega)]
          refine ⟨i - 1, hj, Or.inr ⟨by omega, by omega, ?_⟩⟩
          have := hu hi0 a (by simp)
          simpa [List.getElem?_eq_getElem hj] using this
        · exact (ih i hi).2 ⟨u, v, rfl, fun h => absurd h (by omega),
            fun h x hx => hu h x (by simp [hx]), hv⟩

theorem run_patsNFA_block {R : ℕ} {pats : List (List (List ℕ × List ℕ))}
    (hR : ∀ pat ∈ pats, pat.length ≤ R) {p : ℕ} (hp : p < pats.length) :
    ∀ (w : List ℕ) (i q : ℕ), i ≤ R → (patsNFA R pats).Run (p * (R + 1) + i) w q →
      ∃ j, j ≤ R ∧ q = p * (R + 1) + j := by
  intro w
  induction w with
  | nil => intro i q hi h; exact ⟨i, hi, h.symm⟩
  | cons a w ih =>
    intro i q hi h
    obtain ⟨r, hr, hrun⟩ := h
    rw [mem_patsNFA_trans] at hr
    obtain ⟨p', hp', hr⟩ := hr
    rw [mem_segTrans] at hr
    obtain ⟨j, hj, h⟩ := hr
    have hj' : (pats[p']'hp').length ≤ R := hR _ (List.getElem_mem hp')
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · simp only at h1 h2
      obtain ⟨rfl, rfl⟩ := block_eq hi (by omega) h1
      exact ih (i + 1) q (by omega) (by rw [h2] at hrun; simpa [Nat.add_assoc] using hrun)
    · simp only at h1 h2
      obtain ⟨rfl, -⟩ := block_eq (i := i) (i' := j + 1) hi (by omega) (by omega)
      exact ih (j + 1) q (by omega) (by rw [h2] at hrun; simpa [Nat.add_assoc] using hrun)

/-- The language of `patsNFA`: the union of the patterns. -/
theorem accepts_patsNFA_iff {R : ℕ} {pats : List (List (List ℕ × List ℕ))}
    (hR : ∀ pat ∈ pats, pat.length ≤ R) (w : List ℕ) :
    (patsNFA R pats).Accepts w ↔ ∃ pat ∈ pats, PMatch pat w := by
  constructor
  · rintro ⟨s, hs, q, hq, hrun⟩
    simp only [patsNFA, List.mem_map] at hs hq
    obtain ⟨⟨pat, p⟩, hps, rfl⟩ := hs
    obtain ⟨⟨pat', p'⟩, hps', rfl⟩ := hq
    rw [List.mem_zipIdx_iff_getElem?] at hps hps'
    have hp : p < pats.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hps
    have hp' : p' < pats.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hps'
    have e1 : pats[p] = pat := by simpa [List.getElem?_eq_getElem hp] using hps
    have e2 : pats[p'] = pat' := by simpa [List.getElem?_eq_getElem hp'] using hps'
    simp only at hrun ⊢
    obtain ⟨j, hj, hq⟩ := run_patsNFA_block hR hp w 0 _ (Nat.zero_le _) (by simpa using hrun)
    have hl' : pat'.length ≤ R := hR _ (e2 ▸ List.getElem_mem hp')
    obtain ⟨rfl, -⟩ := block_eq hl' hj hq
    subst e1
    have := (run_patsNFA_iff hR hp w 0 (Nat.zero_le _)).1 (by rw [e2]; simpa using hrun)
    obtain ⟨u, v, rfl, hu, -, hv⟩ := this
    rw [hu rfl]
    exact ⟨_, List.getElem_mem hp, by simpa using hv⟩
  · rintro ⟨pat, hpat, hw⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hpat
    refine ⟨p * (R + 1), ?_, p * (R + 1) + (pats[p]).length, ?_, ?_⟩
    · simp only [patsNFA, List.mem_map]
      exact ⟨(pats[p], p), by rw [List.mem_zipIdx_iff_getElem?]; simp [hp], rfl⟩
    · simp only [patsNFA, List.mem_map]
      exact ⟨(pats[p], p), by rw [List.mem_zipIdx_iff_getElem?]; simp [hp], rfl⟩
    · have := (run_patsNFA_iff hR hp w 0 (Nat.zero_le _)).2
        ⟨[], w, rfl, fun _ => rfl, fun h => absurd h (by omega), by simpa using hw⟩
      simpa using this

theorem wellFormed_patsNFA {N R : ℕ} {pats : List (List (List ℕ × List ℕ))}
    (hR : ∀ pat ∈ pats, pat.length ≤ R)
    (hN : ∀ pat ∈ pats, ∀ s ∈ pat, (∀ a ∈ s.1, a < N) ∧ ∀ a ∈ s.2, a < N) :
    (patsNFA R pats).WellFormed N := by
  have hblock : ∀ p i, p < pats.length → i ≤ R → p * (R + 1) + i < pats.length * (R + 1) := by
    intro p i hp hi
    have : (p + 1) * (R + 1) ≤ pats.length * (R + 1) := Nat.mul_le_mul_right _ hp
    rw [Nat.succ_mul] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [patsNFA, List.mem_map] at hs
    obtain ⟨⟨pat, p⟩, hps, rfl⟩ := hs
    rw [List.mem_zipIdx_iff_getElem?] at hps
    have hp : p < pats.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hps
    have := hblock p 0 hp (Nat.zero_le _)
    rw [Nat.add_zero] at this
    exact this
  · intro s hs
    simp only [patsNFA, List.mem_map] at hs
    obtain ⟨⟨pat, p⟩, hps, rfl⟩ := hs
    rw [List.mem_zipIdx_iff_getElem?] at hps
    have hp : p < pats.length := by
      by_contra hc; push Not at hc; simp [List.getElem?_eq_none hc] at hps
    have e1 : pats[p] = pat := by simpa [List.getElem?_eq_getElem hp] using hps
    exact hblock p _ hp (e1 ▸ hR _ (List.getElem_mem hp))
  · intro t ht
    rw [mem_patsNFA_trans] at ht
    obtain ⟨p, hp, ht⟩ := ht
    rw [mem_segTrans] at ht
    obtain ⟨i, hi, h⟩ := ht
    have hl : (pats[p]).length ≤ R := hR _ (List.getElem_mem hp)
    have hs := hN _ (List.getElem_mem hp) _ (List.getElem_mem hi)
    show t.1 < pats.length * (R + 1) ∧ t.2.1 < N ∧ t.2.2 < pats.length * (R + 1)
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2]
      exact ⟨hblock p i hp (by omega), hs.1 _ h3, by
        have := hblock p (i + 1) hp (by omega); omega⟩
    · rw [h1, h2]
      exact ⟨by have := hblock p (i + 1) hp (by omega); omega, hs.2 _ h3, by
        have := hblock p (i + 1) hp (by omega); omega⟩

/-! ### The NFA of all words -/

/-- The NFA recognizing all words over `{0, …, N - 1}`. -/
def allNFA (N : ℕ) : NFA where
  numStates := 1
  initial := [0]
  final := [0]
  trans := (List.range N).map fun a => (0, a, 0)

theorem mem_allNFA_trans {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ (allNFA N).trans ↔ t.1 = 0 ∧ t.2.1 < N ∧ t.2.2 = 0 := by
  obtain ⟨a, b, c⟩ := t
  simp only [allNFA, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl, rfl⟩; exact ⟨rfl, hx, rfl⟩
  · rintro ⟨rfl, hb, rfl⟩; exact ⟨b, hb, rfl, rfl, rfl⟩

theorem run_allNFA_zero (N : ℕ) (w : List ℕ) (q : ℕ) :
    (allNFA N).Run 0 w q ↔ q = 0 ∧ ∀ a ∈ w, a < N := by
  induction w with
  | nil => simp [NFA.Run, eq_comm]
  | cons a w ih =>
    simp only [NFA.Run]
    constructor
    · rintro ⟨r, hr, h⟩
      rw [mem_allNFA_trans] at hr
      obtain ⟨-, ha, rfl⟩ := hr
      obtain ⟨hq, h'⟩ := ih.1 h
      refine ⟨hq, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact h' b hb
    · rintro ⟨rfl, h⟩
      exact ⟨0, mem_allNFA_trans.2 ⟨rfl, h a (by simp), rfl⟩,
        ih.2 ⟨rfl, fun b hb => h b (by simp [hb])⟩⟩

theorem accepts_allNFA_iff (N : ℕ) (w : List ℕ) : (allNFA N).Accepts w ↔ ∀ a ∈ w, a < N := by
  unfold NFA.Accepts
  simp only [show (allNFA N).initial = [0] from rfl, show (allNFA N).final = [0] from rfl,
    List.mem_singleton, exists_eq_left, run_allNFA_zero, true_and]

theorem wellFormed_allNFA (N : ℕ) : (allNFA N).WellFormed N := by
  refine ⟨by simp [allNFA], by simp [allNFA], ?_⟩
  intro t ht
  rw [mem_allNFA_trans] at ht
  obtain ⟨h1, h2, h3⟩ := ht
  exact ⟨by rw [h1]; simp [allNFA], h2, by rw [h3]; simp [allNFA]⟩

end Proof

namespace Proof

theorem pmatch_append_iff {α : Type} {p1 p2 : List (List α × List α)} {w : List α} :
    PMatch (p1 ++ p2) w ↔ ∃ w1 w2, w = w1 ++ w2 ∧ PMatch p1 w1 ∧ PMatch p2 w2 := by
  induction p1 generalizing w with
  | nil =>
    simp only [List.nil_append, pmatch_nil_iff]
    constructor
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
    · rintro ⟨w1, w2, rfl, rfl, h⟩; exact h
  | cons s p1 ih =>
    obtain ⟨S, T⟩ := s
    simp only [List.cons_append, pmatch_cons_iff]
    constructor
    · rintro ⟨a, u, v, rfl, ha, hu, hv⟩
      obtain ⟨w1, w2, rfl, h1, h2⟩ := ih.1 hv
      exact ⟨a :: (u ++ w1), w2, by simp, ⟨a, u, w1, rfl, ha, hu, h1⟩, h2⟩
    · rintro ⟨w1, w2, rfl, ⟨a, u, v, rfl, ha, hu, hv⟩, h2⟩
      exact ⟨a, u, v ++ w2, by simp, ha, hu, ih.2 ⟨v, w2, rfl, hv, h2⟩⟩

theorem pmatch_singletons_iff {α : Type} {l : List α} {w : List α} :
    PMatch (l.map fun x => ([x], [])) w ↔ w = l := by
  induction l generalizing w with
  | nil => simp [pmatch_nil_iff]
  | cons x l ih =>
    simp only [List.map_cons, pmatch_cons_iff, List.mem_singleton, List.not_mem_nil, imp_false]
    constructor
    · rintro ⟨a, u, v, rfl, rfl, hu, hv⟩
      have : u = [] := List.eq_nil_iff_forall_not_mem.2 hu
      subst this
      rw [ih.1 hv]; rfl
    · rintro rfl
      exact ⟨x, [], l, rfl, rfl, fun _ h => by simp at h, ih.2 rfl⟩

end Proof
