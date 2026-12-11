import Problem

/-!
# Language-theoretic part

* strict infixes, infix-freeness of `reduce L`;
* letter-Cartesian languages are local (one direction of Proposition 3.7);
* Claim 5.10, Lemma 5.9 and Lemma 5.5 of the full version;
* the resulting "gadget data" used by the reduction.
-/

namespace Proof

open Problem

section General

variable {σ : Type}

theorem isStrictInfix_iff {τ β : List σ} :
    IsStrictInfix τ β ↔ τ <:+: β ∧ τ.length < β.length := by
  constructor
  · rintro ⟨δ, γ, rfl, hne⟩
    refine ⟨⟨δ, γ, rfl⟩, ?_⟩
    have : δ.length + γ.length ≠ 0 := by
      intro h
      apply hne
      rw [List.append_eq_nil_iff]
      exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    simp only [List.length_append]
    omega
  · rintro ⟨⟨s, t, rfl⟩, hlen⟩
    refine ⟨s, t, rfl, ?_⟩
    intro h
    rw [List.append_eq_nil_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hlen

theorem mem_reduce {L : Set (List σ)} {α : List σ} :
    α ∈ reduce L ↔ α ∈ L ∧ ∀ τ ∈ L, τ <:+: α → τ.length < α.length → False := by
  unfold reduce
  simp only [Set.mem_ofPred_eq, isStrictInfix_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun τ hτ hi hl => h2 ⟨τ, hτ, hi, hl⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨τ, hτ, hi, hl⟩ => h2 τ hτ hi hl⟩

theorem reduce_subset {L : Set (List σ)} : reduce L ⊆ L := fun _ h => h.1

/-- An infix of a word of `reduce L` that is in `L` is the whole word. -/
theorem reduce_infix_free {L : Set (List σ)} {τ w : List σ} (hw : w ∈ reduce L) (hτ : τ ∈ L)
    (hi : τ <:+: w) (hl : τ.length < w.length) : False :=
  (mem_reduce.mp hw).2 τ hτ hi hl

/-- Every word of `L` has an infix in `reduce L`. -/
theorem exists_reduce_infix {L : Set (List σ)} :
    ∀ (k : ℕ) (τ : List σ), τ.length = k → τ ∈ L → ∃ τ', τ' <:+: τ ∧ τ' ∈ reduce L := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hk hτ
    by_cases h : τ ∈ reduce L
    · exact ⟨τ, List.infix_refl τ, h⟩
    · have : ∃ τ' ∈ L, τ' <:+: τ ∧ τ'.length < τ.length := by
        by_contra hc
        exact h (mem_reduce.mpr ⟨hτ, fun τ' h1 h2 h3 => hc ⟨τ', h1, h2, h3⟩⟩)
      obtain ⟨τ', hτ', hi, hl⟩ := this
      obtain ⟨τ'', hi', hr⟩ := ih τ'.length (hk ▸ hl) τ' rfl hτ'
      exact ⟨τ'', hi'.trans hi, hr⟩

theorem suffix_concat_cases {τ θ : List σ} {x : σ} (h : τ <:+ θ ++ [x]) :
    τ = [] ∨ ∃ τ', τ = τ' ++ [x] ∧ τ' <:+ θ := by
  rcases List.eq_nil_or_concat τ with h0 | ⟨τ', b, rfl⟩
  · exact Or.inl h0
  · right
    obtain ⟨s, hs⟩ := h
    rw [List.concat_eq_append, ← List.append_assoc] at hs
    obtain ⟨h1, h2⟩ := List.append_inj' hs rfl
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact ⟨τ', by simp, ⟨s, h1⟩⟩

theorem prefix_singleton_cases {τ : List σ} {x : σ} (h : τ <+: [x]) : τ = [] ∨ τ = [x] := by
  rw [List.prefix_cons_iff] at h
  rcases h with h | ⟨t, rfl, ht⟩
  · exact Or.inl h
  · right
    rw [List.prefix_nil] at ht
    rw [ht]

/-- Decomposition of an infix of a concatenation. -/
theorem infix_append_cases {τ a b : List σ} (h : τ <:+: a ++ b) :
    τ <:+: a ∨ τ <:+: b ∨ ∃ τ1 τ2, τ = τ1 ++ τ2 ∧ τ1 <:+ a ∧ τ2 <+: b := by
  obtain ⟨s, t, hst⟩ := h
  rw [List.append_assoc, List.append_eq_append_iff] at hst
  rcases hst with ⟨as, rfl, h2⟩ | ⟨bs, rfl, h2⟩
  · rw [List.append_eq_append_iff] at h2
    rcases h2 with ⟨as', rfl, rfl⟩ | ⟨bs', rfl, rfl⟩
    · left
      exact ⟨s, as', by simp⟩
    · right; right
      exact ⟨as, bs', rfl, ⟨s, rfl⟩, ⟨t, rfl⟩⟩
  · right; left
    exact ⟨bs, t, by simp [h2]⟩

/-- Decomposition of an infix of `θ ++ [x] ++ η`. -/
theorem infix_mid_cases {τ θ η : List σ} {x : σ} (h : τ <:+: θ ++ [x] ++ η) :
    τ <:+: θ ∨ τ <:+: η ∨ ∃ τ1 τ2, τ = τ1 ++ [x] ++ τ2 ∧ τ1 <:+ θ ∧ τ2 <+: η := by
  rcases infix_append_cases h with h1 | h1 | ⟨τ1, τ2, rfl, h1, h2⟩
  · rcases infix_append_cases h1 with h3 | h3 | ⟨τ3, τ4, rfl, h3, h4⟩
    · exact Or.inl h3
    · -- `τ <:+: [x]`
      obtain ⟨s, t, hst⟩ := h3
      have hl := congrArg List.length hst
      simp only [List.length_append, List.length_singleton] at hl
      rcases τ with _ | ⟨a, _ | ⟨b, τ⟩⟩
      · exact Or.inl List.nil_infix
      · have hs : s = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
        have ht : t = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
        subst hs ht
        simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at hst
        subst hst
        right; right
        exact ⟨[], [], by simp, List.nil_suffix, List.nil_prefix⟩
      · simp at hl; omega
    · rcases prefix_singleton_cases h4 with rfl | rfl
      · left; simpa using h3.isInfix
      · right; right
        exact ⟨τ3, [], by simp, h3, List.nil_prefix⟩
  · exact Or.inr (Or.inl h1)
  · rcases suffix_concat_cases h1 with rfl | ⟨τ', rfl, h3⟩
    · right; left; simpa using h2.isInfix
    · right; right
      exact ⟨τ', τ2, rfl, h3, h2⟩

theorem infix_left_of_mid {τ θ η : List σ} {x : σ} (h : τ <:+: θ) : τ <:+: θ ++ [x] ++ η :=
  h.trans ⟨[], [x] ++ η, by simp⟩

theorem infix_right_of_mid {τ θ η : List σ} {x : σ} (h : τ <:+: η) : τ <:+: θ ++ [x] ++ η :=
  h.trans ⟨θ ++ [x], [], by simp⟩

theorem infix_mid_of {τ1 τ2 θ η : List σ} {x : σ} (h1 : τ1 <:+ θ) (h2 : τ2 <+: η) :
    τ1 ++ [x] ++ τ2 <:+: θ ++ [x] ++ η := by
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨t, rfl⟩ := h2
  exact ⟨s, t, by simp⟩

/-- A suffix of `θ` is a strict infix of `θ ++ [x] ++ η`. -/
theorem strict_of_suffix {s θ η : List σ} {x : σ} (h : s <:+ θ) :
    s <:+: θ ++ [x] ++ η ∧ s.length < (θ ++ [x] ++ η).length :=
  ⟨infix_left_of_mid h.isInfix, by have := h.length_le; simp; omega⟩

theorem strict_of_prefix {r θ η : List σ} {x : σ} (h : r <+: η) :
    r <:+: θ ++ [x] ++ η ∧ r.length < (θ ++ [x] ++ η).length :=
  ⟨infix_right_of_mid h.isInfix, by have := h.length_le; simp; omega⟩

theorem strict_of_infix_left {s θ η : List σ} {x : σ} (h : s <:+: θ) :
    s <:+: θ ++ [x] ++ η ∧ s.length < (θ ++ [x] ++ η).length :=
  ⟨infix_left_of_mid h, by have := h.length_le; simp; omega⟩

theorem strict_of_infix_right {r θ η : List σ} {x : σ} (h : r <:+: η) :
    r <:+: θ ++ [x] ++ η ∧ r.length < (θ ++ [x] ++ η).length :=
  ⟨infix_right_of_mid h, by have := h.length_le; simp; omega⟩

end General

/-! ## Neutral letters -/

section Neutral

variable {σ : Type} [DecidableEq σ] {L : Set (List σ)} {e : σ}

/-- Erasing the letter `e`. -/
def er (e : σ) (w : List σ) : List σ := w.filter (fun a => a ≠ e)

@[simp] theorem er_append (w w' : List σ) : er e (w ++ w') = er e w ++ er e w' := by
  simp [er, List.filter_append]

@[simp] theorem er_cons_self (w : List σ) : er e (e :: w) = er e w := by
  simp [er]

@[simp] theorem er_nil : er e ([] : List σ) = [] := rfl

theorem er_cons_of_ne {a : σ} (h : a ≠ e) (w : List σ) : er e (a :: w) = a :: er e w := by
  simp [er, h]

theorem er_eq_nil_of_all {w : List σ} (h : ∀ a ∈ w, a = e) : er e w = [] := by
  unfold er
  rw [List.filter_eq_nil_iff]
  intro a ha
  simp [h a ha]

theorem mem_iff_er_aux (he : IsNeutral L e) :
    ∀ (w p : List σ), p ++ w ∈ L ↔ p ++ er e w ∈ L := by
  intro w
  induction w with
  | nil => intro p; simp
  | cons a w ih =>
    intro p
    by_cases ha : a = e
    · subst ha
      rw [er_cons_self, ← ih p]
      have := he p w
      simp only [List.append_assoc, List.singleton_append] at this
      exact this.symm
    · rw [er_cons_of_ne ha]
      have h1 := ih (p ++ [a])
      simp only [List.append_assoc, List.singleton_append] at h1
      exact h1

theorem mem_iff_er (he : IsNeutral L e) (w : List σ) : w ∈ L ↔ er e w ∈ L := by
  simpa using mem_iff_er_aux he w []

theorem mem_congr_er (he : IsNeutral L e) {w w' : List σ} (h : er e w = er e w') :
    w ∈ L ↔ w' ∈ L := by
  rw [mem_iff_er he w, mem_iff_er he w', h]

omit [DecidableEq σ] in
theorem neutral_mid (he : IsNeutral L e) (θ η : List σ) :
    θ ++ [e] ++ η ∈ L ↔ θ ++ η ∈ L := (he θ η).symm

omit [DecidableEq σ] in
/-- **Claim 5.10.** -/
theorem claim510 (he : IsNeutral L e) {θ η : List σ} (hθ : θ ≠ []) (hη : η ≠ [])
    (h : θ ++ η ∈ reduce L) : θ ++ [e] ++ η ∈ reduce L := by
  refine mem_reduce.mpr ⟨(he θ η).mp h.1, fun τ hτ hi hl => ?_⟩
  have hθl : 0 < θ.length := List.length_pos_iff.mpr hθ
  have hηl : 0 < η.length := List.length_pos_iff.mpr hη
  rcases infix_mid_cases hi with h1 | h1 | ⟨τ1, τ2, rfl, h1, h2⟩
  · exact reduce_infix_free h hτ (h1.trans (List.infix_append [] θ η))
      (by have := h1.length_le; simp; omega)
  · exact reduce_infix_free h hτ (h1.trans ⟨θ, [], by simp⟩)
      (by have := h1.length_le; simp; omega)
  · have hτ' : τ1 ++ τ2 ∈ L := (neutral_mid he τ1 τ2).mp hτ
    obtain ⟨s, rfl⟩ := h1
    obtain ⟨t, rfl⟩ := h2
    exact reduce_infix_free h hτ' ⟨s, t, by simp⟩ (by simp at hl ⊢; omega)

omit [DecidableEq σ] in
/-- Inserting a neutral letter preserves having a strict infix in `L`. -/
theorem strict_infix_insert (he : IsNeutral L e) {τ a b : List σ} (hτ : τ ∈ L)
    (hi : τ <:+: a ++ b) (hl : τ.length < (a ++ b).length) :
    ∃ τ' ∈ L, τ' <:+: a ++ [e] ++ b ∧ τ'.length < (a ++ [e] ++ b).length := by
  rcases infix_append_cases hi with h1 | h1 | ⟨τ1, τ2, rfl, h1, h2⟩
  · exact ⟨τ, hτ, infix_left_of_mid h1, by have := h1.length_le; simp; omega⟩
  · exact ⟨τ, hτ, infix_right_of_mid h1, by have := h1.length_le; simp; omega⟩
  · refine ⟨τ1 ++ [e] ++ τ2, (neutral_mid he τ1 τ2).mpr hτ, infix_mid_of h1 h2, ?_⟩
    simp at hl ⊢; omega

end Neutral

/-! ## Letter-Cartesian languages are local -/

section Local

variable {n : ℕ}

/-- `L` is letter-Cartesian. -/
def LetterCartesian (L : Set (List (Fin n))) : Prop :=
  ∀ (x : Fin n) (α β γ δ : List (Fin n)), α ++ [x] ++ β ∈ L → γ ++ [x] ++ δ ∈ L →
    α ++ [x] ++ δ ∈ L

/-- The last letter read in a state (`0` is the initial state). -/
def lastOf (s : Fin (n + 1)) : Option (Fin n) := Fin.cases none some s

/-- The state reached after a word. -/
def stOf (p : List (Fin n)) : Fin (n + 1) :=
  match p.getLast? with
  | none => 0
  | some b => b.succ

@[simp] theorem lastOf_zero : lastOf (0 : Fin (n + 1)) = none := rfl
@[simp] theorem lastOf_succ (b : Fin n) : lastOf b.succ = some b := rfl

theorem lastOf_eq_none {s : Fin (n + 1)} (h : lastOf s = none) : s = 0 := by
  revert h
  refine Fin.cases ?_ ?_ s
  · intro; rfl
  · intro b h; simp at h

theorem lastOf_eq_some {s : Fin (n + 1)} {b : Fin n} (h : lastOf s = some b) : s = b.succ := by
  revert h
  refine Fin.cases ?_ ?_ s
  · intro h; simp at h
  · intro b' h; simp at h; rw [h]

/-- Whether reading `a` in state `s` can still lead to a word of `L`. -/
def viable (L : Set (List (Fin n))) (s : Fin (n + 1)) (a : Fin n) : Prop :=
  match lastOf s with
  | none => ∃ β, a :: β ∈ L
  | some b => ∃ α β, α ++ b :: a :: β ∈ L

/-- Whether a state is final. -/
def isFinal (L : Set (List (Fin n))) (s : Fin (n + 1)) : Prop :=
  match lastOf s with
  | none => [] ∈ L
  | some b => ∃ α, α ++ [b] ∈ L

open Classical in
noncomputable def lcDelta (L : Set (List (Fin n))) (s : Fin (n + 1)) (a : Fin n) :
    Option (Fin (n + 1)) :=
  if viable L s a then some a.succ else none

open Classical in
noncomputable def lcFinal (L : Set (List (Fin n))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun s => isFinal L s)

theorem lc_sound (L : Set (List (Fin n))) (hL : LetterCartesian L) :
    ∀ (w : List (Fin n)) (s : Fin (n + 1)) (p : List (Fin n)),
      lastOf s = p.getLast? →
      (∀ b, lastOf s = some b → ∀ β, (∃ α, α ++ b :: β ∈ L) → p ++ β ∈ L) →
      (∃ f ∈ lcFinal L, dfaRun (lcDelta L) s w = some f) → p ++ w ∈ L := by
  intro w
  induction w with
  | nil =>
    intro s p hlast hctx ⟨f, hf, hrun⟩
    have hsf : s = f := by simpa [dfaRun] using hrun
    rw [← hsf] at hf
    have hf' : isFinal L s := by simpa [lcFinal] using hf
    clear hf
    unfold isFinal at hf'
    rcases h : lastOf s with _ | b
    · rw [h] at hf' hlast
      have : p = [] := by
        rcases p with _ | ⟨a, p⟩
        · rfl
        · exact absurd hlast.symm (by simp [List.getLast?_cons])
      subst this
      simpa using hf'
    · rw [h] at hf'
      simpa using hctx b h [] hf'
  | cons a w ih =>
    intro s p hlast hctx ⟨f, hf, hrun⟩
    simp only [dfaRun] at hrun
    unfold lcDelta at hrun
    split_ifs at hrun with hv
    · simp only [Option.bind_some] at hrun
      have := ih a.succ (p ++ [a]) (by simp) ?_ ⟨f, hf, hrun⟩
      · simpa using this
      · intro b hb β ⟨α, hα⟩
        have hba : b = a := by simpa using hb.symm
        subst hba
        unfold viable at hv
        rcases h : lastOf s with _ | b0
        · rw [h] at hv hlast
          obtain ⟨β0, hβ0⟩ := hv
          have hp : p = [] := by
            rcases p with _ | ⟨a, p⟩
            · rfl
            · exact absurd hlast.symm (by simp [List.getLast?_cons])
          subst hp
          have := hL b [] β0 α β (by simpa using hβ0) (by simpa using hα)
          simpa using this
        · rw [h] at hv
          obtain ⟨α0, β0, h0⟩ := hv
          have h1 : p ++ b :: β0 ∈ L := hctx b0 h (b :: β0) ⟨α0, h0⟩
          have := hL b p β0 α β (by simpa using h1) (by simpa using hα)
          simpa using this
    · simp at hrun

theorem lc_complete (L : Set (List (Fin n))) :
    ∀ (w p : List (Fin n)), p ++ w ∈ L → dfaRun (lcDelta L) (stOf p) w = some (stOf (p ++ w)) := by
  intro w
  induction w with
  | nil => intro p _; simp [dfaRun]
  | cons a w ih =>
    intro p hp
    have hv : viable L (stOf p) a := by
      unfold viable stOf
      rcases h : p.getLast? with _ | b
      · simp only [lastOf_zero]
        have : p = [] := List.getLast?_eq_none_iff.mp h
        subst this
        exact ⟨w, by simpa using hp⟩
      · simp only [lastOf_succ]
        obtain ⟨p0, rfl⟩ := List.getLast?_eq_some_iff.mp h
        exact ⟨p0, w, by simpa using hp⟩
    have hs : stOf (p ++ [a]) = a.succ := by simp [stOf]
    simp only [dfaRun, lcDelta, if_pos hv, Option.bind_some]
    rw [← hs]
    have := ih (p ++ [a]) (by simpa using hp)
    simpa using this

theorem stOf_final (L : Set (List (Fin n))) {α : List (Fin n)} (h : α ∈ L) :
    stOf α ∈ lcFinal L := by
  suffices hs : isFinal L (stOf α) by simpa [lcFinal] using hs
  unfold isFinal stOf
  rcases hα : α.getLast? with _ | b
  · simp only [lastOf_zero]
    rw [List.getLast?_eq_none_iff.mp hα] at h
    exact h
  · simp only [lastOf_succ]
    obtain ⟨p0, rfl⟩ := List.getLast?_eq_some_iff.mp hα
    exact ⟨p0, h⟩

/-- **Proposition 3.7 (one direction)**: a letter-Cartesian language is local. -/
theorem isLocal_of_letterCartesian (L : Set (List (Fin n))) (hL : LetterCartesian L) :
    IsLocal L := by
  refine ⟨n + 1, 0, lcFinal L, lcDelta L, ?_, ?_⟩
  · intro s s' a t t' h1 h2
    unfold lcDelta at h1 h2
    split_ifs at h1 h2 <;> simp_all
  · intro α
    constructor
    · intro h
      refine ⟨stOf α, stOf_final L h, ?_⟩
      have := lc_complete L α [] (by simpa using h)
      simpa [stOf] using this
    · intro h
      have := lc_sound L hL α 0 [] rfl (by intro b hb; simp at hb) h
      simpa using this

end Local

/-! ## Lemma 5.9 and Lemma 5.5 -/

section Lemmas

variable {σ : Type} [DecidableEq σ] {L : Set (List σ)} {e : σ}

/-- **Lemma 5.9.** -/
theorem lemma59 (he : IsNeutral L e) (x : σ) (α' β' γ' δ' : List σ)
    (h1 : α' ++ [x] ++ β' ∈ reduce L) (h2 : γ' ++ [x] ++ δ' ∈ reduce L)
    (h3 : α' ++ [x] ++ δ' ∉ reduce L) :
    (∃ y, [y, y] ∈ reduce L) ∨
      ∃ α β γ δ : List σ, α ≠ [] ∧ β ≠ [] ∧ γ ≠ [] ∧ δ ≠ [] ∧
        α ++ [e] ++ β ∈ reduce L ∧ γ ++ [e] ++ δ ∈ reduce L ∧ α ++ [e] ++ δ ∉ reduce L := by
  -- (★)
  have star1 : ¬ (α' = [] ∧ β' = []) := by
    rintro ⟨rfl, rfl⟩
    by_cases hγδ : γ' = [] ∧ δ' = []
    · obtain ⟨rfl, rfl⟩ := hγδ
      exact h3 h1
    · refine reduce_infix_free h2 h1.1 (by simpa using List.infix_append γ' [x] δ') ?_
      simp only [List.nil_append, List.append_nil, List.length_singleton, List.length_append]
      rcases γ' with _ | ⟨a, γ'⟩ <;> rcases δ' with _ | ⟨b, δ'⟩ <;> simp_all <;> omega
  have star2 : ¬ (γ' = [] ∧ δ' = []) := by
    rintro ⟨rfl, rfl⟩
    refine reduce_infix_free h1 h2.1 (by simpa using List.infix_append α' [x] β') ?_
    simp only [List.nil_append, List.append_nil, List.length_singleton, List.length_append]
    rcases α' with _ | ⟨a, α'⟩ <;> rcases β' with _ | ⟨b, β'⟩ <;> simp_all <;> omega
  -- the degenerate case producing `xx`
  have degen : ∀ η : List σ, η ≠ [] → x :: η ∈ reduce L → [x, e, x] ∈ reduce L →
      [x, x] ∈ reduce L := by
    intro η hη hxη hxex
    refine mem_reduce.mpr ⟨?_, fun τ hτ hi hl => ?_⟩
    · have := (neutral_mid he [x] [x]).mp (by simpa using hxex.1)
      simpa using this
    · have hτx : τ <:+: [x] := by
        rcases infix_append_cases (a := [x]) (b := [x]) (by simpa using hi) with h | h |
          ⟨τ1, τ2, rfl, h1, h2⟩
        · exact h
        · exact h
        · have hl1 := h1.length_le
          have hl2 := h2.length_le
          simp at hl hl1 hl2
          rcases τ1 with _ | ⟨a, τ1⟩
          · simpa using h2.isInfix
          · have : τ2 = [] := List.length_eq_zero_iff.mp (by simp at hl; omega)
            subst this
            simpa using h1.isInfix
      refine reduce_infix_free hxη hτ (hτx.trans ⟨[], η, by simp⟩) ?_
      have := hτx.length_le
      have : 0 < η.length := List.length_pos_iff.mpr hη
      simp at *; omega
  by_cases hA : α' = [] ∧ δ' = []
  · obtain ⟨rfl, rfl⟩ := hA
    have hβ : β' ≠ [] := fun h => star1 ⟨rfl, h⟩
    have hγ : γ' ≠ [] := fun h => star2 ⟨h, rfl⟩
    have k1 : [x] ++ [e] ++ β' ∈ reduce L := claim510 he (by simp) hβ (by simpa using h1)
    have k2 : γ' ++ [e] ++ [x] ∈ reduce L := claim510 he hγ (by simp) (by simpa using h2)
    by_cases hxex : [x] ++ [e] ++ [x] ∈ reduce L
    · exact Or.inl ⟨x, degen β' hβ (by simpa using h1) (by simpa using hxex)⟩
    · exact Or.inr ⟨[x], β', γ', [x], by simp, hβ, hγ, by simp, k1, k2, hxex⟩
  by_cases hB : β' = [] ∧ γ' = []
  · obtain ⟨rfl, rfl⟩ := hB
    have hα : α' ≠ [] := fun h => star1 ⟨h, rfl⟩
    have hδ : δ' ≠ [] := fun h => star2 ⟨rfl, h⟩
    have k1 : α' ++ [e] ++ [x] ∈ reduce L := claim510 he hα (by simp) (by simpa using h1)
    have k2 : [x] ++ [e] ++ δ' ∈ reduce L := claim510 he (by simp) hδ (by simpa using h2)
    by_cases hxex : [x] ++ [e] ++ [x] ∈ reduce L
    · exact Or.inl ⟨x, degen δ' hδ (by simpa using h2) (by simpa using hxex)⟩
    · exact Or.inr ⟨[x], δ', α', [x], by simp, hδ, hα, by simp, k2, k1, hxex⟩
  -- general cases
  have key : ∀ a b : List σ, a ++ b = α' ++ [x] ++ δ' → a ++ [e] ++ b ∉ reduce L := by
    intro a b hab hin
    have hL : a ++ b ∈ L := (neutral_mid he a b).mp hin.1
    rw [hab] at hL
    have : ∃ τ ∈ L, τ <:+: α' ++ [x] ++ δ' ∧ τ.length < (α' ++ [x] ++ δ').length := by
      by_contra hc
      exact h3 (mem_reduce.mpr ⟨hL, fun τ h1 h2 h3 => hc ⟨τ, h1, h2, h3⟩⟩)
    obtain ⟨τ, hτ, hi, hl⟩ := this
    rw [← hab] at hi hl
    obtain ⟨τ', hτ', hi', hl'⟩ := strict_infix_insert he hτ hi hl
    exact reduce_infix_free hin hτ' hi' hl'
  have hcases : (α' ≠ [] ∧ γ' ≠ []) ∨ (β' ≠ [] ∧ δ' ≠ []) := by
    by_cases ha : α' = []
    · right
      exact ⟨fun h => star1 ⟨ha, h⟩, fun h => hA ⟨ha, h⟩⟩
    · by_cases hc : γ' = []
      · right
        exact ⟨fun h => hB ⟨h, hc⟩, fun h => star2 ⟨hc, h⟩⟩
      · left; exact ⟨ha, hc⟩
  right
  rcases hcases with ⟨ha, hc⟩ | ⟨hb, hd⟩
  · refine ⟨α', x :: β', γ', x :: δ', ha, by simp, hc, by simp, ?_, ?_, ?_⟩
    · exact claim510 he ha (by simp) (by simpa using h1)
    · exact claim510 he hc (by simp) (by simpa using h2)
    · exact key α' (x :: δ') (by simp)
  · refine ⟨α' ++ [x], β', γ' ++ [x], δ', by simp, hb, by simp, hd, ?_, ?_, ?_⟩
    · exact claim510 he (by simp) hb h1
    · exact claim510 he (by simp) hd h2
    · exact key (α' ++ [x]) δ' rfl

/-- **Lemma 5.5** (stable legs). -/
theorem lemma55 (x : σ) (α' β' γ' δ' : List σ)
    (ha : α' ≠ []) (hb : β' ≠ []) (hc : γ' ≠ []) (hd : δ' ≠ [])
    (h1 : α' ++ [x] ++ β' ∈ reduce L) (h2 : γ' ++ [x] ++ δ' ∈ reduce L)
    (h3 : α' ++ [x] ++ δ' ∉ reduce L) :
    ∃ α β γ δ : List σ, α ≠ [] ∧ β ≠ [] ∧ γ ≠ [] ∧ δ ≠ [] ∧
      α ++ [x] ++ β ∈ reduce L ∧ γ ++ [x] ++ δ ∈ reduce L ∧
      ∀ τ, τ <:+: α ++ [x] ++ δ → τ ∉ L := by
  by_cases hs : ∀ τ, τ <:+: α' ++ [x] ++ δ' → τ ∉ L
  · exact ⟨α', β', γ', δ', ha, hb, hc, hd, h1, h2, hs⟩
  have hs' : ∃ τ, τ <:+: α' ++ [x] ++ δ' ∧ τ ∈ L := by
    by_contra hc
    exact hs fun τ h1 h2 => hc ⟨τ, h1, h2⟩
  obtain ⟨τ, hτi, hτ⟩ := hs'
  obtain ⟨η, hηi, hη⟩ := exists_reduce_infix _ τ rfl hτ
  have hηi' := hηi.trans hτi
  have hne : η ≠ α' ++ [x] ++ δ' := fun h => h3 (h ▸ hη)
  have hlt : η.length < (α' ++ [x] ++ δ').length := by
    rcases Nat.lt_or_ge η.length (α' ++ [x] ++ δ').length with h | h
    · exact h
    · exact absurd (hηi'.eq_of_length (le_antisymm hηi'.length_le h)) hne
  have hb' : 0 < β'.length := List.length_pos_iff.mpr hb
  have hc' : 0 < γ'.length := List.length_pos_iff.mpr hc
  rcases infix_mid_cases hηi' with h | h | ⟨α1, δ1, rfl, hα1, hδ1⟩
  · exact absurd (reduce_infix_free h1 hη.1 (infix_left_of_mid h)
      (by have := h.length_le; simp; omega)) id
  · exact absurd (reduce_infix_free h2 hη.1 (infix_right_of_mid h)
      (by have := h.length_le; simp; omega)) id
  · have hα1ne : α1 ≠ [] := by
      rintro rfl
      have hi : [] ++ [x] ++ δ1 <:+: γ' ++ [x] ++ δ' := infix_mid_of List.nil_suffix hδ1
      exact reduce_infix_free h2 hη.1 hi (by have := hδ1.length_le; simp; omega)
    have hδ1ne : δ1 ≠ [] := by
      rintro rfl
      have hi : α1 ++ [x] ++ [] <:+: α' ++ [x] ++ β' := infix_mid_of hα1 List.nil_prefix
      exact reduce_infix_free h1 hη.1 hi (by have := hα1.length_le; simp; omega)
    obtain ⟨α2, rfl⟩ := hα1
    obtain ⟨δ2, rfl⟩ := hδ1
    by_cases hδ2 : δ2 = []
    · subst hδ2
      have hα2 : α2 ≠ [] := by
        rintro rfl; simp at hlt
      refine ⟨α1, δ1, α2 ++ α1, β', ‹_›, ‹_›, by simp [‹α1 ≠ []›], hb, hη, h1, ?_⟩
      intro τ hτ hτL
      refine reduce_infix_free h1 hτL (hτ.trans ⟨α2, [], by simp⟩) ?_
      have := hτ.length_le
      have : 0 < α2.length := List.length_pos_iff.mpr hα2
      simp at *; omega
    · refine ⟨γ', δ1 ++ δ2, α1, δ1, hc, by simp [‹δ1 ≠ []›], ‹_›, ‹_›, h2, hη, ?_⟩
      intro τ hτ hτL
      refine reduce_infix_free h2 hτL (hτ.trans ⟨[], δ2, by simp⟩) ?_
      have := hτ.length_le
      have : 0 < δ2.length := List.length_pos_iff.mpr hδ2
      simp at *; omega

end Lemmas

end Proof
