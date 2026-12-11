import Proof.View

/-!
# `parse l = viewInst l` for token strings of the grammar
-/

namespace FCD

open Spec Problem

variable {l : List Token}

theorem top_chunks :
    (splitAtMarkers IsTop l).2 =
      (posIn IsTop l 0 l.length).map fun i => (kk l i, seg l (i + 1) (nextTop l i)) := by
  conv_lhs => rw [← seg_full l]
  rw [split_seg IsTop l _ 0 l.length rfl le_rfl]
  rfl

theorem seg_length {α : Type} (l : List α) {a b : ℕ} (hb : b ≤ l.length) :
    (seg l a b).length = b - a := by
  simp [seg]; omega

theorem readAll_map {β : Type} (κ : Kind) (f : List Token → β) (P : List ℕ)
    (g : ℕ → Kind × List Token) :
    readAll κ f (P.map g) = P.filterMap fun i => if (g i).1 == κ then some (f (g i).2) else none := by
  simp only [readAll, List.filterMap_map]
  rfl

theorem mn_univ' : ∀ κ, Kind.MarkerNext .univ κ = true → κ = .ans := by decide

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg

/-- For a marker after whose digits only top-level markers may come, the next top-level marker
ends its digit run. -/
theorem nextTop_eq_digEnd {i : ℕ} (hi : i < l.length)
    (h : ∀ κ, Kind.MarkerNext (kk l i).base κ = true → IsTop κ = true) :
    nextTop l i = digEnd l i := by
  unfold nextTop
  apply firstFrom_eq_digEnd top_isMarker hi (digEnd_le i)
  intro hlt
  exact h _ (g_after hg hlt)

theorem body_top {m : ℕ} (hm : m < l.length)
    {P : Kind → Bool} (hP : ∀ κ, P κ = true → κ.IsMarker = true)
    (hnext : ∀ κ, Kind.MarkerNext (kk l m).base κ = true → P κ = true ∨ IsTop κ = true) :
    firstFrom P l (m + 1) (nextTop l m) = digEnd l m :=
  body_eq_digEnd hg hP top_isMarker hm le_rfl (fun j h1 h2 => absurd h2 (by omega)) hnext

include hn in
theorem digEnd_zero_lt : digEnd l 0 < l.length := by
  by_contra h
  have h' : digEnd l 0 = l.length := le_antisymm (digEnd_le 0) (by omega)
  have := g_last hg hn h'
  rw [g_first hg hn] at this
  exact absurd this (by decide)

include hn in
theorem kk_ans_pos : kk l (digEnd l 0) = .ans := by
  have := g_after hg (digEnd_zero_lt hg hn)
  rw [g_first hg hn] at this
  exact mn_univ' _ this

include hn in
theorem posIn_top_start :
    posIn IsTop l 0 l.length = 0 :: digEnd l 0 :: posIn IsTop l (digEnd l 0 + 1) l.length := by
  rw [posIn_cons IsTop l hn, g_first hg hn]
  simp only [show IsTop Kind.univ = true from rfl, if_true]
  congr 1
  have h1 : nextTop l 0 = digEnd l 0 :=
    nextTop_eq_digEnd hg hn (by rw [g_first hg hn]; exact mn_univ)
  have h2 : firstFrom IsTop l 1 l.length < l.length := by
    have := digEnd_zero_lt hg hn; unfold nextTop at h1; rw [h1]; exact this
  rw [posIn_at_first h2]
  unfold nextTop at h1
  rw [h1]

theorem parse_univ (hn : 0 < l.length) : (parse l).program.univ = nameAt l 0 := by
  show readFirst .univ (splitAtMarkers IsTop l).2 = _
  rw [top_chunks, posIn_top_start hg hn]
  simp only [List.map_cons, readFirst, List.find?_cons, g_first hg hn]
  simp only [beq_self_eq_true, Option.map_some, Option.getD_some]
  rw [nextTop_eq_digEnd hg hn (by rw [g_first hg hn]; exact mn_univ)]
  rfl

theorem parse_ans (hn : 0 < l.length) : (parse l).program.ans = nameAt l (digEnd l 0) := by
  show readFirst .ans (splitAtMarkers IsTop l).2 = _
  rw [top_chunks, posIn_top_start hg hn]
  simp only [List.map_cons, readFirst, List.find?_cons, g_first hg hn, kk_ans_pos hg hn]
  simp only [show (Kind.univ == Kind.ans) = false from rfl, beq_self_eq_true, Option.map_some,
    Option.getD_some]
  rw [nextTop_eq_digEnd hg (digEnd_zero_lt hg hn) (by rw [kk_ans_pos hg hn]; exact mn_ans)]
  rfl

omit hg in
theorem readAll_top {β : Type} (κ : Kind) (hκ : IsTop κ = true) (f : List Token → β) :
    readAll κ f (splitAtMarkers IsTop l).2 =
      (posIn (· == κ) l 0 l.length).map fun i => f (seg l (i + 1) (nextTop l i)) := by
  rw [top_chunks, readAll_map]
  exact posIn_filterMap (P := IsTop) (Q := (· == κ)) (fun i => f (seg l (i + 1) (nextTop l i)))
    (fun κ' h => by rw [beq_iff_eq] at h; rw [h]; exact hκ)

theorem parse_word : (parse l).word = (posIn (· == .letter) l 0 l.length).map (nameAt l) := by
  show readAll .letter numVal (splitAtMarkers IsTop l).2 = _
  rw [readAll_top .letter rfl]
  apply map_congr_posIn
  intro i _ hi hk
  rw [beq_iff_eq] at hk
  rw [nextTop_eq_digEnd hg hi (by rw [hk]; exact mn_letter)]
  rfl

omit hg in
theorem lt_nextTop_of {r i : ℕ} (h1 : r < i) (h2 : ∀ j, r + 1 ≤ j → j ≤ i → IsTop (kk l j) = false)
    (hi : i < l.length) : i < nextTop l r := by
  unfold nextTop
  rw [firstFrom_skip' (c := i + 1) (by omega) (by omega) (fun j h1 h2' => h2 j h1 (by omega))]
  exact le_firstFrom (by omega)

omit hg in
theorem not_top_of_lt_nextTop {r j : ℕ} (h1 : r + 1 ≤ j) (h2 : j < nextTop l r) :
    IsTop (kk l j) = false := firstFrom_not h1 h2

omit hg in
theorem nextTop_le (r : ℕ) : nextTop l r ≤ l.length := firstFrom_le _ _ _ _

theorem parse_decl {d : ℕ} (hd : d < l.length) (hk : kk l d = .decl) :
    readDecl (seg l (d + 1) (nextTop l d)) = (nameAt l d, ticks l d) := by
  unfold readDecl
  rw [split_seg _ l _ (d + 1) (nextTop l d) rfl (nextTop_le d)]
  have hpre : firstFrom (fun κ => κ == Kind.arity) l (d + 1) (nextTop l d) = digEnd l d :=
    body_top hg hd arity_isMarker (by
      rw [hk]; intro κ h; exact Or.inl (by rw [mn_decl κ h]; rfl))
  have hdn : digEnd l d < l.length := by
    by_contra h
    have h' : digEnd l d = l.length := le_antisymm (digEnd_le d) (by omega)
    have := g_last hg hd h'
    rw [hk] at this; exact absurd this (by decide)
  have hka : kk l (digEnd l d) = .arity := by
    have := g_after hg hdn; rw [hk] at this; exact mn_decl _ this
  have hlt : digEnd l d < nextTop l d := by
    apply lt_nextTop_of (m_lt_digEnd_le d hd).1 _ hdn
    intro j h1 h2
    rcases Nat.lt_or_ge j (digEnd l d) with h | h
    · have := not_marker_of_lt_digEnd (l := l) (m := d) (by omega) h
      cases ht : IsTop (kk l j)
      · rfl
      · rw [top_isMarker _ ht] at this; exact absurd this (by decide)
    · rw [show j = digEnd l d by omega, hka]; rfl
  have hfirst := hpre ▸ hlt
  rw [posIn_at_first hfirst, hpre]
  simp only [List.map_cons, List.head?_cons, Option.map_some, Option.getD_some]
  congr 1
  · rw [seg_length l (le_trans (firstFrom_le _ _ _ _) (nextTop_le d))]
    have : firstFrom (fun κ => κ == Kind.arity) l (digEnd l d + 1) (nextTop l d) =
        digEnd l (digEnd l d) := by
      apply body_eq_digEnd hg arity_isMarker top_isMarker hdn
        (by have := (m_lt_digEnd_le (l := l) d hd).1; omega)
      · intro j h1 h2
        rcases Nat.lt_or_ge j (digEnd l d) with h | h
        · have := not_marker_of_lt_digEnd (l := l) (m := d) (by omega) h
          cases ht : IsTop (kk l j)
          · rfl
          · rw [top_isMarker _ ht] at this; exact absurd this (by decide)
        · rw [show j = digEnd l d by omega, hka]; rfl
      · rw [hka]; intro κ h; exact Or.inr (mn_arity κ h)
    rw [this]; rfl

theorem parse_relations :
    (parse l).program.relations =
      (posIn (· == .decl) l 0 l.length).map fun d => (nameAt l d, ticks l d) := by
  show readAll .decl readDecl (splitAtMarkers IsTop l).2 = _
  rw [readAll_top .decl rfl]
  apply map_congr_posIn
  intro i _ hi hk
  rw [beq_iff_eq] at hk
  exact parse_decl hg hi hk

omit hg in
theorem readHead_eq (κ : Kind) (b : List Token) :
    readHead (κ, b) = if κ = .head then some (numVal b) else none := by
  cases κ <;> rfl

omit hg in
theorem readSym_eq (κ : Kind) (b : List Token) (h : isSymK κ = true) :
    readSym (κ, b) = some (if κ = .term then .term (numVal b) else .var (numVal b)) := by
  cases κ <;> first | rfl | exact absurd h (by decide)

omit hg in
theorem readAtom_none (κ : Kind) (b : List Token) (h : isAtomK κ = false) : readAtom (κ, b) = none := by
  cases κ <;> first | rfl | exact absurd h (by decide)

omit hg in
theorem atomEnd_eq {r i : ℕ} (h1 : r < i) (h2 : i < nextTop l r) :
    firstFrom isRuleK l (i + 1) (nextTop l r) = atomEnd l i := by
  have : nextTop l r = firstFrom IsTop l (i + 1) l.length := by
    unfold nextTop
    exact firstFrom_skip' (by omega) (by have := nextTop_le (l := l) r; omega)
      (fun j h1' h2' => not_top_of_lt_nextTop h1' (by omega))
  rw [this, firstFrom_or (by have := nextTop_le (l := l) r; omega)]
  rfl

theorem parse_atom {r i : ℕ} (h1 : r < i) (h2 : i < nextTop l r) (hA : isAtomK (kk l i) = true) :
    readAtom (kk l i, seg l (i + 1) (firstFrom isRuleK l (i + 1) (nextTop l r))) =
      some (atomV l i) := by
  have hil : i < l.length := lt_of_lt_of_le h2 (nextTop_le r)
  have hE : atomEnd l i ≤ l.length := firstFrom_le _ _ _ _
  rw [atomEnd_eq h1 h2]
  unfold atomV
  by_cases he : kk l i = .eqAtom
  · rw [he, if_pos rfl]
    show some (Atom.eq (numVal (splitAtMarkers isSymK _).1)
      ((splitAtMarkers isSymK _).2.filterMap readSym)) = _
    rw [split_seg _ l _ (i + 1) (atomEnd l i) rfl hE]
    have hpre : firstFrom isSymK l (i + 1) (atomEnd l i) = digEnd l i :=
      body_eq_digEnd hg symK_isMarker atomEnd_isMarker hil le_rfl
        (fun j h1 h2 => absurd h2 (by omega)) (by rw [he]; exact mn_eqAtom)
    rw [hpre, List.filterMap_map]
    congr 2
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro s hs
    obtain ⟨hs1, hs2, hs3⟩ := mem_posIn.mp hs
    have hsl : s < l.length := lt_of_lt_of_le hs2 hE
    have hb : firstFrom isSymK l (s + 1) (atomEnd l i) = digEnd l s :=
      body_eq_digEnd hg symK_isMarker atomEnd_isMarker hsl (by omega)
        (fun j h1 h2 => firstFrom_not (b := l.length) h1 (show j < atomEnd l i by omega)) (by
          have := mn_sym (kk l s) hs3
          intro κ h
          rw [isMarker_base_eq _ (symK_isMarker _ hs3)] at h
          exact this κ h)
    simp only [Function.comp, hb]
    rw [readSym_eq _ _ hs3]
    rfl
  · have hr : kk l i = .relAtom := by
      revert hA he; cases kk l i <;> simp [isAtomK]
    rw [if_neg he, hr]
    show some (Atom.rel (numVal (splitAtMarkers (fun κ => κ == Kind.arg) _).1)
      ((splitAtMarkers (fun κ => κ == Kind.arg) _).2.map fun c => numVal c.2)) = _
    rw [split_seg _ l _ (i + 1) (atomEnd l i) rfl hE]
    have hpre : firstFrom (fun κ => κ == Kind.arg) l (i + 1) (atomEnd l i) = digEnd l i :=
      body_eq_digEnd hg arg_isMarker atomEnd_isMarker hil le_rfl
        (fun j h1 h2 => absurd h2 (by omega)) (by rw [hr]; exact mn_relAtom)
    rw [hpre, List.map_map]
    congr 2
    apply map_congr_posIn
    intro s hs1 hs2 hs3
    have hsl : s < l.length := lt_of_lt_of_le hs2 hE
    have hb : firstFrom (fun κ => κ == Kind.arg) l (s + 1) (atomEnd l i) = digEnd l s :=
      body_eq_digEnd hg arg_isMarker atomEnd_isMarker hsl (by omega)
        (fun j h1 h2 => firstFrom_not (b := l.length) h1 (show j < atomEnd l i by omega)) (by
          rw [beq_iff_eq] at hs3; rw [hs3]; exact mn_arg)
    simp only [Function.comp, hb]
    rfl

theorem parse_rule {r : ℕ} (hr : r < l.length) (hk : kk l r = .rule) :
    readRule (seg l (r + 1) (nextTop l r)) = ruleV l r := by
  show Rule.mk (numVal (splitAtMarkers isRuleK _).1)
    ((splitAtMarkers isRuleK _).2.filterMap readHead)
    ((splitAtMarkers isRuleK _).2.filterMap readAtom) = _
  rw [split_seg _ l _ (r + 1) (nextTop l r) rfl (nextTop_le r)]
  have hpre : firstFrom isRuleK l (r + 1) (nextTop l r) = digEnd l r :=
    body_top hg hr ruleK_isMarker (by rw [hk]; exact mn_rule)
  rw [hpre, List.filterMap_map, List.filterMap_map]
  unfold ruleV
  congr 1
  · rw [← posIn_filterMap (P := isRuleK) (Q := (· == .head)) (nameAt l)
      (fun κ h => by rw [beq_iff_eq] at h; rw [h]; rfl)]
    apply List.filterMap_congr
    intro i hi
    obtain ⟨hi1, hi2, hi3⟩ := mem_posIn.mp hi
    simp only [Function.comp]
    rw [readHead_eq]
    by_cases hh : kk l i = .head
    · have hil : i < l.length := lt_of_lt_of_le hi2 (nextTop_le r)
      have hb : firstFrom isRuleK l (i + 1) (nextTop l r) = digEnd l i :=
        body_eq_digEnd hg ruleK_isMarker top_isMarker hil (by omega)
          (fun j h1 h2 => not_top_of_lt_nextTop h1 (by omega)) (by rw [hh]; exact mn_head)
      rw [if_pos hh, hb, hh]; rfl
    · rw [if_neg hh, if_neg (by simpa using hh)]
  · rw [← posIn_filterMap (P := isRuleK) (Q := isAtomK) (atomV l)
      (fun κ h => by revert h; cases κ <;> decide)]
    apply List.filterMap_congr
    intro i hi
    obtain ⟨hi1, hi2, hi3⟩ := mem_posIn.mp hi
    simp only [Function.comp]
    by_cases hA : isAtomK (kk l i) = true
    · rw [if_pos hA]; exact parse_atom hg (by omega) hi2 hA
    · rw [if_neg hA, readAtom_none _ _ (by simpa using hA)]

theorem parse_rules :
    (parse l).program.rules = (posIn (· == .rule) l 0 l.length).map (ruleV l) := by
  show readAll .rule readRule (splitAtMarkers IsTop l).2 = _
  rw [readAll_top .rule rfl]
  apply map_congr_posIn
  intro i _ hi hk
  rw [beq_iff_eq] at hk
  exact parse_rule hg hi hk

include hn in
/-- **The reading of a token string of the grammar, position by position.** -/
theorem parse_eq_view : parse l = viewInst l := by
  have h1 := parse_univ hg hn
  have h2 := parse_ans hg hn
  have h3 := parse_relations hg
  have h4 := parse_rules hg
  have h5 := parse_word hg
  unfold viewInst
  rw [← h1, ← h2, ← h3, ← h4, ← h5]

end WithGrammar

end FCD
