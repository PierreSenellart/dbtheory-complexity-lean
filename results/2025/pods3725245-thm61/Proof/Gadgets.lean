import Proof.SymGadgets

/-!
# Gadgets for the languages of the case analysis

Each gadget of the paper's proof of Theorem 6.1 (and of Theorem 5.3, for four-legged
languages) is obtained by realizing a checked symbolic gadget (`Proof.SymGadgets`).
-/

namespace Res

open Problem SG

/-- The interpretation of symbols given by a list of words. -/
def ρOf (W : List (List ℕ)) (s : ℕ) : List ℕ := W.getD s []

theorem alpha_of_list {Sg : Finset ℕ} {W : List (List ℕ)} (h : ∀ u ∈ W, ∀ ℓ ∈ u, ℓ ∈ Sg) :
    ∀ s, ∀ ℓ ∈ ρOf W s, ℓ ∈ Sg := by
  intro s ℓ hℓ
  unfold ρOf at hℓ
  rcases Nat.lt_or_ge s W.length with hs | hs
  · rw [List.getD_eq_getElem _ _ hs] at hℓ
    exact h _ (List.getElem_mem hs) ℓ hℓ
  · rw [List.getD_eq_default _ _ hs] at hℓ
    simp at hℓ

/-- Hypotheses common to all gadget constructions. -/
structure LangHyp (Sg : Finset ℕ) (Lg : Finset (List ℕ)) : Prop where
  red : IsReduced Lg
  nil : ([] : List ℕ) ∉ Lg
  sub : ∀ w ∈ Lg, ∀ ℓ ∈ w, ℓ ∈ Sg

variable {Sg : Finset ℕ} {Lg : Finset (List ℕ)}

theorem LangHyp.mem {H : LangHyp Sg Lg} {w : List ℕ} (hw : w ∈ Lg) {ℓ : ℕ} (hℓ : ℓ ∈ w) :
    ℓ ∈ Sg := H.sub w hw ℓ hℓ

/-! ### Four-legged languages, case 1 (Figure 5) -/

/-- A gadget for four-legged languages with stable legs `a·al`, `be·b`, `c·ga`, `de·d`, in the
case where no infix of `γ'xβ'` is in the language. -/
def gadget5 (H : LangHyp Sg Lg) {a b c d x : ℕ} {al be ga de : List ℕ}
    (hA : a :: (al ++ x :: (be ++ [b])) ∈ Lg) (hC : c :: (ga ++ x :: (de ++ [d])) ∈ Lg)
    (hAD : NoInfix Lg (a :: (al ++ x :: (de ++ [d]))))
    (hCB : NoInfix Lg (c :: (ga ++ x :: (be ++ [b])))) : Gadget Sg Lg :=
  Hyp.toGadget (g := g5) (ρ := ρOf [[a], [b], [c], [d], [x], al, be, ga, de])
    { check := g5_check
      letters := by
        intro s hs
        simp only [g5, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
      ne := by simp [g5]
      alpha := alpha_of_list (by
        intro u hu ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hC (by simp_all)
        · exact H.mem hC (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hC (by simp_all)
        · exact H.mem hC (by simp_all))
      red := H.red
      nil := H.nil
      lws := by
        intro w hw
        simp only [g5, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simpa [ev, ρOf] using hA
        · simpa [ev, ρOf] using hC
      certs := by
        intro w hw
        simp only [g5, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simpa [ev, ρOf] using hAD
        · simpa [ev, ρOf] using hCB
      mws := by
        intro w hw
        simp only [g5, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨_, hA, by simp [ev, ρOf]⟩
        · exact ⟨_, hC, by simp [ev, ρOf]⟩ }

/-! ### Four-legged languages, case 2 (Figure 6) -/

/-- A gadget for four-legged languages with stable legs `a·al`, `b·be`, `c1·g1 = g2·c2`,
`de·d`, in the case where some infix of `γ'xβ'` is in the language. -/
def gadget6 (H : LangHyp Sg Lg) {a b c1 c2 d x : ℕ} {al be g1 g2 de : List ℕ}
    (hA : a :: (al ++ x :: b :: be) ∈ Lg) (hγ : c1 :: g1 = g2 ++ [c2])
    (hC : c1 :: (g1 ++ x :: (de ++ [d])) ∈ Lg)
    (hAD : NoInfix Lg (a :: (al ++ x :: (de ++ [d]))))
    (hCB : ∃ u ∈ Lg, u <:+: c1 :: (g1 ++ x :: b :: be)) : Gadget Sg Lg :=
  have hγ' : ∀ rest : List ℕ, g2 ++ c2 :: rest = c1 :: (g1 ++ rest) := fun rest => by
    rw [show g2 ++ c2 :: rest = (g2 ++ [c2]) ++ rest by simp, ← hγ]
    rfl
  Hyp.toGadget (g := g6) (ρ := ρOf [[a], [b], [c1], [c2], [d], [x], al, be, g1, g2, de])
    { check := g6_check
      letters := by
        intro s hs
        simp only [g6, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      ne := by simp [g6]
      alpha := alpha_of_list (by
        have hC' : g2 ++ c2 :: x :: (de ++ [d]) ∈ Lg := by rw [hγ']; exact hC
        intro u hu ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hC (by simp_all)
        · exact H.mem hC' (by simp only [List.mem_singleton] at hℓ; subst hℓ; simp)
        · exact H.mem hC (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hC (by simp_all)
        · exact H.mem hC' (List.mem_append_left _ hℓ)
        · exact H.mem hC (by simp_all))
      red := H.red
      nil := H.nil
      lws := by
        intro w hw
        simp only [g6, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · simpa [ev, ρOf] using hA
        · simpa [ev, ρOf] using hC
        · simp only [ev, ρOf, List.flatMap_cons, List.flatMap_nil, List.getD_eq_getElem?_getD]
          simpa [hγ'] using hC
      certs := by
        intro w hw
        simp only [g6, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        simpa [ev, ρOf] using hAD
      mws := by
        intro w hw
        simp only [g6, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨_, hA, by simp [ev, ρOf]⟩
        · exact ⟨_, hC, by simp [ev, ρOf]⟩
        · exact ⟨_, hC, by simp [ev, ρOf, hγ']⟩
        · obtain ⟨u, hu, hinf⟩ := hCB
          exact ⟨u, hu, by simpa [ev, ρOf, hγ'] using hinf⟩ }

/-! ### Lemma 6.6 (Figures 7 and 8) -/

/-- The gadget of Lemma 6.6 when `δ = ε`. -/
def gadget7 (H : LangHyp Sg Lg) {a : ℕ} {ga : List ℕ} (hA : a :: (ga ++ [a]) ∈ Lg)
    (hS : NoInfix Lg (ga ++ a :: ga)) : Gadget Sg Lg :=
  Hyp.toGadget (g := g7) (ρ := ρOf [[a], ga])
    { check := g7_check
      letters := by
        intro s hs
        simp only [g7, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        rfl
      ne := by simp [g7]
      alpha := alpha_of_list (by
        intro u hu ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all))
      red := H.red
      nil := H.nil
      lws := by
        intro w hw
        simp only [g7, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        simpa [ev, ρOf] using hA
      certs := by
        intro w hw
        simp only [g7, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        simpa [ev, ρOf] using hS
      mws := by
        intro w hw
        simp only [g7, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        exact ⟨_, hA, by simp [ev, ρOf]⟩ }

/-- The gadget of Lemma 6.6 when `δ ≠ ε` and `γ ≠ ε`. -/
def gadget8 (H : LangHyp Sg Lg) {a : ℕ} {ga de : List ℕ} (hA : a :: (ga ++ a :: de) ∈ Lg)
    (hga : ga ≠ []) (hde : de ≠ []) (hS : NoInfix Lg (ga ++ a :: ga)) : Gadget Sg Lg :=
  Hyp.toGadget (g := g8) (ρ := ρOf [[a], ga, de])
    { check := g8_check
      letters := by
        intro s hs
        simp only [g8, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        rfl
      ne := by
        intro s hs
        simp only [g8, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact hga
        · exact hde
      alpha := alpha_of_list (by
        intro u hu ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all))
      red := H.red
      nil := H.nil
      lws := by
        intro w hw
        simp only [g8, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        simpa [ev, ρOf] using hA
      certs := by
        intro w hw
        simp only [g8, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        simpa [ev, ρOf] using hS
      mws := by
        intro w hw
        simp only [g8, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        exact ⟨_, hA, by simp [ev, ρOf]⟩ }

/-- The gadget of Lemma 6.6 when `δ ≠ ε` and `γ = ε`. -/
def gadget8e (H : LangHyp Sg Lg) {a : ℕ} {de : List ℕ} (hA : a :: a :: de ∈ Lg)
    (hde : de ≠ []) : Gadget Sg Lg :=
  Hyp.toGadget (g := g8e) (ρ := ρOf [[a], de])
    { check := g8e_check
      letters := by
        intro s hs
        simp only [g8e, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        rfl
      ne := by
        intro s hs
        simp only [g8e, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        exact hde
      alpha := alpha_of_list (by
        intro u hu ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all))
      red := H.red
      nil := H.nil
      lws := by
        intro w hw
        simp only [g8e, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        simpa [ev, ρOf] using hA
      certs := by simp [g8e]
      mws := by
        intro w hw
        simp only [g8e, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl
        exact ⟨_, hA, by simp [ev, ρOf]⟩ }

/-! ### Claim 6.10 (Figure 9) -/

/-- The gadget of Claim 6.10, for languages containing `aba` and `bab` (`a = b` allowed). -/
def gadget9 (H : LangHyp Sg Lg) {a b : ℕ} (hA : [a, b, a] ∈ Lg) (hB : [b, a, b] ∈ Lg) :
    Gadget Sg Lg :=
  Hyp.toGadget (g := g9) (ρ := ρOf [[a], [b]])
    { check := g9_check
      letters := by
        intro s hs
        simp only [g9, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> rfl
      ne := by simp [g9]
      alpha := alpha_of_list (by
        intro u hu ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all))
      red := H.red
      nil := H.nil
      lws := by
        intro w hw
        simp only [g9, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simpa [ev, ρOf] using hA
        · simpa [ev, ρOf] using hB
      certs := by simp [g9]
      mws := by
        intro w hw
        simp only [g9, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨_, hA, by simp [ev, ρOf]⟩
        · exact ⟨_, hB, by simp [ev, ρOf]⟩ }

/-! ### Claim 6.13 (Figure 12) -/

/-- The gadget of Claim 6.13, for languages containing `axηya` and `yax` (no letter
distinctness needed). -/
def gadget12 (H : LangHyp Sg Lg) {a x y : ℕ} {et : List ℕ} (hA : a :: x :: (et ++ [y, a]) ∈ Lg)
    (hB : [y, a, x] ∈ Lg) : Gadget Sg Lg :=
  Hyp.toGadget (g := g12) (ρ := ρOf [[a], [x], [y], et])
    { check := g12_check
      letters := by
        intro s hs
        simp only [g12, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> rfl
      ne := by simp [g12]
      alpha := alpha_of_list (by
        intro u hu ℓ hℓ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all)
        · exact H.mem hA (by simp_all))
      red := H.red
      nil := H.nil
      lws := by
        intro w hw
        simp only [g12, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simpa [ev, ρOf] using hA
        · simpa [ev, ρOf] using hB
      certs := by simp [g12]
      mws := by
        intro w hw
        simp only [g12, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨_, hA, by simp [ev, ρOf]⟩
        · exact ⟨_, hB, by simp [ev, ρOf]⟩ }

end Res
