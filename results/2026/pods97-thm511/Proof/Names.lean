import Proof.Count
import Proof.Layout

/-!
# The names of the predicates

Predicate names are numbers whose binary digits are drawn by the interpretation:
`q = 1`, `z = 10₂`, `x_a = 110 1^r(a)`, `s_a = 100 1^r(a)`, `p_ab = 111 1^r(a) 0 1^r(b)` in
binary, where `r(a)` is the number of elements below `a`.
-/

namespace Red

open Spec (Letter toBits ofBits)

theorem ofBits_true_pos (l : List Bool) : 1 ≤ ofBits (true :: l) := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l b ih =>
    rw [← List.cons_append, Spec.ofBits_append_single]
    omega

theorem toBits_ofBits (l : List Bool) : toBits (ofBits (true :: l)) = true :: l := by
  induction l using List.reverseRecOn with
  | nil =>
    show toBits 1 = [true]
    rw [toBits]
    rfl
  | append_singleton l b ih =>
    rw [← List.cons_append, Spec.ofBits_append_single]
    have h1 := ofBits_true_pos l
    rw [toBits]
    have h2 : ¬ (2 * ofBits (true :: l) + b.toNat < 2) := by omega
    rw [if_neg h2]
    have h3 : (2 * ofBits (true :: l) + b.toNat) / 2 = ofBits (true :: l) := by
      cases b <;> simp <;> omega
    have h4 : ((2 * ofBits (true :: l) + b.toNat) % 2 == 1) = b := by
      cases b <;> simp
    rw [h3, h4, ih]

theorem numWord_ofBits (l : List Bool) :
    Spec.numWord (ofBits (true :: l)) = (true :: l).map Spec.bitLetter := by
  rw [Spec.numWord, toBits_ofBits]

theorem ofBits_inj {l l' : List Bool} (h : ofBits (true :: l) = ofBits (true :: l')) : l = l' := by
  have := congrArg toBits h
  rw [toBits_ofBits, toBits_ofBits] at this
  exact (List.cons.inj this).2

theorem rep_inj {m n m' n' : ℕ}
    (h : List.replicate m true ++ false :: List.replicate n true =
      List.replicate m' true ++ false :: List.replicate n' true) : m = m' ∧ n = n' := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, (List.replicate_inj.mp h).1⟩
    | succ m' => simp [List.replicate_succ] at h
  | succ m ih =>
    cases m' with
    | zero => simp [List.replicate_succ] at h
    | succ m' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by omega, h2⟩

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The digits `1` below `a`. -/
def ones (V : List A) (a : A) : List Bool := (V.filter (fun w => decide (w < a))).map (fun _ => true)

theorem ones_eq (V : List A) (a : A) :
    ones V a = List.replicate (V.filter (fun w => decide (w < a))).length true := by
  rw [ones, List.map_const']

theorem length_filter_lt (V : List A) (hV : ∀ a, a ∈ V) (hnd : V.Nodup) (a : A) :
    (V.filter (fun w => decide (w < a))).length = (Finset.univ.filter (fun w => w < a)).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext w
  simp [hV]

theorem ones_inj (V : List A) (hV : ∀ a, a ∈ V) (hnd : V.Nodup) {a b : A}
    (h : (V.filter (fun w => decide (w < a))).length = (V.filter (fun w => decide (w < b))).length) :
    a = b := by
  rw [length_filter_lt V hV hnd, length_filter_lt V hV hnd] at h
  by_contra hab
  have key : ∀ a b : A, a < b →
      (Finset.univ.filter (fun w => w < a)).card < (Finset.univ.filter (fun w => w < b)).card := by
    intro a b hlt
    apply Finset.card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact lt_trans hw hlt
    · have := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
      simp at this
  rcases lt_or_gt_of_ne hab with h' | h'
  · exact absurd h (Nat.ne_of_lt (key _ _ h'))
  · exact absurd h (Nat.ne_of_gt (key _ _ h'))

/-- The names of the predicates. -/
def names (V : List A) : Problem.Names A where
  Q := ofBits [true]
  Z := ofBits [true, false]
  x a := ofBits (true :: true :: false :: ones V a)
  s a := ofBits (true :: false :: false :: ones V a)
  p a b := ofBits (true :: true :: true :: (ones V a ++ false :: ones V b))

theorem names_good (V : List A) (hV : ∀ a, a ∈ V) (hnd : V.Nodup) : (names V).Good := by
  have hne : ∀ l l' : List Bool, l ≠ l' → ofBits (true :: l) ≠ ofBits (true :: l') :=
    fun l l' h h' => h (ofBits_inj h')
  have hones : ∀ a b, ones V a = ones V b → a = b := by
    intro a b h
    rw [ones_eq, ones_eq] at h
    exact ones_inj V hV hnd (List.replicate_inj.mp h).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have := ofBits_inj h
    simp only [List.cons.injEq, true_and] at this
    exact hones a b this
  · intro a b h
    have := ofBits_inj h
    simp only [List.cons.injEq, true_and] at this
    exact hones a b this
  · intro a b c d h
    have := ofBits_inj h
    simp only [List.cons.injEq, true_and] at this
    rw [ones_eq, ones_eq, ones_eq, ones_eq] at this
    obtain ⟨h1, h2⟩ := rep_inj this
    exact ⟨ones_inj V hV hnd h1, ones_inj V hV hnd h2⟩
  · exact hne _ _ (by simp)
  · intro a; exact hne _ _ (by simp)
  · intro a; exact hne _ _ (by simp)
  · intro a b; exact hne _ _ (by simp)
  · intro a; exact hne _ _ (by simp)
  · intro a; exact hne _ _ (by simp)
  · intro a b; exact hne _ _ (by simp)
  · intro a b; exact hne _ _ (by simp)
  · intro a b c; exact hne _ _ (by simp)
  · intro a b c; exact hne _ _ (by simp)

end Red
