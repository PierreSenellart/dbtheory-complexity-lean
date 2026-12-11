import Proof.Prog

/-!
# Names and encodings of the reduction
-/

namespace FCD

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

section Names

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The constant variable of `b`. -/
noncomputable def cvN (b : A) : ℕ := numVal (false :: (els A).map fun d => decide (d = b))

/-- The tape variable of the cell `a`. -/
noncomputable def xvN (a : A) : ℕ := numVal (true :: (els A).map fun d => decide (d = a))

/-- The word encoding `b`. -/
noncomputable def enc (b : A) : Word := ((els A).map fun d => if d = b then 1 else 0) ++ [0]

/-- The input word. -/
noncomputable def wW (A : Type) [LinearOrder A] [Fintype A] : Word :=
  List.replicate (els A).length 0 ++ [1] ++ List.replicate (els A).length 0

theorem numSyms_numVal (K : Kind) (bl : List Bool) :
    numSyms K (numVal bl) = .one K :: bl.map (.bit K) := numSyms_foldl K bl

theorem numVal_inj {bl bl' : List Bool} (h : numVal bl = numVal bl') : bl = bl' := by
  have := congrArg (numSyms .univ) h
  rw [numSyms_numVal, numSyms_numVal] at this
  simp only [List.cons.injEq, true_and] at this
  exact List.map_injective_iff.mpr (fun a b h => by injection h) this

theorem numVal_ge (bl : List Bool) : 2 ^ bl.length ≤ numVal bl := by
  unfold numVal
  suffices ∀ a, 1 ≤ a → 2 ^ bl.length * a ≤ bl.foldl (fun a b => 2 * a + b.toNat) a by
    simpa using this 1 le_rfl
  induction bl with
  | nil => intro a _; simp
  | cons b bl ih =>
    intro a ha
    simp only [List.length_cons, List.foldl_cons]
    have := ih (2 * a + b.toNat) (by omega)
    calc 2 ^ (bl.length + 1) * a = 2 ^ bl.length * (2 * a) := by ring
      _ ≤ 2 ^ bl.length * (2 * a + b.toNat) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := this

theorem els_ne_nil [Nonempty A] : els A ≠ [] := by
  intro h
  have := mem_els (Classical.arbitrary A)
  rw [h] at this; simp at this

theorem cvN_ge [Nonempty A] (b : A) : 4 ≤ cvN b := by
  have h := numVal_ge (false :: (els A).map fun d => decide (d = b))
  have hl : 1 ≤ (els A).length := List.length_pos_iff.mpr els_ne_nil
  simp only [List.length_cons, List.length_map] at h
  unfold cvN
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ((els A).length + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := h

theorem xvN_ge [Nonempty A] (a : A) : 4 ≤ xvN a := by
  have h := numVal_ge (true :: (els A).map fun d => decide (d = a))
  have hl : 1 ≤ (els A).length := List.length_pos_iff.mpr els_ne_nil
  simp only [List.length_cons, List.length_map] at h
  unfold xvN
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ((els A).length + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := h

theorem indicator_inj {b b' : A}
    (h : ((els A).map fun d => decide (d = b)) = (els A).map fun d => decide (d = b')) : b = b' := by
  have hb := mem_els b
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hb
  have := congrArg (fun l => l[i]?) h
  simp [hi, hie] at this
  exact this

theorem cvN_inj {b b' : A} (h : cvN b = cvN b') : b = b' := by
  have := numVal_inj h
  simp only [List.cons.injEq, true_and] at this
  exact indicator_inj this

theorem xvN_inj {a a' : A} (h : xvN a = xvN a') : a = a' := by
  have := numVal_inj h
  simp only [List.cons.injEq, true_and] at this
  exact indicator_inj this

theorem cvN_ne_xvN (b a : A) : cvN b ≠ xvN a := by
  intro h
  have := numVal_inj h
  simp at this

theorem indicator_eq {β : Type} [DecidableEq β] (l : List β) (hl : l.Nodup) (b : β) (hb : b ∈ l) :
    (l.map fun d => if d = b then (1 : ℕ) else 0) =
      List.replicate (l.idxOf b) 0 ++ [1] ++ List.replicate (l.length - l.idxOf b - 1) 0 := by
  induction l with
  | nil => simp at hb
  | cons d l ih =>
    by_cases hd : d = b
    · subst hd
      have hnot : d ∉ l := (List.nodup_cons.mp hl).1
      simp only [List.map_cons, if_true, List.idxOf_cons_self, List.replicate_zero, List.nil_append,
        List.length_cons, List.cons_append, List.singleton_append]
      congr 1
      rw [show l.length + 1 - 0 - 1 = l.length by omega]
      apply List.ext_getElem (by simp)
      intro k h1 h2
      simp only [List.getElem_map, List.getElem_replicate]
      rw [if_neg]
      intro h
      exact hnot (h ▸ List.getElem_mem _)
    · have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h.symm hd
        · exact h
      simp only [List.map_cons, if_neg hd, List.length_cons]
      rw [List.idxOf_cons_ne l hd, ih (List.nodup_cons.mp hl).2 hb',
        List.replicate_succ]
      have := List.idxOf_lt_length_of_mem hb'
      simp only [List.cons_append]
      rw [show l.length + 1 - (List.idxOf b l).succ - 1 = l.length - List.idxOf b l - 1 by omega]

theorem els_nodup : (els A).Nodup := (els_pairwise (A := A)).imp ne_of_lt

theorem enc_eq (b : A) : enc b = List.replicate ((els A).idxOf b) 0 ++ [1] ++
    List.replicate ((els A).length - (els A).idxOf b) 0 := by
  unfold enc
  rw [indicator_eq _ els_nodup b (mem_els b)]
  have := List.idxOf_lt_length_of_mem (mem_els b)
  rw [show (els A).length - (els A).idxOf b = ((els A).length - (els A).idxOf b - 1) + 1 by omega,
    List.replicate_succ']
  simp

theorem enc_inj {b b' : A} (h : enc b = enc b') : b = b' := by
  have hb := mem_els b
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hb
  have := congrArg (fun l => l[i]?) h
  simp only [enc] at this
  rw [List.getElem?_append_left (by simpa using hi), List.getElem?_append_left (by simpa using hi),
    List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, hie] at this
  simp only [Option.map_some, if_true, Option.some.injEq] at this
  by_contra hne
  rw [if_neg hne] at this
  exact absurd this (by norm_num)

theorem enc_infix (b : A) : enc b <:+: wW A := by
  rw [enc_eq]
  have := List.idxOf_lt_length_of_mem (mem_els b)
  set n := (els A).length
  set i := (els A).idxOf b
  refine ⟨List.replicate (n - i) 0, List.replicate i 0, ?_⟩
  unfold wW
  have h1 : List.replicate n (0 : ℕ) = List.replicate (n - i) 0 ++ List.replicate i 0 := by
    rw [List.replicate_append_replicate]; congr 1; omega
  have e1 : List.replicate (n - i) 0 ++ List.replicate i 0 = List.replicate n (0 : ℕ) := h1.symm
  calc List.replicate (n - i) 0 ++ (List.replicate i 0 ++ [1] ++ List.replicate (n - i) 0) ++
        List.replicate i 0 =
      (List.replicate (n - i) 0 ++ List.replicate i 0) ++ [1] ++
        (List.replicate (n - i) 0 ++ List.replicate i 0) := by simp only [List.append_assoc]
    _ = _ := by rw [e1]

end Names

end FCD
