import Proof.Words

/-!
# Encoded words

`encW m B β ls` is `# block₀ … block_{B-1} #`, where block `b` is the `m` bits `β b r`
(`r < m`) followed by the letter `ls b`.
-/

namespace Proof

open Classical

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]

/-- A block. -/
noncomputable def blockW (m : ℕ) (β : ℕ → Bool) (l : Letter k St) : List ℕ :=
  (List.range m).map (fun r => bitC k St r (β r)) ++ [code k St l]

/-- The encoded word. -/
noncomputable def encW (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) : List ℕ :=
  hashC :: ((List.range B).flatMap (fun b => blockW m (β b) (ls b)) ++ [hashC])

lemma blockW_length (m : ℕ) (β : ℕ → Bool) (l : Letter k St) : (blockW m β l).length = m + 1 := by
  simp [blockW]

lemma flatMap_uniform_length (B L : ℕ) (g : ℕ → List ℕ) (hg : ∀ b, (g b).length = L) :
    ((List.range B).flatMap g).length = B * L := by
  induction B with
  | zero => simp
  | succ B ih => rw [List.range_succ, List.flatMap_append]; simp [ih, hg]; ring

lemma flatMap_uniform_getD (B L : ℕ) (g : ℕ → List ℕ) (hg : ∀ b, (g b).length = L) {b r : ℕ}
    (hb : b < B) (hr : r < L) :
    ((List.range B).flatMap g).getD (b * L + r) 0 = (g b).getD r 0 := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen := flatMap_uniform_length B L g hg
    rcases Nat.lt_or_ge b B with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith), ih h]
    · have hb' : b = B := by omega
      subst hb'
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      simp

lemma encW_length (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) :
    (encW m B β ls).length = B * (m + 1) + 2 := by
  simp only [encW, List.length_cons, List.length_append, List.length_singleton]
  rw [flatMap_uniform_length B (m + 1) _ (fun b => blockW_length m (β b) (ls b))]
  simp

/-- **Classification of the positions of an encoded word.** -/
lemma encW_getD (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) (p : ℕ) :
    (encW m B β ls).getD p 0 =
      if p = 0 then hashC
      else if p ≤ B * (m + 1) then
        (if (p - 1) % (m + 1) < m then bitC k St ((p - 1) % (m + 1)) (β ((p - 1) / (m + 1)) ((p - 1) % (m + 1)))
         else code k St (ls ((p - 1) / (m + 1))))
      else if p = B * (m + 1) + 1 then hashC else 0 := by
  have hlen := flatMap_uniform_length B (m + 1) _ (fun b => blockW_length m (β b) (ls b))
  simp only [encW]
  rcases p with _ | p
  · simp
  simp only [List.getD_cons_succ, show p + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
  by_cases hp : p + 1 ≤ B * (m + 1)
  · simp only [hp, if_true]
    have hb : p / (m + 1) < B := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hr : p % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
    rw [List.getD_append _ _ _ _ (by rw [hlen]; omega)]
    conv_lhs => rw [← Nat.div_add_mod p (m + 1), Nat.mul_comm]
    rw [flatMap_uniform_getD B (m + 1) _ (fun b => blockW_length m (β b) (ls b)) hb hr]
    simp only [blockW]
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp [show p % (m + 1) = m by omega]
  · simp only [hp, if_false]
    rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
    by_cases hp' : p + 1 = B * (m + 1) + 1
    · simp [hp', show p - B * (m + 1) = 0 by omega]
    · simp only [hp', if_false]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl

lemma encW_bit (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) {b r : ℕ} (hb : b < B)
    (hr : r < m) : (encW m B β ls).getD (1 + b * (m + 1) + r) 0 = bitC k St r (β b r) := by
  rw [encW_getD]
  have h1 : (1 + b * (m + 1) + r - 1) % (m + 1) = r := by
    rw [show 1 + b * (m + 1) + r - 1 = r + (m + 1) * b by ring_nf; omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : (1 + b * (m + 1) + r - 1) / (m + 1) = b := by
    rw [show 1 + b * (m + 1) + r - 1 = r + (m + 1) * b by ring_nf; omega,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  have h3 : 1 + b * (m + 1) + r ≤ B * (m + 1) := by nlinarith
  simp [h1, h2, h3, hr]

lemma encW_letter (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) {b : ℕ} (hb : b < B) :
    (encW m B β ls).getD (1 + b * (m + 1) + m) 0 = code k St (ls b) := by
  rw [encW_getD]
  have h1 : (1 + b * (m + 1) + m - 1) % (m + 1) = m := by
    rw [show 1 + b * (m + 1) + m - 1 = m + (m + 1) * b by ring_nf; omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : (1 + b * (m + 1) + m - 1) / (m + 1) = b := by
    rw [show 1 + b * (m + 1) + m - 1 = m + (m + 1) * b by ring_nf; omega,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp
  have h3 : 1 + b * (m + 1) + m ≤ B * (m + 1) := by nlinarith
  simp [h1, h2, h3]

lemma encW_first (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) :
    (encW m B β ls).getD 0 0 = hashC := by simp [encW]

lemma encW_last (m B : ℕ) (β : ℕ → ℕ → Bool) (ls : ℕ → Letter k St) :
    (encW m B β ls).getD (B * (m + 1) + 1) 0 = hashC := by
  rw [encW_getD]; simp

/-- A position holding a bit `r`. -/
lemma encW_pos_bit {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St} {p r : ℕ} {x : Bool}
    (hr : r < m) (h : (encW m B β ls).getD p 0 = bitC k St r x) :
    ∃ b < B, p = 1 + b * (m + 1) + r ∧ x = β b r := by
  rw [encW_getD] at h
  split_ifs at h with h0 h1 h2 h3
  · exact absurd h (hashC_ne_bitC _ _)
  · obtain ⟨h4, h5⟩ := bitC_inj h
    refine ⟨(p - 1) / (m + 1), ?_, ?_, h5.symm.trans (by rw [h4])⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    · have := Nat.div_add_mod' (p - 1) (m + 1)
      omega
  · exact absurd h (code_ne_bitC _ _ _)
  · exact absurd h (hashC_ne_bitC _ _)
  · simp only [bitC] at h; omega

/-- A position holding a letter. -/
lemma encW_pos_letter {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St} {p : ℕ}
    {l : Letter k St} (h : (encW m B β ls).getD p 0 = code k St l) :
    ∃ b < B, p = 1 + b * (m + 1) + m ∧ l = ls b := by
  rw [encW_getD] at h
  split_ifs at h with h0 h1 h2 h3
  · exact absurd h (hashC_ne_code _)
  · exact absurd h.symm (code_ne_bitC _ _ _)
  · refine ⟨(p - 1) / (m + 1), ?_, ?_, (code_inj h).symm⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    · have := Nat.div_add_mod' (p - 1) (m + 1)
      have hm : (p - 1) % (m + 1) = m := by
        have := Nat.mod_lt (p - 1) (show m + 1 > 0 by omega); omega
      omega
  · exact absurd h (hashC_ne_code _)
  · have := two_le_code l; omega

lemma encW_pos_lset {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St} {p : ℕ}
    {P : Letter k St → Prop} (h : (encW m B β ls).getD p 0 ∈ lset P) :
    ∃ b < B, p = 1 + b * (m + 1) + m ∧ P (ls b) := by
  obtain ⟨l, hl, he⟩ := mem_lset.mp h
  obtain ⟨b, hb, hp, rfl⟩ := encW_pos_letter he.symm
  exact ⟨b, hb, hp, hl⟩

lemma encW_pos_bitAt {m B : ℕ} {β : ℕ → ℕ → Bool} {ls : ℕ → Letter k St} {p r : ℕ}
    (hr : r < m) (h : (encW m B β ls).getD p 0 ∈ bitAt (k := k) (St := St) r) :
    ∃ b < B, p = 1 + b * (m + 1) + r := by
  obtain ⟨x, hx⟩ := mem_bitAt.mp h
  obtain ⟨b, hb, hp, -⟩ := encW_pos_bit hr hx
  exact ⟨b, hb, hp⟩

/-- The counter of block `b`. -/
def ctr (m : ℕ) (β : ℕ → ℕ → Bool) (b : ℕ) : ℕ := bval (β b) m

end Proof
