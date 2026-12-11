import Mathlib

/-! # Bi-infinite walks from lassos -/

namespace Proof.Mem

theorem rtg_seq {α : Type*} {S : α → α → Prop} {x y : α} (h : Relation.ReflTransGen S x y) :
    ∃ n : ℕ, ∃ p : ℕ → α, p 0 = x ∧ p n = y ∧ ∀ i < n, S (p i) (p (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail z w _ hzy ih =>
    obtain ⟨n, p, h0, hn, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then p i else w, by simpa using h0, by simp, ?_⟩
    intro i hi
    by_cases h : i + 1 ≤ n
    · simp only [h, if_true, show i ≤ n by omega]; exact hs i (by omega)
    · have : i = n := by omega
      subst this
      simp only [le_refl, if_true, show ¬ i + 1 ≤ i by omega, if_false]
      rw [hn]; exact hzy

/-- An infinite backward walk into a node on a cycle. -/
theorem backward_walk {α : Type*} {S : α → α → Prop} {a c : α} (hac : S a c)
    (hca : Relation.ReflTransGen S c a) :
    ∃ B : ℕ → α, B 0 = a ∧ (∀ k, S (B (k + 1)) (B k)) := by
  let Z := {x | Relation.ReflTransGen S a x ∧ Relation.ReflTransGen S x a}
  have hpred : ∀ x ∈ Z, ∃ y ∈ Z, S y x := by
    rintro x ⟨hax, hxa⟩
    rcases Relation.ReflTransGen.cases_tail hax with rfl | ⟨y, hay, hyx⟩
    · rcases Relation.ReflTransGen.cases_tail hca with rfl | ⟨y, hcy, hya⟩
      · exact ⟨_, ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, hac⟩
      · exact ⟨y, ⟨Relation.ReflTransGen.head hac hcy, Relation.ReflTransGen.single hya⟩, hya⟩
    · exact ⟨y, ⟨hay, Relation.ReflTransGen.head hyx hxa⟩, hyx⟩
  choose pr hprZ hprS using hpred
  let pz : Z → Z := fun x => ⟨pr x.1 x.2, hprZ x.1 x.2⟩
  have ha : a ∈ Z := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  refine ⟨fun k => (pz^[k] ⟨a, ha⟩).1, rfl, fun k => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hprS _ _

/-- An infinite forward walk from a node on a cycle, staying on the cycle. -/
theorem forward_walk {α : Type*} {S : α → α → Prop} {b e : α} (hbe : S b e)
    (heb : Relation.ReflTransGen S e b) :
    ∃ F : ℕ → α, F 0 = b ∧ (∀ k, S (F k) (F (k + 1))) ∧
      ∀ k, Relation.ReflTransGen S b (F k) := by
  let Z := {x | Relation.ReflTransGen S b x ∧ Relation.ReflTransGen S x b}
  have hsucc : ∀ x ∈ Z, ∃ y ∈ Z, S x y := by
    rintro x ⟨hbx, hxb⟩
    rcases Relation.ReflTransGen.cases_head hxb with rfl | ⟨y, hxy, hyb⟩
    · exact ⟨e, ⟨Relation.ReflTransGen.single hbe, heb⟩, hbe⟩
    · exact ⟨y, ⟨hbx.tail hxy, hyb⟩, hxy⟩
  choose sc hscZ hscS using hsucc
  let sz : Z → Z := fun x => ⟨sc x.1 x.2, hscZ x.1 x.2⟩
  have hb : b ∈ Z := ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  refine ⟨fun k => (sz^[k] ⟨b, hb⟩).1, rfl, fun k => ?_, fun k => (sz^[k] ⟨b, hb⟩).2.1⟩
  simp only [Function.iterate_succ_apply']
  exact hscS _ _

theorem rtg_mono {α : Type*} {S : α → α → Prop} (h : α → ℕ) (hmono : ∀ x y, S x y → h x ≤ h y)
    {x y : α} (hxy : Relation.ReflTransGen S x y) : h x ≤ h y := by
  induction hxy with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (hmono _ _ hs)

theorem walk_mono {α : Type*} {S : α → α → Prop} (h : α → ℕ)
    (hmono : ∀ x y, S x y → h x ≤ h y) (g : ℤ → α) (hg : ∀ t, S (g t) (g (t + 1)))
    {s s' : ℤ} (hss : s ≤ s') : h (g s) ≤ h (g s') := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s' = s + n := ⟨(s' - s).toNat, by omega⟩
  clear hss
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have := hmono _ _ (hg (s + n))
    rwa [show s + ((n + 1 : ℕ) : ℤ) = s + n + 1 by push_cast; ring]

/-- **Lassos give bi-infinite walks** whose potential grows from `0` to `M` by unit steps. -/
theorem biwalk {α : Type*} (S : α → α → Prop) (h : α → ℕ) (M : ℕ) (hM : 0 < M)
    (hS : ∀ x y, S x y → (h y = h x + 1 ∧ h x < M) ∨ (h x = 0 ∧ h y = 0) ∨ (h x = M ∧ h y = M))
    {a b c e : α} (ha : h a = 0) (hb : h b = M) (hac : S a c)
    (hca : Relation.ReflTransGen S c a) (hab : Relation.ReflTransGen S a b) (hbe : S b e)
    (heb : Relation.ReflTransGen S e b) :
    ∃ g : ℤ → α, (∀ t, S (g t) (g (t + 1))) ∧
      (∀ t, t ≤ 0 → h (g t) = 0) ∧ (∀ t : ℕ, t ≤ M → h (g t) = t) ∧
      (∀ t : ℤ, M ≤ t → h (g t) = M) := by
  have hmono : ∀ x y, S x y → h x ≤ h y := by
    intro x y hxy; rcases hS x y hxy with h1 | h1 | h1 <;> omega
  have hle : ∀ x y, S x y → h y ≤ M := by
    intro x y hxy; rcases hS x y hxy with h1 | h1 | h1 <;> omega
  obtain ⟨B, B0, Bs⟩ := backward_walk hac hca
  obtain ⟨F, F0, Fs, Fr⟩ := forward_walk hbe heb
  obtain ⟨n, p, p0, pn, ps⟩ := rtg_seq hab
  have hF : ∀ k, h (F (k + 1)) = M := fun k => by
    have := rtg_mono h hmono (Fr (k + 1)); have := hle _ _ (Fs k); omega
  let G : ℤ → α := fun t =>
    if 0 ≤ t then (if t ≤ n then p t.toNat else F (t.toNat - n)) else B (-t).toNat
  have hGneg : ∀ k : ℕ, G (-((k + 1 : ℕ) : ℤ)) = B (k + 1) := by
    intro k
    simp only [G]
    rw [if_neg (by omega)]
    congr 1; try omega
  have hGpath : ∀ i : ℕ, i ≤ n → G i = p i := by
    intro i hi
    simp only [G]
    rw [if_pos (by omega), if_pos (by omega)]
    simp
  have hGF : ∀ k : ℕ, G ((n + k : ℕ) : ℤ) = F k := by
    intro k
    rcases k with _ | k
    · rw [Nat.add_zero, hGpath n le_rfl, pn, F0]
    · simp only [G]
      rw [if_pos (by omega), if_neg (by omega)]
      congr 1; try omega
  have hG : ∀ t, S (G t) (G (t + 1)) := by
    intro t
    rcases le_or_gt 0 t with h1 | h1
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, t = i := ⟨t.toNat, by omega⟩
      rcases Nat.lt_or_ge i n with h2 | h2
      · rw [hGpath i h2.le, show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
          hGpath (i + 1) h2]
        exact ps i h2
      · obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
        rw [hGF k, show ((n + k : ℕ) : ℤ) + 1 = ((n + (k + 1) : ℕ) : ℤ) by push_cast; ring,
          hGF (k + 1)]
        exact Fs k
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = -((k + 1 : ℕ) : ℤ) := ⟨(-t - 1).toNat, by omega⟩
      rw [hGneg k]
      rcases k with _ | k
      · rw [show -(((0 + 1 : ℕ)) : ℤ) + 1 = ((0 : ℕ) : ℤ) by push_cast; try ring,
          hGpath 0 (Nat.zero_le _), p0, ← B0]
        exact Bs 0
      · rw [show -(((k + 1 + 1 : ℕ)) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, hGneg k]
        exact Bs (k + 1)
  have hex : ∃ s : ℕ, h (G (s + 1)) ≠ 0 := by
    refine ⟨n, ?_⟩
    have := hGF 1
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring] at this
    rw [this, hF 0]; omega
  classical
  obtain ⟨s0, hs0, hmin⟩ : ∃ s0 : ℕ, h (G (s0 + 1)) ≠ 0 ∧ ∀ s < s0, h (G (s + 1)) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => by
      have := Nat.find_min hex hs; push Not at this; exact this⟩
  have hs0' : h (G s0) = 0 := by
    rcases Nat.eq_zero_or_pos s0 with h0 | h0
    · subst h0
      have := hGpath 0 (Nat.zero_le _)
      rw [this, p0, ha]
    · have := hmin (s0 - 1) (by omega)
      rwa [show ((s0 - 1 : ℕ) : ℤ) + 1 = s0 by omega] at this
  have hs1 : h (G (s0 + 1)) = 1 := by
    rcases hS _ _ (hG s0) with h1 | h1 | h1 <;> omega
  have hmid : ∀ t : ℕ, t ≤ M → h (G (t + s0)) = t := by
    intro t ht
    induction t with
    | zero => simpa using hs0'
    | succ t ih =>
      rcases t with _ | t
      · simpa [add_comm] using hs1
      · have ih' := ih (by omega)
        have := hS _ _ (hG ((t + 1 : ℕ) + s0))
        rw [show ((t + 1 : ℕ) : ℤ) + s0 + 1 = ((t + 1 + 1 : ℕ) : ℤ) + s0 by push_cast; ring] at this
        omega
  refine ⟨fun t => G (t + s0), fun t => by
    have := hG (t + s0); rwa [show t + s0 + 1 = t + 1 + s0 by ring] at this, ?_, hmid, ?_⟩
  · intro t ht
    show h (G (t + s0)) = 0
    have := walk_mono h hmono G hG (show t + s0 ≤ s0 by omega)
    omega
  · intro t ht
    show h (G (t + s0)) = M
    have h1 := walk_mono h hmono G hG (show (M : ℤ) + s0 ≤ t + s0 by omega)
    have h2 := hmid M le_rfl
    have h3 := hle _ _ (hG (t + s0 - 1))
    rw [show t + s0 - 1 + 1 = t + s0 by ring] at h3
    omega

end Proof.Mem
