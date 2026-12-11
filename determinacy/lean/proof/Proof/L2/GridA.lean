import Proof.L2.Defs

/-!
# The grid in a finite model (Section VII, Step 2)

Every square rule belongs to `gridRules`; in a green graph satisfying the grid rules, two
αβ-paths of different lengths with common ends span a grid whose north-western square creates a
1-2 pattern.
-/

set_option linter.unusedSectionVars false

namespace L2

open Green Rainworm RSym

theorem blab_odd {k : ℕ} (h : k % 2 = 1) : blab k = beta1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [blab]; rw [if_pos (by omega)]

theorem blab_even {k : ℕ} (h : k % 2 = 0) (h0 : k ≠ 0) : blab k = beta0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [blab]; rw [if_neg (by omega)]

theorem dec_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  simp [h]

theorem dir_ite {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a b : Dir) :
    (if p then a else b) = (if q then a else b) := by
  by_cases hp : p <;> simp [hp, h.1, h.2] <;> simp_all

theorem irule_mem (k Θ Ω X Y : Bool) : irule k Θ Ω X Y ∈ gridRules :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨k, mem_bools k, List.mem_flatMap.2 ⟨Θ, mem_bools Θ,
      List.mem_flatMap.2 ⟨Ω, mem_bools Ω, List.mem_flatMap.2 ⟨X, mem_bools X,
        List.mem_map.2 ⟨Y, mem_bools Y, rfl⟩⟩⟩⟩⟩)))

theorem srule_mem (k a X : Bool) (h : (k = true ∧ X = false) ∨ (k = false ∧ a = false)) :
    srule k a X ∈ gridRules := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.2 ⟨a, mem_bools a, rfl⟩))))
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.2 ⟨X, mem_bools X, rfl⟩))))

theorem erule_mem (k a X : Bool) (h : (k = true ∧ X = false) ∨ (k = false ∧ a = false)) :
    erule k a X ∈ gridRules := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.2 ⟨a, mem_bools a, rfl⟩)))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.2 ⟨X, mem_bools X, rfl⟩)))

macro "fld" : tactic => `(tactic| first
  | rfl
  | trivial
  | (exact dec_eq (by omega))
  | (simp only [decide_eq_false_iff_not, decide_eq_true_eq]; done)
  | (simp only [decide_eq_false_iff_not, decide_eq_true_eq]; omega)
  | (split_ifs <;> first | rfl | (exfalso; simp_all only [decide_eq_true_eq, decide_eq_false_iff_not]; done) | (exfalso; simp_all only [decide_eq_true_eq, decide_eq_false_iff_not]; omega)))

theorem sqRule_mem {m m' i j : ℕ} (hm : m % 2 = 1) (hm' : m' % 2 = 1) (h3 : 3 ≤ m) (h3' : 3 ≤ m')
    (hi : i < m') (hj : j < m) : sqRule m m' i j ∈ gridRules := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
  · -- trigger
    have e : sqRule m m' 0 0 = trigger := by
      simp only [sqRule, labS, labE, labW, labN, trigger, if_true]
      rw [blab_even (by omega) (by omega), blab_even (by omega) (by omega)]
      have e1 : vlab m (0 + 1) 0 = ⟨.n, false, true, true⟩ := by
        unfold vlab; congr 1 <;> fld
      have e2 : hlab m' 0 (0 + 1) = ⟨.w, false, true, true⟩ := by
        unfold hlab; congr 1 <;> fld
      rw [e1, e2]; rfl
    rw [e]; simp [gridRules]
  · -- eastern strip
    have e : sqRule m m' 0 j = erule (decide (j % 2 = 0)) (decide (j = m - 1)) (decide (j = 1)) := by
      have e1 : hlab m' 0 j = ⟨dS (decide (j % 2 = 0)), false, decide (j = 1), true⟩ := by
        unfold hlab dS; congr 1 <;> fld
      have e2 : vlab m (0 + 1) j = ⟨dW (decide (j % 2 = 0)), decide (j = m - 1), decide (j = 1),
          false⟩ := by
        unfold vlab dW; congr 1 <;> fld
      have e3 : hlab m' 0 (j + 1) = ⟨dN (decide (j % 2 = 0)), false, false, true⟩ := by
        unfold hlab dN; congr 1 <;> fld
      have e4 : blab (m - 1 - j) = (if decide (j % 2 = 0) then
          (if decide (j = m - 1) then alpha else beta0) else beta1) := by
        rcases Nat.mod_two_eq_zero_or_one j with hp | hp
        · rcases eq_or_ne j (m - 1) with he | he
          · rw [show m - 1 - j = 0 by omega, if_pos (by simpa using hp), if_pos (by simpa using he)]
            rfl
          · rw [blab_even (by omega) (by omega), if_pos (by simpa using hp),
              if_neg (by simpa using he)]
        · rw [blab_odd (by omega), if_neg (by simp; omega)]
      simp only [sqRule, labS, labE, labW, labN, erule, if_true, if_neg (show j ≠ 0 by omega),
        Nat.zero_add] at e1 e2 e3 ⊢
      rw [e1, e2, e3, e4]
    rw [e]; refine erule_mem _ _ _ ?_
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · left; simp [h]; omega
    · right; simp [h]; omega
  · -- southern strip
    have e : sqRule m m' i 0 = srule (decide (i % 2 = 0)) (decide (i = m' - 1)) (decide (i = 1)) := by
      have e1 : vlab m i 0 = ⟨dE (decide (i % 2 = 0)), false, decide (i = 1), true⟩ := by
        unfold vlab dE; congr 1 <;> fld
      have e2 : vlab m (i + 1) 0 = ⟨dW (decide (i % 2 = 0)), false, false, true⟩ := by
        unfold vlab dW; congr 1 <;> fld
      have e3 : hlab m' i (0 + 1) = ⟨dN (decide (i % 2 = 0)), decide (i = m' - 1), decide (i = 1),
          false⟩ := by
        unfold hlab dN; congr 1 <;> fld
      have e4 : blab (m' - 1 - i) = (if decide (i % 2 = 0) then
          (if decide (i = m' - 1) then alpha else beta0) else beta1) := by
        rcases Nat.mod_two_eq_zero_or_one i with hp | hp
        · rcases eq_or_ne i (m' - 1) with he | he
          · rw [show m' - 1 - i = 0 by omega, if_pos (by simpa using hp), if_pos (by simpa using he)]
            rfl
          · rw [blab_even (by omega) (by omega), if_pos (by simpa using hp),
              if_neg (by simpa using he)]
        · rw [blab_odd (by omega), if_neg (by simp; omega)]
      simp only [sqRule, labS, labE, labW, labN, srule, if_true, if_neg (show i ≠ 0 by omega),
        Nat.add_zero] at e1 e2 e3 ⊢
      rw [e1, e2, e3, e4]
    rw [e]; refine srule_mem _ _ _ ?_
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · left; simp [h]; omega
    · right; simp [h]; omega
  · -- interior
    have e : sqRule m m' i j = irule (decide ((i + j) % 2 = 0)) (decide (i = m' - 1))
        (decide (j = m - 1)) (decide (i = j ∨ i + 1 = j)) (decide (i = j ∨ i = j + 1)) := by
      have e1 : hlab m' i j = ⟨dS (decide ((i + j) % 2 = 0)), decide (i = m' - 1),
          decide (i = j ∨ i + 1 = j), false⟩ := by
        unfold hlab dS; congr 1 <;> fld
      have e2 : vlab m i j = ⟨dE (decide ((i + j) % 2 = 0)), decide (j = m - 1),
          decide (i = j ∨ i = j + 1), false⟩ := by
        unfold vlab dE; congr 1 <;> fld
      have e3 : vlab m (i + 1) j = ⟨dW (decide ((i + j) % 2 = 0)), decide (j = m - 1),
          decide (i = j ∨ i + 1 = j), false⟩ := by
        unfold vlab dW; congr 1 <;> fld
      have e4 : hlab m' i (j + 1) = ⟨dN (decide ((i + j) % 2 = 0)), decide (i = m' - 1),
          decide (i = j ∨ i = j + 1), false⟩ := by
        unfold hlab dN; congr 1 <;> fld
      simp only [sqRule, labS, labE, labW, labN, irule, if_neg (show i ≠ 0 by omega),
        if_neg (show j ≠ 0 by omega)]
      rw [e1, e2, e3, e4]
    rw [e]; exact irule_mem _ _ _ _ _

theorem par_blab (p : ℕ) : par (blab p) = decide (p % 2 = 1) := by
  rcases p with _ | p
  · rfl
  · simp only [blab]
    split_ifs with h <;> simp [par] <;> omega

/-! ## Building the grid -/

section Build

variable {V : Type} (G : GG V)

/-- An αβ-path `q 0, …, q m`. -/
def ABPath (q : ℕ → V) (m : ℕ) : Prop := ∀ j < m, EdgePG G (blab j) (q j) (q (j + 1))

variable (m m' : ℕ)

/-- The two input edges of the square `(i,j)`. -/
def SqIn (i j : ℕ) (SE SW NE : V) : Prop :=
  G (some (labS m m' i j)) (ed (decide ((i + j) % 2 = 0)) SE SW).1
      (ed (decide ((i + j) % 2 = 0)) SE SW).2 ∧
    G (some (labE m m' i j)) (ed (decide ((i + j) % 2 = 0)) SE NE).1
      (ed (decide ((i + j) % 2 = 0)) SE NE).2

/-- The two output edges of the square `(i,j)`. -/
def SqOut (i j : ℕ) (NW SW NE : V) : Prop :=
  G (some (labW m i j)) (ed (decide ((i + j) % 2 = 0)) NW SW).1
      (ed (decide ((i + j) % 2 = 0)) NW SW).2 ∧
    G (some (labN m' i j)) (ed (decide ((i + j) % 2 = 0)) NW NE).1
      (ed (decide ((i + j) % 2 = 0)) NW NE).2

open Classical in
/-- The vertices of the grid. -/
noncomputable def gv (q q' : ℕ → V) (d : V) : ℕ → ℕ → V
  | 0, j => q (m - j)
  | i + 1, 0 => q' (m' - (i + 1))
  | i + 1, j + 1 =>
    if h : ∃ w, SqOut G m m' i j w (gv q q' d (i + 1) j) (gv q q' d i (j + 1)) then h.choose
    else d
termination_by i j => i + j

variable {G m m'}

theorem sqOut_of_sqIn {q q' : ℕ → V} {d : V} (hR : ∀ r ∈ gridRules, r.Sat G)
    (hm : m % 2 = 1) (hm' : m' % 2 = 1) (h3 : 3 ≤ m) (h3' : 3 ≤ m') {i j : ℕ} (hi : i < m')
    (hj : j < m) (h : SqIn G m m' i j (gv G m m' q q' d i j) (gv G m m' q q' d (i + 1) j)
      (gv G m m' q q' d i (j + 1))) :
    SqOut G m m' i j (gv G m m' q q' d (i + 1) (j + 1)) (gv G m m' q q' d (i + 1) j)
      (gv G m m' q q' d i (j + 1)) := by
  have hr := hR _ (sqRule_mem hm hm' h3 h3' hi hj)
  have hex : ∃ w, SqOut G m m' i j w (gv G m m' q q' d (i + 1) j) (gv G m m' q q' d i (j + 1)) :=
    (hr _ _).1 ⟨_, h.1, h.2⟩
  rw [gv, dif_pos hex]
  exact hex.choose_spec

theorem sqIn_all {q q' : ℕ → V} {d : V} (hR : ∀ r ∈ gridRules, r.Sat G)
    (hm : m % 2 = 1) (hm' : m' % 2 = 1) (h3 : 3 ≤ m) (h3' : 3 ≤ m')
    (hq : ABPath G q m) (hq' : ABPath G q' m') (hend : q m = q' m') :
    ∀ n i j, i + j = n → i < m' → j < m →
      SqIn G m m' i j (gv G m m' q q' d i j) (gv G m m' q q' d (i + 1) j)
        (gv G m m' q q' d i (j + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i j hn hi hj
  constructor
  · -- the southern edge
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have e1 : gv G m m' q q' d i 0 = q' (m' - 1 - i + 1) := by
        rcases i with _ | i
        · simp only [gv, Nat.sub_zero]; rw [hend]; congr 1; omega
        · simp only [gv]; congr 1; omega
      have e2 : gv G m m' q q' d (i + 1) 0 = q' (m' - 1 - i) := by
        simp only [gv]; congr 1; omega
      have := hq' (m' - 1 - i) (by omega)
      simp only [EdgePG, par_blab] at this
      rw [e1, e2]
      simp only [labS, if_true]
      have hk : decide ((i + 0) % 2 = 0) = !decide ((m' - 1 - i) % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega
      rw [hk]; exact this
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hout := sqOut_of_sqIn hR hm hm' h3 h3' hi (by omega)
        (ih (i + j') (by omega) i j' rfl hi (by omega))
      have := hout.2
      have el : labN m' i j' = labS m m' i (j' + 1) := by simp [labN, labS]
      rw [el, ed_flip] at this
      have hk : (!decide ((i + j') % 2 = 0)) = decide ((i + (j' + 1)) % 2 = 0) := by
        rcases Nat.mod_two_eq_zero_or_one (i + j') with h | h <;> simp [h] <;> omega
      rw [hk] at this; exact this
  · -- the eastern edge
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have e1 : gv G m m' q q' d 0 j = q (m - 1 - j + 1) := by
        simp only [gv]; congr 1; omega
      have e2 : gv G m m' q q' d 0 (j + 1) = q (m - 1 - j) := by
        simp only [gv]; congr 1; omega
      have := hq (m - 1 - j) (by omega)
      simp only [EdgePG, par_blab] at this
      rw [e1, e2]
      simp only [labE, if_true]
      have hk : decide ((0 + j) % 2 = 0) = !decide ((m - 1 - j) % 2 = 1) := by
        rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h] <;> omega
      rw [hk]; exact this
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hout := sqOut_of_sqIn hR hm hm' h3 h3' (by omega) hj
        (ih (i' + j) (by omega) i' j rfl (by omega) hj)
      have := hout.1
      have el : labW m i' j = labE m m' (i' + 1) j := by simp [labW, labE]
      rw [el, ed_flip] at this
      have hk : (!decide ((i' + j) % 2 = 0)) = decide ((i' + 1 + j) % 2 = 0) := by
        rcases Nat.mod_two_eq_zero_or_one (i' + j) with h | h <;> simp [h] <;> omega
      rw [hk] at this; exact this

/-- **(A2-grid)**: two αβ-paths of different lengths with common ends give a 1-2 pattern. -/
theorem pattern12_of_paths (hR : ∀ r ∈ gridRules, r.Sat G) {q q' : ℕ → V}
    (hm : m % 2 = 1) (hm' : m' % 2 = 1) (h3 : 3 ≤ m) (h3' : 3 ≤ m') (hne : m ≠ m')
    (hq : ABPath G q m) (hq' : ABPath G q' m') (h0 : q 0 = q' 0) (hend : q m = q' m') :
    Pattern12 G := by
  have hin := sqIn_all (d := q 0) hR hm hm' h3 h3' hq hq' hend _ (m' - 1) (m - 1) rfl
    (by omega) (by omega)
  have hout := sqOut_of_sqIn hR hm hm' h3 h3' (by omega) (by omega) hin
  have hk : decide ((m' - 1 + (m - 1)) % 2 = 0) = true := by simp; omega
  simp only [SqOut, hk, ed, if_true] at hout
  have e1 : labW m (m' - 1) (m - 1) = 1 := by
    have : vlab m (m' - 1 + 1) (m - 1) = g1 := by
      unfold vlab g1; congr 1 <;> fld
    simp [labW, this, glab]
  have e2 : labN m' (m' - 1) (m - 1) = 2 := by
    have : hlab m' (m' - 1) (m - 1 + 1) = g2 := by
      unfold hlab g2; congr 1 <;> fld
    simp [labN, this, glab, g1, g2]
  rw [e1, e2] at hout
  exact ⟨_, _, _, hout.1, hout.2⟩

end Build

end L2
