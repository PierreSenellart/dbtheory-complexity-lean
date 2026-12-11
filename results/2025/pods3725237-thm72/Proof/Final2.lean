import Proof.Final1

/-!
# The languages of the atoms of the represented query
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] (m : A) (hm : ∀ a : A, m ≤ a)
  [Fintype (Out A)] [Nonempty (Out A)]

/-- The numbering of the letters. -/
noncomputable def num (l : Letter A) : ℕ := letterVal (nL (Out A)) (mk (lam m l))

omit [Language.wtile.Structure A] [LinearOrder A] [Fintype (Out A)] [Nonempty (Out A)] in
theorem lam_inj {l l' : Letter A} (h : lam m l = lam m l') : l = l' := by
  cases l <;> cases l' <;> simp_all [lam]

include hm

theorem letter_lam {l : Letter A} (hl : Real l) : CVLetter (mk (lam m l) : Out A) :=
  (letter_iff m hm _).mpr ⟨l, hl, rfl⟩

theorem num_inj {l l' : Letter A} (hl : Real l) (hl' : Real l') (h : num m l = num m l') :
    l = l' :=
  lam_inj m (mk_inj (letterVal_inj before_irrefl before_trans (before_total m hm)
    (letter_lam m hm hl) (letter_lam m hm hl') h))

theorem num_lt {l : Letter A} (hl : Real l) : num m l < nL (Out A) :=
  letterVal_lt_nL before_irrefl before_trans (letter_lam m hm hl)

/-- The shape automaton, accepting only when the order is linear. -/
def shapeLin : NFA (Letter A) (KS A) :=
  { shapeNFA' (tsysOf A) with accept := {s | s = .kF ∧ IsLinOrd (WTLe (A := A))} }

theorem lang_K (w : List ℕ) : w ∈ (EN (mk (.at .K, m) : Out A)).accepts ↔
    ∃ w' ∈ (shapeLin (A := A)).accepts, (∀ l ∈ w', Real l) ∧ w = w'.map (num m) := by
  refine accepts_image _ Real (num m) (fun l l' => num_inj m hm) (fun s => mk (encK m s))
    (fun s s' h => ?_) _ (fun s c s' => ?_) (fun s => ?_) (fun s => ?_) w
  · have := mk_inj h
    cases s <;> cases s' <;> simp_all [encK]
  · simp only [EN, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, htr, hz⟩
      obtain ⟨s0, l0, s0', rfl, rfl, hr, rfl, hst⟩ := (trans_K m hm s z s').mp htr
      exact ⟨s0, l0, s0', rfl, hr, hz, rfl, hst⟩
    · rintro ⟨s0, l, s0', rfl, hr, hc, rfl, hst⟩
      exact ⟨_, (trans_K m hm _ _ _).mpr ⟨s0, l, s0', rfl, rfl, hr, rfl, hst⟩, hc⟩
  · simp only [EN, Set.mem_ofPred_eq, init_K m hm]
    simp [shapeLin, shapeNFA']
  · simp only [EN, Set.mem_ofPred_eq, final_K m hm]
    simp [shapeLin, and_comm]

theorem lang_O {a : ATg} {c : Letter A} (hc : (a = .A ∧ c = .ma) ∨ (a = .B ∧ c = .mb))
    (w : List ℕ) : w ∈ (EN (mk (.at a, m) : Out A)).accepts ↔
    ∃ w' ∈ (oneNFA c).accepts, (∀ l ∈ w', Real l) ∧ w = w'.map (num m) := by
  have ha : a = .A ∨ a = .B := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  refine accepts_image _ Real (num m) (fun l l' => num_inj m hm) (fun s => mk (encO m s))
    (fun s s' h => ?_) _ (fun s c s' => ?_) (fun s => ?_) (fun s => ?_) w
  · have := mk_inj h
    cases s <;> cases s' <;> simp_all [encO]
  · simp only [EN, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, htr, hz⟩
      obtain ⟨s0, l0, s0', rfl, rfl, hr, rfl, hst⟩ := (trans_O m hm hc s z s').mp htr
      exact ⟨s0, l0, s0', rfl, hr, hz, rfl, hst⟩
    · rintro ⟨s0, l, s0', rfl, hr, hc', rfl, hst⟩
      exact ⟨_, (trans_O m hm hc _ _ _).mpr ⟨s0, l, s0', rfl, rfl, hr, rfl, hst⟩, hc'⟩
  · simp only [EN, Set.mem_ofPred_eq, init_O m hm ha]
    simp [oneNFA]
  · simp only [EN, Set.mem_ofPred_eq, final_O m hm ha]
    simp [oneNFA]

omit hm [Language.wtile.Structure A] [LinearOrder A] [Fintype (Out A)] [Nonempty (Out A)] in
theorem encL_inj {s s' : LS A} (h : encL m s = encL m s') : s = s' := by
  rcases s with x | ((x | x | x | x | x | x | x) | x) <;>
    rcases s' with y | ((y | y | y | y | y | y | y) | y) <;> cases x <;> cases y <;>
    simp_all [encL, encErr, encV, encInc, encHor, encFst, encLst, encSt, encAcc, encBot, encMc]

theorem lang_L {a : ATg} {j : Option A} {pa : A}
    (hj : (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa))
    (w : List ℕ) : w ∈ (EN (mk (.at a, pa) : Out A)).accepts ↔
    ∃ w' ∈ (lNFA (tsysOf A) j).accepts, (∀ l ∈ w', Real l) ∧ w = w'.map (num m) := by
  refine accepts_image _ Real (num m) (fun l l' => num_inj m hm) (fun s => mk (encL m s))
    (fun s s' h => encL_inj m (mk_inj h)) _ (fun s c s' => ?_) (fun s => ?_) (fun s => ?_) w
  · simp only [EN, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, htr, hz⟩
      obtain ⟨s0, l0, s0', rfl, rfl, hr, rfl, hst⟩ := (trans_L m hm hj s z s').mp htr
      exact ⟨s0, l0, s0', rfl, hr, hz, rfl, hst⟩
    · rintro ⟨s0, l, s0', rfl, hr, hc', rfl, hst⟩
      exact ⟨_, (trans_L m hm hj _ _ _).mpr ⟨s0, l, s0', rfl, rfl, hr, rfl, hst⟩, hc'⟩
  · simp only [EN, Set.mem_ofPred_eq, init_L m hm hj]
  · simp only [EN, Set.mem_ofPred_eq, final_L m hm hj]

end VM
