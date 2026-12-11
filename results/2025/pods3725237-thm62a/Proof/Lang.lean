import Proof.Defs

/-!
# The languages of the automata

Declarative descriptions of the languages of `Enc.FAut` (local errors), `Enc.GAut` and
`Enc.DAut` (vertical errors).
-/

set_option linter.unusedSectionVars false

namespace Enc

open DescriptiveComplexity FirstOrder Language

/-! ### Factors by indices -/

theorem infix_iff_index {α : Type} (v u : List α) :
    v <:+: u ↔ ∃ a, a + v.length ≤ u.length ∧ ∀ j (hj : j < v.length),
      ∃ h : a + j < u.length, u[a + j] = v[j] := by
  rw [List.infix_iff_getElem?]
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k, by omega, fun j hj => ⟨by omega, ?_⟩⟩
    have := h j hj
    rw [Nat.add_comm, List.getElem?_eq_getElem (by omega)] at this
    exact Option.some_injective _ this
  · rintro ⟨a, ha, h⟩
    refine ⟨a, by omega, fun j hj => ?_⟩
    obtain ⟨h1, h2⟩ := h j hj
    rw [Nat.add_comm, List.getElem?_eq_getElem h1, h2]

/-- The factor of `u` from index `a`, of length `len`. -/
theorem infix_of_index {α : Type} (u : List α) (a len : ℕ) (h : a + len ≤ u.length) :
    (u.drop a).take len <:+: u :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem getElem_factor {α : Type} (u : List α) (a len j : ℕ) (hj : j < ((u.drop a).take len).length) :
    ((u.drop a).take len)[j] = u[a + j]'(by simp at hj; omega) := by
  simp

/-! ### Runs through a looping state -/

namespace Aut

variable {Q Λ : Type} (N : Aut Q Λ)

theorem run_loop (p : Q) (P : Λ → Prop) (E : Λ → Q → Prop)
    (hstep : ∀ x q, N.step p x q ↔ (q = p ∧ P x) ∨ E x q) :
    ∀ w q, N.Run p w q ↔ (q = p ∧ ∀ x ∈ w, P x) ∨
      ∃ w₁ x w₂ q₁, w = w₁ ++ x :: w₂ ∧ (∀ y ∈ w₁, P y) ∧ E x q₁ ∧ N.Run q₁ w₂ q
  | [], q => by
    simp only [Run, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true]
    constructor
    · rintro rfl
      exact Or.inl rfl
    · rintro (h | ⟨w₁, x, w₂, q₁, h, -⟩)
      · exact h.symm
      · exact absurd h (by simp)
  | x :: w, q => by
    constructor
    · rintro ⟨r, hs, hr⟩
      rcases (hstep x r).mp hs with ⟨hrp, hP⟩ | hE
      · rw [hrp] at hr
        rcases (run_loop p P E hstep w q).mp hr with ⟨hqp, hall⟩ | ⟨w₁, y, w₂, q₁, hw, h1, h2, h3⟩
        · exact Or.inl ⟨hqp, List.forall_mem_cons.mpr ⟨hP, hall⟩⟩
        · exact Or.inr ⟨x :: w₁, y, w₂, q₁, by rw [hw]; rfl, List.forall_mem_cons.mpr ⟨hP, h1⟩, h2, h3⟩
      · exact Or.inr ⟨[], x, w, r, rfl, by simp, hE, hr⟩
    · rintro (⟨hqp, hall⟩ | ⟨w₁, y, w₂, q₁, he, h1, h2, h3⟩)
      · have := List.forall_mem_cons.mp hall
        exact ⟨p, (hstep x p).mpr (Or.inl ⟨rfl, this.1⟩),
          (run_loop p P E hstep w q).mpr (Or.inl ⟨hqp, this.2⟩)⟩
      · rcases w₁ with _ | ⟨z, w₁⟩
        · simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨q₁, (hstep x q₁).mpr (Or.inr h2), h3⟩
        · simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have := List.forall_mem_cons.mp h1
          exact ⟨p, (hstep x p).mpr (Or.inl ⟨rfl, this.1⟩),
            (run_loop p P E hstep _ q).mpr (Or.inr ⟨w₁, y, w₂, q₁, rfl, this.2, h2, h3⟩)⟩

/-- A state that only loops. -/
theorem run_sink (p : Q) (P : Λ → Prop) (hstep : ∀ x q, N.step p x q ↔ q = p ∧ P x) :
    ∀ w q, N.Run p w q ↔ q = p ∧ ∀ x ∈ w, P x := by
  intro w q
  rw [N.run_loop p P (fun _ _ => False) (fun x q => by rw [hstep]; simp)]
  simp

end Aut

variable {A : Type} [Language.wtile.Structure A]

/-! ### Local errors -/

theorem fstep_init (x : Ltr A) (q : FSt A) :
    FStep .init x q ↔ ∃ m, q = .mid m x ∧ SStart m x := by
  cases q <;> simp [FStep, eq_comm]

theorem fstep_mid (m : Mode) (ℓ x : Ltr A) (q : FSt A) :
    FStep (.mid m ℓ) x q ↔ (q = .mid m ℓ ∧ SMid m ℓ x) ∨ (q = .final ∧ SStop m ℓ x) := by
  cases q <;> simp [FStep]
  constructor
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨⟨rfl, rfl⟩, h⟩
  · rintro ⟨⟨rfl, rfl⟩, h⟩
    exact ⟨rfl, rfl, h⟩

theorem fstep_final (x : Ltr A) (q : FSt A) : ¬FStep .final x q := by
  cases q <;> simp [FStep]

theorem frun_final : ∀ (w : List (Ltr A)) (q : FSt A), FAut.Run .final w q → w = [] ∧ q = .final
  | [], q, h => ⟨rfl, h.symm⟩
  | x :: w, q, ⟨r, hs, _⟩ => absurd hs (fstep_final x r)

/-- **The local errors** are the skip patterns `ℓ₁ X* ℓ₂`. -/
theorem facc_iff (v : List (Ltr A)) :
    FAut.Acc v ↔ ∃ m ℓ₁ w ℓ₂, v = ℓ₁ :: (w ++ [ℓ₂]) ∧ SStart m ℓ₁ ∧ (∀ x ∈ w, SMid m ℓ₁ x) ∧
      SStop m ℓ₁ ℓ₂ := by
  constructor
  · rintro ⟨p, q, rfl, rfl, hr⟩
    rcases v with _ | ⟨ℓ₁, v⟩
    · cases hr
    obtain ⟨r, hs, hr⟩ := hr
    obtain ⟨m, rfl, hst⟩ := (fstep_init ℓ₁ r).mp hs
    rcases (FAut.run_loop (.mid m ℓ₁) (SMid m ℓ₁) (fun x q => q = .final ∧ SStop m ℓ₁ x)
        (fun x q => fstep_mid m ℓ₁ x q) v .final).mp hr with ⟨h, -⟩ | ⟨w₁, x, w₂, q₁, rfl, h1, ⟨rfl, h2⟩, h3⟩
    · cases h
    · obtain ⟨rfl, -⟩ := frun_final w₂ _ h3
      exact ⟨m, ℓ₁, w₁, x, rfl, hst, h1, h2⟩
  · rintro ⟨m, ℓ₁, w, ℓ₂, rfl, h1, h2, h3⟩
    refine ⟨.init, .final, rfl, rfl, .mid m ℓ₁, (fstep_init ℓ₁ _).mpr ⟨m, rfl, h1⟩, ?_⟩
    exact (FAut.run_loop (.mid m ℓ₁) (SMid m ℓ₁) (fun x q => q = .final ∧ SStop m ℓ₁ x)
        (fun x q => fstep_mid m ℓ₁ x q) _ .final).mpr
      (Or.inr ⟨w, ℓ₂, [], .final, rfl, h2, ⟨rfl, h3⟩, rfl⟩)

/-- Local errors as factors, by indices. -/
theorem hasFactor_F_iff (u : List (Ltr A)) :
    HasFactor FAut.Acc u ↔ ∃ m a b, ∃ hab : a < b, ∃ hb : b < u.length,
      SStart m u[a] ∧ (∀ k (h1 : a < k) (h2 : k < b), SMid m u[a] u[k]) ∧ SStop m u[a] u[b] := by
  constructor
  · rintro ⟨v, hv, hacc⟩
    obtain ⟨m, ℓ₁, w, ℓ₂, rfl, h1, h2, h3⟩ := (facc_iff v).mp hacc
    obtain ⟨a, ha, hidx⟩ := (infix_iff_index _ u).mp hv
    simp only [List.length_cons, List.length_append] at ha hidx
    obtain ⟨_, e0⟩ := hidx 0 (by omega)
    obtain ⟨_, e1⟩ := hidx (w.length + 1) (by omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at e0
    simp only [List.getElem_cons_succ, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_singleton] at e1
    refine ⟨m, a, a + (w.length + 1), by omega, by omega, e0 ▸ h1, fun k hk1 hk2 => ?_, ?_⟩
    · obtain ⟨_, ek⟩ := hidx (k - a - 1 + 1) (by omega)
      have hk : a + (k - a - 1 + 1) = k := by omega
      simp only [hk, List.getElem_cons_succ] at ek
      rw [e0, ek]
      rw [List.getElem_append_left (by omega)]
      exact h2 _ (List.getElem_mem _)
    · rw [e0, e1]
      exact h3
  · rintro ⟨m, a, b, hab, hb, h1, h2, h3⟩
    refine ⟨(u.drop a).take (b - a + 1), infix_of_index u a _ (by omega), ?_⟩
    refine (facc_iff _).mpr ⟨m, u[a], ((u.drop (a + 1)).take (b - a - 1)), u[b], ?_, h1, ?_, h3⟩
    · apply List.ext_getElem
      · simp <;> omega
      · intro j hj1 hj2
        simp only [List.getElem_take, List.getElem_drop]
        rcases j with _ | j
        · simp
        · simp only [List.getElem_cons_succ]
          by_cases hj : j < b - a - 1
          · rw [List.getElem_append_left (by simp <;> omega)]
            simp only [List.getElem_take, List.getElem_drop]
            congr 1
            omega
          · have : j = b - a - 1 := by simp at hj1; omega
            subst this
            rw [List.getElem_append_right (by simp <;> omega)]
            simp only [List.length_take, List.length_drop]
            have : b - a - 1 - min (b - a - 1) (u.length - (a + 1)) = 0 := by omega
            simp only [this, List.getElem_singleton]
            congr 1
            omega
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_take, List.length_drop] at hk
      simp only [List.getElem_take, List.getElem_drop]
      exact h2 _ (by omega) (by omega)

/-! ### Vertical errors -/

/-- Exactly one row start among `w` and the tile letter whose flag is `r'`. -/
def OneRS (w : List (Ltr A)) (r' : Bool) : Prop :=
  (r' = true ∧ ∀ x ∈ w, ¬x.IsRS) ∨
    (r' = false ∧ ∃ w₁ t₂ w₂, w = w₁ ++ .tile t₂ true :: w₂ ∧ (∀ x ∈ w₁, ¬x.IsRS) ∧
      ∀ x ∈ w₂, ¬x.IsRS)

theorem gstep_p (t : A) (x : Ltr A) (q : GSt A) :
    GStep (.p t) x q ↔ (q = .p t ∧ ¬x.IsRS) ∨
      ((∃ t', x = .tile t' true) ∧ q = .p' t) ∨ (∃ t', x = .tile t' true ∧ q = .f ∧ ¬WTVert t t') := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨d, b, c⟩ <;> cases q <;>
    (try cases r) <;> simp [GStep, Ltr.IsRS, eq_comm]

theorem gstep_p' (t : A) (x : Ltr A) (q : GSt A) :
    GStep (.p' t) x q ↔ (q = .p' t ∧ ¬x.IsRS) ∨ (∃ t', x = .tile t' false ∧ q = .f ∧ ¬WTVert t t') := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨d, b, c⟩ <;> cases q <;>
    (try cases r) <;> simp [GStep, Ltr.IsRS, eq_comm]

theorem gstep_f (x : Ltr A) (q : GSt A) : GStep .f x q ↔ q = .f ∧ x.IsBit := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨d, b, c⟩ <;> cases q <;> simp [GStep, Ltr.IsBit]

theorem gstep_q0 (x : Ltr A) (q : GSt A) : GStep .q0 x q ↔ ∃ t r, x = .tile t r ∧ q = .p t := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨d, b, c⟩ <;> cases q <;> simp [GStep, eq_comm]

/-- **The tile comparison**. -/
theorem gacc_iff (v : List (Ltr A)) :
    GAut.Acc v ↔ ∃ t r w t' r' β, v = .tile t r :: (w ++ .tile t' r' :: β) ∧
      (∀ x ∈ β, x.IsBit) ∧ ¬WTVert t t' ∧ OneRS w r' := by
  have hf := fun w q => (GAut (A := A)).run_sink .f Ltr.IsBit (fun x q => gstep_f x q) w q
  have hp' := fun t => (GAut (A := A)).run_loop (.p' t) (fun x => ¬x.IsRS)
    (fun x q => ∃ t', x = .tile t' false ∧ q = .f ∧ ¬WTVert t t') (fun x q => gstep_p' t x q)
  have hp := fun t => (GAut (A := A)).run_loop (.p t) (fun x => ¬x.IsRS)
    (fun x q => ((∃ t', x = .tile t' true) ∧ q = .p' t) ∨
      (∃ t', x = .tile t' true ∧ q = .f ∧ ¬WTVert t t')) (fun x q => gstep_p t x q)
  constructor
  · rintro ⟨p, q, rfl, rfl, hr⟩
    rcases v with _ | ⟨x, v⟩
    · cases hr
    obtain ⟨r0, hs, hr⟩ := hr
    obtain ⟨t, r, rfl, rfl⟩ := (gstep_q0 x r0).mp hs
    rcases (hp t v .f).mp hr with ⟨h, -⟩ | ⟨w₁, y, w₂, q₁, rfl, h1, h2, h3⟩
    · cases h
    rcases h2 with ⟨⟨t₂, rfl⟩, rfl⟩ | ⟨t', rfl, rfl, hv⟩
    · rcases (hp' t w₂ .f).mp h3 with ⟨h, -⟩ | ⟨w₃, y, w₄, q₂, rfl, h4, ⟨t', rfl, rfl, hv⟩, h6⟩
      · cases h
      obtain ⟨-, h7⟩ := (hf w₄ .f).mp h6
      refine ⟨t, r, w₁ ++ .tile t₂ true :: w₃, t', false, w₄, by simp, h7, hv,
        Or.inr ⟨rfl, w₁, t₂, w₃, rfl, h1, h4⟩⟩
    · obtain ⟨-, h7⟩ := (hf w₂ .f).mp h3
      exact ⟨t, r, w₁, t', true, w₂, rfl, h7, hv, Or.inl ⟨rfl, h1⟩⟩
  · rintro ⟨t, r, w, t', r', β, rfl, hβ, hv, hone⟩
    refine ⟨.q0, .f, rfl, rfl, .p t, (gstep_q0 _ _).mpr ⟨t, r, rfl, rfl⟩, ?_⟩
    rcases hone with ⟨rfl, hw⟩ | ⟨rfl, w₁, t₂, w₂, rfl, h1, h2⟩
    · exact (hp t _ .f).mpr (Or.inr ⟨w, _, β, .f, rfl, hw, Or.inr ⟨t', rfl, rfl, hv⟩,
        (hf β .f).mpr ⟨rfl, hβ⟩⟩)
    · refine (hp t _ .f).mpr (Or.inr ⟨w₁, .tile t₂ true, w₂ ++ .tile t' false :: β, .p' t,
        by simp, h1, Or.inl ⟨⟨t₂, rfl⟩, rfl⟩, ?_⟩)
      exact (hp' t _ .f).mpr (Or.inr ⟨w₂, _, β, .f, rfl, h2, ⟨t', rfl, rfl, hv⟩,
        (hf β .f).mpr ⟨rfl, hβ⟩⟩)

theorem dstep_q0 (d : A) (x : Ltr A) (q : DSt) :
    DStep d .q0 x q ↔ (∃ t r, x = .tile t r) ∧ q = .q1 := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨e, b, c⟩ <;> cases q <;> simp [DStep]

theorem dstep_q1 (d : A) (x : Ltr A) (q : DSt) :
    DStep d .q1 x q ↔ (q = .q1 ∧ (x.IsBit ∧ ¬x.IsDBit d)) ∨ (∃ b c, x = .bit d b c ∧ q = .q2 b) := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨e, b, c⟩ <;> cases q <;>
    simp [DStep, Ltr.IsBit, Ltr.IsDBit, eq_comm]

theorem dstep_q2 (d : A) (b : Bool) (x : Ltr A) (q : DSt) :
    DStep d (.q2 b) x q ↔ (q = .q2 b ∧ ¬x.IsRS) ∨
      ((∃ t, x = .tile t true) ∧ (q = .q3 b ∨ q = .q4 b)) := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨e, b', c⟩ <;> cases q <;> (try cases r) <;>
    simp [DStep, Ltr.IsRS, eq_comm]

theorem dstep_q3 (d : A) (b : Bool) (x : Ltr A) (q : DSt) :
    DStep d (.q3 b) x q ↔ (q = .q3 b ∧ ¬x.IsRS) ∨ ((∃ t, x = .tile t false) ∧ q = .q4 b) := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨e, b', c⟩ <;> cases q <;> (try cases r) <;>
    simp [DStep, Ltr.IsRS, eq_comm]

theorem dstep_q4 (d : A) (b : Bool) (x : Ltr A) (q : DSt) :
    DStep d (.q4 b) x q ↔ (q = .q4 b ∧ (x.IsBit ∧ ¬x.IsDBit d)) ∨
      ((∃ c, x = .bit d b c) ∧ q = .q5) := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨e, b', c⟩ <;> cases q <;>
    simp [DStep, Ltr.IsBit, Ltr.IsDBit, eq_comm]

theorem dstep_q5 (d : A) (x : Ltr A) (q : DSt) : DStep d .q5 x q ↔ q = .q5 ∧ x.IsBit := by
  rcases x with _ | _ | ⟨t', r⟩ | ⟨e, b', c⟩ <;> cases q <;> simp [DStep, Ltr.IsBit]

/-- **The bit comparison** for the digit `d`. -/
theorem dacc_iff (d : A) (v : List (Ltr A)) :
    (DAut d).Acc v ↔ ∃ t r β₁ b c w t' r' β₂ c' β₃,
      v = .tile t r :: (β₁ ++ .bit d b c :: (w ++ .tile t' r' :: (β₂ ++ .bit d b c' :: β₃))) ∧
      (∀ x ∈ β₁, x.IsBit ∧ ¬x.IsDBit d) ∧ OneRS w r' ∧ (∀ x ∈ β₂, x.IsBit ∧ ¬x.IsDBit d) ∧
      ∀ x ∈ β₃, x.IsBit := by
  have h5 := fun w q => (DAut d).run_sink .q5 Ltr.IsBit (fun x q => dstep_q5 d x q) w q
  have h4 := fun b => (DAut d).run_loop (.q4 b) (fun x => x.IsBit ∧ ¬x.IsDBit d)
    (fun x q => (∃ c, x = .bit d b c) ∧ q = .q5) (fun x q => dstep_q4 d b x q)
  have h3 := fun b => (DAut d).run_loop (.q3 b) (fun x => ¬x.IsRS)
    (fun x q => (∃ t, x = .tile t false) ∧ q = .q4 b) (fun x q => dstep_q3 d b x q)
  have h2 := fun b => (DAut d).run_loop (.q2 b) (fun x => ¬x.IsRS)
    (fun x q => (∃ t, x = .tile t true) ∧ (q = .q3 b ∨ q = .q4 b)) (fun x q => dstep_q2 d b x q)
  have h1 := (DAut d).run_loop .q1 (fun x => x.IsBit ∧ ¬x.IsDBit d)
    (fun x q => ∃ b c, x = .bit d b c ∧ q = .q2 b) (fun x q => dstep_q1 d x q)
  -- the tail, from `q4 b`
  have tail : ∀ b w, (DAut d).Run (.q4 b) w .q5 ↔ ∃ β₂ c' β₃, w = β₂ ++ .bit d b c' :: β₃ ∧
      (∀ x ∈ β₂, x.IsBit ∧ ¬x.IsDBit d) ∧ ∀ x ∈ β₃, x.IsBit := by
    intro b w
    rw [h4 b]
    constructor
    · rintro (⟨h, -⟩ | ⟨w₁, x, w₂, q₁, rfl, hw₁, ⟨⟨c, rfl⟩, rfl⟩, hr⟩)
      · cases h
      · exact ⟨w₁, c, w₂, rfl, hw₁, ((h5 w₂ .q5).mp hr).2⟩
    · rintro ⟨β₂, c', β₃, rfl, hβ₂, hβ₃⟩
      exact Or.inr ⟨β₂, _, β₃, .q5, rfl, hβ₂, ⟨⟨c', rfl⟩, rfl⟩, (h5 β₃ .q5).mpr ⟨rfl, hβ₃⟩⟩
  -- the middle, from `q2 b`
  have mid : ∀ b w, (DAut d).Run (.q2 b) w .q5 ↔ ∃ w' t' r' w'', w = w' ++ .tile t' r' :: w'' ∧
      OneRS w' r' ∧ (DAut d).Run (.q4 b) w'' .q5 := by
    intro b w
    rw [h2 b]
    constructor
    · rintro (⟨h, -⟩ | ⟨w₁, x, w₂, q₁, rfl, hw₁, ⟨⟨t, rfl⟩, rfl | rfl⟩, hr⟩)
      · cases h
      · rcases (h3 b w₂ .q5).mp hr with ⟨h, -⟩ | ⟨w₃, y, w₄, q₂, rfl, hw₃, ⟨⟨t', rfl⟩, rfl⟩, hr'⟩
        · cases h
        exact ⟨w₁ ++ .tile t true :: w₃, t', false, w₄, by simp,
          Or.inr ⟨rfl, w₁, t, w₃, rfl, hw₁, hw₃⟩, hr'⟩
      · exact ⟨w₁, t, true, w₂, rfl, Or.inl ⟨rfl, hw₁⟩, hr⟩
    · rintro ⟨w', t', r', w'', rfl, hone, hr⟩
      rcases hone with ⟨rfl, hw⟩ | ⟨rfl, w₁, t₂, w₂, rfl, hw₁, hw₂⟩
      · exact Or.inr ⟨w', _, w'', .q4 b, rfl, hw, ⟨⟨t', rfl⟩, Or.inr rfl⟩, hr⟩
      · refine Or.inr ⟨w₁, .tile t₂ true, w₂ ++ .tile t' false :: w'', .q3 b, by simp, hw₁,
          ⟨⟨t₂, rfl⟩, Or.inl rfl⟩, ?_⟩
        exact (h3 b _ .q5).mpr (Or.inr ⟨w₂, _, w'', .q4 b, rfl, hw₂, ⟨⟨t', rfl⟩, rfl⟩, hr⟩)
  constructor
  · rintro ⟨p, q, rfl, rfl, hr⟩
    rcases v with _ | ⟨x, v⟩
    · cases hr
    obtain ⟨r0, hs, hr⟩ := hr
    obtain ⟨⟨t, r, rfl⟩, rfl⟩ := (dstep_q0 d x r0).mp hs
    rcases (h1 v .q5).mp hr with ⟨h, -⟩ | ⟨β₁, y, w₂, q₁, rfl, hβ₁, ⟨b, c, rfl, rfl⟩, hr⟩
    · cases h
    obtain ⟨w, t', r', w'', rfl, hone, hr⟩ := (mid b w₂).mp hr
    obtain ⟨β₂, c', β₃, rfl, hβ₂, hβ₃⟩ := (tail b w'').mp hr
    exact ⟨t, r, β₁, b, c, w, t', r', β₂, c', β₃, rfl, hβ₁, hone, hβ₂, hβ₃⟩
  · rintro ⟨t, r, β₁, b, c, w, t', r', β₂, c', β₃, rfl, hβ₁, hone, hβ₂, hβ₃⟩
    refine ⟨.q0, .q5, rfl, rfl, .q1, (dstep_q0 d _ _).mpr ⟨⟨t, r, rfl⟩, rfl⟩, ?_⟩
    refine (h1 _ .q5).mpr (Or.inr ⟨β₁, _, _, .q2 b, rfl, hβ₁, ⟨b, c, rfl, rfl⟩, ?_⟩)
    exact (mid b _).mpr ⟨w, t', r', _, rfl, hone, (tail b _).mpr ⟨β₂, c', β₃, rfl, hβ₂, hβ₃⟩⟩

end Enc
