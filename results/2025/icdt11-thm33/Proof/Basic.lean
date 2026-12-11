import Problem

/-!
# Basic facts about patterns, PCRs and the immediate consequence operator
-/

namespace Sem

open Problem

variable {sig : Signature}

@[simp] theorem subst_app (s : ℕ → Pat) (f : ℕ) (ps : List Pat) :
    (Pat.app f ps).subst s = .app f (ps.map (Pat.subst s)) := by
  simp [Pat.subst]

@[simp] theorem subst_var (s : ℕ → Pat) (x : ℕ) : (Pat.var x).subst s = s x := by
  simp [Pat.subst]

/-- Substituting ground terms into a pattern gives a ground term. -/
theorem subst_ground {s : ℕ → Pat} (hs : ∀ x, (s x).GroundWF sig) :
    ∀ {p : Pat}, p.WF sig → (p.subst s).GroundWF sig
  | _, .var x => by rw [subst_var]; exact hs x
  | _, .app f ps hf hlen hps => by
    rw [subst_app]
    refine .app f _ hf (by simpa using hlen) ?_
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact subst_ground hs (hps p hp)

theorem _root_.Problem.Pat.GroundWF.app_inv {f : ℕ} {ts : List Pat} (h : (Pat.app f ts).GroundWF sig) :
    ∃ hf : f < sig.length, ts.length = sig[f] ∧ ∀ t ∈ ts, t.GroundWF sig := by
  cases h with
  | app _ _ hf hlen hts => exact ⟨hf, hlen, hts⟩

theorem _root_.Problem.Pat.GroundWF.not_var {x : ℕ} (h : (Pat.var x).GroundWF sig) : False := by
  cases h

/-- Ground terms are patterns. -/
theorem _root_.Problem.Pat.GroundWF.wf : ∀ {t : Pat}, t.GroundWF sig → t.WF sig
  | _, .app f ts hf hlen hts => .app f ts hf hlen fun t ht => Problem.Pat.GroundWF.wf (hts t ht)

/-! ### PCRs -/

end Sem

namespace Problem.IsPCR

variable {sig : Signature} {P : Pat → Pat → Prop}

theorem refl_left (h : IsPCR sig P) {a b : Pat} (hab : P a b) : P a a :=
  h.trans _ _ _ hab (h.symm _ _ hab)

theorem refl_right (h : IsPCR sig P) {a b : Pat} (hab : P a b) : P b b :=
  h.trans _ _ _ (h.symm _ _ hab) hab

theorem ground_left (h : IsPCR sig P) {a b : Pat} (hab : P a b) : a.GroundWF sig :=
  h.supp_ground _ (h.refl_left hab)

theorem ground_right (h : IsPCR sig P) {a b : Pat} (hab : P a b) : b.GroundWF sig :=
  h.supp_ground _ (h.refl_right hab)

end Problem.IsPCR

namespace Sem

open Problem

variable {sig : Signature}

/-- The total relation on ground terms. -/
def Tot (sig : Signature) (a b : Pat) : Prop := a.GroundWF sig ∧ b.GroundWF sig

theorem isPCR_tot : IsPCR sig (Tot sig) where
  symm _ _ h := ⟨h.2, h.1⟩
  trans _ _ _ h1 h2 := ⟨h1.1, h2.2⟩
  supp_ground _ h := h.1
  congr f ss ts hlen hall hss := by
    refine ⟨hss.1, ?_⟩
    obtain ⟨hf, hl, _⟩ := Pat.GroundWF.app_inv hss.1
    refine .app f ts hf (by omega) ?_
    intro _ ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact (hall i (by omega) hi).2
  reach f ss h s hs := by
    obtain ⟨_, _, hall⟩ := Pat.GroundWF.app_inv h.1
    exact ⟨hall s hs, hall s hs⟩

/-! ### The PCR closure -/

section Closure

variable {S : Pat → Pat → Prop}

theorem sub_pcrClosure {a b : Pat} (h : S a b) : pcrClosure sig S a b :=
  fun _ _ hS => hS a b h

theorem pcrClosure_le {P : Pat → Pat → Prop} (hP : IsPCR sig P) (hS : ∀ a b, S a b → P a b)
    {a b : Pat} (h : pcrClosure sig S a b) : P a b :=
  h P hP hS

theorem pcrClosure_mono {S' : Pat → Pat → Prop} (hS : ∀ a b, S a b → S' a b) {a b : Pat}
    (h : pcrClosure sig S a b) : pcrClosure sig S' a b :=
  fun P hP hS' => h P hP fun a b hab => hS' a b (hS a b hab)

/-- The closure of a relation on ground terms is a PCR. -/
theorem isPCR_pcrClosure (hS : ∀ a b, S a b → Tot sig a b) : IsPCR sig (pcrClosure sig S) where
  symm _ _ h P hP hS' := hP.symm _ _ (h P hP hS')
  trans _ _ _ h1 h2 P hP hS' := hP.trans _ _ _ (h1 P hP hS') (h2 P hP hS')
  supp_ground t h := (h (Tot sig) isPCR_tot hS).1
  congr f ss ts hlen hall hss P hP hS' :=
    hP.congr f ss ts hlen (fun i h1 h2 => hall i h1 h2 P hP hS') (hss P hP hS')
  reach f ss h s hs P hP hS' := hP.reach f ss (h P hP hS') s hs

/-- A PCR is its own closure. -/
theorem pcrClosure_self {P : Pat → Pat → Prop} (hP : IsPCR sig P) :
    pcrClosure sig P = P := by
  funext a b
  apply propext
  exact ⟨pcrClosure_le hP fun _ _ h => h, sub_pcrClosure⟩

end Closure

/-! ### The immediate consequence operator -/

section Ico

variable {R : List Rule} {P : Pat → Pat → Prop}

theorem le_ico {a b : Pat} (h : P a b) : ico sig R P a b :=
  sub_pcrClosure (Or.inl h)

theorem rule_ico {ρ : Rule} (hρ : ρ ∈ R) {s : ℕ → Pat} (hs : ∀ x, (s x).GroundWF sig)
    (h : P (ρ.lhs.subst s) (ρ.lhs.subst s)) : ico sig R P (ρ.lhs.subst s) (ρ.rhs.subst s) :=
  sub_pcrClosure (Or.inr ⟨ρ, hρ, s, hs, h, rfl, rfl⟩)

theorem ico_mono {P' : Pat → Pat → Prop} (h : ∀ a b, P a b → P' a b) {a b : Pat}
    (hab : ico sig R P a b) : ico sig R P' a b := by
  refine pcrClosure_mono ?_ hab
  rintro a b (hP | ⟨ρ, hρ, s, hs, hl, rfl, rfl⟩)
  · exact Or.inl (h _ _ hP)
  · exact Or.inr ⟨ρ, hρ, s, hs, h _ _ hl, rfl, rfl⟩

/-- `ico` lands below any PCR containing the relation and closed under the rules. -/
theorem ico_le {Q : Pat → Pat → Prop} (hQ : IsPCR sig Q) (hPQ : ∀ a b, P a b → Q a b)
    (hrules : ∀ ρ ∈ R, ∀ s : ℕ → Pat, (∀ x, (s x).GroundWF sig) →
      P (ρ.lhs.subst s) (ρ.lhs.subst s) → Q (ρ.lhs.subst s) (ρ.rhs.subst s))
    {a b : Pat} (hab : ico sig R P a b) : Q a b := by
  refine pcrClosure_le hQ ?_ hab
  rintro a b (hP | ⟨ρ, hρ, s, hs, hl, rfl, rfl⟩)
  · exact hPQ _ _ hP
  · exact hrules ρ hρ s hs hl

theorem ico_isPCR (hR : ∀ ρ ∈ R, ρ.WF sig) (hP : ∀ a b, P a b → Tot sig a b) :
    IsPCR sig (ico sig R P) := by
  apply isPCR_pcrClosure
  rintro a b (h | ⟨ρ, hρ, s, hs, hl, rfl, rfl⟩)
  · exact hP a b h
  · exact ⟨(hP _ _ hl).1, subst_ground hs (hR ρ hρ).2.1⟩

/-- A PCR closed under the rules is a fixpoint of `ico`. -/
theorem ico_eq_self (hP : IsPCR sig P)
    (hrules : ∀ ρ ∈ R, ∀ s : ℕ → Pat, (∀ x, (s x).GroundWF sig) →
      P (ρ.lhs.subst s) (ρ.lhs.subst s) → P (ρ.lhs.subst s) (ρ.rhs.subst s)) :
    ico sig R P = P := by
  funext a b
  apply propext
  exact ⟨ico_le hP (fun _ _ h => h) hrules, le_ico⟩

end Ico

/-! ### Accepted terms are ground -/

theorem accepts_ground {A : FinAutomaton} (hA : A.OverSig sig) :
    ∀ {t : Pat} {q : Fin A.numStates}, A.Accepts t q → t.GroundWF sig
  | _, _, .step f ts qs q hτ hlen hargs => by
    obtain ⟨hf, hl⟩ := hA _ hτ
    simp only at hf hl
    refine .app f ts hf ?_ ?_
    · rw [hlen, hl, getElem!_pos sig f hf]
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact accepts_ground hA (hargs i hi (by omega))

theorem icoIter_tot {R : List Rule} (hR : ∀ ρ ∈ R, ρ.WF sig) {G : FinAutomaton}
    (hG : G.OverSig sig) : ∀ n a b, icoIter sig R G n a b → Tot sig a b
  | 0, a, b, ⟨q, ha, hb⟩ =>
    ⟨accepts_ground hG ha, accepts_ground hG hb⟩
  | n + 1, a, b, h =>
    (ico_isPCR hR (icoIter_tot hR hG n)).supp_ground a
      ((ico_isPCR hR (icoIter_tot hR hG n)).refl_left h) |> fun ha =>
      ⟨ha, (ico_isPCR hR (icoIter_tot hR hG n)).ground_right h⟩

theorem icoIter_isPCR {R : List Rule} (hR : ∀ ρ ∈ R, ρ.WF sig) {G : FinAutomaton}
    (hG : G.OverSig sig) (n : ℕ) : IsPCR sig (icoIter sig R G (n + 1)) :=
  ico_isPCR hR (icoIter_tot hR hG n)

theorem icoIter_mono {R : List Rule} {G : FinAutomaton} {n : ℕ} {a b : Pat}
    (h : icoIter sig R G n a b) : icoIter sig R G (n + 1) a b :=
  le_ico h

theorem icoIter_mono' {R : List Rule} {G : FinAutomaton} {n m : ℕ} (hnm : n ≤ m) {a b : Pat}
    (h : icoIter sig R G n a b) : icoIter sig R G m a b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact icoIter_mono ih

end Sem
