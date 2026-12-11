import Problem

/-!
# General facts about patterns, PCRs and the immediate consequence operator
-/

namespace Problem.Pat

@[simp] theorem subst_var (s : ℕ → Pat) (x : ℕ) : (Pat.var x).subst s = s x := by
  simp [Pat.subst]

@[simp] theorem subst_app (s : ℕ → Pat) (f : ℕ) (ps : List Pat) :
    (Pat.app f ps).subst s = .app f (ps.map (Pat.subst s)) := by
  simp [Pat.subst]

/-- Number of nodes of a pattern. -/
def nodes : Pat → ℕ
  | .var _ => 1
  | .app _ ps => (ps.attach.map fun ⟨p, _⟩ => nodes p).sum + 1

@[simp] theorem nodes_var (x : ℕ) : nodes (.var x) = 1 := by simp [nodes]

@[simp] theorem nodes_app (f : ℕ) (ps : List Pat) :
    nodes (.app f ps) = (ps.map nodes).sum + 1 := by
  simp [nodes]

theorem occurs_var_iff {x y : ℕ} : (Pat.var y).Occurs x ↔ x = y := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact .var

theorem occurs_app_iff {x f : ℕ} {ps : List Pat} :
    (Pat.app f ps).Occurs x ↔ ∃ p ∈ ps, p.Occurs x := by
  constructor
  · intro h
    cases h with
    | app _ _ p hp h => exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩; exact .app f ps p hp h

theorem groundWF_app_iff {sig : Signature} {f : ℕ} {ts : List Pat} :
    (Pat.app f ts).GroundWF sig ↔
      ∃ hf : f < sig.length, ts.length = sig[f] ∧ ∀ t ∈ ts, t.GroundWF sig := by
  constructor
  · intro h
    cases h with
    | app _ _ hf hlen hts => exact ⟨hf, hlen, hts⟩
  · rintro ⟨hf, hlen, hts⟩; exact .app f ts hf hlen hts

theorem groundWF_subst {sig : Signature} {s : ℕ → Pat} (hs : ∀ x, (s x).GroundWF sig) :
    ∀ {p : Pat}, p.WF sig → (p.subst s).GroundWF sig := by
  intro p hp
  induction hp with
  | var x => simpa using hs x
  | app f ps hf hlen hps ih =>
    rw [subst_app]
    refine .app f _ hf (by simpa using hlen) ?_
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact ih p hp

end Problem.Pat

namespace Proof

open Problem

/-! ## PCRs -/

/-- All pairs of the relation are pairs of ground terms. -/
def GroundRel (sig : Signature) (P : Pat → Pat → Prop) : Prop :=
  ∀ a b, P a b → a.GroundWF sig ∧ b.GroundWF sig

/-- The full relation on ground terms. -/
def TopRel (sig : Signature) (a b : Pat) : Prop := a.GroundWF sig ∧ b.GroundWF sig

theorem isPCR_top (sig : Signature) : IsPCR sig (TopRel sig) where
  symm _ _ h := ⟨h.2, h.1⟩
  trans _ _ _ h₁ h₂ := ⟨h₁.1, h₂.2⟩
  supp_ground _ h := h.1
  congr f ss ts hlen hargs h := by
    refine ⟨h.1, ?_⟩
    obtain ⟨hf, hl, -⟩ := Pat.groundWF_app_iff.mp h.1
    refine Pat.groundWF_app_iff.mpr ⟨hf, hlen ▸ hl, ?_⟩
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact (hargs i (hlen ▸ hi) hi).2
  reach f ss h s hs := by
    obtain ⟨-, -, h'⟩ := Pat.groundWF_app_iff.mp h.1
    exact ⟨h' s hs, h' s hs⟩

theorem pcrClosure_le {sig : Signature} {S Q : Pat → Pat → Prop} (hQ : IsPCR sig Q)
    (hS : ∀ a b, S a b → Q a b) : ∀ a b, pcrClosure sig S a b → Q a b :=
  fun _ _ h => h Q hQ hS

theorem le_pcrClosure {sig : Signature} {S : Pat → Pat → Prop} :
    ∀ a b, S a b → pcrClosure sig S a b :=
  fun _ _ h _ _ hS => hS _ _ h

theorem isPCR_pcrClosure {sig : Signature} {S : Pat → Pat → Prop} (hS : GroundRel sig S) :
    IsPCR sig (pcrClosure sig S) where
  symm _ _ h P hP hSP := hP.symm _ _ (h P hP hSP)
  trans _ _ _ h₁ h₂ P hP hSP := hP.trans _ _ _ (h₁ P hP hSP) (h₂ P hP hSP)
  supp_ground _ h := (h (TopRel sig) (isPCR_top sig) hS).1
  congr f ss ts hlen hargs h P hP hSP :=
    hP.congr f ss ts hlen (fun i h₁ h₂ => hargs i h₁ h₂ P hP hSP) (h P hP hSP)
  reach f ss h s hs P hP hSP := hP.reach f ss (h P hP hSP) s hs

theorem pcrClosure_eq_self {sig : Signature} {P : Pat → Pat → Prop} (hP : IsPCR sig P) :
    pcrClosure sig P = P := by
  funext a b
  apply propext
  exact ⟨pcrClosure_le hP (fun _ _ h => h) a b, le_pcrClosure a b⟩

theorem _root_.Problem.IsPCR.left {sig : Signature} {P : Pat → Pat → Prop} (hP : IsPCR sig P) {a b : Pat}
    (h : P a b) : P a a := hP.trans _ _ _ h (hP.symm _ _ h)

theorem _root_.Problem.IsPCR.right {sig : Signature} {P : Pat → Pat → Prop} (hP : IsPCR sig P) {a b : Pat}
    (h : P a b) : P b b := hP.trans _ _ _ (hP.symm _ _ h) h

theorem _root_.Problem.IsPCR.groundRel {sig : Signature} {P : Pat → Pat → Prop} (hP : IsPCR sig P) :
    GroundRel sig P :=
  fun _ _ h => ⟨hP.supp_ground _ (hP.left h), hP.supp_ground _ (hP.right h)⟩

/-! ## The immediate consequence operator -/

section ICO

variable {sig : Signature} {R : List Rule}

/-- The relation whose PCR closure is `ico`. -/
def icoGen (sig : Signature) (R : List Rule) (P : Pat → Pat → Prop) (a b : Pat) : Prop :=
  P a b ∨ ∃ r ∈ R, ∃ s : ℕ → Pat, (∀ x, (s x).GroundWF sig) ∧
      P (r.lhs.subst s) (r.lhs.subst s) ∧ a = r.lhs.subst s ∧ b = r.rhs.subst s

theorem ico_eq : ico sig R = fun P => pcrClosure sig (icoGen sig R P) := rfl

theorem groundRel_icoGen (hR : ∀ r ∈ R, r.WF sig) {P : Pat → Pat → Prop}
    (hP : GroundRel sig P) : GroundRel sig (icoGen sig R P) := by
  rintro a b (h | ⟨r, hr, s, hs, -, rfl, rfl⟩)
  · exact hP a b h
  · exact ⟨Pat.groundWF_subst hs (hR r hr).1, Pat.groundWF_subst hs (hR r hr).2.1⟩

theorem isPCR_ico (hR : ∀ r ∈ R, r.WF sig) {P : Pat → Pat → Prop} (hP : GroundRel sig P) :
    IsPCR sig (ico sig R P) :=
  isPCR_pcrClosure (groundRel_icoGen hR hP)

theorem le_ico {P : Pat → Pat → Prop} {a b : Pat} (h : P a b) : ico sig R P a b :=
  le_pcrClosure a b (Or.inl h)

theorem ico_mono {P Q : Pat → Pat → Prop} (hPQ : ∀ a b, P a b → Q a b) :
    ∀ a b, ico sig R P a b → ico sig R Q a b := by
  intro a b h S hS hQS
  refine h S hS ?_
  rintro c d (h' | ⟨r, hr, s, hs, hl, rfl, rfl⟩)
  · exact hQS _ _ (Or.inl (hPQ _ _ h'))
  · exact hQS _ _ (Or.inr ⟨r, hr, s, hs, hPQ _ _ hl, rfl, rfl⟩)

theorem ico_rule {P : Pat → Pat → Prop} {r : Rule} (hr : r ∈ R) {s : ℕ → Pat}
    (hs : ∀ x, (s x).GroundWF sig) (hl : P (r.lhs.subst s) (r.lhs.subst s)) :
    ico sig R P (r.lhs.subst s) (r.rhs.subst s) :=
  le_pcrClosure _ _ (Or.inr ⟨r, hr, s, hs, hl, rfl, rfl⟩)

/-- `ico` is bounded by any PCR containing its generators. -/
theorem ico_le {P Q : Pat → Pat → Prop} (hQ : IsPCR sig Q) (hPQ : ∀ a b, P a b → Q a b)
    (hrule : ∀ r ∈ R, ∀ s : ℕ → Pat, (∀ x, (s x).GroundWF sig) →
      P (r.lhs.subst s) (r.lhs.subst s) → Q (r.lhs.subst s) (r.rhs.subst s)) :
    ∀ a b, ico sig R P a b → Q a b := by
  refine pcrClosure_le hQ ?_
  rintro a b (h | ⟨r, hr, s, hs, hl, rfl, rfl⟩)
  · exact hPQ a b h
  · exact hrule r hr s hs hl

/-- With no match, `ico` does nothing on a PCR. -/
theorem ico_eq_self_of_noMatch {P : Pat → Pat → Prop} (hP : IsPCR sig P)
    (h : ¬ ∃ r ∈ R, ∃ s : ℕ → Pat, (∀ x, (s x).GroundWF sig) ∧
      P (r.lhs.subst s) (r.lhs.subst s)) :
    ico sig R P = P := by
  funext a b
  apply propext
  refine ⟨ico_le hP (fun _ _ h => h) ?_ a b, le_ico⟩
  intro r hr s hs hl
  exact absurd ⟨r, hr, s, hs, hl⟩ h

/-! ## Iterates -/

variable {G : FinAutomaton}

theorem accepts_groundWF (hG : G.OverSig sig) {t : Pat} {q : Fin G.numStates}
    (h : G.Accepts t q) : t.GroundWF sig := by
  induction h with
  | step f ts qs q hτ hlen hargs ih =>
    obtain ⟨hf, hl⟩ := hG _ hτ
    refine .app f ts hf ?_ ?_
    · rw [hlen]; simpa [List.getElem!_eq_getElem?_getD, hf] using hl
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ih i hi (hlen ▸ hi)

theorem groundRel_pcr (hG : G.OverSig sig) : GroundRel sig G.pcr := by
  rintro a b ⟨q, ha, hb⟩
  exact ⟨accepts_groundWF hG ha, accepts_groundWF hG hb⟩

theorem groundRel_icoIter (hR : ∀ r ∈ R, r.WF sig) (hG : G.OverSig sig) :
    ∀ n, GroundRel sig (icoIter sig R G n)
  | 0 => groundRel_pcr hG
  | n + 1 => (isPCR_ico hR (groundRel_icoIter hR hG n)).groundRel

theorem isPCR_icoIter_succ (hR : ∀ r ∈ R, r.WF sig) (hG : G.OverSig sig) (n : ℕ) :
    IsPCR sig (icoIter sig R G (n + 1)) :=
  isPCR_ico hR (groundRel_icoIter hR hG n)

theorem icoIter_succ (n : ℕ) : icoIter sig R G (n + 1) = ico sig R (icoIter sig R G n) := rfl

theorem icoIter_mono_succ (n : ℕ) {a b : Pat} (h : icoIter sig R G n a b) :
    icoIter sig R G (n + 1) a b := le_ico h

theorem icoIter_mono {n m : ℕ} (hnm : n ≤ m) {a b : Pat} (h : icoIter sig R G n a b) :
    icoIter sig R G m a b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact icoIter_mono_succ _ ih

/-- One rule application on the support. -/
theorem icoIter_rule (hR : ∀ r ∈ R, r.WF sig) (hG : G.OverSig sig) {n : ℕ} {r : Rule}
    (hr : r ∈ R) {s : ℕ → Pat} (hs : ∀ x, (s x).GroundWF sig)
    (hl : icoIter sig R G n (r.lhs.subst s) (r.lhs.subst s)) :
    icoIter sig R G (n + 1) (r.rhs.subst s) (r.rhs.subst s) :=
  (isPCR_icoIter_succ hR hG n).right (ico_rule hr hs hl)

theorem icoIter_eq_of_succ_eq {n : ℕ} (h : icoIter sig R G (n + 1) = icoIter sig R G n) :
    ∀ m, n ≤ m → icoIter sig R G m = icoIter sig R G n := by
  intro m hm
  induction hm with
  | refl => rfl
  | step _ ih => rw [icoIter_succ, ih, ← icoIter_succ, h]

end ICO

end Proof
