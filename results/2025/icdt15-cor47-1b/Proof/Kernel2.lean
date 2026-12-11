import Proof.Kernel

/-!
# The kernel formulas: representatives, safety of the product, homomorphisms
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {b : ℕ}

/-- Entries `x` and `y` have the same index in their tuples. -/
def AlignT (w : List Letter) (x y : ℕ) : Prop := IsSep w x ∧ IsSep w y ∧ bT w x = bT w y

section Builders

variable {α : Type}

/-- The product of `e_q` with the positive examples ending at `c` is safe. -/
def safeF {m : ℕ} (c : Fin m → α) : (Lk b).Formula α :=
  allF (Formula.iAlls (Fin (m + 1))
    ((headCloseF (Sum.inl (Sum.inr ())) ⊓ inTupF (Sum.inr 0) (Sum.inl (Sum.inr ())) ⊓
      Formula.iInf (fun j : Fin m => inTupF (Sum.inr j.succ) (Sum.inl (Sum.inl (c j))) ⊓
        alF 2 (Sum.inr 0) (Sum.inr j.succ))).imp
    (exF (Formula.iExs (Fin m) (Formula.iExs (Fin (m + 1))
      (inBodyF (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
        Formula.iInf (fun j : Fin m =>
          inDBF (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (c j)))))) ⊓
          eqsF (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
          sameLenF (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl (Sum.inr ())))) ⊓
        inTupF (Sum.inr 0) (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
        Formula.iInf (fun j : Fin m => inTupF (Sum.inr j.succ) (Sum.inl (Sum.inr j)) ⊓
          alF 2 (Sum.inr 0) (Sum.inr j.succ)) ⊓
        Formula.iInf (fun j : Fin (m + 1) =>
          eqvF (Sum.inr j) (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))))))))

/-- The homomorphism relation, applied to a tuple of positions and an image. -/
def hrF (m : Fin (b + 1)) {β : Type} (s : Fin (m.val + 1) → β) (u : β) : (Lk b).Formula β :=
  homF m (Fin.snoc (α := fun _ => β) s u)

/-- The guessed relation is functional up to equality of values. -/
def homP1F (m : Fin (b + 1)) : (Lk b).Formula α :=
  Formula.iAlls (Fin (m.val + 1)) (allF (Formula.iAlls (Fin (m.val + 1)) (allF
    ((hrF m (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))
        (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
      hrF m (fun j => Sum.inl (Sum.inr j)) (Sum.inr ()) ⊓
      Formula.iInf (fun j : Fin (m.val + 1) =>
        eqvF (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) (Sum.inl (Sum.inr j)))).imp
    (eqvF (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))))))

/-- The image of the tuple `r` exists and has the value of `u`. -/
def imgF (m : Fin (b + 1)) {β : Type} (r : Fin (m.val + 1) → β) (u : β) : (Lk b).Formula β :=
  exF (hrF m (fun j => Sum.inl (r j)) (Sum.inr ())) ⊓
    allF ((hrF m (fun j => Sum.inl (r j)) (Sum.inr ())).imp (eqvF (Sum.inr ()) (Sum.inl u)))

/-- Every product fact is mapped to a fact of the negative example ending at `cn`. -/
def homP2F (m : Fin (b + 1)) (c : Fin m.val → α) (cn : α) : (Lk b).Formula α :=
  allF (Formula.iAlls (Fin m.val)
    ((inBodyF (Sum.inl (Sum.inr ())) ⊓
      Formula.iInf (fun j : Fin m.val =>
        inDBF (Sum.inr j) (Sum.inl (Sum.inl (c j))) ⊓
        eqsF (Sum.inr j) (Sum.inl (Sum.inr ())) ⊓ sameLenF (Sum.inr j) (Sum.inl (Sum.inr ())))).imp
    (exF (inDBF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl cn))) ⊓
      eqsF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
      sameLenF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
      Formula.iAlls (Fin (m.val + 1)) (allF
        ((inTupF (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) ⊓
          Formula.iInf (fun j : Fin m.val =>
            inTupF (Sum.inl (Sum.inr j.succ)) (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) ⊓
            alF 2 (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr j.succ))) ⊓
          inTupF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
          alF 2 (Sum.inl (Sum.inr 0)) (Sum.inr ())).imp
        (imgF m (fun j => Sum.inl (Sum.inr j)) (Sum.inr ()))))))))

/-- The answer tuple of the product is mapped to the tuple of the negative example. -/
def homP3F (m : Fin (b + 1)) (c : Fin m.val → α) (cn : α) : (Lk b).Formula α :=
  allF (Formula.iAlls (Fin (m.val + 1)) (allF
    ((headCloseF (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
      inTupF (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl (Sum.inr ()))) ⊓
      Formula.iInf (fun j : Fin m.val =>
        inTupF (Sum.inl (Sum.inr j.succ)) (Sum.inl (Sum.inl (Sum.inl (c j)))) ⊓
        alF 2 (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr j.succ))) ⊓
      inTupF (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl cn))) ⊓
      alF 2 (Sum.inl (Sum.inr 0)) (Sum.inr ())).imp
    (imgF m (fun j => Sum.inl (Sum.inr j)) (Sum.inr ())))))

/-- The guessed relation is a homomorphism from the product to the negative example. -/
def homOKF (m : Fin (b + 1)) (c : Fin m.val → α) (cn : α) : (Lk b).Formula α :=
  homP1F m ⊓ homP2F m c cn ⊓ homP3F m c cn

end Builders

section Sat

variable {w : List Letter} {ρ : (blockB b).Assignment (Fin w.length)} {α : Type}

theorem sat_repsF (hal : AlCorrect ρ) {m : ℕ} (c : Fin m → α) (v : α → Fin w.length) :
    Sat b w ρ (repsF c) v ↔ (∀ j, PosClose w (v (c j))) ∧
      ∀ c' : Fin w.length, PosClose w c' → ∃ j, exm w c' = exm w (v (c j)) := by
  simp [repsF, sat_sameExF hal]

/-- Safety of the product, on positions. -/
def SafeN (w : List Letter) {m : ℕ} (c : Fin m → Fin w.length) : Prop :=
  ∀ (h : Fin w.length) (p : Fin (m + 1) → Fin w.length),
    (HeadClose w h ∧ (p 0 : ℕ) ∈ blkT w h ∧
      ∀ j : Fin m, (p j.succ : ℕ) ∈ blkT w (c j) ∧ AlignT w (p 0) (p j.succ)) →
    ∃ (a : Fin w.length) (f : Fin m → Fin w.length) (r : Fin (m + 1) → Fin w.length),
      InBody w a ∧
      (∀ j, ((f j : ℕ) ∈ blkF w (c j) ∧ symv w (f j) = symv w a) ∧ len w (f j) = len w a) ∧
      (r 0 : ℕ) ∈ blkT w a ∧
      (∀ j : Fin m, (r j.succ : ℕ) ∈ blkT w (f j) ∧ AlignT w (r 0) (r j.succ)) ∧
      ∀ j, val w (r j) = val w (p j)

theorem sat_safeF (hal : AlCorrect ρ) {m : ℕ} (c : Fin m → α) (v : α → Fin w.length) :
    Sat b w ρ (safeF c) v ↔ SafeN w (v ∘ c) := by
  simp only [safeF, sat_allF, sat_iAlls, sat_imp, sat_inf, sat_iInf, sat_exF, sat_iExs,
    sat_headCloseF, sat_inTupF, sat_inBodyF, sat_inDBF, sat_eqsF hal, sat_sameLenF hal,
    sat_alT hal, sat_eqvF hal, Sum.elim_inl, Sum.elim_inr, SafeN, AlignT, Function.comp]
  constructor
  · intro H h p ⟨h1, h2, h3⟩
    obtain ⟨a, f, r, ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩⟩ := H h p ⟨⟨h1, h2⟩, h3⟩
    exact ⟨a, f, r, h4, h5, h6, h7, h8⟩
  · intro H h p ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨a, f, r, h4, h5, h6, h7, h8⟩ := H h p ⟨h1, h2, h3⟩
    exact ⟨a, f, r, ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩⟩

/-- The relation `Hr` maps the tuple `r` to the value of `u`. -/
def ImgN (w : List Letter) {m : ℕ} (Hr : (Fin (m + 2) → Fin w.length) → Prop)
    (r : Fin (m + 1) → Fin w.length) (u : ℕ) : Prop :=
  (∃ u', Hr (Fin.snoc r u')) ∧ ∀ u', Hr (Fin.snoc r u') → val w u' = val w u

/-- The guessed relation is a homomorphism, on positions. -/
def HomN (w : List Letter) {m : ℕ} (Hr : (Fin (m + 2) → Fin w.length) → Prop)
    (c : Fin m → Fin w.length) (cn : Fin w.length) : Prop :=
  ((∀ (s : Fin (m + 1) → Fin w.length) (u : Fin w.length) (s' : Fin (m + 1) → Fin w.length)
      (u' : Fin w.length), ((Hr (Fin.snoc s u) ∧ Hr (Fin.snoc s' u')) ∧
        ∀ j, val w (s j) = val w (s' j)) → val w u = val w u') ∧
  (∀ (a : Fin w.length) (f : Fin m → Fin w.length), (InBody w a ∧
      ∀ j, ((f j : ℕ) ∈ blkF w (c j) ∧ symv w (f j) = symv w a) ∧ len w (f j) = len w a) →
    ∃ g : Fin w.length, (((g : ℕ) ∈ blkF w cn ∧ symv w g = symv w a) ∧ len w g = len w a) ∧
      ∀ (r : Fin (m + 1) → Fin w.length) (u : Fin w.length),
        ((((r 0 : ℕ) ∈ blkT w a ∧ ∀ j : Fin m, (r j.succ : ℕ) ∈ blkT w (f j) ∧
          AlignT w (r 0) (r j.succ)) ∧ (u : ℕ) ∈ blkT w g) ∧ AlignT w (r 0) u) →
        ImgN w Hr r u)) ∧
  (∀ (h : Fin w.length) (p : Fin (m + 1) → Fin w.length) (a : Fin w.length),
    ((((HeadClose w h ∧ (p 0 : ℕ) ∈ blkT w h) ∧ ∀ j : Fin m, (p j.succ : ℕ) ∈ blkT w (c j) ∧
      AlignT w (p 0) (p j.succ)) ∧ (a : ℕ) ∈ blkT w cn) ∧ AlignT w (p 0) a) →
    ImgN w Hr p a)

theorem sat_hrF (m : Fin (b + 1)) {β : Type} (s : Fin (m.val + 1) → β) (u : β)
    (v : β → Fin w.length) :
    Sat b w ρ (hrF m s u) v ↔ ρ (Sum.inr m) (Fin.snoc (v ∘ s) (v u)) := by
  rw [hrF, sat_homF, Fin.comp_snoc]

theorem sat_imgF (hal : AlCorrect ρ) (m : Fin (b + 1)) {β : Type} (r : Fin (m.val + 1) → β)
    (u : β) (v : β → Fin w.length) :
    Sat b w ρ (imgF m r u) v ↔ ImgN w (ρ (Sum.inr m)) (v ∘ r) (v u) := by
  simp only [imgF, sat_inf, sat_exF, sat_allF, sat_imp, sat_hrF, sat_eqvF hal, Sum.elim_inl,
    Sum.elim_inr, ImgN, Function.comp_def]

theorem sat_homOKF (hal : AlCorrect ρ) (m : Fin (b + 1)) (c : Fin m.val → α) (cn : α)
    (v : α → Fin w.length) :
    Sat b w ρ (homOKF m c cn) v ↔ HomN w (ρ (Sum.inr m)) (v ∘ c) (v cn) := by
  simp only [homOKF, homP1F, homP2F, homP3F, sat_inf, sat_allF, sat_iAlls, sat_imp, sat_iInf,
    sat_exF, sat_hrF, sat_imgF hal, sat_eqvF hal, sat_inBodyF, sat_inDBF, sat_eqsF hal,
    sat_sameLenF hal, sat_inTupF, sat_alT hal, sat_headCloseF, Sum.elim_inl, Sum.elim_inr, HomN,
    AlignT, Function.comp_def]

end Sat

end Proof

end
