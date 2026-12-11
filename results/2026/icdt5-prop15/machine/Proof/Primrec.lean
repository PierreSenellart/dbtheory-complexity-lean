import Proof.BoundedForall

/-!
# Primitive recursive functions are Diophantine

Every `Nat.Primrec` function has a Diophantine graph. Primitive recursion is handled with
Gödel's β function (`Nat.beta`) and the bounded universal quantifier theorem.
-/

open Dioph

namespace H10

/-- The function defined by primitive recursion in `Nat.Primrec.prec`. -/
def precFn (f g : ℕ → ℕ) (z n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f z) (fun y IH => g (Nat.pair z (Nat.pair y IH))) n

theorem precFn_zero (f g : ℕ → ℕ) (z : ℕ) : precFn f g z 0 = f z := rfl

theorem precFn_succ (f g : ℕ → ℕ) (z n : ℕ) :
    precFn f g z (n + 1) = g (Nat.pair z (Nat.pair n (precFn f g z n))) := rfl

theorem precFn_graph (f g : ℕ → ℕ) (z n r : ℕ) :
    precFn f g z n = r ↔ ∃ w, Nat.beta w 0 = f z ∧
      (∀ i < n, Nat.beta w (i + 1) = g (Nat.pair z (Nat.pair i (Nat.beta w i)))) ∧
      Nat.beta w n = r := by
  constructor
  · rintro rfl
    let l := List.ofFn fun i : Fin (n + 1) => precFn f g z i
    have hb : ∀ i ≤ n, Nat.beta (Nat.unbeta l) i = precFn f g z i := fun i hi => by
      have := Nat.beta_unbeta_coe l ⟨i, by simp only [l, List.length_ofFn]; omega⟩
      rw [this]
      simp only [l, Fin.getElem_fin, List.getElem_ofFn]
    refine ⟨Nat.unbeta l, ?_, fun i hi => ?_, hb n le_rfl⟩
    · rw [hb 0 (Nat.zero_le _)]; rfl
    · rw [hb (i + 1) hi, hb i hi.le]; rfl
  · rintro ⟨w, h0, hs, hn⟩
    have : ∀ i ≤ n, Nat.beta w i = precFn f g z i := by
      intro i hi
      induction i with
      | zero => exact h0
      | succ i ih => rw [hs i hi, ih (by omega)]; rfl
    rw [← hn, this n le_rfl]

theorem primrec_dioph {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∀ {α : Type} {G : (α → ℕ) → ℕ}, DiophFn G → DiophFn fun v => f (G v) := by
  induction hf with
  | zero => intro α G _; exact const_dioph 0
  | succ => intro α G dG; exact add_dioph dG (const_dioph 1)
  | left => intro α G dG; exact unpair_fst_dioph dG
  | right => intro α G dG; exact unpair_snd_dioph dG
  | pair _ _ ihf ihg => intro α G dG; exact pair_dioph (ihf dG) (ihg dG)
  | comp _ _ ihf ihg => intro α G dG; exact ihf (ihg dG)
  | @prec f g _ _ ihf ihg =>
    intro α G dG
    -- variables: e none = i, e (some none) = w, e (some (some none)) = r,
    -- e (some (some (some a))) = v a
    let Z3 : (Option (Option (Option α)) → ℕ) → ℕ := fun e =>
      (G fun a => e (some (some (some a)))).unpair.1
    have dZ3 : DiophFn Z3 :=
      unpair_fst_dioph (reindex_diophFn (fun a => some (some (some a))) dG)
    let S2 : Set (Option (Option (Option α)) → ℕ) := {e |
      Nat.beta (e (some none)) (e none + 1) =
        g (Nat.pair (Z3 e) (Nat.pair (e none) (Nat.beta (e (some none)) (e none))))}
    have dS2 : Dioph S2 :=
      eq_dioph (beta_dioph (proj_dioph _) (add_dioph (proj_dioph _) (const_dioph 1)))
        (ihg (pair_dioph dZ3 (pair_dioph (proj_dioph _)
          (beta_dioph (proj_dioph _) (proj_dioph _)))))
    -- y none = w, y (some none) = r, y (some (some a)) = v a
    let Z2 : (Option (Option α) → ℕ) → ℕ := fun y => (G fun a => y (some (some a))).unpair.1
    let N2 : (Option (Option α) → ℕ) → ℕ := fun y => (G fun a => y (some (some a))).unpair.2
    have dZ2 : DiophFn Z2 := unpair_fst_dioph (reindex_diophFn (fun a => some (some a)) dG)
    have dN2 : DiophFn N2 := unpair_snd_dioph (reindex_diophFn (fun a => some (some a)) dG)
    let S1 : Set (Option (Option α) → ℕ) := {y |
      Nat.beta (y none) 0 = f (Z2 y) ∧ (∀ i < N2 y, Option.elim' i y ∈ S2) ∧
      Nat.beta (y none) (N2 y) = y (some none)}
    have dS1 : Dioph S1 :=
      Dioph.inter (eq_dioph (beta_dioph (proj_dioph _) (const_dioph 0)) (ihf dZ2)) <|
      Dioph.inter (bforall_dioph dS2 dN2) <|
      eq_dioph (beta_dioph (proj_dioph _) dN2) (proj_dioph _)
    refine Dioph.ext (ex1_dioph dS1) fun x => ?_
    show (∃ w, _) ↔ Nat.unpaired _ (G (x ∘ some)) = x none
    rw [Nat.unpaired, show ∀ z n, Nat.rec (motive := fun _ => ℕ) (f z)
      (fun y IH => g (Nat.pair z (Nat.pair y IH))) n = precFn f g z n from fun _ _ => rfl,
      precFn_graph]
    rfl

end H10
