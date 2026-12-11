import Proof.TmplLem

/-!
# First-order formulas of a token template
-/

set_option linter.unusedSectionVars false

namespace Tmpl

open FirstOrder Language Structure Spec DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}
variable {A : Type} [L.Structure A] [LinearOrder A]

abbrev LO (L : FirstOrder.Language.{0, 0}) := L.sum Language.order

def bF {α : Type} (b : Prop) [Decidable b] : (LO L).Formula α := if b then ⊤ else ⊥

theorem realize_bF {α : Type} (b : Prop) [Decidable b] (v : α → A) :
    (bF (L := L) b).Realize v ↔ b := by
  unfold bF; split <;> simp_all

/-- `x ≤ y`. -/
def leF {α : Type} (x y : α) : (LO L).Formula α :=
  Relations.formula₂ (Sum.inr IsOrdered.leSymb) (Term.var x) (Term.var y)

theorem realize_leF {α : Type} (x y : α) (v : α → A) :
    (leF (L := L) x y).Realize v ↔ v x ≤ v y := by
  simp only [leF, Formula.realize_rel₂, Term.realize_var]; rfl

/-- `x` is the least element. -/
def minF {α : Type} (x : α) : (LO L).Formula α :=
  BoundedFormula.all (Relations.boundedFormula₂ (Sum.inr IsOrdered.leSymb)
    (Term.var (Sum.inl x)) (Term.var (Sum.inr 0)))

theorem realize_minF {α : Type} (x : α) (v : α → A) :
    (minF (L := L) x).Realize v ↔ ∀ y, v x ≤ y := by
  simp only [minF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_rel₂]
  rfl

/-! ## Domain -/

def domF : ∀ {d : ℕ}, TT L D d → List ℕ → (LO L).Formula (Fin D)
  | _, .raw _, [] => ⊤
  | _, .seq a _, 0 :: π => domF a π
  | _, .seq _ b, 1 :: π => domF b π
  | _, .zero, [] => ⊤
  | _, .eps, [] => ⊤
  | _, .char _ a _ _, [i] => bF (i ≤ nd a)
  | _, .plus _ _, [0] => ⊤
  | _, .plus r _, 1 :: π => domF r π
  | _, .plus _ s, 2 :: π => domF s π
  | _, .comp _ _, [0] => ⊤
  | _, .comp r _, 1 :: π => domF r π
  | _, .comp _ s, 2 :: π => domF s π
  | _, .star _, [0] => ⊤
  | _, .star r, 1 :: π => domF r π
  | _, .fold _ hd φ _ _, [0, 0] => φ.relabel (Fin.castLE (Nat.succ_le_of_lt hd))
  | _, .fold _ hd φ body _, 0 :: 1 :: π =>
      φ.relabel (Fin.castLE (Nat.succ_le_of_lt hd)) ⊓ domF body π
  | _, .fold _ _ _ _ last, 1 :: π => domF last π
  | _, _, _ => ⊥

noncomputable def padF (k : ℕ) : (LO L).Formula (Fin D) :=
  Formula.iInf fun j : Fin D => if k ≤ j.val then minF j else ⊤

theorem realize_padF (k : ℕ) (v : Fin D → A) :
    (padF (L := L) k).Realize v ↔ ∀ j : Fin D, k ≤ j.val → ∀ y, v j ≤ y := by
  simp only [padF, Formula.realize_iInf]
  refine forall_congr' fun j => ?_
  split
  · simp [realize_minF, *]
  · simp [*]

variable (els : List A) (m0 : A)

theorem castW_congr {k : ℕ} (h : k ≤ D) (v v' : Fin D → A)
    (hv : ∀ j : Fin D, j.val < k → v j = v' j) : castW h v = castW h v' := by
  funext j
  exact hv _ (by simp)

/-- An element of a template, given the coordinates of its context, is a slot satisfying
the domain formula whose coordinates extend the context and are padded with `m0`. -/
theorem mem_elems (hall : ∀ a, a ∈ els) : ∀ {d : ℕ} (T : TT L D d) (w : Fin D → A),
    (∀ j : Fin D, d ≤ j.val → w j = m0) → ∀ e : Elem D A,
    e ∈ elems els T w ↔ (domF T e.1).Realize e.2 ∧ (∀ j : Fin D, j.val < d → e.2 j = w j) ∧
      (∀ j : Fin D, depth T e.1 ≤ j.val → e.2 j = m0) := by
  -- coordinates determined by the context and the padding
  have hdet : ∀ {d : ℕ} (w v : Fin D → A), (∀ j : Fin D, d ≤ j.val → w j = m0) →
      (∀ j : Fin D, j.val < d → v j = w j) → (∀ j : Fin D, d ≤ j.val → v j = m0) → v = w := by
    intro d w v hw h1 h2
    funext j
    by_cases hj : j.val < d
    · exact h1 j hj
    · rw [h2 j (by omega), hw j (by omega)]
  intro d T
  induction T with
  | raw t =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simp [domF], fun _ _ => rfl, fun j hj => hw j hj⟩
    · rintro ⟨h1, h2, h3⟩
      cases π with
      | nil => exact ⟨rfl, hdet w v hw h2 h3⟩
      | cons _ _ => simp [domF] at h1
  | zero =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simp [domF], fun _ _ => rfl, fun j hj => hw j hj⟩
    · rintro ⟨h1, h2, h3⟩
      cases π with
      | nil => exact ⟨rfl, hdet w v hw h2 h3⟩
      | cons _ _ => simp [domF] at h1
  | eps =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simp [domF], fun _ _ => rfl, fun j hj => hw j hj⟩
    · rintro ⟨h1, h2, h3⟩
      cases π with
      | nil => exact ⟨rfl, hdet w v hw h2 h3⟩
      | cons _ _ => simp [domF] at h1
  | char hd a b φ =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
      · exact ⟨by simp [domF, realize_bF], fun _ _ => rfl, fun j hj => hw j hj⟩
      · exact ⟨by simp [domF, realize_bF]; omega, fun _ _ => rfl, fun j hj => hw j hj⟩
    · rintro ⟨h1, h2, h3⟩
      have hv := hdet w v hw h2 h3
      subst hv
      match π, h1 with
      | [0], _ => exact Or.inl ⟨rfl, rfl⟩
      | [i + 1], h1 =>
        simp only [domF, realize_bF] at h1
        exact Or.inr ⟨i, by omega, rfl, rfl⟩
      | [], h1 => simp [domF] at h1
      | _ :: _ :: _, h1 => simp [domF] at h1
  | seq a b iha ihb =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨⟨π', v'⟩, he, he'⟩ | ⟨⟨π', v'⟩, he, he'⟩)
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (iha w hw _).mp he
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (ihb w hw _).mp he
    · rintro ⟨h1, h2, h3⟩
      match π, h1, h3 with
      | 0 :: π', h1, h3 => exact Or.inl ⟨(π', v), (iha w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩
      | 1 :: π', h1, h3 => exact Or.inr ⟨(π', v), (ihb w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩
      | [], h1, _ => simp [domF] at h1
      | (_ + 2) :: _, h1, _ => simp [domF] at h1
  | plus r s ihr ihs =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (he | ⟨⟨π', v'⟩, he, he'⟩ | ⟨⟨π', v'⟩, he, he'⟩)
      · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        exact ⟨by simp [domF], fun _ _ => rfl, fun j hj => hw j hj⟩
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (ihr w hw _).mp he
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (ihs w hw _).mp he
    · rintro ⟨h1, h2, h3⟩
      match π, h1, h3 with
      | [0], _, h3 => exact Or.inl (by rw [hdet w v hw h2 h3])
      | 1 :: π', h1, h3 => exact Or.inr (Or.inl ⟨(π', v), (ihr w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩)
      | 2 :: π', h1, h3 => exact Or.inr (Or.inr ⟨(π', v), (ihs w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩)
      | [], h1, _ => simp [domF] at h1
      | 0 :: _ :: _, h1, _ => simp [domF] at h1
      | (_ + 3) :: _, h1, _ => simp [domF] at h1
  | comp r s ihr ihs =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (he | ⟨⟨π', v'⟩, he, he'⟩ | ⟨⟨π', v'⟩, he, he'⟩)
      · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        exact ⟨by simp [domF], fun _ _ => rfl, fun j hj => hw j hj⟩
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (ihr w hw _).mp he
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (ihs w hw _).mp he
    · rintro ⟨h1, h2, h3⟩
      match π, h1, h3 with
      | [0], _, h3 => exact Or.inl (by rw [hdet w v hw h2 h3])
      | 1 :: π', h1, h3 => exact Or.inr (Or.inl ⟨(π', v), (ihr w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩)
      | 2 :: π', h1, h3 => exact Or.inr (Or.inr ⟨(π', v), (ihs w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩)
      | [], h1, _ => simp [domF] at h1
      | 0 :: _ :: _, h1, _ => simp [domF] at h1
      | (_ + 3) :: _, h1, _ => simp [domF] at h1
  | star r ihr =>
    rintro w hw ⟨π, v⟩
    simp only [elems, List.mem_cons, List.mem_map]
    constructor
    · rintro (he | ⟨⟨π', v'⟩, he, he'⟩)
      · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        exact ⟨by simp [domF], fun _ _ => rfl, fun j hj => hw j hj⟩
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (ihr w hw _).mp he
    · rintro ⟨h1, h2, h3⟩
      match π, h1, h3 with
      | [0], _, h3 => exact Or.inl (by rw [hdet w v hw h2 h3])
      | 1 :: π', h1, h3 => exact Or.inr ⟨(π', v), (ihr w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩
      | [], h1, _ => simp [domF] at h1
      | 0 :: _ :: _, h1, _ => simp [domF] at h1
      | (_ + 2) :: _, h1, _ => simp [domF] at h1
  | @fold d isPlus hd φ body last ihb ihl =>
    rintro w hw ⟨π, v⟩
    -- the coordinates of an iteration
    have hupd : ∀ v : Fin D → A, (∀ j : Fin D, j.val < d → v j = w j) →
        (∀ j : Fin D, d + 1 ≤ j.val → v j = m0) → v = upd hd w (v ⟨d, hd⟩) := by
      intro v h1 h2
      funext j
      simp only [upd, Function.update_apply]
      split
      · next h => rw [h]
      · next h =>
        by_cases hj : j.val < d
        · exact h1 j hj
        · have : j.val ≠ d := fun h' => h (Fin.ext h')
          rw [h2 j (by omega), hw j (by omega)]
    have hupdw : ∀ p, ∀ j : Fin D, d + 1 ≤ j.val → upd hd w p j = m0 := by
      intro p j hj
      rw [upd, Function.update_of_ne (fun h => by rw [h] at hj; simp at hj)]
      exact hw j (by omega)
    have hagree : ∀ p (v : Fin D → A), (∀ j : Fin D, j.val < d + 1 → v j = upd hd w p j) ↔
        ((∀ j : Fin D, j.val < d → v j = w j) ∧ v ⟨d, hd⟩ = p) := by
      intro p v
      constructor
      · intro h
        exact ⟨fun j hj => by rw [h j (by omega)]; exact upd_apply_lt hd w p j hj,
          by rw [h _ (by simp)]; exact upd_apply_self hd w p⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjd : j.val < d
        · rw [h1 j hjd, upd_apply_lt hd w p j hjd]
        · have : j = ⟨d, hd⟩ := Fin.ext (by simp; omega)
          subst this; rw [h2, upd_apply_self]
    have hrange : ∀ p, p ∈ range els hd φ w ↔
        φ.Realize (castW (Nat.succ_le_of_lt hd) (upd hd w p)) := by
      intro p; simp [range, hall p]
    simp only [elems, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map]
    constructor
    · rintro (⟨p, hp, he | ⟨⟨π', v'⟩, he, he'⟩⟩ | ⟨⟨π', v'⟩, he, he'⟩)
      · simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        refine ⟨?_, fun j hj => upd_apply_lt hd w p j hj, fun j hj => hupdw p j hj⟩
        simp only [domF, Formula.realize_relabel]
        exact (hrange p).mp hp
      · simp only [pre2, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        obtain ⟨h1, h2, h3⟩ := (ihb _ (fun j hj => hupdw p j hj) _).mp he
        obtain ⟨h2a, h2b⟩ := (hagree p _).mp h2
        refine ⟨?_, h2a, h3⟩
        simp only [domF, Formula.realize_inf, Formula.realize_relabel]
        refine ⟨?_, h1⟩
        have := (hrange p).mp hp
        have e := castW_congr (Nat.succ_le_of_lt hd) _ _ h2
        unfold castW at e this
        rw [e]; exact this
      · simp only [pre, Prod.mk.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
        exact (ihl w hw _).mp he
    · rintro ⟨h1, h2, h3⟩
      match π, h1, h3 with
      | [0, 0], h1, h3 =>
        refine Or.inl ⟨v ⟨d, hd⟩, (hrange _).mpr ?_, Or.inl ?_⟩
        · simp only [domF, Formula.realize_relabel] at h1
          rw [← hupd v h2 h3]; exact h1
        · rw [← hupd v h2 h3]
      | 0 :: 1 :: π', h1, h3 =>
        simp only [domF, Formula.realize_inf, Formula.realize_relabel] at h1
        have hag := (hagree (v ⟨d, hd⟩) v).mpr ⟨h2, rfl⟩
        refine Or.inl ⟨v ⟨d, hd⟩, (hrange _).mpr ?_, Or.inr ⟨(π', v),
          (ihb _ (fun j hj => hupdw _ j hj) _).mpr ⟨h1.2, hag, h3⟩, rfl⟩⟩
        have e := castW_congr (Nat.succ_le_of_lt hd) _ _ hag
        unfold castW at e ⊢
        rw [← e]; exact h1.1
      | 1 :: π', h1, h3 => exact Or.inr ⟨(π', v), (ihl w hw _).mpr ⟨h1, h2, h3⟩, rfl⟩
      | [], h1, _ => simp [domF] at h1
      | [0], h1, _ => simp [domF] at h1
      | 0 :: 0 :: _ :: _, h1, _ => simp [domF] at h1
      | 0 :: (_ + 2) :: _, h1, _ => simp [domF] at h1
      | (_ + 2) :: _, h1, _ => simp [domF] at h1

end Tmpl

namespace Tmpl

open FirstOrder Language Structure Spec DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}
variable {A : Type} [L.Structure A] [LinearOrder A]

/-! ## Tokens -/

def tokF : ∀ {d : ℕ}, TT L D d → List ℕ → Tok → (LO L).Formula (Fin D)
  | _, .raw t0, _, t => bF (t = t0)
  | _, .seq a _, 0 :: π, t => tokF a π t
  | _, .seq _ b, 1 :: π, t => tokF b π t
  | _, .zero, _, t => bF (t = .zero)
  | _, .eps, _, t => bF (t = .eps)
  | _, .char _ _ _ _, [0], t => bF (t = .char)
  | _, .char hd a b φ, (i + 1) :: _, t =>
      (φ.relabel (Fin.castLE hd) ⊓ bF (t = .digit .charLetter ((binDigits a).getD i false))) ⊔
        (∼(φ.relabel (Fin.castLE hd)) ⊓ bF (t = .digit .charLetter ((binDigits b).getD i false)))
  | _, .plus _ _, [0], t => bF (t = .plus)
  | _, .plus r _, 1 :: π, t => tokF r π t
  | _, .plus _ s, 2 :: π, t => tokF s π t
  | _, .comp _ _, [0], t => bF (t = .comp)
  | _, .comp r _, 1 :: π, t => tokF r π t
  | _, .comp _ s, 2 :: π, t => tokF s π t
  | _, .star _, [0], t => bF (t = .star)
  | _, .star r, 1 :: π, t => tokF r π t
  | _, .fold isPlus _ _ _ _, [0, 0], t => bF (t = opTok isPlus)
  | _, .fold _ _ _ body _, 0 :: 1 :: π, t => tokF body π t
  | _, .fold _ _ _ _ last, 1 :: π, t => tokF last π t
  | _, _, _, _ => ⊥

theorem realize_tokF (els : List A) : ∀ {d : ℕ} (T : TT L D d) (w : Fin D → A),
    ∀ e ∈ elems els T w, ∀ t, (tokF T e.1 t).Realize e.2 ↔ tokAt T e.1 e.2 = t := by
  intro d T
  induction T with
  | raw t0 => intro w e he t; simp [elems] at he; subst he; simp [tokF, tokAt, realize_bF, eq_comm]
  | zero => intro w e he t; simp [elems] at he; subst he; simp [tokF, tokAt, realize_bF, eq_comm]
  | eps => intro w e he t; simp [elems] at he; subst he; simp [tokF, tokAt, realize_bF, eq_comm]
  | char hd a b φ =>
    intro w e he t
    simp only [elems, List.mem_cons, List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨i, -, rfl⟩
    · simp [tokF, tokAt, realize_bF, eq_comm]
    · simp only [tokF, tokAt, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
        Formula.realize_relabel, realize_bF, letter, castW]
      by_cases h : φ.Realize (w ∘ Fin.castLE hd) <;> simp [h, eq_comm]
  | seq a b iha ihb =>
    intro w e he t
    simp only [elems, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact iha w e' he' t
    · exact ihb w e' he' t
  | plus r s ihr ihs =>
    intro w e he t
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [tokF, tokAt, realize_bF, eq_comm]
    · exact ihr w e' he' t
    · exact ihs w e' he' t
  | comp r s ihr ihs =>
    intro w e he t
    simp only [elems, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · simp [tokF, tokAt, realize_bF, eq_comm]
    · exact ihr w e' he' t
    · exact ihs w e' he' t
  | star r ihr =>
    intro w e he t
    simp only [elems, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩
    · simp [tokF, tokAt, realize_bF, eq_comm]
    · exact ihr w e' he' t
  | fold isPlus hd φ body last ihb ihl =>
    intro w e he t
    simp only [elems, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map] at he
    rcases he with ⟨p, -, rfl | ⟨e', he', rfl⟩⟩ | ⟨e', he', rfl⟩
    · simp [tokF, tokAt, realize_bF, eq_comm]
    · exact ihb _ e' he' t
    · exact ihl w e' he' t

/-! ## The order -/

def cLtF : (ℕ ⊕ Fin D) → (ℕ ⊕ Fin D) → (LO L).Formula (Fin 2 × Fin D)
  | .inl a, .inl b => bF (a < b)
  | .inr i, .inr j => leF (0, i) (1, j) ⊓ ∼(leF (1, j) (0, i))
  | .inl _, .inr _ => ⊤
  | .inr _, .inl _ => ⊥

def cEqF : (ℕ ⊕ Fin D) → (ℕ ⊕ Fin D) → (LO L).Formula (Fin 2 × Fin D)
  | .inl a, .inl b => bF (a = b)
  | .inr i, .inr j => Term.equal (Term.var (0, i)) (Term.var (1, j))
  | _, _ => ⊥

def kLtF : List (ℕ ⊕ Fin D) → List (ℕ ⊕ Fin D) → (LO L).Formula (Fin 2 × Fin D)
  | [], [] => ⊥
  | [], _ :: _ => ⊤
  | _ :: _, [] => ⊥
  | a :: k, b :: k' => cLtF a b ⊔ (cEqF a b ⊓ kLtF k k')

theorem realize_cLtF (a b : ℕ ⊕ Fin D) (v : Fin 2 × Fin D → A) :
    (cLtF (L := L) a b).Realize v ↔
      cLt (Sum.map id (fun j => v (0, j)) a) (Sum.map id (fun j => v (1, j)) b) := by
  cases a <;> cases b
  · simp [cLtF, cLt, realize_bF]
  · simp [cLtF, cLt]
  · simp [cLtF, cLt]
  · simp only [cLtF, cLt, Formula.realize_inf, Formula.realize_not, realize_leF, Sum.map_inr]
    exact (lt_iff_le_not_ge).symm

theorem realize_cEqF (a b : ℕ ⊕ Fin D) (v : Fin 2 × Fin D → A) :
    (cEqF (L := L) a b).Realize v ↔
      Sum.map id (fun j => v (0, j)) a = Sum.map id (fun j => v (1, j)) b := by
  cases a <;> cases b <;> simp [cEqF, realize_bF]

theorem realize_kLtF (k k' : List (ℕ ⊕ Fin D)) (v : Fin 2 × Fin D → A) :
    (kLtF (L := L) k k').Realize v ↔
      kLt (realKey k fun j => v (0, j)) (realKey k' fun j => v (1, j)) := by
  induction k generalizing k' with
  | nil => cases k' <;> simp [kLtF, kLt, realKey]
  | cons a k ih =>
    cases k' with
    | nil => simp [kLtF, kLt, realKey]
    | cons b k' =>
      simp only [kLtF, Formula.realize_sup, Formula.realize_inf, realKey, List.map_cons, kLt,
        realize_cLtF, realize_cEqF]
      rw [ih k']
      rfl

/-! ## Regular-expression extents -/

noncomputable def subF {d : ℕ} (T : TT L D d) (π1 π2 : List ℕ) : (LO L).Formula (Fin 2 × Fin D) :=
  bF (isStart T π1 = true ∧ π2 = endPath T π1) ⊓
    Formula.iInf fun j : Fin D =>
      if j.val < depth T π2 then Term.equal (Term.var (0, j)) (Term.var (1, j)) else ⊤

theorem realize_subF {d : ℕ} (T : TT L D d) (π1 π2 : List ℕ) (v : Fin 2 × Fin D → A) :
    (subF T π1 π2).Realize v ↔ (isStart T π1 = true ∧ π2 = endPath T π1) ∧
      ∀ j : Fin D, j.val < depth T π2 → v (0, j) = v (1, j) := by
  simp only [subF, Formula.realize_inf, realize_bF, Formula.realize_iInf]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  split <;> simp [*]

end Tmpl
