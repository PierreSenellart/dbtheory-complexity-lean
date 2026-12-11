import Proof.Use
import Proof.Translate

/-!
# The reduction: `π₁(L) × F` is testable iff `F` is always empty

Following the paper (proof of Proposition 18): with the access schema having one binary external
predicate `L` (with only the trivial access pattern), and `F = tr n ψ` an expression without
external predicates, the expression `E₁ × F` with `E₁ = π₁(L)` is testable iff `F` is empty on
every database, iff `ψ` is not finitely satisfiable.
-/

namespace Proof

open Problem Cslib.Logic.FO RawFormula

/-! ## Oracles of relations accessed with output `∅` -/

theorem sort_positions_two : (positions 2).sort (· ≤ ·) = [1, 2] := by
  have : positions 2 = [1, 2].toFinset := by decide
  rw [this, List.toFinset_sort _ (by decide)]
  decide

theorem restrict_empty (γ : List ℕ) : restrict γ ∅ = [] := by simp [restrict]

theorem restrict_pair (a b : ℕ) : restrict [a, b] (positions 2) = [a, b] := by
  simp [restrict, sort_positions_two]

/-- The oracle answers of an `I ⇝ ∅` access, given its membership test `p`. -/
def oval (p : List ℕ → Bool) (n : ℕ) : ℕ :=
  Option.casesOn (Encodable.decode (α := List ℕ) n) 0 fun α =>
    cond (p α) (Encodable.encode ({[]} : Finset (List ℕ))) (Encodable.encode (∅ : Finset (List ℕ)))

theorem computable_oval {p : List ℕ → Bool} (hp : Computable p) : Computable (oval p) :=
  Computable.option_casesOn Computable.decode (Computable.const 0)
    ((Computable.cond (hp.comp Computable.snd) (Computable.const _)
      (Computable.const _)).to₂)

theorem access_empty_out (R : Set (List ℕ)) (I : Finset ℕ) (α : List ℕ) :
    access R I ∅ α = {β | (∃ γ ∈ R, restrict γ I = α) ∧ β = []} := by
  ext β
  simp only [access, restrict_empty, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨γ, hγ, h1, rfl⟩; exact ⟨⟨γ, hγ, h1⟩, rfl⟩
  · rintro ⟨⟨γ, hγ, h1⟩, rfl⟩; exact ⟨γ, hγ, h1, rfl⟩

theorem access_finite (R : Set (List ℕ)) (I : Finset ℕ) (α : List ℕ) :
    (access R I ∅ α).Finite := by
  refine (Set.finite_singleton []).subset fun β hβ => ?_
  rw [access_empty_out] at hβ
  exact hβ.2

theorem accessOracle_eq (R : Set (List ℕ)) (I : Finset ℕ) (p : List ℕ → Bool)
    (hR : ∀ α, (∃ γ ∈ R, restrict γ I = α) ↔ p α = true) : accessOracle R I ∅ = oval p := by
  funext n
  unfold accessOracle oval
  cases Encodable.decode (α := List ℕ) n with
  | none => rfl
  | some α =>
    simp only
    rw [dif_pos (access_finite R I α)]
    have : (access_finite R I α).toFinset = cond (p α) {[]} ∅ := by
      ext β
      rw [Set.Finite.mem_toFinset, access_empty_out, Set.mem_ofPred_eq, hR]
      cases p α <;> simp
    rw [this]
    cases p α <;> rfl

theorem supports_of (R : Set (List ℕ)) (I : Finset ℕ) (p : List ℕ → Bool) (hp : Computable p)
    (hR : ∀ α, (∃ γ ∈ R, restrict γ I = α) ↔ p α = true) : Supports R I ∅ :=
  ⟨fun α _ => access_finite R I α, by rw [accessOracle_eq R I p hR]; exact computable_oval hp⟩

/-! ## The instance -/

/-- The instance `π₁(L₀) × F` over the database schema `R₀/2, R₁/1` and the access schema
`L₀/2` (with only the trivial access pattern). -/
def inst (F : Expr) : Instance := ⟨[2, 1], [(2, [])], .prod (.proj [1] (.ext 0)) F⟩

theorem oracles_inst (F : Expr) (lam : ℕ → Set (List ℕ)) (l : ℕ) (I O : Finset ℕ) (m : ℕ) :
    oracles (inst F) lam l I O m =
      if l = 0 ∧ I = positions 2 ∧ O = ∅ then Part.some (accessOracle (lam 0) I O m)
      else Part.none := by
  rcases l with _ | l
  · simp [oracles, availablePatterns, inst]
  · simp [oracles, availablePatterns, inst]

theorem isInterp_inst (F : Expr) (lam : ℕ → Set (List ℕ)) (h0 : ∀ t ∈ lam 0, t.length = 2)
    (hs : Supports (lam 0) (positions 2) ∅) : IsInterp (inst F) lam := by
  intro l le hle
  rcases l with _ | l
  · simp only [inst, List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hle
    subst hle
    refine ⟨h0, ?_⟩
    simp only [availablePatterns, inst, List.getElem?_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq]
    exact hs
  · simp [inst] at hle

/-- The empty interpretation. -/
def lam₁ : ℕ → Set (List ℕ) := fun _ => ∅

/-- The interpretation `L₀ = {(0, w)}`. -/
def lam₂ (w : ℕ) : ℕ → Set (List ℕ) := fun l => if l = 0 then {[0, w]} else ∅

theorem isInterp_lam₁ (F : Expr) : IsInterp (inst F) lam₁ :=
  isInterp_inst F lam₁ (fun _ h => h.elim)
    (supports_of _ _ (fun _ => false) (Computable.const false) (fun α => by simp [lam₁]))

theorem isInterp_lam₂ (F : Expr) (w : ℕ) : IsInterp (inst F) (lam₂ w) :=
  isInterp_inst F (lam₂ w) (fun t h => by simp only [lam₂, if_true] at h; rw [h]; rfl)
    (supports_of _ _ (fun α => decide (α = [0, w]))
      (Primrec.eq.comp Primrec.id (Primrec.const _)).decide.to_comp
      (fun α => by simp [lam₂, restrict_pair, eq_comm]))

theorem arity_inst (F : Expr) (n : ℕ) (hF : F.arity (inst F) = some n) :
    (inst F).expr.arity (inst F) = some (1 + n) :=
  arity_prod' _ (arity_proj' (inst F) (k := 2) rfl (by simp)) hF

/-! ## Correctness of the reduction -/

theorem isYes_inst_iff {n : ℕ} (hn : 1 ≤ n) {ψ : RawFormula} (hb : ψ.varBound ≤ n)
    (ha : ∀ a ∈ ψ.atoms, a = (0, 2)) : IsYes (inst (tr n ψ)) ↔ ¬FinSat ψ := by
  have har : (inst (tr n ψ)).expr.arity (inst (tr n ψ)) = some (1 + n) :=
    arity_inst _ n (arity_tr _ rfl rfl n hn ψ hb)
  constructor
  · rintro ⟨-, k, hk, c, hc⟩ hsat
    rw [har, Option.some.injEq] at hk
    subst hk
    obtain ⟨D, hDl, hD0, hD1, t, htl, ht⟩ := exists_db_of_finSat n hb ha hsat
    have hDB : IsDatabase (inst (tr n ψ)) D := by
      refine ⟨hDl, fun r k hk p hp => ?_⟩
      rcases r with _ | _ | r
      · simp only [inst, List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hk
        subst hk; exact hD0 p hp
      · simp only [inst, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.mem_def,
          Option.some.injEq] at hk
        subst hk; exact hD1 p hp
      · simp [inst] at hk
    have hα : (0 :: t).length = 1 + n := by simp [htl]; omega
    have h1 := hc lam₁ (isInterp_lam₁ _) D hDB (0 :: t) hα
    have hnot : (0 :: t) ∉ (inst (tr n ψ)).expr.sem lam₁ D := by
      simp [inst, Expr.sem, lam₁]
    rw [if_neg hnot] at h1
    obtain ⟨S, hS, hS'⟩ := finUse_eval _ c _ 0 (by rw [h1]; exact Part.mem_some 0)
    let g : ℕ → Query := fun w => (0, positions 2, ∅, Encodable.encode [0, w])
    have hfin : (g ⁻¹' S).Finite := hS.preimage fun a _ b _ h => by
      simp only [g, Prod.mk.injEq, true_and] at h
      simpa using Encodable.encode_injective h
    obtain ⟨w, hw⟩ := hfin.exists_notMem
    have hagree : Agree S (oracles (inst (tr n ψ)) lam₁) (oracles (inst (tr n ψ)) (lam₂ w)) := by
      rintro ⟨l, I, O, m⟩ hq
      simp only [oracles_inst]
      split_ifs with hc'
      · obtain ⟨rfl, rfl, rfl⟩ := hc'
        rw [accessOracle_eq (lam₁ 0) _ (fun _ => false) (fun α => by simp [lam₁]),
          accessOracle_eq (lam₂ w 0) _ (fun α => decide (α = [0, w]))
            (fun α => by simp [lam₂, restrict_pair, eq_comm])]
        congr 1
        unfold oval
        rcases hd : Encodable.decode (α := List ℕ) m with _ | β
        · rfl
        · simp only
          by_cases hβ : β = [0, w]
          · subst hβ
            exfalso
            apply hw
            have hm : Encodable.encode [0, w] = m := by
              rw [Denumerable.decode_eq_ofNat, Option.some.injEq] at hd
              rw [← hd, Denumerable.encode_ofNat]
            have hg : g w = (0, positions 2, ∅, m) := by simp only [g]; rw [hm]
            show g w ∈ S
            rw [hg]; exact hq
          · simp [hβ]
      · rfl
    have h2 : 0 ∈ c.eval (oracles (inst (tr n ψ)) (lam₂ w)) (Encodable.encode (D, 0 :: t)) :=
      hS' _ hagree
    have hmem : (0 :: t) ∈ (inst (tr n ψ)).expr.sem (lam₂ w) D := by
      simp only [inst, Expr.sem, Set.mem_ofPred_eq]
      exact ⟨[0], ⟨[0, w], by simp [lam₂], rfl⟩, t, ht _, rfl⟩
    rw [hc (lam₂ w) (isInterp_lam₂ _ w) D hDB (0 :: t) hα, if_pos hmem] at h2
    exact absurd (Part.mem_some_iff.1 h2) (by norm_num)
  · intro hns
    refine ⟨by simp [AccessSchemaWF, inst], 1 + n, har, OCode.zero,
      fun lam _ D _ α _ => ?_⟩
    rw [if_neg]
    · rfl
    · rintro ⟨t₁, -, t₂, ht₂, -⟩
      exact hns (finSat_of_mem lam D hn hb ha ht₂)

end Proof
