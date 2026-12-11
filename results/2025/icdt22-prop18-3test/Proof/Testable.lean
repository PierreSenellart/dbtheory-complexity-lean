import Proof.Use

/-!
# Testability of `π₁(L) × F`

For an expression `F` of arity `0` without external predicates, and a binary external
predicate `L` with no listed access pattern, the expression `π₁(L) × F` is testable iff `F`
is empty on every database (Proposition 18 of the paper, proof of item 3, and item 1 for
`E₁ = π₁(L)`).
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open Problem

/-- The instance `π₁(L₀) × F` over the database schema `S`, with `L₀` binary and `E(L₀) = ∅`. -/
def mkInst (S : List ℕ) (F : Expr) : Instance :=
  ⟨S, [(2, [])], .prod (.proj [1] (.ext 0)) F⟩

theorem restrict_pos2 (u v : ℕ) : restrict [u, v] (positions 2) = [u, v] := by
  have h1 : positions 2 = [1, 2].toFinset := by decide
  have h2 : (positions 2).sort (· ≤ ·) = [1, 2] := by
    rw [h1]; exact (List.toFinset_sort _ (by decide)).mpr (by decide)
  rw [restrict, h2]; simp

theorem accessOracle_eq (R : Set (List ℕ)) (I O : Finset ℕ) (s : List ℕ → Finset (List ℕ))
    (hs : ∀ α, access R I O α = ↑(s α)) :
    accessOracle R I O = fun n => Option.casesOn (Encodable.decode (α := List ℕ) n) 0
      (fun α => Encodable.encode (s α)) := by
  funext n
  unfold accessOracle
  cases Encodable.decode (α := List ℕ) n with
  | none => rfl
  | some α =>
    have hf : (access R I O α).Finite := by rw [hs]; exact Finset.finite_toSet _
    simp only [dif_pos hf]
    congr 1
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, hs]

/-- The interpretation of `L₀` as the empty relation or as the single tuple `[u, v]`. -/
def lamOf (o : Option (ℕ × ℕ)) : ℕ → Set (List ℕ) :=
  fun l => if l = 0 then (match o with | none => ∅ | some (u, v) => {[u, v]}) else ∅

/-- The access set of `lamOf o` for the trivial pattern. -/
def accSet (o : Option (ℕ × ℕ)) (α : List ℕ) : Finset (List ℕ) :=
  match o with
  | none => ∅
  | some (u, v) => if α = [u, v] then {[]} else ∅

theorem access_lamOf (o : Option (ℕ × ℕ)) (α : List ℕ) :
    access (lamOf o 0) (positions 2) ∅ α = ↑(accSet o α) := by
  ext β
  cases o with
  | none => simp [access, lamOf, accSet]
  | some p =>
    obtain ⟨u, v⟩ := p
    simp only [access, lamOf, accSet, if_true, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_setOf_eq, restrict_pos2]
    by_cases h : α = [u, v]
    · subst h; simp [restrict]
    · rw [if_neg h]; simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h', -⟩; exact h h'.symm

theorem computable_lamOf (o : Option (ℕ × ℕ)) :
    Computable (accessOracle (lamOf o 0) (positions 2) ∅) := by
  rw [accessOracle_eq _ _ _ _ (access_lamOf o)]
  cases o with
  | none =>
    exact (Primrec.option_casesOn Primrec.decode (Primrec.const 0)
      (Primrec₂.const (Encodable.encode (∅ : Finset (List ℕ))))).to_comp
  | some p =>
    obtain ⟨u, v⟩ := p
    have : (fun (α : List ℕ) => Encodable.encode (accSet (some (u, v)) α)) =
        fun α => if α = [u, v] then Encodable.encode ({[]} : Finset (List ℕ))
          else Encodable.encode (∅ : Finset (List ℕ)) := by
      funext α; simp only [accSet]; split_ifs <;> rfl
    simp only [this]
    refine (Primrec.option_casesOn Primrec.decode (Primrec.const 0) ?_).to_comp
    have hc : Primrec (fun (α : List ℕ) => if α = [u, v] then
        Encodable.encode ({[]} : Finset (List ℕ)) else Encodable.encode (∅ : Finset (List ℕ))) :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const _)) (Primrec.const _)
        (Primrec.const _)
    exact hc.comp Primrec.snd

theorem availablePatterns_mkInst (S : List ℕ) (F : Expr) (l : ℕ) :
    availablePatterns (mkInst S F) l = if l = 0 then [(positions 2, ∅)] else [] := by
  unfold availablePatterns
  rcases l with _ | l
  · rfl
  · simp [mkInst]

theorem isInterp_lamOf (S : List ℕ) (F : Expr) (o : Option (ℕ × ℕ)) :
    IsInterp (mkInst S F) (lamOf o) := by
  intro l le hle
  rcases l with _ | l
  · simp only [mkInst, List.getElem?_cons_zero, Option.mem_def, Option.some.injEq] at hle
    subst hle
    refine ⟨fun t ht => ?_, fun p hp => ?_⟩
    · cases o with
      | none => simp [lamOf] at ht
      | some p => obtain ⟨u, v⟩ := p; simp [lamOf] at ht; subst ht; rfl
    · rw [availablePatterns_mkInst, if_pos rfl, List.mem_singleton] at hp
      subst hp
      refine ⟨fun α _ => ?_, computable_lamOf o⟩
      rw [access_lamOf]; exact Finset.finite_toSet _
  · simp [mkInst] at hle

theorem oracles_agree (S : List ℕ) (F : Expr) (u v : ℕ) (T : Finset ℕ)
    (hT : ∀ m ∈ T, Encodable.decode (α := List ℕ) m ≠ some [u, v]) :
    Agree T (oracles (mkInst S F) (lamOf none)) (oracles (mkInst S F) (lamOf (some (u, v)))) := by
  intro l I O m hm
  unfold oracles
  by_cases hl : l = 0
  · subst hl
    rw [availablePatterns_mkInst, if_pos rfl]
    by_cases hIO : (I, O) ∈ [(positions 2, (∅ : Finset ℕ))]
    · rw [if_pos hIO, if_pos hIO]
      rw [List.mem_singleton, Prod.mk.injEq] at hIO
      obtain ⟨rfl, rfl⟩ := hIO
      congr 1
      rw [accessOracle_eq _ _ _ _ (access_lamOf _), accessOracle_eq _ _ _ _ (access_lamOf _)]
      simp only
      have := hT m hm
      cases h : Encodable.decode (α := List ℕ) m with
      | none => rfl
      | some α =>
        rw [h] at this
        have hα : α ≠ [u, v] := fun e => this (by rw [e])
        simp only [accSet, if_neg hα]
    · rw [if_neg hIO, if_neg hIO]
  · rw [availablePatterns_mkInst, if_neg hl]
    simp

theorem sem_mkInst_empty_of (S : List ℕ) (F : Expr) (lam : ℕ → Set (List ℕ))
    (D : List (List (List ℕ))) (a : ℕ) (h : [a] ∈ (mkInst S F).expr.sem lam D) :
    [] ∈ F.sem lam D := by
  obtain ⟨t₁, ht₁, t₂, ht₂, he⟩ := h
  obtain ⟨u, -, rfl⟩ := ht₁
  have : t₂ = [] := by
    simp at he
    exact he.2
  subst this
  exact ht₂

theorem not_mem_sem_none (S : List ℕ) (F : Expr) (D : List (List (List ℕ))) (a : ℕ) :
    [a] ∉ (mkInst S F).expr.sem (lamOf none) D := by
  rintro ⟨t₁, ht₁, t₂, ht₂, he⟩
  obtain ⟨u, hu, rfl⟩ := ht₁
  change u ∈ lamOf none 0 at hu
  simp [lamOf] at hu

theorem mem_sem_some (S : List ℕ) (F : Expr) (D : List (List (List ℕ))) (a v : ℕ)
    (h : [] ∈ F.sem (lamOf (some (a, v))) D) :
    [a] ∈ (mkInst S F).expr.sem (lamOf (some (a, v))) D :=
  ⟨[a], ⟨[a, v], show [a, v] ∈ lamOf (some (a, v)) 0 by simp [lamOf], by simp⟩, [], h, by simp⟩

/-- **Testability of `π₁(L₀) × F`.** -/
theorem isYes_mkInst_iff (S : List ℕ) (F : Expr)
    (hF : ∀ lam lam' D, F.sem lam D = F.sem lam' D)
    (har : F.arity (mkInst S F) = some 0) :
    IsYes (mkInst S F) ↔
      ¬ ∃ D, IsDatabase (mkInst S F) D ∧ [] ∈ F.sem (fun _ => ∅) D := by
  have har' : (mkInst S F).expr.arity (mkInst S F) = some 1 := by
    simp [mkInst, Expr.arity] at har ⊢
    rw [har]; rfl
  constructor
  · rintro ⟨-, k, hk, c, hc⟩ ⟨D, hD, hFD⟩
    rw [har'] at hk; cases hk
    have h0 := hc (lamOf none) (isInterp_lamOf S F none) D hD [0] rfl
    rw [if_neg (not_mem_sem_none S F D 0)] at h0
    have hmem : (0 : ℕ) ∈ c.eval (oracles (mkInst S F) (lamOf none)) (Encodable.encode (D, [0])) := by
      rw [h0]; exact Part.mem_some 0
    obtain ⟨T, hT⟩ := use_principle c _ _ 0 hmem
    -- a value `v` such that `[0, v]` is not decoded from `T`
    have hinf : (Set.range fun v : ℕ => some [0, v]).Infinite :=
      Set.infinite_range_of_injective fun v w h => by simpa using h
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hinf.exists_notMem_finset (T.image (Encodable.decode (α := List ℕ)))
    have hag := oracles_agree S F 0 v T fun m hm e => hv (Finset.mem_image.mpr ⟨m, hm, e⟩)
    have h1 := hc (lamOf (some (0, v))) (isInterp_lamOf S F _) D hD [0] rfl
    have hin : [0] ∈ (mkInst S F).expr.sem (lamOf (some (0, v))) D :=
      mem_sem_some S F D 0 v (by rw [hF _ (fun _ => ∅)]; exact hFD)
    rw [if_pos hin] at h1
    have := hT _ hag
    rw [h1] at this
    exact absurd (Part.mem_some_iff.mp this) (by decide)
  · intro hn
    refine ⟨fun le hle p hp => ?_, 1, har', OCode.zero, fun lam _ D hD α hα => ?_⟩
    · simp [mkInst] at hle; subst hle; simp at hp
    · obtain ⟨a, rfl⟩ : ∃ a, α = [a] := by
        match α, hα with
        | [a], _ => exact ⟨a, rfl⟩
      rw [if_neg]
      · rfl
      · intro h
        exact hn ⟨D, hD, by rw [hF _ lam]; exact sem_mkInst_empty_of S F lam D a h⟩

end Proof
