import Proof.Sem3

/-!
# The produced instance is well formed, and safe exactly when the kernel has no model
-/

namespace Proof

open Problem FirstOrder FirstOrder.Language DescriptiveComplexity

/-! ## Arities -/

section Arity

variable (S : List ℕ) (E : List (ℕ × Finset AccessPattern))

theorem arity_Upow (h0 : S[0]? = some 1) : ∀ n, arity S E (Upow n) = some n
  | 0 => rfl
  | n + 1 => by simp [Upow, arity, arity_Upow h0 n, h0]

theorem arity_emp (h0 : S[0]? = some 1) (n : ℕ) : arity S E (emp n) = some n := by
  simp [emp, arity, arity_Upow S E h0]

theorem arity_foldr_prod {ι : Type} (f : ι → ℕ) :
    ∀ (l : List ι), (∀ i ∈ l, S[f i]? = some 1) →
      arity S E (l.foldr (fun i acc => .prod (.db (f i)) acc) (.const [])) = some l.length
  | [], _ => rfl
  | i :: l, h => by
    simp only [List.foldr_cons, arity, h i (by simp), Option.bind_eq_bind, Option.bind_some,
      arity_foldr_prod f l (fun j hj => h j (by simp [hj])), List.length_cons]
    congr 1; omega

theorem arity_foldr_union {ι : Type} (g : ι → Expr) (k : ℕ) (term : Expr) (ht : arity S E term = some k) :
    ∀ (l : List ι), (∀ i ∈ l, arity S E (g i) = some k) →
      arity S E (l.foldr (fun i acc => .union (g i) acc) term) = some k
  | [], _ => ht
  | i :: l, h => by
    simp [arity, h i (by simp), arity_foldr_union g k term ht l (fun j hj => h j (by simp [hj]))]

theorem arity_union_list (k : ℕ) (term : Expr) (ht : arity S E term = some k) (l : List Expr)
    (h : ∀ p ∈ l, arity S E p = some k) : arity S E (l.foldr .union term) = some k :=
  arity_foldr_union S E id k term ht l h

theorem arity_selAll (ps : List (ℕ × ℕ)) (e : Expr) (a : ℕ) (he : arity S E e = some a)
    (hp : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ a ∧ 1 ≤ p.2 ∧ p.2 ≤ a) : arity S E (selAll ps e) = some a := by
  induction ps with
  | nil => exact he
  | cons p ps ih =>
    simp only [selAll, List.foldr_cons] at ih ⊢
    have := hp p (by simp)
    rw [arity, ih (fun q hq => hp q (by simp [hq]))]
    simp [this]

theorem arity_posList (n : ℕ) : ∀ k ∈ posList n, 1 ≤ k ∧ k ≤ n := by
  intro k hk
  simp only [posList, List.mem_map, List.mem_range] at hk
  obtain ⟨i, hi, rfl⟩ := hk
  omega

theorem length_posList (n : ℕ) : (posList n).length = n := by simp [posList]

variable {L' : FirstOrder.Language.{0, 0}} [L'.IsRelational] (nm' : ∀ {l : ℕ}, L'.Relations l → ℕ)

theorem arity_trans (h0 : S[0]? = some 1) :
    ∀ {n : ℕ} (f : L'.BoundedFormula Empty n),
      (∀ l (R : L'.Relations l), ⟨l, R⟩ ∈ symsOf f → S[nm' R]? = some l) →
      arity S E (trans nm' f) = some n
  | n, .falsum, _ => arity_emp S E h0 n
  | n, .equal t₁ t₂, _ => by
    have := termIdx_lt t₁; have := termIdx_lt t₂
    simp only [trans]
    rw [arity, arity_Upow S E h0]
    simp; omega
  | n, .rel (l := l) R ts, hR => by
    have hRl := hR l R (by simp [symsOf])
    have hp : arity S E (Expr.prod (Upow n) (.db (nm' R))) = some (n + l) := by
      simp [arity, arity_Upow S E h0, hRl]
    have hs := arity_selAll S E
      ((List.finRange l).map fun p : Fin l => (n + (p : ℕ) + 1, termIdx (ts p) + 1)) _ _ hp (by
      intro p hp
      simp only [List.mem_map, List.mem_finRange, true_and] at hp
      obtain ⟨q, rfl⟩ := hp
      have := termIdx_lt (ts q)
      omega)
    simp only [trans]
    rw [arity, hs]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [if_pos (fun k hk => by have := arity_posList n k hk; omega), length_posList]
  | n, .imp f g, hR => by
    have hf := arity_trans h0 f (fun l R h => hR l R (by simp [symsOf, h]))
    have hg := arity_trans h0 g (fun l R h => hR l R (by simp [symsOf, h]))
    simp [trans, arity, arity_Upow S E h0, hf, hg]
  | n, .all f, hR => by
    have hf := arity_trans h0 f (fun l R h => hR l R (by simp [symsOf, h]))
    simp only [trans]
    rw [arity, arity_Upow S E h0]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [arity, arity, arity_Upow S E h0, hf]
    simp only [Option.bind_eq_bind, Option.bind_some, if_true]
    rw [if_pos (fun k hk => by have := arity_posList n k hk; omega), length_posList]
    simp

end Arity

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] {B : SOBlock} (φ : (Lst L B).Sentence)
variable (A : Type) [L.Structure A] [LinearOrder A] [Fintype A]

section WF

variable {E : List (ℕ × Finset AccessPattern)}

theorem arity_tblE {k : ℕ} (ψ : (L.sum Language.order).Formula (Fin k)) (js : List (Fin k)) (term : Expr)
    (ht : arity (schemaA φ A) E term = some js.length) :
    arity (schemaA φ A) E (tblE (A := A) (c0 φ) ψ js term) = some js.length := by
  apply arity_foldr_union _ _ _ _ _ ht
  intro ā _
  exact arity_foldr_prod _ _ _ js (fun j _ => schemaA_N φ A _)

theorem arity_T1 : arity (schemaA φ A) E (T1 φ A) = some 1 :=
  arity_tblE φ A _ [0] _ (arity_emp _ _ (schemaA_zero φ A) 1)

theorem arity_TEq : arity (schemaA φ A) E (TEq φ A) = some 2 :=
  arity_tblE φ A _ [0, 0] _ (arity_emp _ _ (schemaA_zero φ A) 2)

theorem arity_TNe : arity (schemaA φ A) E (TNe φ A) = some 2 :=
  arity_tblE φ A _ [0, 1] _ (arity_emp _ _ (schemaA_zero φ A) 2)

theorem arity_pIncl (X Y : Expr) (k : ℕ) (hX : arity (schemaA φ A) E X = some k)
    (hY : arity (schemaA φ A) E Y = some k) : arity (schemaA φ A) E (pIncl X Y) = some 0 := by
  simp [pIncl, arity, hX, hY]

theorem arity_pieces : ∀ p ∈ pieces φ A, arity (schemaA φ A) E p = some 0 := by
  intro p hp
  simp only [pieces, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hp
  rcases hp with ⟨j, hp⟩ | hp
  · have hs := schemaA_sym φ A j j.2
    revert hp hs
    generalize (syms φ)[j] = s
    rcases s with ⟨l, (r | o) | i⟩
    · intro hp hs
      have hT : arity (schemaA φ A) E (tblE (A := A) (c0 φ) (relF r) (List.finRange l) (emp l)) = some l := by
        have := arity_tblE φ A (E := E) (relF r) (List.finRange l) (emp l)
          (by rw [List.length_finRange]; exact arity_emp _ _ (schemaA_zero φ A) l)
        rwa [List.length_finRange] at this
      have hdb : arity (schemaA φ A) E (.db (2 + j)) = some l := hs
      simp only [lpieces, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact arity_pIncl φ A _ _ l hT hdb
      · exact arity_pIncl φ A _ _ l hdb hT
    · intro hp; exact (List.not_mem_nil hp).elim
    · intro hp; exact (List.not_mem_nil hp).elim
  · simp only [fixedPieces, List.mem_cons, List.not_mem_nil, or_false] at hp
    have h1 : arity (schemaA φ A) E (.db 1) = some 1 := schemaA_one φ A
    have h0 : arity (schemaA φ A) E (.db 0) = some 1 := schemaA_zero φ A
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact arity_pIncl φ A _ _ 1 (arity_T1 φ A) h1
    · exact arity_pIncl φ A _ _ 1 h1 (arity_T1 φ A)
    · exact arity_pIncl φ A _ _ 1 (arity_T1 φ A) h0
    · simp [arity, arity_TEq φ A]
    · simp [arity, arity_TNe φ A]

theorem arity_Gexp : arity (schemaA φ A) E (Gexp φ A) = some 0 := by
  have hpc : arity (schemaA φ A) E (pcE A (c0 φ)) = some (sortedA A).length :=
    arity_foldr_prod _ _ _ _ (fun a _ => schemaA_N φ A a)
  have hV : arity (schemaA φ A) E (Vexp φ A) = some 0 :=
    arity_union_list _ _ 0 _ (arity_emp _ _ (schemaA_zero φ A) 0) _ (arity_pieces φ A)
  simp [Gexp, arity, hpc, hV]

theorem arity_transφ : arity (schemaA φ A) E (trans (nm φ) φ) = some 0 := by
  apply arity_trans _ _ _ (schemaA_zero φ A)
  intro l R hR
  have hRs : (⟨l, R⟩ : Σ l, (Lst L B).Relations l) ∈ syms φ := hR
  rcases R with (r | o) | i
  · show (schemaA φ A)[2 + symIdx φ _]? = some l
    rw [schemaA_sym φ A _ (symIdx_lt φ hRs), getElem_symIdx φ hRs]
  · cases o; exact schemaA_one φ A
  · show (schemaA φ A)[2 + symIdx φ _]? = some l
    rw [schemaA_sym φ A _ (symIdx_lt φ hRs), getElem_symIdx φ hRs]

theorem wellFormed_instA : WellFormed (instA φ A) := by
  refine ⟨?_, ?_⟩
  · intro e he p hp
    simp [instA] at he; subst he; simp at hp
  · show (arity (schemaA φ A) [(1, ∅)] (mainE φ A)).isSome
    simp [mainE, arity, arity_transφ φ A, arity_Gexp φ A]

end WF

/-! ## Safety -/

/-- An interpretation of the external predicate by all unary tuples. -/
def lamAll : ℕ → Set Tuple := fun _ => {t | t.length = 1}

theorem isInterpretation_lamAll : IsInterpretation [(1, ∅)] lamAll := by
  intro l hl
  have : l = 0 := by simpa using hl
  subst this
  refine ⟨fun t ht => ht, fun p hp => by simp at hp, ?_⟩
  simp only [List.getElem_cons_zero, trivialPattern]
  have hacc : ∀ α : Tuple, α.length = 1 →
      access (lamAll 0) (Finset.Icc 1 1) ∅ α = {[]} := by
    intro α hα
    ext β
    simp only [access, restrict, Finset.sort_empty, List.map_nil, Set.mem_singleton_iff,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨γ, -, -, rfl⟩; rfl
    · rintro rfl
      refine ⟨α, hα, ?_, rfl⟩
      match α, hα with
      | [v], _ => simp [Finset.Icc_self, Finset.sort_singleton]
  refine ⟨fun α hα => ?_, fun _ => [([] : Tuple)], Computable.const _, fun α hα => ?_⟩
  · dsimp only at hα ⊢
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hα
    rw [hacc α hα]; exact Set.finite_singleton _
  · dsimp only at hα ⊢
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hα
    rw [hacc α hα]; ext β; simp

theorem isSafe_instA_iff : IsSafe (instA φ A) ↔ ¬ ∃ m, SORealize (newLang L) (A ⊕ Fin m) [B] φ true := by
  constructor
  · intro hs hm
    obtain ⟨D, hD, t, ht⟩ := (sem_iff φ (A := A) lamAll).mpr hm
    have hfin := hs lamAll D isInterpretation_lamAll hD
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => [k] ++ t) _ _ hfin
    · intro a b h; simpa using h
    · intro k
      exact ⟨[k], rfl, t, ht, rfl⟩
  · intro hn lam D _ hD
    have hempty : eval lam D (.prod (trans (nm φ) φ) (Gexp φ A)) = ∅ := by
      by_contra hne
      exact hn ((sem_iff φ lam).mp ⟨D, hD, Set.nonempty_iff_ne_empty.mpr hne⟩)
    have : eval lam D (mainE φ A) = ∅ := by
      ext t
      simp only [mainE, mem_eval_prod, hempty, Set.mem_empty_iff_false, false_and, exists_false,
        and_false, iff_false]
    show (eval lam D (mainE φ A)).Finite
    rw [this]; exact Set.finite_empty

theorem isYes_instA_iff : IsYes (instA φ A) ↔ ¬ ∃ m, SORealize (newLang L) (A ⊕ Fin m) [B] φ true :=
  ⟨fun h => (isSafe_instA_iff φ A).mp h.2, fun h => ⟨wellFormed_instA φ A, (isSafe_instA_iff φ A).mpr h⟩⟩

end Proof
