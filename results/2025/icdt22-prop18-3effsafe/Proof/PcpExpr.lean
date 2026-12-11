import Proof.PcpFml

/-!
# The expression `F`

`F` is nonempty on a database exactly when `R₀` is the literal relation `Lit`
(given as a list of constant tuples, plus a base tuple), the values of `R₀` lie
in the domain `R₄`, and the database satisfies `Ψ`.
-/

open Problem

namespace Proof

/-- The base tuple of the literal comb. -/
def base : List ℕ := [0, 0, 0, 0]

/-- A literal relation, as a right comb of unions of constant tuples. -/
def litE : List (List ℕ) → Expr
  | [] => .const base
  | t :: l => .union (.const t) (litE l)

/-- Values of columns 2, 3, 4 of `R₀` outside the domain. -/
def colsE : Expr :=
  .union (.diff (.proj [2] (.rel 0)) (.rel 4))
    (.union (.diff (.proj [3] (.rel 0)) (.rel 4)) (.diff (.proj [4] (.rel 0)) (.rel 4)))

/-- The expression `F`. -/
def FE (l : List (List ℕ)) : Expr :=
  .diff (.diff (.proj [] (comp 4 8 Psi))
      (.proj [] (.union (.diff (.rel 0) (litE l)) (.diff (litE l) (.rel 0)))))
    (.proj [] colsE)

theorem sem_litE (lam D : ℕ → Set (List ℕ)) :
    ∀ l : List (List ℕ), (litE l).sem lam D = {t | t ∈ l ∨ t = base}
  | [] => by ext t; simp [litE, Expr.sem]
  | t :: l => by
    ext u
    simp only [litE, Expr.sem, sem_litE lam D l, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, List.mem_cons]
    tauto

theorem noExt_litE : ∀ l, NoExt (litE l)
  | [] => trivial
  | _ :: l => ⟨trivial, noExt_litE l⟩

theorem noExt_FE (l : List (List ℕ)) : NoExt (FE l) := by
  simp only [FE, colsE, NoExt]
  exact ⟨⟨noExt_comp _ _ _, ⟨⟨trivial, noExt_litE l⟩, ⟨noExt_litE l, trivial⟩⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩

theorem arity_litE (A : List ExtPred) :
    ∀ l : List (List ℕ), (∀ t ∈ l, t.length = 4) → (litE l).arity S0 A = 4
  | [], _ => rfl
  | t :: l, h => by simp [litE, Expr.arity, h t (by simp)]

theorem wf_litE (A : List ExtPred) :
    ∀ l : List (List ℕ), (∀ t ∈ l, t.length = 4) → (litE l).WellFormed S0 A
  | [], _ => trivial
  | t :: l, h => ⟨trivial, wf_litE A l (fun u hu => h u (by simp [hu])), by
      rw [arity_litE A l (fun u hu => h u (by simp [hu]))]
      exact h t (by simp)⟩

theorem wf_FE (A : List ExtPred) (l : List (List ℕ)) (hl : ∀ t ∈ l, t.length = 4) :
    (FE l).WellFormed S0 A := by
  have h4 := arity_litE A l hl
  have hc := wf_comp S0 A 4 (by rfl) (by decide) 8 Psi scoped_Psi ar_Psi
  have h8 := arity_comp S0 A 4 rfl 8 Psi
  simp [FE, colsE, Expr.WellFormed, Expr.arity, h4, hc, wf_litE A l hl, h8]
  simp [S0]

theorem sem_proj_nil (lam D : ℕ → Set (List ℕ)) (e : Expr) :
    (Expr.proj [] e).sem lam D = {t | t = [] ∧ (e.sem lam D).Nonempty} := by
  ext t
  simp only [Expr.sem, List.map_nil, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨rfl, u, hu⟩
  · rintro ⟨rfl, u, hu⟩; exact ⟨u, hu, rfl⟩

/-- **Semantics of `F`.** -/
theorem FE_nonempty (lam D : ℕ → Set (List ℕ)) (l : List (List ℕ))
    (hS : ∀ r, ∀ a ∈ D r, a.length = S0.getD r 0) :
    ((FE l).sem lam D).Nonempty ↔
      Good D (AD D 4) ∧ D 0 = {t | t ∈ l ∨ t = base} ∧
        ∀ t ∈ D 0, at' t 2 ∈ AD D 4 ∧ at' t 3 ∈ AD D 4 ∧ at' t 4 ∈ AD D 4 := by
  have hc := sem_comp D 4 lam S0 hS rfl 8 Psi scoped_Psi ar_Psi
  have sd : ∀ e f : Expr, (Expr.diff e f).sem lam D = e.sem lam D \ f.sem lam D := fun _ _ => rfl
  rw [FE, sd, sd, sem_proj_nil, sem_proj_nil, sem_proj_nil, hc]
  simp only [Expr.sem, sem_litE]
  constructor
  · rintro ⟨t, ⟨⟨rfl, u, hu1, hu2, hu3⟩, hH⟩, hC⟩
    simp only [Set.mem_ofPred_eq, true_and, Set.not_nonempty_iff_eq_empty] at hH hC
    refine ⟨(eval_Psi D _ _).mp hu3, ?_, ?_⟩
    · ext v
      have := congrArg (v ∈ ·) hH
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        eq_iff_iff, iff_false, not_or, not_and, not_not] at this
      simp only [Set.mem_ofPred_eq]
      by_cases hv : v ∈ l <;> by_cases hb : v = base <;> tauto
    · intro t ht
      simp only [colsE, Expr.sem, Set.ext_iff, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_or, not_and, not_not, forall_exists_index,
        and_imp] at hC
      refine ⟨?_, ?_, ?_⟩
      · exact (hC _).1 t ht rfl
      · exact (hC _).2.1 t ht rfl
      · exact (hC _).2.2 t ht rfl
  · rintro ⟨hg, h0, hcols⟩
    obtain ⟨a, ha, -⟩ := hg.s1
    refine ⟨[], ⟨⟨rfl, List.replicate 8 a, by simp, ?_, (eval_Psi D _ _).mpr hg⟩, ?_⟩, ?_⟩
    · intro x hx; rw [List.eq_of_mem_replicate hx]; exact ha
    · simp only [Set.mem_ofPred_eq, true_and, Set.not_nonempty_iff_eq_empty]
      rw [h0]; ext v; simp
    · simp only [Set.mem_ofPred_eq, true_and, Set.not_nonempty_iff_eq_empty]
      ext v
      simp only [colsE, Expr.sem, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      rintro (⟨⟨t, ht, rfl⟩, hn⟩ | ⟨⟨t, ht, rfl⟩, hn⟩ | ⟨⟨t, ht, rfl⟩, hn⟩)
      · exact hn (by simpa [AD] using (hcols t ht).1)
      · exact hn (by simpa [AD] using (hcols t ht).2.1)
      · exact hn (by simpa [AD] using (hcols t ht).2.2)

end Proof
