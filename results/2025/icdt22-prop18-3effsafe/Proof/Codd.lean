import Proof.Safety

/-!
# First-order formulas compiled to relational algebra

Codd's translation, relativized to a unary domain relation `R_ad` of the
database: a formula with variables `x₀, …, x_{k-1}` becomes an RA expression of
arity `k`, whose tuples are the assignments (over the domain) satisfying it.
-/

open Problem

namespace Proof

/-- Terms: variables and constants. -/
inductive Tm where
  | var (i : ℕ)
  | cst (n : ℕ)

/-- Value of a term. -/
def Tm.eval (ρ : ℕ → ℕ) : Tm → ℕ
  | var i => ρ i
  | cst n => n

/-- The constant of a term (`0` for a variable). -/
def Tm.cv : Tm → ℕ
  | var _ => 0
  | cst n => n

/-- First-order formulas over the database relations. -/
inductive Fml where
  | atom (r : ℕ) (ts : List Tm)
  | eq (i j : ℕ)
  | neg (φ : Fml)
  | and (φ ψ : Fml)
  | or (φ ψ : Fml)
  | ex (i : ℕ) (φ : Fml)

namespace Fml

/-- Semantics, with quantifiers ranging over `AD`. -/
def eval (D : ℕ → Set (List ℕ)) (AD : Set ℕ) : (ℕ → ℕ) → Fml → Prop
  | ρ, atom r ts => ts.map (Tm.eval ρ) ∈ D r
  | ρ, eq i j => ρ i = ρ j
  | ρ, neg φ => ¬ eval D AD ρ φ
  | ρ, and φ ψ => eval D AD ρ φ ∧ eval D AD ρ ψ
  | ρ, or φ ψ => eval D AD ρ φ ∨ eval D AD ρ ψ
  | ρ, ex i φ => ∃ a ∈ AD, eval D AD (Function.update ρ i a) φ

/-- Variables are among `x₀, …, x_{k-1}`. -/
def Scoped (k : ℕ) : Fml → Prop
  | atom _ ts => ∀ t ∈ ts, ∀ i, t = Tm.var i → i < k
  | eq i j => i < k ∧ j < k
  | neg φ => Scoped k φ
  | and φ ψ => Scoped k φ ∧ Scoped k ψ
  | or φ ψ => Scoped k φ ∧ Scoped k ψ
  | ex i φ => i < k ∧ Scoped k φ

theorem eval_congr (D : ℕ → Set (List ℕ)) (AD : Set ℕ) (k : ℕ) :
    ∀ (φ : Fml), Scoped k φ → ∀ ρ ρ' : ℕ → ℕ, (∀ i < k, ρ i = ρ' i) →
      (eval D AD ρ φ ↔ eval D AD ρ' φ)
  | atom r ts, h, ρ, ρ', hρ => by
    simp only [eval]
    have : ts.map (Tm.eval ρ) = ts.map (Tm.eval ρ') := by
      apply List.map_congr_left
      intro t ht
      cases t with
      | var i => exact hρ i (h _ ht i rfl)
      | cst n => rfl
    rw [this]
  | eq i j, h, ρ, ρ', hρ => by
    simp only [eval, hρ i h.1, hρ j h.2]
  | neg φ, h, ρ, ρ', hρ => by
    simp only [eval, eval_congr D AD k φ h ρ ρ' hρ]
  | and φ ψ, h, ρ, ρ', hρ => by
    simp only [eval, eval_congr D AD k φ h.1 ρ ρ' hρ, eval_congr D AD k ψ h.2 ρ ρ' hρ]
  | or φ ψ, h, ρ, ρ', hρ => by
    simp only [eval, eval_congr D AD k φ h.1 ρ ρ' hρ, eval_congr D AD k ψ h.2 ρ ρ' hρ]
  | ex i φ, h, ρ, ρ', hρ => by
    simp only [eval]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    apply eval_congr D AD k φ h.2
    intro j hj
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hρ j hj]

end Fml

/-! ### The compilation -/

/-- `R_ad^k`. -/
def pw (ad : ℕ) : ℕ → Expr
  | 0 => .const []
  | k + 1 => .prod (.rel ad) (pw ad k)

/-- A chain of selections. -/
def selAll : List (ℕ × ℕ) → Expr → Expr
  | [], e => e
  | (i, j) :: l, e => .sel i j (selAll l e)

/-- The selection target of the `p`-th argument of an atom with `m` arguments,
over `R × R_ad^k × (constants)`. -/
def tgt (m k p : ℕ) : Tm → ℕ
  | .var i => m + 1 + i
  | .cst _ => m + k + 1 + p

/-- The compiled atom. -/
def atomE (ad k r : ℕ) (ts : List Tm) : Expr :=
  .proj ((List.range k).map (fun i => ts.length + 1 + i))
    (selAll ((List.range ts.length).map fun p => (p + 1, tgt ts.length k p (ts.getD p (.cst 0))))
      (.prod (.rel r) (.prod (pw ad k) (.const (ts.map Tm.cv)))))

/-- The projection list of an existential quantifier on `x_i`. -/
def exList (k i : ℕ) : List ℕ := (List.range k).map fun j => if j = i then k + 1 else j + 1

/-- Compilation of a formula with `k` variables, over the domain relation `R_ad`. -/
def comp (ad k : ℕ) : Fml → Expr
  | .atom r ts => atomE ad k r ts
  | .eq i j => .sel (i + 1) (j + 1) (pw ad k)
  | .neg φ => .diff (pw ad k) (comp ad k φ)
  | .and φ ψ => .diff (pw ad k) (.union (.diff (pw ad k) (comp ad k φ)) (.diff (pw ad k) (comp ad k ψ)))
  | .or φ ψ => .union (comp ad k φ) (comp ad k ψ)
  | .ex i φ => .proj (exList k i) (.prod (comp ad k φ) (.rel ad))

/-! ### Semantics of the compilation -/

/-- The assignment read off a tuple. -/
def env (t : List ℕ) : ℕ → ℕ := fun i => t.getD i 0

theorem at'_eq (t : List ℕ) (i : ℕ) : at' t (i + 1) = t.getD i 0 := by
  simp [at']

theorem at'_append_left {a b : List ℕ} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ a.length) :
    at' (a ++ b) i = at' a i := by
  simp only [at']
  rw [List.getD_append _ _ _ _ (by omega)]

theorem at'_append_right {a b : List ℕ} {i : ℕ} (h : a.length < i) :
    at' (a ++ b) i = at' b (i - a.length) := by
  simp only [at']
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

section Sem

variable (D : ℕ → Set (List ℕ)) (ad : ℕ) (lam : ℕ → Set (List ℕ))

/-- The domain. -/
def AD : Set ℕ := {x | [x] ∈ D ad}

theorem sem_pw (hD : ∀ a ∈ D ad, a.length = 1) :
    ∀ k, (pw ad k).sem lam D = {t | t.length = k ∧ ∀ x ∈ t, x ∈ AD D ad}
  | 0 => by
    ext t
    simp only [pw, Expr.sem, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | k + 1 => by
    ext t
    simp only [pw, Expr.sem, Set.mem_ofPred_eq, sem_pw hD k]
    constructor
    · rintro ⟨a, ha, b, ⟨hb1, hb2⟩, rfl⟩
      have := hD a ha
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp this
      refine ⟨by simp [hb1], ?_⟩
      intro y hy
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ha
      · exact hb2 y hy
    · rintro ⟨h1, h2⟩
      obtain ⟨x, b, rfl⟩ : ∃ x b, t = x :: b := by
        cases t with
        | nil => simp at h1
        | cons x b => exact ⟨x, b, rfl⟩
      refine ⟨[x], h2 x (by simp), b, ⟨by simpa using h1, fun y hy => h2 y (by simp [hy])⟩, rfl⟩

theorem sem_selAll (e : Expr) :
    ∀ l : List (ℕ × ℕ), (selAll l e).sem lam D = {t | t ∈ e.sem lam D ∧ ∀ p ∈ l, at' t p.1 = at' t p.2}
  | [] => by ext t; simp [selAll]
  | (i, j) :: l => by
    ext t
    simp only [selAll, Expr.sem, sem_selAll e l, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
    tauto

theorem at3_a {a b c : List ℕ} {p : ℕ} (hp : p < a.length) :
    at' (a ++ (b ++ c)) (p + 1) = a.getD p 0 := by
  rw [at'_append_left (by omega) (by omega), at'_eq]

theorem at3_b {a b c : List ℕ} {i : ℕ} (hi : i < b.length) :
    at' (a ++ (b ++ c)) (a.length + 1 + i) = b.getD i 0 := by
  rw [at'_append_right (by omega), show a.length + 1 + i - a.length = i + 1 by omega,
    at'_append_left (by omega) (by omega), at'_eq]

theorem at3_c {a b c : List ℕ} (p : ℕ) :
    at' (a ++ (b ++ c)) (a.length + b.length + 1 + p) = c.getD p 0 := by
  rw [at'_append_right (by omega), show a.length + b.length + 1 + p - a.length = b.length + (p + 1)
    by omega, at'_append_right (by omega), show b.length + (p + 1) - b.length = p + 1 by omega,
    at'_eq]

theorem sem_atomE (hD : ∀ a ∈ D ad, a.length = 1) (k r : ℕ) (ts : List Tm)
    (hr : ∀ a ∈ D r, a.length = ts.length) (hs : ∀ t ∈ ts, ∀ i, t = Tm.var i → i < k) :
    (atomE ad k r ts).sem lam D =
      {t | t.length = k ∧ (∀ x ∈ t, x ∈ AD D ad) ∧ ts.map (Tm.eval (env t)) ∈ D r} := by
  ext t
  simp only [atomE, Expr.sem, sem_selAll, sem_pw D ad lam hD, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · rintro ⟨u, ⟨⟨a, ha, w, ⟨b, ⟨hb1, hb2⟩, c, rfl, rfl⟩, rfl⟩, hsel⟩, rfl⟩
    have hal := hr a ha
    have ht : List.map (at' (a ++ (b ++ ts.map Tm.cv)))
        ((List.range k).map (fun i => ts.length + 1 + i)) = b := by
      apply List.ext_getElem
      · simp [hb1]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [← hal, at3_b (by omega)]
        simp [List.getElem?_eq_getElem h2]
    rw [ht]
    refine ⟨hb1, hb2, ?_⟩
    convert ha using 1
    apply List.ext_getElem
    · simp [hal]
    · intro p h1 h2
      simp only [List.getElem_map]
      have hp : p < ts.length := by simpa using h1
      have e := hsel _ p hp rfl
      simp only at e
      rw [at3_a (by omega), List.getD_eq_getElem _ _ h2] at e
      rw [e, List.getD_eq_getElem _ _ hp]
      cases hts : ts[p] with
      | var i =>
        have hik : i < k := hs _ (List.getElem_mem hp) i hts
        simp only [tgt, Tm.eval, env]
        rw [← hal, at3_b (by omega)]
      | cst n =>
        simp only [tgt, Tm.eval]
        rw [← hal, ← hb1, at3_c]
        simp [List.getElem?_eq_getElem hp, hts, Tm.cv]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨ts.map (Tm.eval (env t)) ++ (t ++ ts.map Tm.cv),
      ⟨⟨_, h3, _, ⟨t, ⟨h1, h2⟩, _, rfl, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · intro q p hp hq
      subst hq
      simp only
      have hl : (ts.map (Tm.eval (env t))).length = ts.length := by simp
      rw [at3_a (by simpa using hp), List.getD_eq_getElem _ _ (by simpa using hp)]
      rw [List.getD_eq_getElem _ _ hp]
      simp only [List.getElem_map]
      cases hts : ts[p] with
      | var i =>
        have hik : i < k := hs _ (List.getElem_mem hp) i hts
        simp only [tgt, Tm.eval, env]
        rw [← hl, at3_b (by omega)]
      | cst n =>
        simp only [tgt, Tm.eval]
        rw [← hl, ← h1, at3_c]
        simp [List.getElem?_eq_getElem hp, hts, Tm.cv]
    · apply List.ext_getElem
      · simp [h1]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range]
        have hl : (ts.map (Tm.eval (env t))).length = ts.length := by simp
        rw [← hl, at3_b (by omega)]
        simp [List.getElem?_eq_getElem hi1]

theorem at_exList {x : List ℕ} {k i j a : ℕ} (hx : x.length = k) (hj : j < k) :
    at' (x ++ [a]) (if j = i then k + 1 else j + 1) = if j = i then a else x.getD j 0 := by
  split_ifs
  · rw [at'_append_right (by omega), show k + 1 - x.length = 1 by omega]
    simp [at']
  · rw [at'_append_left (by omega) (by omega), at'_eq]

end Sem

namespace Fml

/-- Atoms use relations of the schema `S`, with their arities. -/
def Ar (S : List ℕ) : Fml → Prop
  | atom r ts => r < S.length ∧ S.getD r 0 = ts.length
  | eq _ _ => True
  | neg φ => Ar S φ
  | and φ ψ => Ar S φ ∧ Ar S ψ
  | or φ ψ => Ar S φ ∧ Ar S ψ
  | ex _ φ => Ar S φ

end Fml

theorem sem_comp (D : ℕ → Set (List ℕ)) (ad : ℕ) (lam : ℕ → Set (List ℕ)) (S : List ℕ)
    (hS : ∀ r, ∀ a ∈ D r, a.length = S.getD r 0) (had : S.getD ad 0 = 1) (k : ℕ) :
    ∀ φ : Fml, φ.Scoped k → φ.Ar S → (comp ad k φ).sem lam D =
      {t | t.length = k ∧ (∀ x ∈ t, x ∈ AD D ad) ∧ φ.eval D (AD D ad) (env t)} := by
  have hD : ∀ a ∈ D ad, a.length = 1 := fun a ha => (hS ad a ha).trans had
  intro φ
  induction φ with
  | atom r ts =>
    intro hs har
    rw [comp, sem_atomE D ad lam hD k r ts (fun a ha => (hS r a ha).trans har.2) hs]
    rfl
  | eq i j =>
    intro hs _
    ext t
    simp only [comp, Expr.sem, sem_pw D ad lam hD, Set.mem_ofPred_eq, Fml.eval, env, at'_eq]
    tauto
  | neg φ ih =>
    intro hs har
    ext t
    simp only [comp, Expr.sem, sem_pw D ad lam hD, ih hs har, Set.mem_sdiff, Set.mem_ofPred_eq,
      Fml.eval]
    tauto
  | and φ ψ ih1 ih2 =>
    intro hs har
    ext t
    simp only [comp, Expr.sem, sem_pw D ad lam hD, ih1 hs.1 har.1, ih2 hs.2 har.2, Set.mem_sdiff,
      Set.mem_union, Set.mem_ofPred_eq, Fml.eval]
    tauto
  | or φ ψ ih1 ih2 =>
    intro hs har
    ext t
    simp only [comp, Expr.sem, ih1 hs.1 har.1, ih2 hs.2 har.2, Set.mem_union, Set.mem_ofPred_eq,
      Fml.eval]
    tauto
  | ex i φ ih =>
    intro hs har
    obtain ⟨hik, hs⟩ := hs
    ext t
    simp only [comp, Expr.sem, ih hs har, Set.mem_ofPred_eq, Fml.eval]
    constructor
    · rintro ⟨u, ⟨x, ⟨hx1, hx2, hx3⟩, w, hw, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hD w hw)
      have hlen : ((exList k i).map (at' (x ++ [a]))).length = k := by simp [exList]
      have hget : ∀ j (hj : j < k), ((exList k i).map (at' (x ++ [a]))).getD j 0 =
          if j = i then a else x.getD j 0 := by
        intro j hj
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [exList, List.getElem_map, List.getElem_range]
        exact at_exList hx1 hj
      refine ⟨hlen, ?_, x.getD i 0, ?_, ?_⟩
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hj' : j < k := by omega
        have := hget j hj'
        rw [List.getD_eq_getElem _ _ hj] at this
        rw [this]
        split_ifs
        · exact hw
        · rw [List.getD_eq_getElem _ _ (by omega)]
          exact hx2 _ (List.getElem_mem _)
      · rw [List.getD_eq_getElem _ _ (by omega)]
        exact hx2 _ (List.getElem_mem _)
      · refine (Fml.eval_congr D _ k φ hs _ _ ?_).mpr hx3
        intro j hj
        by_cases hji : j = i
        · subst hji; simp [env]
        · rw [Function.update_of_ne hji]
          simp only [env]
          rw [hget j hj, if_neg hji]
    · rintro ⟨h1, h2, b, hb, h3⟩
      refine ⟨t.set i b ++ [t.getD i 0], ⟨t.set i b, ⟨by simp [h1], ?_, ?_⟩, [t.getD i 0], ?_, rfl⟩,
        ?_⟩
      · intro y hy
        rcases List.mem_or_eq_of_mem_set hy with hy | hy
        · exact h2 y hy
        · rw [hy]; exact hb
      · refine (Fml.eval_congr D _ k φ hs _ _ ?_).mpr h3
        intro j hj
        simp only [env]
        by_cases hji : j = i
        · subst hji
          rw [List.getD_eq_getElem _ _ (by simp [h1]; omega)]
          simp
        · rw [Function.update_of_ne hji]
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji), env]
      · show t.getD i 0 ∈ AD D ad
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact h2 _ (List.getElem_mem _)
      · apply List.ext_getElem
        · simp [exList, h1]
        · intro j hj1 hj2
          simp only [exList, List.getElem_map, List.getElem_range]
          rw [at_exList (by simp [h1]) (by omega)]
          split_ifs with hji
          · subst hji; rw [List.getD_eq_getElem _ _ hj1]
          · rw [List.getD_eq_getElem _ _ (by simp; omega)]
            simp [List.getElem_set_ne (Ne.symm hji)]

/-! ### Shape of the compilation -/

theorem noExt_pw (ad : ℕ) : ∀ k, NoExt (pw ad k)
  | 0 => trivial
  | k + 1 => ⟨trivial, noExt_pw ad k⟩

theorem noExt_selAll (e : Expr) (he : NoExt e) : ∀ l, NoExt (selAll l e)
  | [] => he
  | _ :: l => noExt_selAll e he l

theorem noExt_comp (ad k : ℕ) : ∀ φ : Fml, NoExt (comp ad k φ)
  | .atom _ _ => noExt_selAll _ (by simp only [NoExt]; exact ⟨trivial, noExt_pw ad k, trivial⟩) _
  | .eq _ _ => noExt_pw ad k
  | .neg φ => ⟨noExt_pw ad k, noExt_comp ad k φ⟩
  | .and φ ψ => ⟨noExt_pw ad k, ⟨noExt_pw ad k, noExt_comp ad k φ⟩, ⟨noExt_pw ad k, noExt_comp ad k ψ⟩⟩
  | .or φ ψ => ⟨noExt_comp ad k φ, noExt_comp ad k ψ⟩
  | .ex _ φ => ⟨noExt_comp ad k φ, trivial⟩

section WF

variable (S : List ℕ) (A : List ExtPred) (ad : ℕ)

theorem arity_pw (had : S.getD ad 0 = 1) : ∀ k, (pw ad k).arity S A = k
  | 0 => rfl
  | k + 1 => by
    show S.getD ad 0 + (pw ad k).arity S A = k + 1
    rw [had, arity_pw had k]; omega

theorem wf_pw (had1 : ad < S.length) : ∀ k, (pw ad k).WellFormed S A
  | 0 => trivial
  | k + 1 => ⟨had1, wf_pw had1 k⟩

theorem arity_selAll (e : Expr) : ∀ l, (selAll l e).arity S A = e.arity S A
  | [] => rfl
  | _ :: l => arity_selAll e l

theorem wf_selAll (e : Expr) (he : e.WellFormed S A) :
    ∀ l : List (ℕ × ℕ), (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ e.arity S A ∧ 1 ≤ p.2 ∧ p.2 ≤ e.arity S A) →
      (selAll l e).WellFormed S A
  | [] , _ => he
  | (i, j) :: l, h => by
    have h0 := h (i, j) (by simp)
    refine ⟨wf_selAll e he l (fun p hp => h p (by simp [hp])), ?_⟩
    rw [arity_selAll]
    exact h0

theorem arity_comp (had : S.getD ad 0 = 1) (k : ℕ) :
    ∀ φ : Fml, (comp ad k φ).arity S A = k
  | .atom _ _ => by simp [comp, atomE, Expr.arity]
  | .eq _ _ => by simp [comp, Expr.arity, arity_pw S A ad had]
  | .neg _ => by simp [comp, Expr.arity, arity_pw S A ad had]
  | .and _ _ => by simp [comp, Expr.arity, arity_pw S A ad had]
  | .or φ _ => by simp [comp, Expr.arity, arity_comp had k φ]
  | .ex _ _ => by simp [comp, Expr.arity, exList]

theorem wf_comp (had : S.getD ad 0 = 1) (had1 : ad < S.length) (k : ℕ) :
    ∀ φ : Fml, φ.Scoped k → φ.Ar S → (comp ad k φ).WellFormed S A
  | .atom r ts, hs, har => by
    simp only [comp, atomE, Expr.WellFormed]
    have har' : S.getD r 0 = ts.length := har.2
    have hb : (Expr.prod (.rel r) (.prod (pw ad k) (.const (ts.map Tm.cv)))).arity S A =
        ts.length + (k + ts.length) := by
      show S.getD r 0 + ((pw ad k).arity S A + (ts.map Tm.cv).length) = _
      rw [har', arity_pw S A ad had]; simp
    refine ⟨wf_selAll S A _ (by simp only [Expr.WellFormed]; exact ⟨har.1, wf_pw S A ad had1 k,
      trivial⟩) _ ?_, ?_⟩
    · intro p hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [hb]
      refine ⟨by omega, by omega, ?_⟩
      cases hts : ts.getD q (Tm.cst 0) with
      | var i =>
        have : i < k := by
          rw [List.getD_eq_getElem _ _ hq] at hts
          exact hs _ (List.getElem_mem hq) i hts
        simp only [tgt]; omega
      | cst n => simp only [tgt]; omega
    · intro i hi
      simp only [List.mem_map, List.mem_range] at hi
      obtain ⟨q, hq, rfl⟩ := hi
      rw [arity_selAll, hb]
      omega
  | .eq i j, hs, _ => by
    simp only [comp, Expr.WellFormed, arity_pw S A ad had]
    exact ⟨wf_pw S A ad had1 k, by omega, by have := hs.1; omega, by omega,
      by have := hs.2; omega⟩
  | .neg φ, hs, har => ⟨wf_pw S A ad had1 k, wf_comp had had1 k φ hs har,
      by rw [arity_pw S A ad had, arity_comp S A ad had k φ]⟩
  | .and φ ψ, hs, har => by
    refine ⟨wf_pw S A ad had1 k, ⟨⟨wf_pw S A ad had1 k, wf_comp had had1 k φ hs.1 har.1, ?_⟩,
      ⟨wf_pw S A ad had1 k, wf_comp had had1 k ψ hs.2 har.2, ?_⟩, ?_⟩, ?_⟩ <;>
    simp [Expr.arity, arity_pw S A ad had, arity_comp S A ad had k]
  | .or φ ψ, hs, har => ⟨wf_comp had had1 k φ hs.1 har.1, wf_comp had had1 k ψ hs.2 har.2,
      by rw [arity_comp S A ad had k φ, arity_comp S A ad had k ψ]⟩
  | .ex i φ, hs, har => by
    refine ⟨⟨wf_comp had had1 k φ hs.2 har, had1⟩, ?_⟩
    intro j hj
    simp only [exList, List.mem_map, List.mem_range] at hj
    obtain ⟨q, hq, rfl⟩ := hj
    simp only [Expr.arity, arity_comp S A ad had k φ, had]
    split_ifs <;> omega

end WF

end Proof
