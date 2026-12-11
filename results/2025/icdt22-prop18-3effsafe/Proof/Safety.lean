import Problem

/-!
# Effective safety of `L × π_∅(F)`

The argument of Proposition 18 (items 1 and 3) of the paper: with a single unary
external predicate `L₀` supporting only the trivial access pattern, the
expression `L₀ × π_∅(F)`, where `F` has no external predicate, is effectively
safe exactly when `F` is empty on every database.
-/

open Problem Nat.Partrec

namespace Proof

/-- `F` mentions no external predicate. -/
def NoExt : Expr → Prop
  | .rel _ => True
  | .ext _ => False
  | .const _ => True
  | .union e f => NoExt e ∧ NoExt f
  | .diff e f => NoExt e ∧ NoExt f
  | .prod e f => NoExt e ∧ NoExt f
  | .sel _ _ e => NoExt e
  | .proj _ e => NoExt e

theorem sem_noExt : ∀ (e : Expr), NoExt e → ∀ (lam lam' : ℕ → Set (List ℕ)) (D : ℕ → Set (List ℕ)),
    e.sem lam D = e.sem lam' D
  | .rel _, _, _, _, _ => rfl
  | .ext _, h, _, _, _ => h.elim
  | .const _, _, _, _, _ => rfl
  | .union e f, h, lam, lam', D => by
    simp only [Expr.sem, sem_noExt e h.1 lam lam' D, sem_noExt f h.2 lam lam' D]
  | .diff e f, h, lam, lam', D => by
    simp only [Expr.sem, sem_noExt e h.1 lam lam' D, sem_noExt f h.2 lam lam' D]
  | .prod e f, h, lam, lam', D => by
    simp only [Expr.sem, sem_noExt e h.1 lam lam' D, sem_noExt f h.2 lam lam' D]
  | .sel _ _ e, h, lam, lam', D => by
    simp only [Expr.sem, sem_noExt e h lam lam' D]
  | .proj _ e, h, lam, lam', D => by
    simp only [Expr.sem, sem_noExt e h lam lam' D]

/-- The access schema: one unary external predicate `L₀`, with no declared
access pattern (only the trivial one). -/
def accS : List ExtPred := [⟨1, []⟩]

/-- The expression `L₀ × π_∅(F)`. -/
def wrap (F : Expr) : Expr := .prod (.ext 0) (.proj [] F)

/-! ### Runs of oracle machines -/

section Runs

variable {c : Code} {Ω Ω' : ℕ → ℕ → ℕ} {x : ℕ}

theorem reaches_get {t : List (ℕ × ℕ × ℕ)} (h : Reaches c Ω x t) :
    ∀ k (hk : k < t.length), ∃ j u, Sum.inl (j, u) ∈ step c x (t.take k) ∧
      t[k] = (j, u, Ω j u) := by
  induction h with
  | nil => intro k hk; simp at hk
  | @call t j u _ hs ih =>
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkt : k < t.length
    · obtain ⟨j', u', h1, h2⟩ := ih k hkt
      refine ⟨j', u', ?_, ?_⟩
      · rwa [List.take_append_of_le_length (by omega)]
      · rw [List.getElem_append_left hkt]; exact h2
    · have hk' : k = t.length := by omega
      subst hk'
      refine ⟨j, u, ?_, ?_⟩
      · rwa [List.take_left']
      · simp

theorem reaches_take {t₁ t₂ : List (ℕ × ℕ × ℕ)} (h₁ : Reaches c Ω x t₁) (h₂ : Reaches c Ω x t₂)
    (hl : t₁.length ≤ t₂.length) : t₁ = t₂.take t₁.length := by
  induction h₁ with
  | nil => simp
  | @call t j u ht hs ih =>
    simp only [List.length_append, List.length_singleton] at hl
    have e := ih (by omega)
    obtain ⟨j', u', h1, h2⟩ := reaches_get h₂ t.length (by omega)
    rw [← e] at h1
    have := Part.mem_unique hs h1
    simp only [Sum.inl.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    simp only [List.length_append, List.length_singleton]
    rw [List.take_add_one, ← e]
    simp [List.getElem?_eq_getElem (show t.length < t₂.length by omega), h2]

theorem halts_unique {y₁ y₂ : ℕ} (h₁ : HaltsWith c Ω x y₁) (h₂ : HaltsWith c Ω x y₂) :
    y₁ = y₂ := by
  obtain ⟨t₁, r₁, s₁⟩ := h₁
  obtain ⟨t₂, r₂, s₂⟩ := h₂
  have key : ∀ {t₁ t₂ : List (ℕ × ℕ × ℕ)} {y₁ y₂ : ℕ}, Reaches c Ω x t₁ → Reaches c Ω x t₂ →
      Sum.inr y₁ ∈ step c x t₁ → Sum.inr y₂ ∈ step c x t₂ → t₁.length ≤ t₂.length →
      y₁ = y₂ := by
    intro t₁ t₂ y₁ y₂ r₁ r₂ s₁ s₂ hl
    have e := reaches_take r₁ r₂ hl
    rcases Nat.lt_or_eq_of_le hl with hlt | heq
    · obtain ⟨j, u, h1, _⟩ := reaches_get r₂ t₁.length hlt
      rw [← e] at h1
      cases Part.mem_unique s₁ h1
    · rw [heq, List.take_length] at e
      subst e
      have := Part.mem_unique s₁ s₂
      simpa using this
  rcases le_total t₁.length t₂.length with h | h
  · exact key r₁ r₂ s₁ s₂ h
  · exact (key r₂ r₁ s₂ s₁ h).symm

theorem reaches_transfer {t : List (ℕ × ℕ × ℕ)} (h : Reaches c Ω x t)
    (hag : ∀ e ∈ t, Ω e.1 e.2.1 = Ω' e.1 e.2.1) : Reaches c Ω' x t := by
  induction h with
  | nil => exact Reaches.nil
  | @call t j u _ hs ih =>
    have h1 : Ω j u = Ω' j u := hag (j, u, Ω j u) (by simp)
    have h2 := Reaches.call (Ω := Ω') (ih (fun e he => hag e (by simp [he]))) hs
    rwa [← h1] at h2

end Runs

/-! ### The two interpretations -/

/-- The interpretation with `L₀ = {(v)}`. -/
def lamV (v : ℕ) : ℕ → Set (List ℕ) := fun l => if l = 0 then {[v]} else ∅

/-- The empty interpretation. -/
def lam0 : ℕ → Set (List ℕ) := fun _ => ∅

theorem icc_one : restrict (Finset.Icc 1 1) [v] = [v] := by
  simp [restrict, at']

theorem restrict_empty (γ : List ℕ) : restrict ∅ γ = [] := by
  simp [restrict]

theorem access_lamV (v : ℕ) (α : List ℕ) :
    Access {[v]} (Finset.Icc 1 1) ∅ α = if α = [v] then {[]} else ∅ := by
  ext β
  simp only [Access, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, icc_one,
    restrict_empty]
  split_ifs with h
  · subst h; simp [eq_comm]
  · simp [Ne.symm h]

theorem allPatterns_accS (p : ExtPred) (hp : p ∈ accS) :
    p.allPatterns = [⟨Finset.Icc 1 1, ∅⟩] := by
  simp [accS] at hp; subst hp; rfl

theorem interp_lamV (v : ℕ) : IsInterp accS (lamV v) := by
  intro l p hp
  have hl : l = 0 := by
    rcases l with _ | l
    · rfl
    · simp [accS] at hp
  subst hl
  have hp' : p = ⟨1, []⟩ := by simpa [accS] using hp.symm
  subst hp'
  refine ⟨fun γ hγ => by simp [lamV] at hγ; simp [hγ], ?_⟩
  intro pat hpat
  have : pat = ⟨Finset.Icc 1 1, ∅⟩ := by simpa [ExtPred.allPatterns] using hpat
  subst this
  refine ⟨fun α => if α = [v] then [[]] else [], ?_, ?_⟩
  · exact (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const _))
      (Primrec.const _) (Primrec.const _)).to_comp
  · intro α _
    simp only [lamV, ite_true]
    rw [access_lamV]
    split_ifs <;> simp

theorem interp_lam0 : IsInterp accS lam0 := by
  intro l p hp
  have hl : l = 0 := by
    rcases l with _ | l
    · rfl
    · simp [accS] at hp
  subst hl
  have hp' : p = ⟨1, []⟩ := by simpa [accS] using hp.symm
  subst hp'
  refine ⟨fun γ hγ => by simp [lam0] at hγ, ?_⟩
  intro pat _
  refine ⟨fun _ => [], Computable.const _, ?_⟩
  intro α _
  ext β
  simp [Access, lam0]

theorem oracle_congr (A : List ExtPred) (lam lam' : ℕ → Set (List ℕ)) (j u : ℕ)
    (h : ∀ p, A[(Nat.unpair j).1]? = some p → ∀ pat ∈ p.allPatterns,
      Access (lam (Nat.unpair j).1) pat.inp pat.out (Denumerable.ofNat (List ℕ) u) =
      Access (lam' (Nat.unpair j).1) pat.inp pat.out (Denumerable.ofNat (List ℕ) u)) :
    oracle A lam j u = oracle A lam' j u := by
  unfold oracle
  split
  · rfl
  · rename_i p hp
    split
    · rfl
    · rename_i pat hpat
      have hm : pat ∈ p.allPatterns := List.mem_of_getElem? hpat
      dsimp only
      have e := h p hp pat hm
      split_ifs with h1 h2 h2
      · congr 1
        ext β
        simp only [Set.Finite.mem_toFinset, e]
      · exact absurd ⟨h1.1, e ▸ h1.2⟩ h2
      · exact absurd ⟨h2.1, e ▸ h2.2⟩ h1
      · rfl

theorem oracle_lamV (j u v : ℕ) (hv : v ∉ Denumerable.ofNat (List ℕ) u) :
    oracle accS (lamV v) j u = oracle accS lam0 j u := by
  apply oracle_congr
  intro p hp pat hpat
  have hp' : p ∈ accS := List.mem_of_getElem? hp
  rw [allPatterns_accS p hp'] at hpat
  simp only [List.mem_singleton] at hpat
  subst hpat
  simp only [lamV, lam0]
  split_ifs
  · ext β
    simp only [Access, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, icc_one, false_and, exists_false, iff_false, not_and]
    intro h
    exfalso
    apply hv
    rw [← h]
    simp
  · rfl

theorem sem_wrap (F : Expr) (hF : NoExt F) (lam : ℕ → Set (List ℕ)) (D : ℕ → Set (List ℕ)) :
    (wrap F).sem lam D = {t | t ∈ lam 0 ∧ (F.sem lam0 D).Nonempty} := by
  ext t
  simp only [wrap, Expr.sem, Set.mem_ofPred_eq, List.map_nil, sem_noExt F hF lam lam0 D]
  constructor
  · rintro ⟨t₁, h1, t₂, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨by simpa using h1, u, hu⟩
  · rintro ⟨h1, u, hu⟩
    exact ⟨t, h1, [], ⟨u, hu, rfl⟩, by simp⟩

/-- **Effective safety of `L₀ × π_∅(F)`**: it holds exactly when `F` is empty on
every database. -/
theorem effSafe_wrap (S : List ℕ) (F : Expr) (hF : NoExt F) :
    EffectivelySafe S accS (wrap F) ↔ ∀ D, IsDB S D → F.sem lam0 (dbRel D) = ∅ := by
  constructor
  · rintro ⟨c, hc⟩ D hD
    by_contra hne
    have hne' : (F.sem lam0 (dbRel D)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨y, s, ⟨t, ht, hst⟩, hdec, -⟩ := hc lam0 interp_lam0 D hD
    let Fs : Finset ℕ := (t.flatMap (fun e => Denumerable.ofNat (List ℕ) e.2.1)).toFinset ∪
      s.biUnion (fun l => l.toFinset)
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset Fs
    have hag : ∀ e ∈ t, oracle accS lam0 e.1 e.2.1 = oracle accS (lamV v) e.1 e.2.1 := by
      intro e he
      refine (oracle_lamV _ _ v ?_).symm
      intro hmem
      apply hv
      simp only [Fs, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      exact Or.inl ⟨e, he, hmem⟩
    have hhalt : HaltsWith c (oracle accS (lamV v)) (Encodable.encode D) y :=
      ⟨t, reaches_transfer ht hag, hst⟩
    obtain ⟨y', s', hh', hdec', hsub⟩ := hc (lamV v) (interp_lamV v) D hD
    have hy : y = y' := halts_unique hhalt hh'
    subst hy
    rw [hdec] at hdec'
    cases hdec'
    have hvin : [v] ∈ (wrap F).sem (lamV v) (dbRel D) := by
      rw [sem_wrap F hF]
      exact ⟨by simp [lamV], hne'⟩
    have := hsub hvin
    apply hv
    simp only [Fs, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
    exact Or.inr ⟨[v], this, by simp⟩
  · intro h
    refine ⟨Code.const (Encodable.encode
      (Sum.inr (Encodable.encode (∅ : Finset (List ℕ))) : (ℕ × ℕ) ⊕ ℕ)), ?_⟩
    intro lam _ D hD
    refine ⟨Encodable.encode (∅ : Finset (List ℕ)), ∅, ⟨[], Reaches.nil, ?_⟩, ?_, ?_⟩
    · simp only [step, Code.eval_const, Part.map_some, Part.mem_some_iff,
        Denumerable.ofNat_encode]
    · simp
    · rw [sem_wrap F hF, h D hD]
      rintro t ⟨_, hn⟩
      simp at hn

end Proof
