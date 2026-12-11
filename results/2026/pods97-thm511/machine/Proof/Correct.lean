import Proof.Facts

namespace Reduction

open Problem Cslib.Logic.PL Cslib.Complexity

/-! ## Helpers -/

theorem zip_map_same {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map (fun x => (f x, g x))
  | [] => rfl
  | a :: l => by simp [zip_map_same f g l]

theorem forall₂_mem_zip {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {a}, a ∈ l₁ →
      ∃ b, (a, b) ∈ l₁.zip l₂ ∧ R a b
  | _, _, .nil, _, h => by simp at h
  | a' :: _, b' :: _, .cons hab hrest, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b', by simp, hab⟩
    · obtain ⟨b, hb, hR⟩ := forall₂_mem_zip hrest h
      exact ⟨b, by simp [hb], hR⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {b}, b ∈ l₂ → ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => by simp at h
  | a' :: _, b' :: _, .cons hab hrest, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a', by simp, hab⟩
    · obtain ⟨a, ha, hR⟩ := forall₂_mem_right hrest h
      exact ⟨a, by simp [ha], hR⟩

theorem mem_pairsOf {P : Program} {R : Rule} {ρs : List Adornment} {a : Atom} {ρ : Adornment}
    (h : (a, ρ) ∈ (idbAtoms P R).zip ρs) {p : Term × Term} (hp : p ∈ a.args.zip ρ.head) :
    p ∈ pairsOf P R ρs :=
  List.mem_flatMap.2 ⟨(a, ρ), h, hp⟩

theorem b2n_inj {a b : Bool} (h : b2n a = b2n b) : a = b := by
  cases a <;> cases b <;> simp_all [b2n]

/-- The Boolean read off a substitution. -/
def readσ (σ : ℕ → Term) (v : ℕ) : Bool := decide (σ v = .const 1)

theorem readσ_of {σ : ℕ → Term} {v : ℕ} {b : Bool} (h : σ v = .const (b2n b)) :
    readσ σ v = b ∧ σ v = .const (b2n (readσ σ v)) := by
  have : readσ σ v = b := by cases b <;> simp [readσ, h, b2n]
  exact ⟨this, by rw [this, h]⟩

/-! ## The adornments of the program -/

def bAd (c : ℕ) : Adornment := ⟨0, [.const c], ∅⟩

def satAd (j : ℕ) (c : Clause ℕ) (val : Literal ℕ → Bool) : Adornment :=
  ⟨j + 3, c.map (fun l' => .const (b2n (val l'))), ∅⟩

def qAd (φ : CNF ℕ) (τ : ℕ → Bool) : Adornment :=
  ⟨2, φ.vars.map (fun v => .const (b2n (τ v))), ∅⟩

def litVal (l : Literal ℕ) (τ : ℕ → Bool) (l' : Literal ℕ) : Bool :=
  if l' = l then l.2 else τ l'.1

variable (φ : CNF ℕ)

def InT (ρ : Adornment) : Prop :=
  ρ = bAd 0 ∨ ρ = bAd 1 ∨
    (∃ c j, (c, j) ∈ φ.zipIdx ∧ ∃ l ∈ c, ∃ τ : ℕ → Bool, ρ = satAd j c (litVal l τ)) ∨
    (∃ τ : ℕ → Bool, φ.eval τ = true ∧ ρ = qAd φ τ)

theorem flat_bAd (c : ℕ) : Flat (bAd c) := ⟨rfl, by simp [bAd]⟩

theorem flat_satAd (j : ℕ) (c : Clause ℕ) (val : Literal ℕ → Bool) : Flat (satAd j c val) :=
  ⟨rfl, by
    intro t ht
    simp only [satAd, List.mem_map] at ht
    obtain ⟨l, -, rfl⟩ := ht
    exact ⟨_, rfl⟩⟩

theorem flat_qAd (τ : ℕ → Bool) : Flat (qAd φ τ) := ⟨rfl, by simp [qAd]⟩

theorem flat_of_InT {ρ : Adornment} (h : InT φ ρ) : Flat ρ := by
  rcases h with rfl | rfl | ⟨c, j, -, l, -, τ, rfl⟩ | ⟨τ, -, rfl⟩
  · exact flat_bAd 0
  · exact flat_bAd 1
  · exact flat_satAd _ _ _
  · exact flat_qAd φ τ

/-- An element of `T` with predicate `j + 3` for a clause index `j`. -/
theorem InT_sat {ρ : Adornment} (h : InT φ ρ) {c : Clause ℕ} {j : ℕ} (hcj : (c, j) ∈ φ.zipIdx)
    (hp : ρ.pred = j + 3) : ∃ l ∈ c, ∃ τ, ρ = satAd j c (litVal l τ) := by
  rcases h with rfl | rfl | ⟨c', j', hcj', l, hl, τ, rfl⟩ | ⟨τ, -, rfl⟩
  · simp [bAd] at hp
  · simp [bAd] at hp
  · simp only [satAd, Nat.add_right_cancel_iff] at hp
    subst hp
    obtain rfl := mem_zipIdx_eq φ hcj hcj'
    exact ⟨l, hl, τ, rfl⟩
  · simp [qAd] at hp

theorem InT_b {ρ : Adornment} (h : InT φ ρ) (hp : ρ.pred = 0) : ∃ b, ρ = bAd (b2n b) := by
  rcases h with rfl | rfl | ⟨c', j', hcj', l, hl, τ, rfl⟩ | ⟨τ, -, rfl⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
  · simp [satAd] at hp
  · simp [qAd] at hp

/-- The pairs contributed by a clause atom matched with a clause adornment. -/
theorem zip_clause (j : ℕ) (c : Clause ℕ) (val : Literal ℕ → Bool) :
    (clAtom j c).args.zip (satAd j c val).head =
      c.map (fun l' => (Term.var l'.1, Term.const (b2n (val l')))) :=
  zip_map_same _ _ c


/-! ## Soundness: a round stays inside `T` -/

theorem sound {S : Finset Adornment} (hS : ∀ ρ ∈ S, InT φ ρ) {x : Adornment}
    (hx : x ∈ round (program φ) S) : InT φ x := by
  rcases mem_round.1 hx with hx | ⟨R, hR, ρs, hρs, hprop⟩
  · exact hS x hx
  have hflat : ∀ ρ ∈ ρs, Flat ρ := fun ρ hρ => by
    obtain ⟨a, -, h⟩ := forall₂_mem_right hρs hρ
    exact flat_of_InT φ (hS ρ h.1)
  obtain ⟨-, σ, hσ, rfl⟩ := (propagate_flat hflat (edb_nil φ hR)).1 hprop
  obtain ⟨-, -, hsound⟩ := unify_sound _ _ _ substInv_var (constRight_pairsOf hflat) hσ
  -- clause atoms matched with clause adornments
  have hclause : ∀ {c : Clause ℕ} {j : ℕ}, (c, j) ∈ φ.zipIdx → clAtom j c ∈ idbAtoms (program φ) R →
      ∃ l ∈ c, ∃ τ', ∀ l' ∈ c, σ l'.1 = .const (b2n (litVal l τ' l')) := by
    intro c j hcj hmem
    obtain ⟨ρ, hz, hρS, hρp⟩ := forall₂_mem_zip hρs hmem
    obtain ⟨l, hl, τ', rfl⟩ := InT_sat φ (hS ρ hρS) hcj (by rw [hρp]; rfl)
    refine ⟨l, hl, τ', fun l' hl' => ?_⟩
    have hp := hsound _ (mem_pairsOf hz (p := (Term.var l'.1, Term.const (b2n (litVal l τ' l'))))
      (by rw [zip_clause]; exact List.mem_map.2 ⟨l', hl', rfl⟩))
    exact hp
  rcases (mem_program φ).1 hR with rfl | rfl | rfl | ⟨c, j, hcj, rfl | ⟨l, hl, rfl⟩⟩
  · left
    rw [canon_flat (by exact flat_bAd 0)]
    rfl
  · right; left
    rw [canon_flat (by exact flat_bAd 1)]
    rfl
  · -- the query rule
    have hcl : ∀ {c : Clause ℕ} {j : ℕ}, (c, j) ∈ φ.zipIdx →
        ∃ l ∈ c, ∃ τ', ∀ l' ∈ c, σ l'.1 = .const (b2n (litVal l τ' l')) := by
      intro c j hcj
      refine hclause hcj ?_
      rw [idb_qRule]
      simp only [qRuleP, List.mem_cons, List.mem_map]
      exact Or.inr ⟨(c, j), hcj, rfl⟩
    have hvar : ∀ v ∈ φ.vars, σ v = .const (b2n (readσ σ v)) := by
      intro v hv
      obtain ⟨c, hc, l', hl', rfl⟩ := (mem_vars φ).1 hv
      obtain ⟨j, hcj⟩ := exists_zipIdx φ hc
      obtain ⟨l, -, τ', h⟩ := hcl hcj
      exact (readσ_of (h l' hl')).2
    right; right; right
    refine ⟨readσ σ, ?_, ?_⟩
    · simp only [CNF.eval, List.all_eq_true]
      intro c hc
      obtain ⟨j, hcj⟩ := exists_zipIdx φ hc
      obtain ⟨l, hl, τ', h⟩ := hcl hcj
      have := (readσ_of (h l hl)).1
      simp only [litVal] at this
      simp only [Clause.eval, List.any_eq_true]
      exact ⟨l, hl, by simp [Literal.eval, this]⟩
    · have e : (⟨(qRuleP φ).head.pred, (qRuleP φ).head.args.map (Term.subst σ), ∅⟩ : Adornment) =
          qAd φ (readσ σ) := by
        simp only [qRuleP, qAd, List.map_map, Adornment.mk.injEq, true_and, and_true]
        exact List.map_congr_left fun v hv => hvar v hv
      rw [e, canon_flat (flat_qAd φ _)]
  · -- the recursive clause rule
    obtain ⟨l, hl, τ', h⟩ := hclause hcj (by rw [idb_recRule φ hcj]; simp)
    right; right; left
    refine ⟨c, j, hcj, l, hl, τ', ?_⟩
    have e : (⟨(recRuleP j c).head.pred, (recRuleP j c).head.args.map (Term.subst σ), ∅⟩ :
        Adornment) = satAd j c (litVal l τ') := by
      simp only [recRuleP, clAtom, satAd, List.map_map, Adornment.mk.injEq, true_and, and_true]
      exact List.map_congr_left fun l' hl' => h l' hl'
    rw [e, canon_flat (flat_satAd _ _ _)]
  · -- a literal rule
    rw [idb_litRule] at hρs
    have hb : ∀ l' ∈ c, ∃ b, (litTerm l l').subst σ = .const (b2n b) := by
      intro l' hl'
      have hmem : (⟨0, [litTerm l l']⟩ : Atom) ∈ (litRuleP j c l).body := by
        simp only [litRuleP, litHeadP, List.map_map, List.mem_map]
        exact ⟨l', hl', rfl⟩
      obtain ⟨ρ, hz, hρS, hρp⟩ := forall₂_mem_zip hρs hmem
      obtain ⟨b, rfl⟩ := InT_b φ (hS ρ hρS) hρp
      refine ⟨b, hsound (litTerm l l', Term.const (b2n b)) (mem_pairsOf (a := ⟨0, [litTerm l l']⟩)
        (ρ := bAd (b2n b)) (by rw [idb_litRule]; exact hz) ?_)⟩
      simp [bAd]
    right; right; left
    refine ⟨c, j, hcj, l, hl, readσ σ, ?_⟩
    have e : (⟨(litRuleP j c l).head.pred, (litRuleP j c l).head.args.map (Term.subst σ), ∅⟩ :
        Adornment) = satAd j c (litVal l (readσ σ)) := by
      simp only [litRuleP, litHeadP, satAd, List.map_map, Adornment.mk.injEq, true_and, and_true]
      refine List.map_congr_left fun l' hl' => ?_
      obtain ⟨b, hb'⟩ := hb l' hl'
      simp only [Function.comp_apply, litTerm, litVal] at hb' ⊢
      split_ifs at hb' ⊢ with h
      · rfl
      · exact (readσ_of hb').2
    rw [e, canon_flat (flat_satAd _ _ _)]


/-! ## Completeness -/

theorem bAd_mem (S : Finset Adornment) (b : Bool) : bAd (b2n b) ∈ round (program φ) S := by
  have hR : bRuleP (b2n b) ∈ program φ := by
    rw [mem_program]; cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  refine mem_round.2 (Or.inr ⟨bRuleP (b2n b), hR, [], by rw [idb_bRule]; exact .nil, ?_⟩)
  refine (propagate_flat (by simp) (edb_nil φ hR)).2 ⟨by rw [idb_bRule]; exact .nil,
    Term.var, by simp [pairsOf, unify], ?_⟩
  rw [canon_flat (by exact flat_bAd _)]
  rfl

theorem sat_mem (S : Finset Adornment) (h0 : bAd 0 ∈ S) (h1 : bAd 1 ∈ S) {c : Clause ℕ} {j : ℕ}
    (hcj : (c, j) ∈ φ.zipIdx) {l : Literal ℕ} (hl : l ∈ c) (τ : ℕ → Bool) :
    satAd j c (litVal l τ) ∈ round (program φ) S := by
  have hR : litRuleP j c l ∈ program φ :=
    (mem_program φ).2 (Or.inr (Or.inr (Or.inr ⟨c, j, hcj, Or.inr ⟨l, hl, rfl⟩⟩)))
  let ρs := c.map (fun l' => bAd (b2n (litVal l τ l')))
  have hidb : idbAtoms (program φ) (litRuleP j c l) = c.map (fun l' => ⟨0, [litTerm l l']⟩) := by
    rw [idb_litRule]; simp [litRuleP, litHeadP, List.map_map, Function.comp_def]
  have hflat : ∀ ρ ∈ ρs, Flat ρ := by
    intro ρ hρ; simp only [ρs, List.mem_map] at hρ; obtain ⟨_, _, rfl⟩ := hρ; exact flat_bAd _
  have hmem : ∀ b : Bool, bAd (b2n b) ∈ S := fun b => by cases b <;> assumption
  have hpairs : pairsOf (program φ) (litRuleP j c l) ρs =
      c.flatMap (fun l' => [(litTerm l l', Term.const (b2n (litVal l τ l')))]) := by
    simp only [pairsOf, hidb, ρs, zip_map_same, List.flatMap_map]
    rfl
  have hall : ∀ p ∈ pairsOf (program φ) (litRuleP j c l) ρs,
      p.1.subst (fun v => .const (b2n (τ v))) = p.2 := by
    rw [hpairs]
    intro p hp
    simp only [List.mem_flatMap, List.mem_singleton] at hp
    obtain ⟨l', -, rfl⟩ := hp
    simp only [litTerm, litVal]
    split_ifs with h
    · subst h; rfl
    · rfl
  obtain ⟨σ, hσ⟩ := unify_complete _ _ substInv_var (constRight_pairsOf hflat) _
    (by simp) hall
  obtain ⟨-, -, hsound⟩ := unify_sound _ _ _ substInv_var (constRight_pairsOf hflat) hσ
  refine mem_round.2 (Or.inr ⟨_, hR, ρs, ?_, (propagate_flat hflat (edb_nil φ hR)).2
    ⟨?_, σ, hσ, ?_⟩⟩)
  · rw [hidb]
    simp only [ρs, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun _ _ => ⟨hmem _, rfl⟩
  · rw [hidb]
    simp only [ρs, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun _ _ => ⟨rfl, rfl⟩
  · have e : (⟨(litRuleP j c l).head.pred, (litRuleP j c l).head.args.map (Term.subst σ), ∅⟩ :
        Adornment) = satAd j c (litVal l τ) := by
      simp only [litRuleP, litHeadP, satAd, List.map_map, Adornment.mk.injEq, true_and, and_true]
      refine List.map_congr_left fun l' hl' => ?_
      have := hsound _ (by rw [hpairs]; exact List.mem_flatMap.2 ⟨l', hl', List.mem_singleton_self _⟩)
      exact this
    rw [e, canon_flat (flat_satAd _ _ _)]

theorem q_mem (S : Finset Adornment) (h0 : bAd 0 ∈ S)
    (hsat : ∀ c j, (c, j) ∈ φ.zipIdx → ∀ l ∈ c, ∀ τ, satAd j c (litVal l τ) ∈ S)
    (τ : ℕ → Bool) (hτ : φ.eval τ = true) : qAd φ τ ∈ round (program φ) S := by
  have hR : qRuleP φ ∈ program φ := (mem_program φ).2 (Or.inr (Or.inr (Or.inl rfl)))
  let f : Clause ℕ × ℕ → Adornment := fun p => satAd p.2 p.1 (fun l' => τ l'.1)
  let ρs := bAd 0 :: φ.zipIdx.map f
  have hf : ∀ p ∈ φ.zipIdx, f p ∈ S := by
    rintro ⟨c, j⟩ hcj
    have hc : c ∈ φ := by
      rw [List.mem_zipIdx_iff_getElem?] at hcj
      exact List.mem_of_getElem? hcj
    have := List.all_eq_true.1 hτ c hc
    simp only [Clause.eval, List.any_eq_true, Literal.eval, beq_iff_eq] at this
    obtain ⟨l, hl, hτl⟩ := this
    have e : f (c, j) = satAd j c (litVal l τ) := by
      simp only [f, satAd, Adornment.mk.injEq, true_and, and_true]
      refine List.map_congr_left fun l' _ => ?_
      simp only [litVal]
      split_ifs with h
      · subst h; rw [hτl]
      · rfl
    rw [e]
    exact hsat c j hcj l hl τ
  have hflat : ∀ ρ ∈ ρs, Flat ρ := by
    intro ρ hρ
    simp only [ρs, List.mem_cons, List.mem_map] at hρ
    rcases hρ with rfl | ⟨p, -, rfl⟩
    · exact flat_bAd 0
    · exact flat_satAd _ _ _
  have hidb : idbAtoms (program φ) (qRuleP φ) =
      ⟨0, [.const 0]⟩ :: φ.zipIdx.map fun p => clAtom p.2 p.1 := by
    rw [idb_qRule]; rfl
  have hall : ∀ p ∈ pairsOf (program φ) (qRuleP φ) ρs,
      p.1.subst (fun v => .const (b2n (τ v))) = p.2 := by
    intro p hp
    simp only [pairsOf, hidb, ρs, List.zip_cons_cons, zip_map_same, List.flatMap_cons,
      List.flatMap_map, List.mem_append, List.mem_flatMap] at hp
    rcases hp with hp | ⟨⟨c, j⟩, -, hp⟩
    · simp [bAd] at hp; subst hp; rfl
    · simp only [f, zip_clause, List.mem_map] at hp
      obtain ⟨l', -, rfl⟩ := hp
      rfl
  obtain ⟨σ, hσ⟩ := unify_complete _ _ substInv_var (constRight_pairsOf hflat) _
    (by simp) hall
  obtain ⟨-, -, hsound⟩ := unify_sound _ _ _ substInv_var (constRight_pairsOf hflat) hσ
  refine mem_round.2 (Or.inr ⟨_, hR, ρs, ?_, (propagate_flat hflat (edb_nil φ hR)).2
    ⟨?_, σ, hσ, ?_⟩⟩)
  · rw [hidb]
    refine .cons ⟨h0, rfl⟩ ?_
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p hp => ⟨hf p hp, rfl⟩
  · rw [hidb]
    refine .cons ⟨rfl, rfl⟩ ?_
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p _ => ⟨rfl, by simp [clAtom, f, satAd]⟩
  · have hv : ∀ v ∈ φ.vars, σ v = .const (b2n (τ v)) := by
      intro v hv
      obtain ⟨c, hc, l', hl', rfl⟩ := (mem_vars φ).1 hv
      obtain ⟨j, hcj⟩ := exists_zipIdx φ hc
      refine hsound (Term.var l'.1, Term.const (b2n (τ l'.1))) ?_
      simp only [pairsOf, hidb, ρs, List.zip_cons_cons, zip_map_same, List.flatMap_cons,
        List.flatMap_map, List.mem_append, List.mem_flatMap]
      refine Or.inr ⟨(c, j), hcj, ?_⟩
      simp only [f, zip_clause, List.mem_map]
      exact ⟨l', hl', rfl⟩
    have e : (⟨(qRuleP φ).head.pred, (qRuleP φ).head.args.map (Term.subst σ), ∅⟩ :
        Adornment) = qAd φ τ := by
      simp only [qRuleP, qAd, List.map_map, Adornment.mk.injEq, true_and, and_true]
      exact List.map_congr_left fun v hv' => hv v hv'
    rw [e, canon_flat (flat_qAd _ _)]


/-! ## The fixpoint -/

def S3 : Finset Adornment := (round (program φ))^[3] ∅

theorem iter_sound : ∀ k : ℕ, ∀ ρ ∈ (round (program φ))^[k] ∅, InT φ ρ
  | 0, ρ, h => by simp at h
  | k + 1, ρ, h => by
    rw [Function.iterate_succ_apply'] at h
    exact sound φ (iter_sound k) h

theorem mem_S3 {ρ : Adornment} : ρ ∈ S3 φ ↔ InT φ ρ := by
  refine ⟨iter_sound φ 3 ρ, fun h => ?_⟩
  have e : S3 φ = round (program φ) (round (program φ) (round (program φ) ∅)) := rfl
  rw [e]
  set S1 := round (program φ) ∅
  set S2 := round (program φ) S1
  have h10 : bAd 0 ∈ S1 := bAd_mem φ ∅ false
  have h11 : bAd 1 ∈ S1 := bAd_mem φ ∅ true
  have hsat : ∀ c j, (c, j) ∈ φ.zipIdx → ∀ l ∈ c, ∀ τ, satAd j c (litVal l τ) ∈ S2 :=
    fun c j hcj l hl τ => sat_mem φ S1 h10 h11 hcj hl τ
  rcases h with rfl | rfl | ⟨c, j, hcj, l, hl, τ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · exact bAd_mem φ _ false
  · exact bAd_mem φ _ true
  · exact subset_round _ _ (hsat c j hcj l hl τ)
  · exact q_mem φ S2 (subset_round _ _ h10) hsat τ hτ

theorem round_S3 : round (program φ) (S3 φ) = S3 φ :=
  Finset.Subset.antisymm (fun _ hx => (mem_S3 φ).2 (sound φ (fun _ h => (mem_S3 φ).1 h) hx))
    (subset_round _ _)

theorem adornments_eq : adornments (program φ) = S3 φ :=
  iterate_eq _ _ (round_S3 φ) 3 ∅ _ rfl (by have := roundBound_ge φ; omega)

theorem count_reduce : count (reduce φ) = SharpSAT φ := by
  unfold count
  simp only [valid_reduce φ, ite_true]
  change ((adornments (program φ)).filter (fun ρ => ρ.pred = 2)).card = φ.modelCount
  rw [adornments_eq, CNF.modelCount]
  symm
  refine Finset.card_bij (fun τ _ => qAd φ (φ.extendAssignment τ)) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp only [Finset.mem_filter, mem_S3]
    exact ⟨Or.inr (Or.inr (Or.inr ⟨_, hτ, rfl⟩)), rfl⟩
  · intro τ₁ _ τ₂ _ h
    simp only [qAd, Adornment.mk.injEq, true_and, and_true] at h
    funext ⟨v, hv⟩
    have hv' := List.mem_toFinset.1 hv
    have := (List.map_inj_left.1 h) v hv'
    simp only [Term.const.injEq] at this
    have := b2n_inj this
    rwa [CNF.extendAssignment_of_mem _ hv', CNF.extendAssignment_of_mem _ hv'] at this
  · intro ρ hρ
    simp only [Finset.mem_filter, mem_S3] at hρ
    obtain ⟨hρ, hp⟩ := hρ
    rcases hρ with rfl | rfl | ⟨c, j, -, l, -, τ, rfl⟩ | ⟨τ, hτ, rfl⟩
    · simp [bAd] at hp
    · simp [bAd] at hp
    · simp [satAd] at hp
    · refine ⟨fun v => τ v.1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [CNF.eval_extendAssignment_restrict]; exact hτ
      · simp only [qAd, Adornment.mk.injEq, true_and, and_true]
        refine List.map_congr_left fun v hv => ?_
        rw [CNF.extendAssignment_of_mem _ hv]

end Reduction
