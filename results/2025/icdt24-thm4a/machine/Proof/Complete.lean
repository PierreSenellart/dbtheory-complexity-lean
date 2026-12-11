import Proof.Sound

/-! Completeness of the verifier: every member has an accepted witness. -/

namespace PT

open Problem Turing.MultiTapeTM

deriving instance DecidableEq for PLabel

/-! ### Renaming the variables of a transformation -/

/-- Rename each variable to the position of its first occurrence in `L`. -/
def ren (L : List PLabel) : PLabel → PLabel
  | .sym a => .sym a
  | .nvar x => .nvar (L.idxOf (.nvar x))
  | .tvar X => .tvar (L.idxOf (.tvar X))

/-- The valuation of the renamed variables. -/
def γv (L : List PLabel) (β : Valuation) : Valuation :=
  ⟨fun y => match L[y]? with | some (.nvar x) => β.node x | _ => 0,
   fun y => match L[y]? with | some (.tvar X) => β.tree X | _ => .node 0 []⟩

theorem transport_ren (L : List PLabel) (β : Valuation) :
    ∀ l ∈ L, Transport (ren L) β (γv L β) l := by
  intro l hl
  cases l with
  | sym a => rfl
  | nvar x => exact ⟨_, rfl, by simp [γv, List.getElem?_idxOf hl]⟩
  | tvar X => exact ⟨_, rfl, by simp [γv, List.getElem?_idxOf hl]⟩

def renRho (ρ : Transformation) : Transformation :=
  ⟨omap (ren ρ.body.labels) ρ.body, omap (ren ρ.body.labels) ρ.head⟩

theorem isTreePattern_omap_ren (L : List PLabel) {σ : Pattern} (h : IsTreePattern σ) :
    IsTreePattern (omap (ren L) σ) := by
  induction h with
  | sym a cs _ ih =>
    rw [omap_node]
    exact .sym a _ (fun c hc => by obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc; exact ih c' hc')
  | nvar x cs _ ih =>
    rw [omap_node]
    exact .nvar _ _ (fun c hc => by obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc; exact ih c' hc')
  | tvar X =>
    rw [omap_node]
    exact .tvar _

theorem isVar_ren {L : List PLabel} {l : PLabel} (h : (ren L l).IsVar) : l.IsVar := by
  cases l <;> simp_all [ren, PLabel.IsVar]

/-- Instantiation after renaming. -/
theorem inst_ren_body (ρ : Transformation) (β : Valuation) :
    Pattern.inst (γv ρ.body.labels β) (renRho ρ).body = ρ.body.inst β :=
  inst_omap _ _ _ _ (transport_ren _ β)

theorem inst_ren_head {ρ : Transformation} (hρ : ρ.IsValid) (β : Valuation) :
    Pattern.inst (γv ρ.body.labels β) (renRho ρ).head = ρ.head.inst β := by
  apply inst_omap
  intro l hl
  cases l with
  | sym a => rfl
  | nvar x => exact transport_ren _ β _ (hρ.2.2 _ hl trivial)
  | tvar X => exact transport_ren _ β _ (hρ.2.2 _ hl trivial)

/-! ### Encoding patterns as tokens -/

def encL : PLabel → ℕ × ℕ
  | .sym a => (0, a)
  | .nvar x => (1, x)
  | .tvar X => (2, X)

theorem decL_encL (l : PLabel) : decL (encL l) = l := by
  cases l <;> rfl

def ptoks (σ : Pattern) : List PTok := (gtoks σ).map (fun p => (encL p.1, p.2))

theorem ptoks_eq (σ : Pattern) : ptoks σ = gtoks (omap encL σ) := by
  rw [ptoks, gtoks_omap]

theorem wf_ptoks (σ : Pattern) : wf (ptoks σ) = true := by
  rw [ptoks_eq, wf_iff]; exact ⟨_, rfl⟩

theorem omap_comp {α β γ : Type} (f : α → β) (g : β → γ) (t : OTree α) :
    omap g (omap f t) = omap (g ∘ f) t := by
  induction t using OTree.ind with
  | h a cs ih =>
    rw [omap_node, omap_node, omap_node, List.map_map]
    congr 1
    exact List.map_congr_left (fun c hc => ih c hc)

theorem decT_gtoks {α : Type} [Inhabited α] (t : OTree α) : decT (gtoks t) = t :=
  gtoks_injective (gtoks_decT ((wf_iff _).2 ⟨t, rfl⟩))

theorem decPat_ptoks (σ : Pattern) : decPat (ptoks σ) = σ := by
  rw [decPat, ptoks_eq, decT_gtoks, omap_comp]
  have : decL ∘ encL = id := funext decL_encL
  rw [this, omap_id]

theorem tvLeaf_ptoks {σ : Pattern} (h : IsTreePattern σ) : tvLeaf (ptoks σ) = true := by
  rw [isTreePattern_iff] at h
  simp only [tvLeaf, ptoks, List.all_map, List.all_eq_true, Function.comp_apply,
    Bool.or_eq_true, decide_eq_true_eq]
  intro p hp
  obtain ⟨l, k⟩ := p
  cases l with
  | sym a => simp [encL]
  | nvar x => simp [encL]
  | tvar X => right; exact h _ hp rfl

/-- The encoded, renamed transformation. -/
def encRhoN (ρ : Transformation) : Rho := (ptoks (renRho ρ).body, ptoks (renRho ρ).head)

theorem rhoOK_encRhoN {ρ : Transformation} (hρ : ρ.IsValid) : rhoOK (encRhoN ρ) = true := by
  have hb := isTreePattern_omap_ren ρ.body.labels hρ.1
  have hh := isTreePattern_omap_ren ρ.body.labels hρ.2.1
  simp only [rhoOK, encRhoN, renRho, wf_ptoks, tvLeaf_ptoks hb, tvLeaf_ptoks hh,
    Bool.true_and, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro q hq
  obtain ⟨⟨l, k⟩, hlk, rfl⟩ := List.mem_map.1 hq
  rw [gtoks_omap] at hlk
  obtain ⟨⟨l₀, k₀⟩, hl₀, he⟩ := List.mem_map.1 hlk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  by_cases hv : l₀.IsVar
  · right
    have hl₀' : l₀ ∈ ρ.head.labels := by rw [labels_eq]; exact List.mem_map.2 ⟨_, hl₀, rfl⟩
    have hb₀ := hρ.2.2 l₀ hl₀' hv
    rw [labels_eq] at hb₀
    obtain ⟨⟨l₁, k₁⟩, h₁, rfl⟩ := List.mem_map.1 hb₀
    simp only [ptoks, gtoks_omap, List.map_map, List.mem_map, Function.comp_apply]
    exact decide_eq_true ⟨(l₁, k₁), h₁, rfl⟩
  · left
    cases l₀ <;> simp_all [PLabel.IsVar, ren, encL]

/-! ### Association lists of the renamed valuation -/

theorem find?_range_map (m y : ℕ) (hy : y < m) {δ : Type} (f : ℕ → δ) :
    ((List.range m).map (fun y => (y, f y))).find? (fun q => decide (q.1 = y)) =
      some (y, f y) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.find?_append]
    by_cases h : y < m
    · rw [ih h]; rfl
    · have hym : y = m := by omega
      subst hym
      rw [List.find?_eq_none.2 (by simp; omega)]
      simp

theorem lookN_range (m y : ℕ) (hy : y < m) (f : ℕ → ℕ) :
    lookN ((List.range m).map (fun y => (y, f y))) y = f y := by
  simp [lookN, find?_range_map m y hy f]

theorem lookT_range (m y : ℕ) (hy : y < m) (f : ℕ → List Tok) :
    lookT ((List.range m).map (fun y => (y, f y))) y = f y := by
  simp [lookT, find?_range_map m y hy f]

/-- The valuation part of the certificate. -/
def valOf (L : List PLabel) (β : Valuation) : Val :=
  ((List.range L.length).map (fun y => (y, (γv L β).node y)),
   (List.range L.length).map (fun y => (y, gtoks ((γv L β).tree y))))

theorem valOf_wf (L : List PLabel) (β : Valuation) : ∀ q ∈ (valOf L β).2, wf q.2 = true := by
  intro q hq
  simp only [valOf, List.mem_map, List.mem_range] at hq
  obtain ⟨y, _, rfl⟩ := hq
  exact (wf_iff _).2 ⟨_, rfl⟩

theorem agree_valOf (L : List PLabel) (β : Valuation) (σ : Pattern) :
    ∀ l ∈ σ.labels, (l.IsVar → l ∈ L) →
      Agree (vβ (valOf L β)) (γv L β) (ren L l) := by
  intro l _ hL
  cases l with
  | sym a => trivial
  | nvar x =>
    have hlt := List.idxOf_lt_length_iff.2 (hL trivial)
    simp only [ren, Agree, vβ, valOf]
    exact lookN_range _ _ hlt _
  | tvar X =>
    have hlt := List.idxOf_lt_length_iff.2 (hL trivial)
    simp only [ren, Agree, vβ, valOf]
    rw [lookT_range _ _ hlt, decT_gtoks]

theorem inst_valOf {L : List PLabel} {β : Valuation} {σ : Pattern} (hσ : IsTreePattern σ)
    (hL : ∀ l ∈ σ.labels, l.IsVar → l ∈ L) :
    instT (valOf L β) (ptoks (omap (ren L) σ)) =
      gtoks (Pattern.inst (γv L β) (omap (ren L) σ)) := by
  have hσ' := isTreePattern_omap_ren L hσ
  rw [instT_eq _ (valOf_wf L β) (wf_ptoks _) (tvLeaf_ptoks hσ'), decPat_ptoks]
  congr 1
  apply inst_congr
  intro l hl
  rw [labels_omap] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
  exact agree_valOf L β σ l₀ hl₀ (hL l₀ hl₀)

end PT

namespace PT

open Problem Turing.MultiTapeTM

/-! ### The certificate of one pair -/

def certRest (pr : List Tok × List Tok) (c : Cert) : Bool :=
  c.2.2.2.all (fun q => wf q.2) &&
  decide (pr.1 = c.2.1.1 ++ instT c.2.2 c.1.1 ++ c.2.1.2) &&
  decide (pr.2 = c.2.1.1 ++ instT c.2.2 c.1.2 ++ c.2.1.2)

theorem certOK_eq (G : List Rho) (pr : List Tok × List Tok) (c : Cert) :
    certOK G pr c = (G.any (fun g => decide (g = c.1)) && certRest pr c) := by
  simp only [certOK, certRest, Bool.and_assoc]

def mkCert (ρ : Transformation) (A B : List Tok) (β : Valuation) : Cert :=
  (encRhoN ρ, ((A, B), valOf ρ.body.labels β))

/-- A transformation explaining a pair can use one valuation for body and head. -/
theorem norm_transforms {ρ : Transformation} (hρ : ρ.IsValid) {t t' : OTree ℕ}
    (h : Transforms ρ t t') : ∃ v β, t.subtree? v = some (ρ.body.inst β) ∧
      t' = t.replaceAt v (ρ.head.inst β) := by
  obtain ⟨v, β, β', h1, -, h3, hN, hT⟩ := h
  refine ⟨v, β, h1, ?_⟩
  rw [h3]
  congr 1
  apply inst_congr
  intro l hl
  cases l with
  | sym a => trivial
  | nvar x => exact (hN x (hρ.2.2 _ hl trivial) hl).symm
  | tvar X => exact (hT X (hρ.2.2 _ hl trivial) hl).symm

theorem cert_exists {ρ : Transformation} (hρ : ρ.IsValid) {t t' : OTree ℕ}
    (h : Transforms ρ t t') : ∃ v β A B, t.subtree? v = some (ρ.body.inst β) ∧
      t' = t.replaceAt v (ρ.head.inst β) ∧
      gtoks t = A ++ gtoks (ρ.body.inst β) ++ B ∧
      gtoks t' = A ++ gtoks (ρ.head.inst β) ++ B ∧
      certRest (Spec.toks t, Spec.toks t') (mkCert ρ A B β) = true := by
  obtain ⟨v, β, hv, ht'⟩ := norm_transforms hρ h
  obtain ⟨A, B, hA, hr⟩ := seg_rev v t _ hv
  have h2 : gtoks t' = A ++ gtoks (ρ.head.inst β) ++ B := by rw [ht', hr]
  refine ⟨v, β, A, B, hv, ht', hA, h2, ?_⟩
  simp only [certRest, mkCert, encRhoN, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    toks_eq_gtoks]
  refine ⟨⟨valOf_wf _ _, ?_⟩, ?_⟩
  · rw [renRho, inst_valOf hρ.1 (fun l hl _ => hl)]
    have := inst_ren_body ρ β
    rw [renRho] at this
    rw [this, hA]
  · rw [renRho, inst_valOf hρ.2.1 (fun l hl hv => hρ.2.2 l hl hv)]
    have := inst_ren_head hρ β
    rw [renRho] at this
    rw [this, h2]

end PT
