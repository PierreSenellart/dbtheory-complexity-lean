import Proof.Tokens

namespace PT

open Problem

variable {α β : Type}

theorem toks_eq_gtoks (t : OTree ℕ) : Spec.toks t = gtoks t := by
  induction t using OTree.ind with
  | h a cs ih =>
    rw [Spec.toks, gtoks_node]
    congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihc =>
      rw [Spec.toksL, ih c (by simp), ihc (fun c hc => ih c (by simp [hc]))]
      simp

theorem labels_eq (t : OTree α) : t.labels = (gtoks t).map Prod.fst := by
  induction t using OTree.ind with
  | h a cs ih =>
    rw [OTree.labels, gtoks_node]
    simp only [List.map_cons, List.cons.injEq, true_and, List.map_flatten, List.map_map]
    congr 1
    exact List.map_congr_left (fun c hc => by simp [ih c hc])

/-- Relabelling a tree. -/
def omap (f : α → β) : OTree α → OTree β
  | .node a cs => .node (f a) (cs.map (omap f))

theorem omap_node (f : α → β) (a : α) (cs : List (OTree α)) :
    omap f (.node a cs) = .node (f a) (cs.map (omap f)) := by
  rw [omap]

theorem gtoks_omap (f : α → β) (t : OTree α) :
    gtoks (omap f t) = (gtoks t).map (fun p => (f p.1, p.2)) := by
  induction t using OTree.ind with
  | h a cs ih =>
    rw [omap_node, gtoks_node, gtoks_node]
    simp only [List.length_map, List.map_cons, List.map_map, List.map_flatten, List.cons.injEq,
      true_and]
    congr 1
    exact List.map_congr_left (fun c hc => by simp [ih c hc])

theorem labels_omap (f : α → β) (t : OTree α) : (omap f t).labels = t.labels.map f := by
  rw [labels_eq, labels_eq, gtoks_omap]; simp

/-! ### Instantiation in token form -/

/-- The tokens that a pattern token becomes under a valuation. -/
def instTokP (β : Valuation) : PLabel × ℕ → List (ℕ × ℕ)
  | (.sym a, k) => [(a, k)]
  | (.nvar x, k) => [(β.node x, k)]
  | (.tvar X, _) => gtoks (β.tree X)

theorem inst_node_sym (β : Valuation) (a : ℕ) (cs : List Pattern) :
    Pattern.inst β (.node (.sym a) cs) = .node a (cs.map (Pattern.inst β)) := by
  rw [Pattern.inst]
theorem inst_node_nvar (β : Valuation) (x : ℕ) (cs : List Pattern) :
    Pattern.inst β (.node (.nvar x) cs) = .node (β.node x) (cs.map (Pattern.inst β)) := by
  rw [Pattern.inst]
theorem inst_node_tvar (β : Valuation) (X : ℕ) (cs : List Pattern) :
    Pattern.inst β (.node (.tvar X) cs) = β.tree X := by
  rw [Pattern.inst]

theorem flatten_map_flatMap {γ δ ε : Type} (l : List γ) (g : γ → List δ) (h : δ → List ε) :
    (l.map (fun c => (g c).flatMap h)).flatten = (l.map g).flatten.flatMap h := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

theorem inst_toks (β : Valuation) {σ : Pattern} (hσ : IsTreePattern σ) :
    gtoks (σ.inst β) = (gtoks σ).flatMap (instTokP β) := by
  induction hσ with
  | sym a cs _ ih =>
    rw [inst_node_sym, gtoks_node, gtoks_node]
    simp only [List.length_map, List.flatMap_cons, instTokP, List.singleton_append,
      List.map_map, List.cons.injEq, true_and]
    rw [← flatten_map_flatMap]
    congr 1
    exact List.map_congr_left (fun c hc => by simp [ih c hc])
  | nvar x cs _ ih =>
    rw [inst_node_nvar, gtoks_node, gtoks_node]
    simp only [List.length_map, List.flatMap_cons, instTokP, List.singleton_append,
      List.map_map, List.cons.injEq, true_and]
    rw [← flatten_map_flatMap]
    congr 1
    exact List.map_congr_left (fun c hc => by simp [ih c hc])
  | tvar X =>
    rw [inst_node_tvar, gtoks_node]
    simp [instTokP]

/-! ### Tree patterns in token form -/

/-- Whether a pattern label is a tree variable. -/
def isTvar : PLabel → Bool
  | .tvar _ => true
  | _ => false

theorem isTreePattern_iff (σ : Pattern) :
    IsTreePattern σ ↔ ∀ p ∈ gtoks σ, isTvar p.1 = true → p.2 = 0 := by
  induction σ using OTree.ind with
  | h l cs ih =>
    rw [gtoks_node]
    simp only [List.mem_cons, List.mem_flatten, List.mem_map, forall_eq_or_imp]
    constructor
    · intro h
      cases h with
      | sym a cs hc =>
        refine ⟨by simp [isTvar], ?_⟩
        rintro p ⟨_, ⟨c, hc', rfl⟩, hp⟩
        exact (ih c hc').1 (hc c hc') p hp
      | nvar x cs hc =>
        refine ⟨by simp [isTvar], ?_⟩
        rintro p ⟨_, ⟨c, hc', rfl⟩, hp⟩
        exact (ih c hc').1 (hc c hc') p hp
      | tvar X => exact ⟨fun _ => rfl, by simp⟩
    · rintro ⟨h1, h2⟩
      have hc : ∀ c ∈ cs, IsTreePattern c := fun c hc =>
        (ih c hc).2 (fun p hp => h2 p ⟨_, ⟨c, hc, rfl⟩, hp⟩)
      cases l with
      | sym a => exact .sym a cs hc
      | nvar x => exact .nvar x cs hc
      | tvar X =>
        have : cs = [] := List.eq_nil_of_length_eq_zero (h1 rfl)
        subst this
        exact .tvar X

/-! ### Instantiation depends only on the variables that occur -/

/-- `β` and `β'` agree on the variable label `l` (no condition for symbols). -/
def Agree (β β' : Valuation) : PLabel → Prop
  | .sym _ => True
  | .nvar x => β.node x = β'.node x
  | .tvar X => β.tree X = β'.tree X

/-- Instantiating a relabelled pattern: `f` keeps symbols and maps variables to variables of
the same kind, with values transported from `β` to `γ`. -/
def Transport (f : PLabel → PLabel) (β γ : Valuation) : PLabel → Prop
  | .sym a => f (.sym a) = .sym a
  | .nvar x => ∃ y, f (.nvar x) = .nvar y ∧ γ.node y = β.node x
  | .tvar X => ∃ Y, f (.tvar X) = .tvar Y ∧ γ.tree Y = β.tree X

theorem inst_omap (f : PLabel → PLabel) (β γ : Valuation) (σ : Pattern)
    (h : ∀ l ∈ σ.labels, Transport f β γ l) : Pattern.inst γ (omap f σ) = σ.inst β := by
  induction σ using OTree.ind with
  | h l cs ih =>
    rw [OTree.labels] at h
    have hc : ∀ c ∈ cs, Pattern.inst γ (omap f c) = Pattern.inst β c := fun c hc =>
      ih c hc (fun l hl => h l (List.mem_cons_of_mem _ (List.mem_flatten.2
        ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hl⟩)))
    have hl := h l (List.mem_cons_self ..)
    have hmap : (cs.map (omap f)).map (Pattern.inst γ) = cs.map (Pattern.inst β) := by
      rw [List.map_map]; exact List.map_congr_left (fun c hc' => hc c hc')
    rw [omap_node]
    cases l with
    | sym a =>
      simp only [Transport] at hl
      rw [hl, inst_node_sym, inst_node_sym, hmap]
    | nvar x =>
      obtain ⟨y, hy, hv⟩ := hl
      rw [hy, inst_node_nvar, inst_node_nvar, hmap, hv]
    | tvar X =>
      obtain ⟨Y, hY, hv⟩ := hl
      rw [hY, inst_node_tvar, inst_node_tvar, hv]

theorem omap_id (σ : OTree α) : omap id σ = σ := by
  induction σ using OTree.ind with
  | h l cs ih =>
    rw [omap_node]; congr 1
    conv_rhs => rw [← List.map_id cs]
    exact List.map_congr_left (fun c hc => ih c hc)

theorem inst_congr (β β' : Valuation) (σ : Pattern) (h : ∀ l ∈ σ.labels, Agree β β' l) :
    σ.inst β = σ.inst β' := by
  rw [← inst_omap id β' β σ, omap_id]
  intro l hl
  have := h l hl
  cases l <;> simp_all [Transport, Agree]

end PT
