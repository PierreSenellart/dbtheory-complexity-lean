import Proof.ReadRules

/-!
# The instance read off the interpreted structure is the TRS of `Sem`
-/

set_option linter.unusedSectionVars false

noncomputable section

open Classical

namespace Red

open FirstOrder Language Structure DescriptiveComplexity Pcp Spec Problem

variable {A : Type} [Language.pcp.Structure A] [LinearOrder A]

/-- The dominoes. -/
def domList [Finite A] : List A :=
  (@Finset.univ A (Fintype.ofFinite A)).filter (fun d => DomG d) |>.toList

theorem mem_domList [Finite A] {d : A} : d ∈ (domList : List A) ↔ DomG d := by
  simp [domList]

section P

variable {mn : A} (hmn : IsMin mn) (hG : Global A) [Finite A] (l : List (B A))

/-- The parameters of the TRS read off the structure. -/
def params : Sem.Params A where
  sig := (readInstance (relOf (B A)) l).sig
  e := idx l (symE hmn .eps mn)
  g := idx l (symE hmn .goal mn)
  k := idx l (symE hmn .k mn)
  r := idx l (symE hmn .r mn)
  IsU f := ∃ a, f = uI hmn l a
  ds := domList
  us := uI hmn l
  α := wordI hmn hG l false
  β := wordI hmn hG l true

theorem symE_ne_u {s : SK} (hs : s ≠ .u) (d : A) : symE hmn s d = symE hmn s mn :=
  (symE_eq_iff hmn).mpr ⟨rfl, fun h => absurd h hs⟩

variable {l} (hl : Spec.Enumerates l)
include hG hl

theorem idx_symE_inj {t t' : SK} {a a' : A}
    (h : idx l (symE hmn t a) = idx l (symE hmn t' a')) : t = t' ∧ (t = .u → a = a') :=
  (symE_eq_iff hmn).mp (idx_inj hmn hG hl (symE_sym hmn hG hl _ _) (symE_sym hmn hG hl _ _) h)

theorem params_good : (params hmn hG l).Good := by
  have lt_sig : ∀ t a, idx l (symE hmn t a) < (params hmn hG l).sig.length := fun t a => by
    simp only [params]
    rw [sig_length hmn hG hl]
    exact idx_lt hmn hG hl (symE_sym hmn hG hl _ _)
  have ar : ∀ t a, (params hmn hG l).sig[idx l (symE hmn t a)]? = some t.arity := fun t a => by
    simp only [params]
    rw [sig_get hmn hG hl (symE_sym hmn hG hl _ _), valueOf_symE hmn hG hl]
  have ne : ∀ t t' a a', t ≠ t' → idx l (symE hmn t a) ≠ idx l (symE hmn t' a') :=
    fun t t' a a' h e => h (idx_symE_inj hmn hG hl e).1
  refine
    { e_lt := lt_sig _ _
      g_lt := lt_sig _ _
      k_lt := lt_sig _ _
      r_lt := lt_sig _ _
      u_lt := fun f ⟨a, ha⟩ => ha ▸ lt_sig _ _
      ar_e := ar .eps mn
      ar_g := ar .goal mn
      ar_k := ar .k mn
      ar_r := ar .r mn
      ar_u := fun f ⟨a, ha⟩ => ha ▸ ar .u a
      cover := ?_
      e_g := ne _ _ _ _ (by decide)
      e_k := ne _ _ _ _ (by decide)
      e_r := ne _ _ _ _ (by decide)
      g_k := ne _ _ _ _ (by decide)
      g_r := ne _ _ _ _ (by decide)
      k_r := ne _ _ _ _ (by decide)
      u_e := fun f ⟨a, ha⟩ => ha ▸ ne _ _ _ _ (by decide)
      u_g := fun f ⟨a, ha⟩ => ha ▸ ne _ _ _ _ (by decide)
      u_k := fun f ⟨a, ha⟩ => ha ▸ ne _ _ _ _ (by decide)
      u_r := fun f ⟨a, ha⟩ => ha ▸ ne _ _ _ _ (by decide)
      ds_ne := ?_
      ds_u := fun d _ => ⟨d, rfl⟩
      α_u := ?_
      β_u := ?_
      us_inj := fun d _ d' _ h => (idx_symE_inj hmn hG hl h).2 rfl }
  · intro f hf
    obtain ⟨x, hx, rfl⟩ := idx_cover hmn hG hl hf
    obtain ⟨t, ht⟩ : ∃ t, tg x = .sym t := by
      rw [rel_sym] at hx
      cases e : tg x <;> rw [e] at hx <;> simp_all [Tag.symB]
    rw [symE_of_tg hmn ht]
    cases t
    · exact Or.inl (by simp only [params]; rw [symE_ne_u hmn (by decide)])
    · exact Or.inr (Or.inl (by simp only [params]; rw [symE_ne_u hmn (by decide)]))
    · exact Or.inr (Or.inr (Or.inl (by simp only [params]; rw [symE_ne_u hmn (by decide)])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [params]; rw [symE_ne_u hmn (by decide)]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨co x 0, rfl⟩)))
  · obtain ⟨d, hd⟩ := hG.2
    intro h
    have : d ∈ (domList : List A) := mem_domList.mpr hd
    simp only [params] at h
    rw [h] at this
    simp at this
  · intro d _ a ha
    simp only [params, wordI, List.mem_map] at ha
    obtain ⟨q, _, rfl⟩ := ha
    exact ⟨_, rfl⟩
  · intro d _ a ha
    simp only [params, wordI, List.mem_map] at ha
    obtain ⟨q, _, rfl⟩ := ha
    exact ⟨_, rfl⟩

theorem rules_iff (ρ : Rule) :
    ρ ∈ (readInstance (relOf (B A)) l).rules ↔ (params hmn hG l).RuleSet ρ := by
  rw [mem_rules_iff hmn hG hl]
  have sk := symE_ne_u hmn (s := .k) (by decide)
  have sr := symE_ne_u hmn (s := .r) (by decide)
  have se := symE_ne_u hmn (s := .eps) (by decide)
  have sg := symE_ne_u hmn (s := .goal) (by decide)
  constructor
  · rintro ⟨k, d, hd, rfl⟩
    cases k <;> simp only [RkDom] at hd
    · left
      simp [ruleAt, tmpl, nodePat, leafPat, sk, se, params, Sem.Params.E, Sem.X, Sem.Y]
    · right; left
      simp [ruleAt, tmpl, nodePat, leafPat, sk, sr, se, params, Sem.Params.E, Sem.X, Sem.Y]
    · right; right; left
      simp [ruleAt, tmpl, nodePat, leafPat, sr, se, sg, params, Sem.Params.E, Sem.Params.G]
    · right; right; right; left
      simp [ruleAt, tmpl, nodePat, leafPat, se, sg, params, Sem.Params.E, Sem.Params.G]
    · right; right; right; right; left
      simp [ruleAt, tmpl, nodePat, leafPat, sk, sg, params, Sem.Params.G]
    · right; right; right; right; right; left
      simp [ruleAt, tmpl, nodePat, leafPat, sr, sg, params, Sem.Params.G]
    · right; right; right; right; right; right; left
      refine ⟨uI hmn l d, ⟨d, rfl⟩, ?_⟩
      simp [ruleAt, tmpl, nodePat, sg, params, Sem.Params.G, uI]
    · right; right; right; right; right; right; right
      refine ⟨d, mem_domList.mpr hd, Or.inl ?_⟩
      simp [ruleAt, tmpl, nodePat, leafPat, sk, params, Sem.Params.ruleW, Sem.X, Sem.Y]
    · right; right; right; right; right; right; right
      refine ⟨d, mem_domList.mpr hd, Or.inr (Or.inl ?_)⟩
      simp [ruleAt, tmpl, nodePat, leafPat, sk, sr, params, Sem.Params.ruleW, Sem.X, Sem.Y]
    · right; right; right; right; right; right; right
      refine ⟨d, mem_domList.mpr hd, Or.inr (Or.inr ?_)⟩
      simp [ruleAt, tmpl, nodePat, leafPat, sr, params, Sem.Params.ruleB, Sem.X, Sem.Y]
  · rintro (h | h | h | h | h | h | ⟨f, ⟨a, rfl⟩, h⟩ | ⟨d, hd, h | h | h⟩) <;> subst h
    · exact ⟨.stK, mn, hmn, by
        simp [ruleAt, tmpl, nodePat, leafPat, sk, se, params, Sem.Params.E, Sem.X, Sem.Y]⟩
    · exact ⟨.stR, mn, hmn, by
        simp [ruleAt, tmpl, nodePat, leafPat, sk, sr, se, params, Sem.Params.E, Sem.X, Sem.Y]⟩
    · exact ⟨.fin, mn, hmn, by
        simp [ruleAt, tmpl, nodePat, leafPat, sr, se, sg, params, Sem.Params.E, Sem.Params.G]⟩
    · exact ⟨.gE, mn, hmn, by
        simp [ruleAt, tmpl, nodePat, leafPat, se, sg, params, Sem.Params.E, Sem.Params.G]⟩
    · exact ⟨.gK, mn, hmn, by
        simp [ruleAt, tmpl, nodePat, leafPat, sk, sg, params, Sem.Params.G]⟩
    · exact ⟨.gR, mn, hmn, by
        simp [ruleAt, tmpl, nodePat, leafPat, sr, sg, params, Sem.Params.G]⟩
    · exact ⟨.gU, a, trivial, by
        simp [ruleAt, tmpl, nodePat, sg, params, Sem.Params.G, uI]⟩
    · exact ⟨.wK, d, mem_domList.mp hd, by
        simp [ruleAt, tmpl, nodePat, leafPat, sk, params, Sem.Params.ruleW, Sem.X, Sem.Y]⟩
    · exact ⟨.wR, d, mem_domList.mp hd, by
        simp [ruleAt, tmpl, nodePat, leafPat, sk, sr, params, Sem.Params.ruleW, Sem.X, Sem.Y]⟩
    · exact ⟨.wB, d, mem_domList.mp hd, by
        simp [ruleAt, tmpl, nodePat, leafPat, sr, params, Sem.Params.ruleB, Sem.X, Sem.Y]⟩

end P

end Red

end
