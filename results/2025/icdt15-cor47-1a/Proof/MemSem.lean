import Proof.MemExp

/-!
# Membership: what the sentences of the expansion say
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

/-- Same number. -/
def SameV {A : Type} [Spec.L.Structure A] (x y : A) : Prop := ∀ p, Pt p → (Bit x p ↔ Bit y p)

/-- Same length. -/
def SameL {A : Type} [Spec.L.Structure A] (r : Spec.L.Relations 2) (x y : A) : Prop :=
  ∀ p, Pt p → (Occ r x p ↔ Occ r y p)

/-- The well-formedness of the represented instance, read. -/
def WFMs (A : Type) [Spec.L.Structure A] : Prop :=
  (∀ q o : A, Qry q → RelMap cgTup ![o, q] →
    ∃ a o' : A, Inb a q ∧ RelMap cgArg ![o', a] ∧ SameV o o') ∧
  (∀ b b' a a' : A, (Qry b ∨ Pex b ∨ Nex b) → (Qry b' ∨ Pex b' ∨ Nex b') → Inb a b →
    Inb a' b' → SameV a a' → SameL cgArg a a') ∧
  (∀ q b : A, Qry q → (Pex b ∨ Nex b) → SameL cgTup b q)

variable {A : Type} [Spec.L.Structure A] [LinearOrder A]

/-- A factor block. -/
def Factor (b : A) : Prop := Qry b ∨ Pex b

theorem realize_wfmS {K : FirstOrder.Language.{0, 0}} [K.Structure A] :
    (wfmS (K := K)).Realize A ↔ WFMs A := by
  simp only [wfmS, Sentence.Realize, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_iExs, Formula.realize_imp, Formula.realize_sup, realize_g1, realize_g2,
    realize_kindF, realize_sameValF, realize_sameLenF, forall_fin_one'', exists_fin_one'',
    Sum.elim_inl, Sum.elim_inr]
  unfold WFMs SameV SameL
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun q o hq ho => h1 q o ⟨hq, ho⟩, fun b b' a a' hb hb' ha ha' hs =>
      h2 b b' a a' ⟨hb, hb', ha, ha', hs⟩, fun q b hq hb => h3 q b ⟨hq, hb⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun q o h => h1 q o h.1 h.2, fun b b' a a' h => h2 b b' a a' h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2, fun q b h => h3 q b h.1 h.2⟩

/-! ### Domains -/

section Dom

variable (ρ : xBlock.Assignment A)

/-- Singletons. -/
def DomSP : Prop := ∃ u, ∀ x y, Rr ρ x y ↔ (x = u ∧ y = u)

/-- Product elements. -/
def DomVP : Prop :=
  (∀ b, Factor b → ∃ o, Rr ρ b o) ∧ (∀ b o o', Rr ρ b o → Rr ρ b o' → o = o') ∧
    (∀ b o, Rr ρ b o → Factor b)

/-- Product facts. -/
def DomCP : Prop :=
  (∀ b, Factor b → ∃ a, Rr ρ b a) ∧ (∀ b a a', Rr ρ b a → Rr ρ b a' → a = a') ∧
    (∀ b a, Rr ρ b a → Factor b ∧ Inb a b) ∧
    (∀ b b' a a', Rr ρ b a → Rr ρ b' a' → SameV a a' ∧ SameL cgArg a a')

theorem realize_domS :
    @Sentence.Realize _ A (xBlock.structure₁ (L := Spec.L.sum FirstOrder.Language.order) ρ)
      domS ↔ DomSP ρ := by
  letI := xBlock.structure ρ
  simp only [domS, rF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_iff, Formula.realize_inf, realize_kR, realize_geq, forall_fin_one'',
    exists_fin_one'', Sum.elim_inl, Sum.elim_inr, relMap_xSym]
  rfl

theorem realize_domV :
    @Sentence.Realize _ A (xBlock.structure₁ (L := Spec.L.sum FirstOrder.Language.order) ρ)
      domV ↔ DomVP ρ := by
  letI := xBlock.structure ρ
  simp only [domV, rF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, realize_kR, realize_geq, realize_factorF,
    forall_fin_one'', exists_fin_one'', Sum.elim_inl, Sum.elim_inr, relMap_xSym]
  unfold DomVP Factor
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun b o o' ho ho' => h2 b o o' ⟨ho, ho'⟩, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun b o o' h => h2 b o o' h.1 h.2, h3⟩

theorem realize_domC :
    @Sentence.Realize _ A (xBlock.structure₁ (L := Spec.L.sum FirstOrder.Language.order) ρ)
      domC ↔ DomCP ρ := by
  letI := xBlock.structure ρ
  simp only [domC, rF, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, realize_kR, realize_geq, realize_factorF,
    realize_g2, realize_sameValF, realize_sameLenF,
    forall_fin_one'', exists_fin_one'', Sum.elim_inl, Sum.elim_inr, relMap_xSym]
  unfold DomCP Factor SameV SameL
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun b a a' ha ha' => h2 b a a' ⟨ha, ha'⟩, h3,
      fun b b' a a' ha ha' => h4 b b' a a' ⟨ha, ha'⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun b a a' h => h2 b a a' h.1 h.2, h3, fun b b' a a' h => h4 b b' a a' h.1 h.2⟩

end Dom

/-! ### Relations -/

section Rel

/-- The structure of `n` copies of the block. -/
abbrev repStr {n : ℕ} (ρs : Fin n → xBlock.Assignment A) :
    (BL (xBlock.replicate n).lang).Structure A :=
  (xBlock.replicate n).structure₁ (L := Spec.L.sum FirstOrder.Language.order)
    (xBlock.replicateAssign ρs)

/-- `argOf`, read. -/
def ArgOfP (ρf ρc ρs : xBlock.Assignment A) : Prop :=
  ∃ p, Rr ρs p p ∧ Pt p ∧ ∀ b o a, Factor b → Rr ρf b o → Rr ρc b a →
    RelMap cgArg ![o, a] ∧ Idx o p

/-- `tupOf`, read. -/
def TupOfP (ρf ρs : xBlock.Assignment A) : Prop :=
  ∃ p, Rr ρs p p ∧ Pt p ∧ ∀ b o, Factor b → Rr ρf b o → RelMap cgTup ![o, b] ∧ Idx o p

/-- `eqv`, read. -/
def EqvP (ρf ρf' : xBlock.Assignment A) : Prop :=
  ∀ b o o', Factor b → Rr ρf b o → Rr ρf' b o' → SameV o o'

/-- `nb`, read. -/
def NbP (ρs : xBlock.Assignment A) : Prop := ∃ u, Rr ρs u u ∧ Nex u

/-- `fact`, read. -/
def FactP (ρc ρb ρa : xBlock.Assignment A) : Prop :=
  ∃ b a, Rr ρb b b ∧ Rr ρa a a ∧ Inb a b ∧ ∀ b' a', Rr ρc b' a' → SameV a' a ∧ SameL cgArg a' a

/-- `argAt`, read. -/
def ArgAtP (ρo ρa ρp : xBlock.Assignment A) : Prop :=
  ∃ o a p, Rr ρo o o ∧ Rr ρa a a ∧ Rr ρp p p ∧ RelMap cgArg ![o, a] ∧ Idx o p ∧ Pt p

/-- `tupAt`, read. -/
def TupAtP (ρo ρb ρp : xBlock.Assignment A) : Prop :=
  ∃ o b p, Rr ρo o o ∧ Rr ρb b b ∧ Rr ρp p p ∧ RelMap cgTup ![o, b] ∧ Idx o p ∧ Pt p

/-- `samev`, read. -/
def SamevP (ρo ρo' : xBlock.Assignment A) : Prop := ∃ o o', Rr ρo o o ∧ Rr ρo' o' o' ∧ SameV o o'

variable {n : ℕ} (ρs : Fin n → xBlock.Assignment A)

theorem realize_rkF (k : Fin n) {γ : Type} (x y : γ) (v : γ → A) :
    @Formula.Realize _ A (repStr ρs) _ (rkF k x y) v ↔ Rr (ρs k) (v x) (v y) := by
  letI := (xBlock.replicate n).structure (xBlock.replicateAssign ρs)
  rw [rkF, realize_kR]
  exact relMap_rep k ρs (v x) (v y)

theorem realize_badS (ρs : Fin 1 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) badS ↔ (¬WF A ∨ ¬WFMs A) := by
  letI := (xBlock.replicate 1).structure (xBlock.replicateAssign ρs)
  have h1 := realize_wfmS (A := A) (K := (xBlock.replicate 1).lang)
  have h2 := realize_liftS (A := A) (K := (xBlock.replicate 1).lang) wfSentence
  simp only [Sentence.Realize] at h1 h2
  simp only [badS, Sentence.Realize, Formula.realize_sup, Formula.realize_not, h1, h2]
  rw [← wellFormed_iff]
  rfl

theorem realize_argOfS (ρs : Fin 3 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) argOfS ↔ ArgOfP (ρs 0) (ρs 1) (ρs 2) := by
  letI := (xBlock.replicate 3).structure (xBlock.replicateAssign ρs)
  simp only [argOfS, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, realize_rkF, realize_g1, realize_g2,
    realize_factorF, forall_fin_one'', exists_fin_one'', Sum.elim_inl, Sum.elim_inr]
  unfold ArgOfP Factor
  constructor
  · rintro ⟨p, hp, hpt, h⟩
    exact ⟨p, hp, hpt, fun b o a hb ho ha => h b o a ⟨hb, ho, ha⟩⟩
  · rintro ⟨p, hp, hpt, h⟩
    exact ⟨p, hp, hpt, fun b o a h' => h b o a h'.1 h'.2.1 h'.2.2⟩

theorem realize_tupOfS (ρs : Fin 2 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) tupOfS ↔ TupOfP (ρs 0) (ρs 1) := by
  letI := (xBlock.replicate 2).structure (xBlock.replicateAssign ρs)
  simp only [tupOfS, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, realize_rkF, realize_g1, realize_g2,
    realize_factorF, forall_fin_one'', exists_fin_one'', Sum.elim_inl, Sum.elim_inr]
  unfold TupOfP Factor
  constructor
  · rintro ⟨p, hp, hpt, h⟩
    exact ⟨p, hp, hpt, fun b o hb ho => h b o ⟨hb, ho⟩⟩
  · rintro ⟨p, hp, hpt, h⟩
    exact ⟨p, hp, hpt, fun b o h' => h b o h'.1 h'.2⟩

theorem realize_eqvS (ρs : Fin 2 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) eqvS ↔ EqvP (ρs 0) (ρs 1) := by
  letI := (xBlock.replicate 2).structure (xBlock.replicateAssign ρs)
  simp only [eqvS, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_imp, Formula.realize_inf, realize_rkF, realize_sameValF,
    realize_factorF, forall_fin_one'', Sum.elim_inl, Sum.elim_inr]
  unfold EqvP Factor SameV
  constructor
  · intro h b o o' hb ho ho'; exact h b o o' ⟨hb, ho, ho'⟩
  · intro h b o o' h'; exact h b o o' h'.1 h'.2.1 h'.2.2

theorem realize_nbS (ρs : Fin 1 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) nbS ↔ NbP (ρs 0) := by
  letI := (xBlock.replicate 1).structure (xBlock.replicateAssign ρs)
  simp only [nbS, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf, realize_rkF,
    realize_g1, exists_fin_one'', Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_factS (ρs : Fin 3 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) factS ↔ FactP (ρs 0) (ρs 1) (ρs 2) := by
  letI := (xBlock.replicate 3).structure (xBlock.replicateAssign ρs)
  simp only [factS, Sentence.Realize, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_imp, Formula.realize_inf, realize_rkF, realize_g2, realize_sameValF,
    realize_sameLenF, forall_fin_one'', exists_fin_one'', Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_argAtS (ρs : Fin 3 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) argAtS ↔ ArgAtP (ρs 0) (ρs 1) (ρs 2) := by
  letI := (xBlock.replicate 3).structure (xBlock.replicateAssign ρs)
  simp only [argAtS, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf, realize_rkF,
    realize_g1, realize_g2, exists_fin_one'', Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_tupAtS (ρs : Fin 3 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) tupAtS ↔ TupAtP (ρs 0) (ρs 1) (ρs 2) := by
  letI := (xBlock.replicate 3).structure (xBlock.replicateAssign ρs)
  simp only [tupAtS, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf, realize_rkF,
    realize_g1, realize_g2, exists_fin_one'', Sum.elim_inl, Sum.elim_inr]
  rfl

theorem realize_samevS (ρs : Fin 2 → xBlock.Assignment A) :
    @Sentence.Realize _ A (repStr ρs) samevS ↔ SamevP (ρs 0) (ρs 1) := by
  letI := (xBlock.replicate 2).structure (xBlock.replicateAssign ρs)
  simp only [samevS, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf, realize_rkF,
    realize_sameValF, exists_fin_one'', Sum.elim_inl, Sum.elim_inr]
  rfl

end Rel

end Proof
