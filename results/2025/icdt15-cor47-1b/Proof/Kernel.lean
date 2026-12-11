import Proof.Preds2

/-!
# The kernel formulas

The parts of the first-order kernel of the `Σ₁` definition of the complement, with their
meaning on the positions of a word (assuming correct alignment relations).
-/

set_option linter.style.haveILetI false

noncomputable section

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec Classical

variable {b : ℕ}

/-- The entries of the tuple ended at `c`. -/
abbrev blkT (w : List Letter) : ℕ → List ℕ := blk (IsSep w) (IsClose w)

/-- The index of an entry in its tuple. -/
abbrev bT (w : List Letter) : ℕ → ℕ := bidx (IsSep w) (IsClose w)

/-- The facts of the database read before `c`. -/
abbrev blkF (w : List Letter) : ℕ → List ℕ := blk (FactClose w) (FactsReset w)

/-- The symbol of the fact ended at `f`. -/
abbrev symv (w : List Letter) (f : ℕ) : ℕ := ofBits (symCF w f)

/-- The length of the tuple ended at `f`. -/
abbrev len (w : List Letter) (f : ℕ) : ℕ := (tupCF w f).length

section Builders

variable {α : Type}

/-- The examples ended at `c` and `c'` are different (as elements of `E⁺` or `E⁻`). -/
def diffF (c c' : α) : (Lk b).Formula α :=
  (posCloseF c ⊓ negCloseF c') ⊔ (negCloseF c ⊓ posCloseF c') ⊔ ∼(sameExF c c')

/-- There are more than `b` examples. -/
def cardBadF (b : ℕ) : (Lk b).Formula Empty :=
  Formula.iExs (Fin (b + 1))
    (Formula.iInf (fun i : Fin (b + 1) => posCloseF (Sum.inr i) ⊔ negCloseF (Sum.inr i)) ⊓
      Formula.iInf (fun ij : Fin (b + 1) × Fin (b + 1) =>
        if ij.1 = ij.2 then ⊤ else diffF (Sum.inr ij.1) (Sum.inr ij.2)))

/-- `f` is a fact of the body or of an example. -/
def relF (f : α) : (Lk b).Formula α :=
  inBodyF f ⊔ exF ((posCloseF (Sum.inr ()) ⊔ negCloseF (Sum.inr ())) ⊓
    inDBF (Sum.inl f) (Sum.inr ()))

/-- The schema is functional. -/
def functionalF (b : ℕ) : (Lk b).Formula Empty :=
  Formula.iAlls (Fin 2) ((relF (Sum.inr 0) ⊓ relF (Sum.inr 1) ⊓ eqsF (Sum.inr 0) (Sum.inr 1)).imp
    (sameLenF (Sum.inr 0) (Sum.inr 1)))

/-- The query is safe. -/
def safetyF (b : ℕ) : (Lk b).Formula Empty :=
  Formula.iAlls (Fin 2) ((headCloseF (Sum.inr 0) ⊓ inTupF (Sum.inr 1) (Sum.inr 0)).imp
    (Formula.iExs (Fin 2) (inBodyF (Sum.inr 0) ⊓ inTupF (Sum.inr 1) (Sum.inr 0) ⊓
      eqvF (Sum.inl (Sum.inr 1)) (Sum.inr 1))))

/-- Every example has the arity of the query. -/
def arityF (b : ℕ) : (Lk b).Formula Empty :=
  allF ((posCloseF (Sum.inr ()) ⊔ negCloseF (Sum.inr ())).imp
    (exF (headCloseF (Sum.inr ()) ⊓ sameLenF (Sum.inl (Sum.inr ())) (Sum.inr ())) ⊔
      (∼(exF (headCloseF (Sum.inr ()))) ⊓
        ∼(exF (inTupF (Sum.inr ()) (Sum.inl (Sum.inr ())))))))

/-- Well-formedness of the input. -/
def wfF (b : ℕ) : (Lk b).Formula Empty := functionalF b ⊓ safetyF b ⊓ arityF b

/-- `c` lists positive examples, and every positive example is one of them. -/
def repsF {m : ℕ} (c : Fin m → α) : (Lk b).Formula α :=
  Formula.iInf (fun j => posCloseF (c j)) ⊓
    allF ((posCloseF (Sum.inr ())).imp
      (Formula.iSup fun j => sameExF (Sum.inr ()) (Sum.inl (c j))))

end Builders

section Sat

variable {w : List Letter} {ρ : (blockB b).Assignment (Fin w.length)} {α : Type}

theorem sat_alT (hal : AlCorrect ρ) (x y : α) (v : α → Fin w.length) :
    Sat b w ρ (alF 2 x y) v ↔ IsSep w (v x) ∧ IsSep w (v y) ∧ bT w (v x) = bT w (v y) := by
  rw [sat_alF]; exact hal.2.2 _ _

theorem posClose_not_neg {c : ℕ} (h : PosClose w c) : ¬ NegClose w c := by
  rintro ⟨-, h'⟩; rw [h.2] at h'; cases h'

/-- The tag of an example close. -/
def tagOf (w : List Letter) (c : ℕ) : Problem.DataExample ⊕ Problem.DataExample :=
  if PosClose w c then Sum.inl (exm w c) else Sum.inr (exm w c)

theorem sat_diffF (hal : AlCorrect ρ) (c c' : α) (v : α → Fin w.length)
    (hc : PosClose w (v c) ∨ NegClose w (v c)) (hc' : PosClose w (v c') ∨ NegClose w (v c')) :
    Sat b w ρ (diffF c c') v ↔ tagOf w (v c) ≠ tagOf w (v c') := by
  simp only [diffF, sat_sup, sat_inf, sat_posCloseF, sat_negCloseF, sat_not, sat_sameExF hal,
    tagOf]
  rcases hc with h1 | h1 <;> rcases hc' with h2 | h2
  · simp [h1, h2, posClose_not_neg h1, posClose_not_neg h2]
  · have : ¬ PosClose w (v c') := fun h => posClose_not_neg h h2
    simp [h1, h2, posClose_not_neg h1, this]
  · have : ¬ PosClose w (v c) := fun h => posClose_not_neg h h1
    simp [h1, h2, posClose_not_neg h2, this]
  · have : ¬ PosClose w (v c) := fun h => posClose_not_neg h h1
    have : ¬ PosClose w (v c') := fun h => posClose_not_neg h h2
    simp [h1, h2, *]

/-- The input read from `w`. -/
abbrev inp (w : List Letter) : Problem.Instance := parse w

theorem sat_cardBadF (hal : AlCorrect ρ) (v : Empty → Fin w.length) :
    Sat b w ρ (cardBadF b) v ↔ b + 1 ≤ (inp w).pos.card + (inp w).neg.card := by
  simp only [cardBadF, sat_iExs, sat_inf, sat_iInf, sat_sup, sat_posCloseF, sat_negCloseF,
    Sum.elim_inr]
  have hpos : (inp w).pos = (posCF w w.length).toFinset := by rw [inp, parse_eq]
  have hneg : (inp w).neg = (negCF w w.length).toFinset := by rw [inp, parse_eq]
  let S : Finset (Problem.DataExample ⊕ Problem.DataExample) :=
    (inp w).pos.map Function.Embedding.inl ∪ (inp w).neg.map Function.Embedding.inr
  have hS : S.card = (inp w).pos.card + (inp w).neg.card := by
    rw [Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, hy⟩ := hb
      cases hy
  have hmemS : ∀ c : Fin w.length, (PosClose w c ∨ NegClose w c) → tagOf w c ∈ S := by
    intro c hc
    simp only [S, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, tagOf]
    rcases hc with h | h
    · left
      refine ⟨exm w c, ?_, by simp [h]⟩
      rw [hpos, mem_pos_iff]; exact ⟨c, c.2, h, rfl⟩
    · right
      have : ¬ PosClose w c := fun hp => posClose_not_neg hp h
      refine ⟨exm w c, ?_, by simp [this]⟩
      rw [hneg, mem_neg_iff]; exact ⟨c, c.2, h, rfl⟩
  rw [← hS]
  constructor
  · rintro ⟨c, hc, hd⟩
    have hinj : Function.Injective (fun i => tagOf w (c i)) := by
      intro i j hij
      by_contra hne
      have := hd (i, j)
      simp only [hne, ite_false] at this
      exact ((sat_diffF hal (Sum.inr i) (Sum.inr j) (Sum.elim v c) (hc i) (hc j)).mp this) hij
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (fun i => tagOf w (c i))
      (fun i _ => hmemS (c i) (hc i)) (fun i _ j _ h => hinj h)
    simpa using this
  · intro hcard
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
    let e := T.equivFin
    have hpre : ∀ x ∈ S, ∃ c : Fin w.length, (PosClose w c ∨ NegClose w c) ∧ tagOf w c = x := by
      intro x hx
      simp only [S, Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rw [hpos, mem_pos_iff] at hy
        obtain ⟨c, hc, h1, rfl⟩ := hy
        exact ⟨⟨c, hc⟩, Or.inl h1, by simp [tagOf, h1]⟩
      · rw [hneg, mem_neg_iff] at hy
        obtain ⟨c, hc, h1, rfl⟩ := hy
        have : ¬ PosClose w c := fun hp => posClose_not_neg hp h1
        exact ⟨⟨c, hc⟩, Or.inr h1, by simp [tagOf, this]⟩
    choose g hg1 hg2 using hpre
    let pick : Fin (b + 1) → Fin w.length := fun i =>
      let x := e.symm (Fin.cast hTc.symm i)
      g x.1 (hT x.2)
    refine ⟨pick, fun i => hg1 _ _, fun ij => ?_⟩
    split_ifs with h
    · simp
    · rw [sat_diffF hal (Sum.inr ij.1) (Sum.inr ij.2) (Sum.elim v pick) (hg1 _ _) (hg1 _ _)]
      simp only [Sum.elim_inr, pick, hg2]
      intro heq
      apply h
      have := e.symm.injective (Subtype.ext heq)
      simpa using this

/-- `f` is a fact of the body or of an example. -/
def RelN (w : List Letter) (f : ℕ) : Prop :=
  InBody w f ∨ ∃ c < w.length, (PosClose w c ∨ NegClose w c) ∧ f ∈ blkF w c

theorem sat_relF (f : α) (v : α → Fin w.length) : Sat b w ρ (relF f) v ↔ RelN w (v f) := by
  simp only [relF, sat_sup, sat_inBodyF, sat_exF, sat_inf, sat_posCloseF, sat_negCloseF,
    sat_inDBF, Sum.elim_inl, Sum.elim_inr, RelN]
  constructor
  · rintro (h | ⟨c, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, c.2, h1, h2⟩
  · rintro (h | ⟨c, hc, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨c, hc⟩, h1, h2⟩

theorem inp_query : (inp w).query = ⟨headCF w w.length, bodyCF w w.length⟩ := by
  rw [inp, parse_eq]

theorem inp_pos : (inp w).pos = (posCF w w.length).toFinset := by rw [inp, parse_eq]

theorem inp_neg : (inp w).neg = (negCF w w.length).toFinset := by rw [inp, parse_eq]

theorem mem_schema_iff (p : ℕ × ℕ) :
    p ∈ (inp w).schema ↔ ∃ f < w.length, RelN w f ∧ p = (symv w f, len w f) := by
  simp only [Problem.Instance.schema, Set.mem_setOf_eq, inp_query, inp_pos, inp_neg,
    Finset.mem_union, mem_body_iff, mem_pos_iff, mem_neg_iff]
  constructor
  · rintro (⟨α, ⟨f, hf, rfl⟩, rfl⟩ | ⟨e, he, g, hg, rfl⟩)
    · have hf' := hf
      obtain ⟨r, hr, -, -, hfr⟩ := hf'
      exact ⟨f, by have := (mem_blk.mp hfr).1; omega, Or.inl hf, rfl⟩
    · have : ∃ c < w.length, (PosClose w c ∨ NegClose w c) ∧ exm w c = e := by
        rcases he with ⟨c, hc, h1, h2⟩ | ⟨c, hc, h1, h2⟩
        · exact ⟨c, hc, Or.inl h1, h2⟩
        · exact ⟨c, hc, Or.inr h1, h2⟩
      obtain ⟨c, hc, h1, rfl⟩ := this
      obtain ⟨f, hf, rfl⟩ := (mem_db_iff w c g).mp hg
      exact ⟨f, by have := (mem_blk.mp hf).1; omega, Or.inr ⟨c, hc, h1, hf⟩, rfl⟩
  · rintro ⟨f, -, hf, rfl⟩
    rcases hf with hf | ⟨c, hc, h1, hfc⟩
    · exact Or.inl ⟨factAt w f, ⟨f, hf, rfl⟩, rfl⟩
    · right
      refine ⟨exm w c, ?_, factAt w f, (mem_db_iff w c _).mpr ⟨f, hfc, rfl⟩, rfl⟩
      rcases h1 with h1 | h1
      · exact Or.inl ⟨c, hc, h1, rfl⟩
      · exact Or.inr ⟨c, hc, h1, rfl⟩

theorem sat_functionalF (hal : AlCorrect ρ) (v : Empty → Fin w.length) :
    Sat b w ρ (functionalF b) v ↔ (inp w).schema.Functional := by
  simp only [functionalF, sat_iAlls, sat_imp, sat_inf, sat_relF, sat_eqsF hal, sat_sameLenF hal,
    Sum.elim_inr]
  unfold Problem.Schema.Functional
  constructor
  · intro h p hp p' hp' he
    obtain ⟨f, hf, hr, rfl⟩ := (mem_schema_iff p).mp hp
    obtain ⟨f', hf', hr', rfl⟩ := (mem_schema_iff p').mp hp'
    exact h ![⟨f, hf⟩, ⟨f', hf'⟩] ⟨⟨hr, hr'⟩, he⟩
  · rintro h i ⟨⟨hr, hr'⟩, he⟩
    exact h _ ((mem_schema_iff _).mpr ⟨i 0, (i 0).2, hr, rfl⟩) _
      ((mem_schema_iff _).mpr ⟨i 1, (i 1).2, hr', rfl⟩) he

theorem mem_tupCF_iff (c x : ℕ) : x ∈ tupCF w c ↔ ∃ p ∈ blkT w c, val w p = x := by
  rw [tupCF_eq, List.mem_map]

theorem sat_safetyF (hal : AlCorrect ρ) (v : Empty → Fin w.length) :
    Sat b w ρ (safetyF b) v ↔
      ∀ x ∈ (inp w).query.head, ∃ α ∈ (inp w).query.body, x ∈ α.2 := by
  simp only [safetyF, sat_iAlls, sat_imp, sat_inf, sat_headCloseF, sat_inTupF, sat_iExs,
    sat_inBodyF, sat_eqvF hal, Sum.elim_inr, Sum.elim_inl, inp_query, mem_body_iff]
  have key : ∀ x, (∃ α, (∃ f, InBody w f ∧ factAt w f = α) ∧ x ∈ α.2) ↔
      ∃ f p', InBody w f ∧ p' ∈ blkT w f ∧ val w p' = x := by
    intro x
    constructor
    · rintro ⟨α, ⟨f, hf, rfl⟩, hx⟩
      obtain ⟨p', hp', rfl⟩ := (mem_tupCF_iff f x).mp hx
      exact ⟨f, p', hf, hp', rfl⟩
    · rintro ⟨f, p', hf, hp', rfl⟩
      exact ⟨factAt w f, ⟨f, hf, rfl⟩, (mem_tupCF_iff f _).mpr ⟨p', hp', rfl⟩⟩
  simp only [key]
  rcases headCF_cases w with ⟨h, hh, hcl, he⟩ | ⟨hno, he⟩
  · rw [he]
    constructor
    · intro H x hx
      obtain ⟨p, hp, rfl⟩ := (mem_tupCF_iff h x).mp hx
      obtain ⟨j, hj, hj'⟩ := H ![⟨h, hh⟩, ⟨p, by have := (mem_blk.mp hp).1; omega⟩] ⟨hcl, hp⟩
      exact ⟨j 0, j 1, hj.1, hj.2, hj'.symm⟩
    · rintro H i ⟨hi0, hi1⟩
      have h0 : (i 0 : ℕ) = h := headClose_unique w hi0 hcl
      have hp : (i 1 : ℕ) ∈ blkT w h := h0 ▸ hi1
      obtain ⟨f, p', hf, hp', e⟩ := H _ ((mem_tupCF_iff h _).mpr ⟨_, hp, rfl⟩)
      refine ⟨![⟨f, ?_⟩, ⟨p', ?_⟩], ⟨hf, hp'⟩, e.symm⟩
      · obtain ⟨r, hr, -, -, hfr⟩ := hf; have := (mem_blk.mp hfr).1; omega
      · have := (mem_blk.mp hp').1
        obtain ⟨r, hr, -, -, hfr⟩ := hf; have := (mem_blk.mp hfr).1; omega
  · rw [he]
    simp only [List.not_mem_nil, false_implies, implies_true, iff_true]
    rintro i ⟨hi0, -⟩
    exact absurd hi0 (hno _ (i 0).2)

theorem sat_arityF (hal : AlCorrect ρ) (v : Empty → Fin w.length) :
    Sat b w ρ (arityF b) v ↔ ∀ e ∈ (inp w).pos ∪ (inp w).neg, e.2.length = (inp w).arity := by
  simp only [arityF, sat_allF, sat_imp, sat_sup, sat_inf, sat_posCloseF, sat_negCloseF, sat_exF,
    sat_headCloseF, sat_sameLenF hal, sat_not, sat_inTupF, Sum.elim_inl, Sum.elim_inr,
    Problem.Instance.arity, inp_query, inp_pos, inp_neg, Finset.mem_union, mem_pos_iff,
    mem_neg_iff]
  have hlen : ∀ c, (blkT w c = []) ↔ (tupCF w c).length = 0 := by
    intro c; rw [tupCF_eq]; simp
  rcases headCF_cases w with ⟨h, hh, hcl, he⟩ | ⟨hno, he⟩
  · rw [he]
    constructor
    · rintro H e (⟨c, hc, h1, rfl⟩ | ⟨c, hc, h1, rfl⟩)
      · rcases H ⟨c, hc⟩ (Or.inl h1) with ⟨h', h2, h3⟩ | ⟨h2, -⟩
        · rw [exm, ← headClose_unique w h2 hcl]; exact h3
        · exact absurd ⟨⟨h, hh⟩, hcl⟩ h2
      · rcases H ⟨c, hc⟩ (Or.inr h1) with ⟨h', h2, h3⟩ | ⟨h2, -⟩
        · rw [exm, ← headClose_unique w h2 hcl]; exact h3
        · exact absurd ⟨⟨h, hh⟩, hcl⟩ h2
    · intro H c hc
      left
      refine ⟨⟨h, hh⟩, hcl, ?_⟩
      rcases hc with hc | hc
      · exact H _ (Or.inl ⟨c, c.2, hc, rfl⟩)
      · exact H _ (Or.inr ⟨c, c.2, hc, rfl⟩)
  · rw [he]
    simp only [List.length_nil]
    constructor
    · rintro H e (⟨c, hc, h1, rfl⟩ | ⟨c, hc, h1, rfl⟩)
      · rcases H ⟨c, hc⟩ (Or.inl h1) with ⟨h', h2, -⟩ | ⟨-, h3⟩
        · exact absurd h2 (hno _ h'.2)
        · rw [exm, ← hlen, List.eq_nil_iff_forall_not_mem]
          intro p hp
          exact h3 ⟨⟨p, by have := (mem_blk.mp hp).1; omega⟩, hp⟩
      · rcases H ⟨c, hc⟩ (Or.inr h1) with ⟨h', h2, -⟩ | ⟨-, h3⟩
        · exact absurd h2 (hno _ h'.2)
        · rw [exm, ← hlen, List.eq_nil_iff_forall_not_mem]
          intro p hp
          exact h3 ⟨⟨p, by have := (mem_blk.mp hp).1; omega⟩, hp⟩
    · intro H c hc
      right
      refine ⟨fun ⟨h', h2⟩ => hno _ h'.2 h2, fun ⟨p, hp⟩ => ?_⟩
      have : (tupCF w c).length = 0 := by
        rcases hc with hc | hc
        · exact H _ (Or.inl ⟨c, c.2, hc, rfl⟩)
        · exact H _ (Or.inr ⟨c, c.2, hc, rfl⟩)
      rw [← hlen] at this
      have hp' : (p : ℕ) ∈ blkT w c := hp
      rw [this] at hp'
      simp at hp'

theorem sat_wfF (hal : AlCorrect ρ) (v : Empty → Fin w.length) :
    Sat b w ρ (wfF b) v ↔ (inp w).WellFormed := by
  simp only [wfF, sat_inf, sat_functionalF hal, sat_safetyF hal, sat_arityF hal,
    Problem.Instance.WellFormed, Problem.CQ.IsCQ]
  have h2 : ∀ α ∈ (inp w).query.body, (α.1, α.2.length) ∈ (inp w).schema :=
    fun α hα => Or.inl ⟨α, hα, rfl⟩
  simp only [Problem.Instance.arity]
  tauto

end Sat

end Proof

end
