import Spec
import Proof.Char

/-!
# Reading a well-formed structure

Every finite structure satisfying `Spec.WF` represents an instance (`Proof.xOf`), and its
answer is a condition stated on the structure itself (`Proof.problem_iff`), through the
characterization of `Proof.Char`: the factors of the product are the query block and the
positive blocks, read as set-examples (`Proof.exS`).
-/

set_option linter.unusedSectionVars false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Basic

variable {M : Type} [L.Structure M]

private theorem forall_fin_one' {A : Type} (P : (Fin 1 → A) → Prop) :
    (∀ f, P f) ↔ ∀ a, P fun _ => a := by
  refine ⟨fun h a => h _, fun h f => ?_⟩
  have hf : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [hf]
  exact h _

private theorem exists_fin_one' {A : Type} (P : (Fin 1 → A) → Prop) :
    (∃ f, P f) ↔ ∃ a, P fun _ => a := by
  refine ⟨fun ⟨f, hf⟩ => ⟨f 0, ?_⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩
  have e : f = fun _ => f 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [← e]
  exact hf

theorem realize_listWF (r : L.Relations 2) :
    M ⊨ listWFSentence r ↔ ListWF M r := by
  simp only [listWFSentence, Sentence.Realize, Formula.realize_inf, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, forall_fin_one', exists_fin_one']
  rfl

theorem wellFormed_iff : wellFormed M ↔ WF M := by
  have h1 := realize_listWF (M := M) cgArg
  have h2 := realize_listWF (M := M) cgTup
  simp only [Sentence.Realize] at h1 h2
  simp only [wellFormed, DecisionProblem.ofSentence_holds, wfSentence, Sentence.Realize,
    Formula.realize_inf, h1, h2, Formula.realize_iExs,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_rel₁, Formula.realize_rel₂,
    Formula.realize_equal, Formula.realize_not, Formula.realize_sup, Term.realize_var,
    Sum.elim_inr, Sum.elim_inl, forall_fin_one', exists_fin_one']
  rfl

/-! ### Ranks -/

theorem rank_eq_ncard (p : M) : rank p = {q : M | Pt q ∧ Lt q p}.ncard := by
  rw [rank, ← Nat.card_coe_set_eq]; rfl

variable [Fintype M]

open Classical

theorem rank_lt (hw : WF M) {p q : M} (hp : Pt p) (hq : Pt q) (hlt : Lt p q) :
    rank p < rank q := by
  rw [rank_eq_ncard, rank_eq_ncard]
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun r ⟨hr, hrp⟩ => ⟨hr, hw.2.2.1 r p q hr hp hq hrp hlt⟩, fun h => ?_⟩
  exact hw.2.1 p hp (h ⟨hp, hlt⟩).2

theorem rank_inj (hw : WF M) {p q : M} (hp : Pt p) (hq : Pt q) (h : rank p = rank q) :
    p = q := by
  rcases hw.2.2.2.1 p q hp hq with h1 | h1 | h1
  · exact absurd h (rank_lt hw hp hq h1).ne
  · exact h1
  · exact absurd h (rank_lt hw hq hp h1).ne'

theorem lt_of_rank_lt (hw : WF M) {p q : M} (hp : Pt p) (hq : Pt q) (h : rank p < rank q) :
    Lt p q := by
  rcases hw.2.2.2.1 p q hp hq with h1 | h1 | h1
  · exact h1
  · subst h1; exact absurd h (lt_irrefl _)
  · exact absurd (rank_lt hw hq hp h1) (by omega)

/-- Below a point, every smaller rank is the rank of a point. -/
theorem exists_rank (hw : WF M) {p : M} (hp : Pt p) {i : ℕ} (hi : i < rank p) :
    ∃ p', Pt p' ∧ Lt p' p ∧ rank p' = i := by
  let S : Set M := {q | Pt q ∧ Lt q p}
  have hS : S.Finite := Set.toFinite _
  have hinj : Set.InjOn rank S := fun a ha b hb h => rank_inj hw ha.1 hb.1 h
  have himg : rank '' S ⊆ Set.Iio (rank p) := by
    rintro _ ⟨a, ha, rfl⟩; exact rank_lt hw ha.1 hp ha.2
  have hcard : (rank '' S).ncard = (Set.Iio (rank p)).ncard := by
    rw [hinj.ncard_image, Set.ncard_Iio, Nat.card_Iio, rank_eq_ncard]
  have heq : rank '' S = Set.Iio (rank p) :=
    Set.eq_of_subset_of_ncard_le himg hcard.ge (Set.finite_Iio _)
  have : i ∈ rank '' S := by rw [heq]; exact hi
  obtain ⟨a, ha, rfl⟩ := this
  exact ⟨a, ha.1, ha.2, rfl⟩

/-! ### Values -/

/-- The number carried by an element. -/
noncomputable def valOf (o : M) : ℕ :=
  ∑ i ∈ (Finset.univ.filter fun p => Pt p ∧ Bit o p).image rank, 2 ^ i

theorem testBit_sum (T : Finset ℕ) (j : ℕ) : (∑ i ∈ T, 2 ^ i).testBit j ↔ j ∈ T := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

theorem hasVal_valOf (o : M) : HasVal o (valOf o) := by
  intro i
  simp only [valOf]
  rw [testBit_sum]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨hp, hb⟩, rfl⟩; exact ⟨p, hp, rfl, hb⟩
  · rintro ⟨p, hp, rfl, hb⟩; exact ⟨p, ⟨hp, hb⟩, rfl⟩

theorem hasVal_unique {o : M} {n m : ℕ} (h1 : HasVal o n) (h2 : HasVal o m) : n = m :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ((h1 i).trans (h2 i).symm)

theorem hasVal_iff {o : M} {n : ℕ} : HasVal o n ↔ n = valOf o :=
  ⟨fun h => hasVal_unique h (hasVal_valOf o), fun h => h ▸ hasVal_valOf o⟩

/-! ### Lists -/

/-- The length of the `r`-list of `a`. -/
noncomputable def lenOf (r : L.Relations 2) (a : M) : ℕ :=
  (Finset.univ.filter fun o => RelMap r ![o, a]).sup fun o =>
    (Finset.univ.filter fun p => Pt p ∧ Idx o p).sup fun p => rank p + 1

/-- The entry at position `i` of the `r`-list of `a`, if any. -/
noncomputable def entryAt (r : L.Relations 2) (a : M) (i : ℕ) : M :=
  if h : ∃ o, RelMap r ![o, a] ∧ AtPos o i then h.choose else a

/-- The `r`-list of `a`. -/
noncomputable def listOf (r : L.Relations 2) (a : M) : List ℕ :=
  List.ofFn fun i : Fin (lenOf r a) => valOf (entryAt r a i)

theorem atPos_unique (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) {a o o' : M} {i : ℕ}
    (h1 : RelMap r ![o, a]) (h2 : RelMap r ![o', a]) (h3 : AtPos o i) (h4 : AtPos o' i) :
    o = o' := by
  obtain ⟨p, hp, hop, rfl⟩ := h3
  obtain ⟨p', hp', hop', hr'⟩ := h4
  have := rank_inj hw hp' hp hr'
  subst this
  exact hr.2.1 o o' a _ h1 h2 hp hop hop'

theorem lt_lenOf {r : L.Relations 2} {a o : M} {i : ℕ} (h1 : RelMap r ![o, a])
    (h2 : AtPos o i) : i < lenOf r a := by
  obtain ⟨p, hp, hop, rfl⟩ := h2
  simp only [lenOf]
  rw [Nat.lt_iff_add_one_le]
  refine le_trans ?_ (Finset.le_sup (f := fun o => (Finset.univ.filter fun p =>
    Pt p ∧ Idx o p).sup fun p => rank p + 1) (by simpa using h1))
  exact Finset.le_sup (f := fun p => rank p + 1) (by simpa using ⟨hp, hop⟩)

theorem exists_atPos (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) {a : M} {i : ℕ}
    (hi : i < lenOf r a) : ∃ o, RelMap r ![o, a] ∧ AtPos o i := by
  simp only [lenOf] at hi
  obtain ⟨o, ho, hlt⟩ := Finset.lt_sup_iff.mp hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
  obtain ⟨p, hp, hlt'⟩ := Finset.lt_sup_iff.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
  · obtain ⟨p', hp', hlt2, hrk⟩ := exists_rank hw hp.1 h
    obtain ⟨o', ho', hidx⟩ := hr.2.2 o a p p' ho hp.1 hp.2 hp' hlt2
    exact ⟨o', ho', p', hp', hidx, hrk⟩
  · exact ⟨o, ho, p, hp.1, hp.2, h.symm⟩

theorem listIs_listOf (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) (a : M) :
    ListIs r a (listOf r a) := by
  intro i v
  simp only [listOf, List.getElem?_ofFn]
  constructor
  · intro h
    by_cases hi : i < lenOf r a
    · simp only [hi, dite_true, Option.some.injEq] at h
      have hex := exists_atPos hw hr hi
      have hspec : RelMap r ![entryAt r a i, a] ∧ AtPos (entryAt r a i) i := by
        simp only [entryAt, hex, dite_true]; exact hex.choose_spec
      exact ⟨_, hspec.1, hspec.2, h ▸ hasVal_valOf _⟩
    · simp [hi] at h
  · rintro ⟨o, ho, hpos, hv⟩
    have hi := lt_lenOf ho hpos
    simp only [hi, dite_true, Option.some.injEq]
    have hex : ∃ o, RelMap r ![o, a] ∧ AtPos o i := ⟨o, ho, hpos⟩
    have hspec : RelMap r ![entryAt r a i, a] ∧ AtPos (entryAt r a i) i := by
      simp only [entryAt, hex, dite_true]; exact hex.choose_spec
    have := atPos_unique hw hr hspec.1 ho hspec.2 hpos
    rw [this, hasVal_iff.mp hv]

theorem listIs_unique' {r : L.Relations 2} {a : M} {l l' : List ℕ} (h1 : ListIs r a l)
    (h2 : ListIs r a l') : l = l' := by
  apply List.ext_getElem?
  intro i
  rcases hl : l[i]? with _ | v
  · rcases hl' : l'[i]? with _ | w
    · rfl
    · obtain ⟨o, ho⟩ := (h2 i w).mp hl'
      have := (h1 i w).mpr ⟨o, ho⟩
      rw [hl] at this; cases this
  · obtain ⟨o, ho⟩ := (h1 i v).mp hl
    exact ((h2 i v).mpr ⟨o, ho⟩).symm

theorem listIs_iff (hw : WF M) {r : L.Relations 2} (hr : ListWF M r) {a : M} {l : List ℕ} :
    ListIs r a l ↔ l = listOf r a :=
  ⟨fun h => listIs_unique' h (listIs_listOf hw hr a), fun h => h ▸ listIs_listOf hw hr a⟩

/-! ### Atoms and blocks -/

/-- The atom carried by an element. -/
noncomputable def atomOf (a : M) : Atom := (valOf a, listOf cgArg a)

theorem atomIs_iff (hw : WF M) {a : M} {α : Atom} : AtomIs a α ↔ α = atomOf a := by
  rw [AtomIs, hasVal_iff, listIs_iff hw hw.2.2.2.2.1]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- The data example carried by a block. -/
noncomputable def exOf (b : M) : DataExample :=
  ⟨((Finset.univ.filter fun a => Inb a b).toList).map atomOf, listOf cgTup b⟩

theorem mem_exOf_facts {b : M} {α : Atom} : α ∈ (exOf b).facts ↔ ∃ a, Inb a b ∧ α = atomOf a := by
  simp only [exOf, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

theorem blockIs_exOf (hw : WF M) (b : M) : BlockIs b (exOf b) := by
  refine ⟨fun α => ?_, listIs_listOf hw hw.2.2.2.2.2 b⟩
  rw [mem_exOf_facts]
  simp only [atomIs_iff hw]

/-- The set-example carried by a block. -/
noncomputable def exS (b : M) : SEx := toSEx (exOf b)

theorem exS_facts {b : M} {α : Atom} : α ∈ (exS b).facts ↔ ∃ a, Inb a b ∧ α = atomOf a :=
  mem_exOf_facts

theorem exS_tuple (b : M) : (exS b).tuple = listOf cgTup b := rfl

theorem toSEx_of_blockIs (hw : WF M) {b : M} {e : DataExample} (h : BlockIs b e) :
    toSEx e = exS b := by
  have h' := blockIs_exOf hw b
  simp only [toSEx, exS]
  congr 1
  · ext α
    exact (h.1 α).trans (h'.1 α).symm
  · exact listIs_unique' h.2 h'.2

/-! ### The instance a structure represents -/

/-- The instance read off a well-formed structure. -/
noncomputable def xOf (M : Type) [L.Structure M] [Fintype M] : Instance :=
  let qe : DataExample := if h : ∃ b : M, Qry b then exOf h.choose else ⟨[], []⟩
  ⟨⟨qe.tuple, qe.facts⟩,
    ((Finset.univ.filter fun b : M => Pex b).toList).map exOf,
    ((Finset.univ.filter fun b : M => Nex b).toList).map exOf⟩

theorem qry_unique (hw : WF M) {b b' : M} (hb : Qry b) (hb' : Qry b') : b = b' := by
  obtain ⟨c, _, hc⟩ := hw.1
  rw [hc b hb, hc b' hb']

theorem represents_xOf (hw : WF M) : Represents M (xOf M) := by
  obtain ⟨qb, hqb, _⟩ := hw.1
  have hex : ∃ b : M, Qry b := ⟨qb, hqb⟩
  refine ⟨⟨qb, hqb, fun b' hb' => qry_unique hw hb' hqb, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [xOf, hex, dite_true]
    rw [qry_unique hw hex.choose_spec hqb]
    exact blockIs_exOf hw qb
  · intro e he
    simp only [xOf, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    obtain ⟨b, hb, rfl⟩ := he
    exact ⟨b, hb, blockIs_exOf hw b⟩
  · intro b hb
    exact ⟨exOf b, by simp only [xOf]; exact List.mem_map.mpr ⟨b, by simpa using hb, rfl⟩, blockIs_exOf hw b⟩
  · intro e he
    simp only [xOf, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at he
    obtain ⟨b, hb, rfl⟩ := he
    exact ⟨b, hb, blockIs_exOf hw b⟩
  · intro b hb
    exact ⟨exOf b, by simp only [xOf]; exact List.mem_map.mpr ⟨b, by simpa using hb, rfl⟩, blockIs_exOf hw b⟩

/-! ### The answer, read on the structure -/

/-- The factor blocks: the query block and the positive blocks. -/
abbrev FB (M : Type) [L.Structure M] : Type := {b : M // Qry b ∨ Pex b}

/-- The factors of the product, read on the structure. -/
noncomputable def GF : FB M → SEx := fun b => exS b.1

/-- A fact of some block. -/
def AllFact (α : Atom) : Prop := ∃ b : M, (Qry b ∨ Pex b ∨ Nex b) ∧ α ∈ (exS b).facts

/-- Well-formedness of the represented instance, read on the structure (with `qb` the query
block). -/
def WFM (qb : M) : Prop :=
  (∀ v ∈ (exS qb).tuple, ∃ α ∈ (exS qb).facts, v ∈ α.2) ∧
  (∀ α β : Atom, AllFact (M := M) α → AllFact (M := M) β → α.1 = β.1 →
    α.2.length = β.2.length) ∧
  (∀ b : M, Pex b ∨ Nex b → (exS b).tuple.length = (exS qb).tuple.length)

/-- The condition on the structure equivalent to the answer. -/
def Cond (qb : M) : Prop :=
  WFM qb ∧ ProdSafe (GF (M := M)) (exS qb).tuple.length ∧
    ∀ b : M, Nex b → ¬ProdHom (GF (M := M)) (exS qb).tuple.length (exS b)

theorem isYes_iff_cond (hw : WF M) {qb : M} (hqb : Qry qb) {y : Instance}
    (hy : Represents M y) : IsYes y ↔ Cond qb := by
  obtain ⟨⟨b₀, hb₀, hu, hbq⟩, ⟨hp1, hp2⟩, ⟨hn1, hn2⟩⟩ := hy
  have hq0 : b₀ = qb := (hu qb hqb).symm
  subst hq0
  have hq : toSEx (eq y) = exS b₀ := toSEx_of_blockIs hw hbq
  have hk : arity y = (exS b₀).tuple.length := by
    rw [← hq]; rfl
  -- correspondences
  have hpos1 : ∀ e ∈ y.pos, ∃ b, Pex b ∧ toSEx e = exS b := fun e he => by
    obtain ⟨b, hb, hbe⟩ := hp1 e he
    exact ⟨b, hb, toSEx_of_blockIs hw hbe⟩
  have hpos2 : ∀ b, Pex b → ∃ e ∈ y.pos, toSEx e = exS b := fun b hb => by
    obtain ⟨e, he, hbe⟩ := hp2 b hb
    exact ⟨e, he, toSEx_of_blockIs hw hbe⟩
  have hneg1 : ∀ e ∈ y.neg, ∃ b, Nex b ∧ toSEx e = exS b := fun e he => by
    obtain ⟨b, hb, hbe⟩ := hn1 e he
    exact ⟨b, hb, toSEx_of_blockIs hw hbe⟩
  have hneg2 : ∀ b, Nex b → ∃ e ∈ y.neg, toSEx e = exS b := fun b hb => by
    obtain ⟨e, he, hbe⟩ := hn2 b hb
    exact ⟨e, he, toSEx_of_blockIs hw hbe⟩
  have hc1 : ∀ i, ∃ j : FB M, GF j = factors y i := by
    rintro (_ | i)
    · exact ⟨⟨b₀, Or.inl hqb⟩, hq.symm⟩
    · obtain ⟨b, hb, hbe⟩ := hpos1 _ (List.getElem_mem i.2)
      exact ⟨⟨b, Or.inr hb⟩, hbe.symm⟩
  have hc2 : ∀ j : FB M, ∃ i, factors y i = GF j := by
    rintro ⟨b, hb | hb⟩
    · exact ⟨none, by show toSEx (eq y) = exS b; rw [qry_unique hw hb hqb]; exact hq⟩
    · obtain ⟨e, he, hbe⟩ := hpos2 b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨some ⟨i, hi⟩, hbe⟩
  have hall : ∀ α, α ∈ y.allAtoms ↔ AllFact (M := M) α := by
    intro α
    simp only [Instance.allAtoms, List.mem_append, List.mem_flatMap]
    constructor
    · rintro ((h | ⟨e, he, h⟩) | ⟨e, he, h⟩)
      · refine ⟨b₀, Or.inl hqb, ?_⟩
        rw [← hq]; exact h
      · obtain ⟨b, hb, hbe⟩ := hpos1 e he
        refine ⟨b, Or.inr (Or.inl hb), ?_⟩
        rw [← hbe]; exact h
      · obtain ⟨b, hb, hbe⟩ := hneg1 e he
        refine ⟨b, Or.inr (Or.inr hb), ?_⟩
        rw [← hbe]; exact h
    · rintro ⟨b, hb | hb | hb, h⟩
      · rw [qry_unique hw hb hqb, ← hq] at h
        exact Or.inl (Or.inl h)
      · obtain ⟨e, he, hbe⟩ := hpos2 b hb
        rw [← hbe] at h
        exact Or.inl (Or.inr ⟨e, he, h⟩)
      · obtain ⟨e, he, hbe⟩ := hneg2 b hb
        rw [← hbe] at h
        exact Or.inr ⟨e, he, h⟩
  have hwf : y.WellFormed ↔ WFM b₀ := by
    have hqt : y.query.head = (exS b₀).tuple := congrArg SEx.tuple hq
    have hqf : ∀ α, α ∈ y.query.body ↔ α ∈ (exS b₀).facts := fun α => by
      rw [← hq]; rfl
    simp only [Instance.WellFormed, WFM, CQ.Safe, Instance.ConsistentArities, hall, hqt, hqf]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, fun α β hα hβ => h2 α hα β hβ, ?_⟩
      rintro b (hb | hb)
      · obtain ⟨e, he, hbe⟩ := hpos2 b hb
        rw [← hbe]; exact h3 e he
      · obtain ⟨e, he, hbe⟩ := hneg2 b hb
        rw [← hbe]; exact h4 e he
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun α hα β hβ => h2 α β hα hβ, fun e he => ?_, fun e he => ?_⟩
      · obtain ⟨b, hb, hbe⟩ := hpos1 e he
        have := h3 b (Or.inl hb); rw [← hbe] at this; exact this
      · obtain ⟨b, hb, hbe⟩ := hneg1 e he
        have := h3 b (Or.inr hb); rw [← hbe] at this; exact this
  rw [isYes_iff, Cond, hwf, hk, prodSafe_congr _ _ hc1 hc2]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h b hb hhom
    obtain ⟨e, he, hbe⟩ := hneg2 b hb
    exact h e he ((prodHom_congr _ _ hc1 hc2 _ _).mpr (hbe ▸ hhom))
  · intro h e he hhom
    obtain ⟨b, hb, hbe⟩ := hneg1 e he
    exact h b hb (hbe ▸ (prodHom_congr _ _ hc1 hc2 _ _).mp hhom)

/-- **The answer of a well-formed structure, read on the structure.** -/
theorem problem_iff (hw : WF M) {qb : M} (hqb : Qry qb) : problem M ↔ Cond qb := by
  constructor
  · rintro ⟨y, hy, hyes⟩
    exact (isYes_iff_cond hw hqb hy).mp hyes
  · intro h
    exact ⟨xOf M, represents_xOf hw, (isYes_iff_cond hw hqb (represents_xOf hw)).mpr h⟩

end Basic

end Proof
