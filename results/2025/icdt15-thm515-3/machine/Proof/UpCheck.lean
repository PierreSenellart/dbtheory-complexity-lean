import Proof.UpLemmas
import Proof.Enc

/-!
# Upper bound, part 3: raw checks of the input conditions
-/

namespace Problem.Up

open Finset

variable (r : RawInst)

abbrev qh : List ℕ := r.1.1
abbrev qb : List RA := r.1.2
abbrev posR : List RawEx := r.2.1
abbrev negR : List RawEx := r.2.2.1
abbrev ch : List ℕ := r.2.2.2.1
abbrev cb : List RA := r.2.2.2.2

variable {r}

lemma instOf_query : (instOf r).query = ⟨qh r, (qb r).map toAtom⟩ := rfl
lemma instOf_candidate : (instOf r).candidate = ⟨ch r, (cb r).map toAtom⟩ := rfl
lemma instOf_pos : (instOf r).pos = (posR r).map exOf := rfl
lemma instOf_neg : (instOf r).neg = (negR r).map exOf := rfl

lemma canonical_raw (t : List ℕ) (F : List RA) : CQ.canonical ⟨t, F.map toAtom⟩ = (fs F, t) := rfl

lemma answers_raw {t : List ℕ} {F : List RA} {e : RawEx} :
    Answers ⟨t, F.map toAtom⟩ (exOf e).facts.toFinset (exOf e).tuple ↔
      HomTo (fs F, t) (fs e.1, e.2) := by
  rw [answers_iff_homTo]; rfl

/-! ### Symbols, CQs and well-formedness -/

def symOccR (r : RawInst) (a : RA) : Bool :=
  ((qb r).any fun b => decide (b.1 = a.1 ∧ b.2.length = a.2.length)) ||
    ((posR r ++ negR r).any fun e => e.1.any fun b => decide (b.1 = a.1 ∧ b.2.length = a.2.length))

lemma symOccR_iff {a : RA} : symOccR r a = true ↔ (instOf r).SymbolOccurs (toAtom a).symbol := by
  simp only [symOccR, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    Instance.SymbolOccurs, instOf_query, instOf_pos, instOf_neg, Atom.symbol, List.mem_map,
    List.mem_append, toAtom_rel, toAtom_args, Prod.mk.injEq]
  apply or_congr
  · constructor
    · rintro ⟨b, hb, h1, h2⟩; exact ⟨_, ⟨b, hb, rfl⟩, h1, h2⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, h1, h2⟩; exact ⟨b, hb, h1, h2⟩
  · constructor
    · rintro ⟨e, he, b, hb, h1, h2⟩
      refine ⟨exOf e, ?_, toAtom b, List.mem_map_of_mem hb, h1, h2⟩
      rcases he with he | he
      · exact .inl ⟨e, he, rfl⟩
      · exact .inr ⟨e, he, rfl⟩
    · rintro ⟨_, he, _, hb, h1, h2⟩
      rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
        exact ⟨e, .inl he, b, hb', h1, h2⟩
      · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
        exact ⟨e, .inr he, b, hb', h1, h2⟩

def isCQR (k : ℕ) (t : List ℕ) (F : List RA) : Bool :=
  decide (t.length = k) && decide t.Nodup && t.all fun v => F.any fun a => decide (v ∈ a.2)

lemma isCQR_iff {k : ℕ} {t : List ℕ} {F : List RA} :
    isCQR k t F = true ↔ IsCQ k ⟨t, F.map toAtom⟩ := by
  simp only [isCQR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    IsCQ, List.mem_map]
  rw [and_assoc]
  apply and_congr_right; intro; apply and_congr_right; intro
  apply forall₂_congr; intro v _
  constructor
  · rintro ⟨a, ha, hv⟩; exact ⟨_, ⟨a, ha, rfl⟩, hv⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hv⟩; exact ⟨a, ha, hv⟩

def inLangR (r : RawInst) (t : List ℕ) (F : List RA) : Bool :=
  isCQR (qh r).length t F && F.all (symOccR r)

lemma inLangR_iff {t : List ℕ} {F : List RA} :
    inLangR r t F = true ↔ (instOf r).InLanguage ⟨t, F.map toAtom⟩ := by
  simp only [inLangR, Bool.and_eq_true, isCQR_iff, List.all_eq_true, symOccR_iff,
    Instance.InLanguage, instOf_query, List.mem_map]
  apply and_congr_right; intro
  constructor
  · rintro h _ ⟨a, ha, rfl⟩; exact h a ha
  · intro h a ha; exact h _ ⟨a, ha, rfl⟩

def wfR (r : RawInst) : Bool :=
  isCQR (qh r).length (qh r) (qb r) &&
    (posR r ++ negR r).all fun e => decide (e.2.length = (qh r).length)

lemma wfR_iff : wfR r = true ↔ (instOf r).WellFormed := by
  simp only [wfR, Bool.and_eq_true, isCQR_iff, List.all_eq_true, decide_eq_true_eq,
    Instance.WellFormed, instOf_query, instOf_pos, instOf_neg, List.mem_append, List.mem_map]
  apply and_congr_right; intro
  constructor
  · rintro h _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact h e (.inl he)
    · exact h e (.inr he)
  · rintro h e (he | he)
    · exact h _ (.inl ⟨e, he, rfl⟩)
    · exact h _ (.inr ⟨e, he, rfl⟩)

def baseR (r : RawInst) : Bool := wfR r && inLangR r (ch r) (cb r)

lemma baseR_iff : baseR r = true ↔
    (instOf r).WellFormed ∧ (instOf r).InLanguage (instOf r).candidate := by
  simp only [baseR, Bool.and_eq_true, wfR_iff, inLangR_iff]; rfl

/-! ### Converting finsets to raw lists -/

noncomputable def rawOf (X : Finset Atom) : List RA := X.toList.map atomRaw

lemma fs_rawOf (X : Finset Atom) : fs (rawOf X) = X := by
  ext α; simp [fs, rawOf, List.map_map, Function.comp_def]

lemma mem_rawOf {X : Finset Atom} {a : RA} : a ∈ rawOf X ↔ toAtom a ∈ X := by
  simp only [rawOf, List.mem_map, Finset.mem_toList]
  exact ⟨fun ⟨α, hα, e⟩ => e ▸ hα, fun h => ⟨_, h, rfl⟩⟩

lemma length_rawOf (X : Finset Atom) : (rawOf X).length = X.card := by simp [rawOf]

end Problem.Up
