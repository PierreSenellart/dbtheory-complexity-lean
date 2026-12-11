import Proof.Glue
import Proof.WfOut
import Proof.PartB
import Proof.StrongMin
import DescriptiveComplexity.Problems.Wide.CorridorHard

/-!
# The reduction, and Proposition 3.10
-/

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity Spec
open scoped Classical

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] [Fintype A] [Nonempty A]

variable (A) in
/-- The atoms `L_j`. -/
noncomputable def atomsL : List (Kind × A) := (.Ls, amin A) :: (digits A).map fun a => (.Ld, a)

theorem atomList_eq : atomList A = (.K, amin A) :: atomsL A := rfl

theorem mem_atomsL {a : Kind × A} :
    a ∈ atomsL A ↔ a = (.Ls, amin A) ∨ (a.1 = .Ld ∧ WTDig a.2) := by
  obtain ⟨κ, j⟩ := a
  simp only [atomsL, digits, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro (h | ⟨d, ⟨-, hd⟩, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hd⟩
  · rintro (h | ⟨rfl, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, ⟨mem_els j, hd⟩, rfl, rfl⟩

theorem atomsL_ne_K {a : Kind × A} (ha : a ∈ atomsL A) : a.1 ≠ .K := by
  rcases mem_atomsL.1 ha with rfl | ⟨h, -⟩
  · simp
  · rw [h]; simp

theorem atomsL_nodup : (atomsL A).Nodup := by
  unfold atomsL
  rw [List.nodup_cons]
  refine ⟨by simp, (List.Nodup.map (fun a b h => by simpa using h)
    ((els_nodup (A := A)).filter _))⟩

theorem okL_of_path {κ : Kind} {j : A} {q r : STag × A} {w : List (LTag × A)}
    (hp : NPath (nfa A κ j) q w r) : ∀ ℓ ∈ w, OkL ℓ := by
  induction hp with
  | nil => simp
  | cons hst _ ih =>
    intro ℓ hℓ
    rcases List.mem_cons.1 hℓ with rfl | hℓ
    · obtain ⟨_, _, _, _, hl, _⟩ := hst; exact hl
    · exact ih ℓ hℓ

theorem okL_of_accepts {κ : Kind} {j : A} {w : List (LTag × A)} (hw : w ∈ (nfa A κ j).accepts) :
    ∀ ℓ ∈ w, OkL ℓ := by
  obtain ⟨_, _, _, _, hp⟩ := accepts_iff.1 hw
  exact okL_of_path hp

theorem map_cLet_inj : ∀ {f g : List (LTag × A)}, (∀ ℓ ∈ f, OkL ℓ) → (∀ ℓ ∈ g, OkL ℓ) →
    f.map cLet = g.map cLet → f = g
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: f, b :: g, hf, hg, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [cLet_inj (hf a (by simp)) (hg b (by simp)) h.1,
      map_cLet_inj (fun ℓ hℓ => hf ℓ (by simp [hℓ])) (fun ℓ hℓ => hg ℓ (by simp [hℓ])) h.2]

theorem codeV_ne {u v : Fin 4} (h : u ≠ v) : codeV A u ≠ codeV A v := by
  intro he
  have := code_inj (mem_posPairs_V u) (mem_posPairs_V v) he
  simp only [Prod.mk.injEq, Tag.posV.injEq, and_true] at this
  exact h this

theorem cLet_ne {l l' : LTag × A} (hl : OkL l) (hl' : OkL l') (h : l ≠ l') : cLet l ≠ cLet l' :=
  fun he => h (cLet_inj hl hl' he)

theorem okL_atLetter (κ : Kind) (j : A) : OkL (atLetter κ j) := by
  unfold atLetter; split_ifs <;> simp [OkL, LTag.coord]

theorem atLetter_accepts {a : Kind × A} (ha : a ∈ atomsL A) :
    [atLetter a.1 a.2] ∈ (nfa A a.1 a.2).accepts := by
  rcases mem_atomsL.1 ha with rfl | ⟨h, hd⟩
  · refine acc_of_path (s := .aS) (t := .aF) (by simp [inits]) (by simp [finals]) ?_
    exact .cons (mkStep .atS rfl rfl (okS_amin _) (okL_amin _) (okS_amin _) trivial) (.nil _)
  · obtain ⟨κ, j⟩ := a
    simp only at h; subst h
    refine acc_of_path (s := .aS) (t := .aF) (by simp [inits]) (by simp [finals]) ?_
    simp only [atLetter, reduceCtorEq, if_false]
    exact .cons (mkStep .atD rfl rfl (okS_amin _) (Or.inl rfl) (okS_amin _) rfl) (.nil _)

theorem mem_joinR : ∀ {rows : List (List (Cell A))} {ℓ : LTag × A}, ℓ ∈ joinR rows →
    ℓ = sepL A ∨ ∃ c : Cell A, ℓ ∈ cellW c
  | [], _, h => by simp [joinR] at h
  | [r], _, h => by
    simp only [joinR, rowW, List.mem_flatMap] at h
    obtain ⟨c, -, hc⟩ := h
    exact Or.inr ⟨c, hc⟩
  | r :: r' :: rs, ℓ, h => by
    simp only [joinR, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · simp only [rowW, List.mem_flatMap] at h
      obtain ⟨c, -, hc⟩ := h
      exact Or.inr ⟨c, hc⟩
    · exact Or.inl h
    · exact mem_joinR h

theorem mem_enc_tags {rows : List (List (Cell A))} {ℓ : LTag × A} (hℓ : ℓ ∈ enc rows) :
    ℓ.1 ≠ .hash ∧ ℓ.1 ≠ .atS ∧ ℓ.1 ≠ .atD := by
  simp only [enc, List.mem_cons, List.mem_append, List.mem_singleton, List.mem_nil_iff,
    or_false] at hℓ
  rcases hℓ with rfl | h | rfl
  · simp [begL]
  · rcases mem_joinR h with rfl | ⟨c, hc⟩
    · simp [sepL]
    · simp only [cellW, bitsW, List.mem_append, List.mem_map, List.mem_singleton] at hc
      rcases hc with ⟨a, -, rfl⟩ | rfl <;> simp
  · simp [finL]

theorem K0_okL {v : List (LTag × A)} (hv : v ∈ K0 A) : ∀ ℓ ∈ v, OkL ℓ := okL_of_path hv

theorem K0_tags {v : List (LTag × A)} (hv : v ∈ K0 A) :
    ∀ ℓ ∈ v, ℓ.1 ≠ .hash ∧ ℓ.1 ≠ .atS ∧ ℓ.1 ≠ .atD := by
  obtain ⟨rows, -, rfl⟩ := mem_K0_iff.1 hv
  exact fun ℓ hℓ => mem_enc_tags hℓ

variable (A) in
/-- The atoms `L_j`, as data. -/
noncomputable def esL : List Problem.AtomData := (atomsL A).map (atomData A)

theorem esL_length : (esL A).length = (atomsL A).length := by simp [esL]

/-- The atom of an index. -/
noncomputable def atomAt (k : Fin (esL A).length) : Kind × A :=
  (atomsL A)[k.val]'(by have h1 := k.isLt; have h2 := esL_length (A := A); omega)

theorem atomAt_mem (k : Fin (esL A).length) : atomAt k ∈ atomsL A := List.getElem_mem _

theorem esL_get (k : Fin (esL A).length) : (esL A).get k = atomData A (atomAt k) := by
  simp only [List.get_eq_getElem, atomAt]
  simp only [esL, List.getElem_map]

/-- The letters `@_j`. -/
noncomputable def cAt (k : Fin (esL A).length) : ℕ := cLet (atLetter (atomAt k).1 (atomAt k).2)

theorem atLetter_tag (a : Kind × A) : (atLetter a.1 a.2).1 = .atS ∨ (atLetter a.1 a.2).1 = .atD := by
  unfold atLetter; split_ifs <;> simp

theorem lang_esL (k : Fin (esL A).length) (w : List ℕ) :
    w ∈ ((esL A).get k).lang.lang ↔ ∃ w0 ∈ (nfa A (atomAt k).1 (atomAt k).2).accepts,
      w = w0.map cLet := by
  rw [esL_get]; exact nfaData_lang _ _ w

variable (A) in
/-- **The hard query, with the hypotheses of Part A.** -/
noncomputable def theH : HardQuery where
  x' := codeV A 0
  y' := codeV A 1
  x := codeV A 2
  y := codeV A 3
  NK := nfaData A .K (amin A)
  es := esL A
  hash := cLet (hashL A)
  K0 := {v | ∃ v0 ∈ K0 A, v = v0.map cLet}
  c := cAt
  hdist := ⟨codeV_ne (by decide), codeV_ne (by decide), codeV_ne (by decide), codeV_ne (by decide),
    codeV_ne (by decide), codeV_ne (by decide)⟩
  hne := by simp [esL, atomsL]
  hsrc := fun k => by
    rw [esL_get]
    simp [atomData, atomsL_ne_K (atomAt_mem k)]
  htgt := fun k => by
    rw [esL_get]
    simp [atomData, atomsL_ne_K (atomAt_mem k)]
  hK := fun w => by
    rw [nfaData_lang]
    constructor
    · rintro ⟨w0, hw0, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (lang_K w0).1 hw0
      exact ⟨v.map cLet, ⟨v, hv, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨hashL A :: (v ++ [hashL A]), (lang_K _).2 ⟨v, hv, rfl⟩, by simp⟩
  hK0 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun h => ?_, fun k h => ?_⟩
    · obtain ⟨ℓ, hℓ, he⟩ := List.mem_map.1 h
      have := cLet_inj (K0_okL hv ℓ hℓ) (okL_amin _) he
      exact (K0_tags hv ℓ hℓ).1 (by rw [this])
    · obtain ⟨ℓ, hℓ, he⟩ := List.mem_map.1 h
      have := cLet_inj (K0_okL hv ℓ hℓ) (okL_atLetter _ _) he
      have ht := K0_tags hv ℓ hℓ
      rcases atLetter_tag (atomAt k) with h' | h' <;> rw [this] at ht
      · exact ht.2.1 h'
      · exact ht.2.2 h'
  hcinj := by
    intro k k' h
    have := cLet_inj (okL_atLetter _ _) (okL_atLetter _ _) h
    have hk : atomAt k = atomAt k' := by
      have hm := mem_atomsL.1 (atomAt_mem k)
      have hm' := mem_atomsL.1 (atomAt_mem k')
      rcases hm with h1 | ⟨h1, -⟩ <;> rcases hm' with h1' | ⟨h1', -⟩
      · rw [h1, h1']
      · rw [h1] at this; simp [atLetter, h1'] at this
      · rw [h1'] at this; simp [atLetter, h1] at this
      · simp only [atLetter, h1, h1', reduceCtorEq, if_false, Prod.mk.injEq, true_and] at this
        exact Prod.ext (h1.trans h1'.symm) this
    exact Fin.ext ((atomsL_nodup (A := A)).getElem_inj_iff.1 hk)
  hchash := fun k h => by
    have := cLet_inj (okL_atLetter _ _) (okL_amin _) h
    rcases atLetter_tag (atomAt k) with h' | h' <;> rw [this] at h' <;> simp [hashL] at h'
  hc := fun k => (lang_esL k _).2 ⟨_, atLetter_accepts (atomAt_mem k), rfl⟩
  hM := fun k w hw hne => by
    obtain ⟨w0, hw0, rfl⟩ := (lang_esL k w).1 hw
    rcases L_words (atomsL_ne_K (atomAt_mem k)) hw0 with rfl | ⟨hne0, hclean⟩
    · exact absurd rfl hne
    refine ⟨by simpa using hne0, fun h => ?_, fun k' h => ?_⟩
    · obtain ⟨ℓ, hℓ, he⟩ := List.mem_map.1 h
      have := cLet_inj (okL_of_accepts hw0 ℓ hℓ) (okL_amin _) he
      exact (hclean ℓ hℓ).1 (by rw [this])
    · obtain ⟨ℓ, hℓ, he⟩ := List.mem_map.1 h
      have := cLet_inj (okL_of_accepts hw0 ℓ hℓ) (okL_atLetter _ _) he
      have ht := hclean ℓ hℓ
      rcases atLetter_tag (atomAt k') with h' | h' <;> rw [this] at ht
      · exact ht.2.1 h'
      · exact ht.2.2 h'

theorem theH_Γ : (theH A).Γ = ΓA A := by
  simp only [HardQuery.Γ, HardQuery.γ, ΓA, theH, atomList_eq, List.map_cons, esL]
  rfl

/-! ### Translating the condition of Part A to that of Part B -/

theorem all_es {f0 : List (LTag × A)} (hok : ∀ ℓ ∈ f0, OkL ℓ) :
    (∀ k, f0.map cLet ∈ ((theH A).es.get k).lang.lang) ↔
      (f0 ∈ (nfa A .Ls (amin A)).accepts ∧ ∀ d, WTDig d → f0 ∈ (nfa A .Ld d).accepts) := by
  have key : ∀ k : Fin (esL A).length,
      f0.map cLet ∈ ((esL A).get k).lang.lang ↔ f0 ∈ (nfa A (atomAt k).1 (atomAt k).2).accepts := by
    intro k
    rw [lang_esL]
    constructor
    · rintro ⟨w0, hw0, he⟩
      rwa [map_cLet_inj hok (okL_of_accepts hw0) he]
    · intro h; exact ⟨f0, h, rfl⟩
  change (∀ k : Fin (esL A).length, f0.map cLet ∈ ((esL A).get k).lang.lang) ↔ _
  simp only [key]
  have hidx : ∀ a ∈ atomsL A, ∃ k : Fin (esL A).length, atomAt k = a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ⟨⟨i, by rw [esL_length]; exact hi⟩, rfl⟩
  constructor
  · intro h
    refine ⟨?_, fun d hd => ?_⟩
    · obtain ⟨k, hk⟩ := hidx (.Ls, amin A) (mem_atomsL.2 (Or.inl rfl))
      have := h k; rwa [hk] at this
    · obtain ⟨k, hk⟩ := hidx (.Ld, d) (mem_atomsL.2 (Or.inr ⟨rfl, hd⟩))
      have := h k; rwa [hk] at this
  · rintro ⟨h1, h2⟩ k
    rcases mem_atomsL.1 (atomAt_mem k) with h | ⟨h, hd⟩
    · rw [h]; exact h1
    · have : atomAt k = (.Ld, (atomAt k).2) := Prod.ext h rfl
      rw [this]; exact h2 _ hd

theorem translate :
    (∃ v ∈ (theH A).K0, ∀ f, f <:+: v → ¬ ∀ k, f ∈ ((theH A).es.get k).lang.lang) ↔
      ∃ v ∈ K0 A, ∀ f, f <:+: v →
        ¬ (f ∈ (nfa A .Ls (amin A)).accepts ∧ ∀ d, WTDig d → f ∈ (nfa A .Ld d).accepts) := by
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hno⟩
    refine ⟨v, hv, fun f hf hacc => hno (f.map cLet) (hf.map cLet) ?_⟩
    exact (all_es fun ℓ hℓ => K0_okL hv ℓ (hf.subset hℓ)).2 hacc
  · rintro ⟨v, hv, hno⟩
    refine ⟨v.map cLet, ⟨v, hv, rfl⟩, fun f hf hall => ?_⟩
    obtain ⟨f0, hf0, rfl⟩ := List.infix_map_iff.1 hf
    exact hno f0 hf0 ((all_es fun ℓ hℓ => K0_okL hv ℓ (hf0.subset hℓ)).1 hall)

/-- **The query is strongly minimal iff the corridor can be tiled.** -/
theorem stronglyMinimal_iff_corridor (hlin : IsLinOrd (WTLe (A := A))) :
    Problem.StronglyMinimal (ΓA A) ↔ WideCorridor A := by
  rw [← theH_Γ, HardQuery.stronglyMinimal_iff, translate, wideCorridor_iff hlin]

/-! ### The reduction -/

theorem isYes_ΓA (q : Problem.Param) :
    Problem.IsYes q (ΓA A) ↔ Problem.StronglyMinimal (ΓA A) := by
  cases q <;> simp [Problem.IsYes, ΓA, Problem.UCRPQData.WellFormed]

theorem correct_iff (q : Problem.Param) :
    WideCorridor A ↔ (Spec.wellFormed q ⊓ Spec.problem q) (Out A) := by
  rw [DecisionProblem.min_holds]
  change _ ↔ (Out A) ⊨ Spec.wfSentence q ∧ Spec.Holds q (Out A)
  rw [Spec.realize_wfSentence]
  by_cases hlin : IsLinOrd (WTLe (A := A))
  · rw [holds_out, tokens_eq hlin, Spec.parse_ser]
    simp only [Option.some.injEq, exists_eq_left', wf_out hlin, true_and]
    rw [isYes_ΓA, stronglyMinimal_iff_corridor hlin]
  · have : ¬ WideCorridor A := fun h => hlin ((wellFormed_iff).1 h.1)
    exact iff_of_false this fun h => not_wf_out hlin h.1

end Proof

open DescriptiveComplexity in
/-- **The reduction from the tiling of a wide corridor.** -/
noncomputable def theReduction (q : Problem.Param) :
    WideCorridor ≤ʳᶠᵒ[≤] (Spec.wellFormed q ⊓ Spec.problem q) where
  Tag := Proof.Tag
  dim := 4
  toRelInterpretation := Proof.interp
  dom_nonempty := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    exact ⟨.outClose, Proof.mins A,
      (Proof.realize_domF (A := A) Proof.Tag.outClose (Proof.mins A)).2 ⟨rfl, rfl, rfl, rfl⟩⟩
  correct := fun A _ _ _ _ => by
    letI := Fintype.ofFinite A
    exact Proof.correct_iff q
