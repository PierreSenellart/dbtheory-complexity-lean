import Proof.HFwd1

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem olt_of_succ_ge {c x x' y : A} {n n' m : Bool} (hs : OcSucc c x n x' n')
    (h : OLe x' n' y m) : OLt x n y m := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact olt_trans hs.2.2.1 h
  · exact hs.2.2.1

theorem key_step (hwf : QsatWf A) {c x : A} {n : Bool} {u' : Cst A} (hnext : OcNext c x n u')
    {g : GFact (Cst A)} (hg : HDb g) :
    Key c (.oc c x n) g ↔ (g.pred = 19 ∧ g.args.head? = some (.oc c x n)) ∨
      (g.pred = 20 ∧ g.args.head? = some (.oc c x n)) ∨ Key c u' g := by
  have hocc : ∀ y m, (g.pred = 19 ∨ g.pred = 20) → g.args.head? = some (.oc c y m) →
      IsOcc c y m := by
    intro y m hp hh
    obtain ⟨p, l⟩ := g
    simp only at hp hh
    rcases hp with rfl | rfl
    · obtain ⟨c', x', n', u, rfl, ho, -⟩ := hdb19.mp hg
      simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh; exact ho
    · obtain ⟨c', x', n', rfl, ho⟩ := hdb20.mp hg
      simp at hh; obtain ⟨rfl, rfl, rfl⟩ := hh; exact ho
  have hge : ∀ y m, IsOcc c y m → (GeU c (.oc c x n) y m ↔ (y = x ∧ m = n) ∨ GeU c u' y m) := by
    intro y m hy
    rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, hmax⟩
    · exact geU_of_succ hs hy
    · rw [geU_of_max hmax hy]; simp [geU_cl]
  unfold Key
  constructor
  · rintro (⟨hp, y, m, hgu, hh⟩ | h21)
    · rcases (hge y m (hocc y m hp hh)).mp hgu with ⟨rfl, rfl⟩ | h
      · rcases hp with hp | hp
        · exact Or.inl ⟨hp, hh⟩
        · exact Or.inr (Or.inl ⟨hp, hh⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hp, y, m, h, hh⟩))
    · exact Or.inr (Or.inr (Or.inr h21))
  · rintro (⟨hp, hh⟩ | ⟨hp, hh⟩ | ⟨hp, y, m, hgu, hh⟩ | h21)
    · exact Or.inl ⟨Or.inl hp, x, n, geU_oc.mpr (Or.inr ⟨rfl, rfl⟩), hh⟩
    · exact Or.inl ⟨Or.inr hp, x, n, geU_oc.mpr (Or.inr ⟨rfl, rfl⟩), hh⟩
    · exact Or.inl ⟨hp, y, m, (hge y m (hocc y m hp hh)).mpr (Or.inr hgu), hh⟩
    · exact Or.inr h21

theorem key_excl {c x : A} {n : Bool} {u' : Cst A} (hnext : OcNext c x n u')
    {g : GFact (Cst A)} (hh : g.args.head? = some (.oc c x n)) : ¬ Key c u' g := by
  rintro (⟨-, y, m, hgu, hh'⟩ | ⟨-, hh'⟩)
  · rw [hh] at hh'
    simp only [Option.some.injEq, Cst.oc.injEq, true_and] at hh'
    obtain ⟨rfl, rfl⟩ := hh'
    rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, -⟩
    · exact olt_irrefl x n (olt_of_succ_ge hs (geU_oc.mp hgu))
    · exact geU_cl hgu
  · rw [hh] at hh'; simp at hh'

def SdL (c : A) (u : Cst A) (b : GFact (Cst A)) : Prop :=
  (∃ y m, GeU c u y m ∧ b = ⟨6, [.oc c y m]⟩) ∨ b = ⟨6, [.cl c]⟩ ∨ 10 ≤ b.pred

def SdOK (c : A) (u : Cst A) (T : GTree (Cst A)) : Prop :=
  (absInst A).IsPT qH T ∧ T.label = ⟨6, [u]⟩ ∧ GNonRec T ∧ (∀ b, GOccurs b T → SdL c u b) ∧
    (∀ g, HDb g → T.leaves.count g = if Key c u g then 1 else 0)

theorem nonrec_leaf (l : GFact (Cst A)) : GNonRec (.node l []) := .node _ _ (by simp) (by simp)

theorem sd_end (hwf : QsatWf A) {c : A} (hc : IsCl c) :
    SdOK c (.cl c) (.node ⟨6, [.cl c]⟩ [.node ⟨21, [.cl c]⟩ [] ]) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine .step _ _ r16 (fun _ => .cl c) ⟨har6, by simpa using inDom_cl hc⟩ (by simp)
      r16_mem (by simp [ginst, r16]) (by simp [ginst, r16]) ?_
    intro t ht; simp at ht; subst ht; exact pt_leaf (.cend c hc)
  · refine .node _ _ ?_ ?_
    · intro t ht; simp at ht; subst ht; rw [occ_leaf]; simp
    · intro t ht; simp at ht; subst ht; exact nonrec_leaf _
  · intro b hb
    rw [occ_node] at hb
    rcases hb with rfl | ⟨t, ht, hb⟩
    · exact Or.inr (Or.inl rfl)
    · simp at ht; subst ht; rw [occ_leaf] at hb; subst hb; exact Or.inr (Or.inr (by simp))
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf]
    rw [leaf_eq_iff hwf (.cend c hc) hg]
    congr 1
    apply propext
    unfold Key
    constructor
    · intro h; exact Or.inr ⟨h.1, h.2⟩
    · rintro (⟨-, y, m, hgu, -⟩ | h)
      · exact absurd hgu geU_cl
      · exact ⟨h.1, h.2⟩

theorem sd_step (hwf : QsatWf A) {c x : A} {n : Bool} (hocc : IsOcc c x n) {u' : Cst A}
    (hnext : OcNext c x n u') {T' : GTree (Cst A)} (hT' : SdOK c u' T') :
    SdOK c (.oc c x n) (.node ⟨6, [.oc c x n]⟩
      [.node ⟨19, [.oc c x n, .var x, bn n, u']⟩ [],
       .node ⟨20, [.oc c x n, .var x, bn n]⟩ [], T']) := by
  obtain ⟨hpt, hl, hnr, hlab, hcnt⟩ := hT'
  have h19 : HDb (⟨19, [.oc c x n, .var x, bn n, u']⟩ : GFact (Cst A)) := .oc c x n u' hocc hnext
  have h20 : HDb (⟨20, [.oc c x n, .var x, bn n]⟩ : GFact (Cst A)) := .ocw c x n hocc
  let h : ℕ → Cst A := fun v => if v = 8 then .oc c x n else if v = 1 then .var x
    else if v = 6 then bn n else u'
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine .step _ _ r15 h ⟨har6, by simpa using inDom_oc hocc⟩ (by simp)
      r15_mem (by simp [ginst, r15, h]) ?_ ?_
    · simp [ginst, r15, h, hl]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact pt_leaf h19
      · exact pt_leaf h20
      · exact hpt
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf]; simp
      · rw [occ_leaf]; simp
      · intro ho
        rcases hlab _ ho with ⟨y, m, hgu, he⟩ | he | he
        · simp only [GFact.mk.injEq, List.cons.injEq, Cst.oc.injEq, true_and, and_true] at he
          obtain ⟨rfl, rfl⟩ := he
          exact key_excl hnext (g := ⟨19, [.oc c _ _]⟩) rfl
            (Or.inl ⟨Or.inl rfl, _, _, hgu, rfl⟩)
        · simp at he
        · simp at he
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact nonrec_leaf _
      · exact nonrec_leaf _
      · exact hnr
  · intro b hb
    rw [occ_node] at hb
    rcases hb with rfl | ⟨t, ht, hb⟩
    · exact Or.inl ⟨x, n, geU_oc.mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf] at hb; subst hb; exact Or.inr (Or.inr (by simp))
      · rw [occ_leaf] at hb; subst hb; exact Or.inr (Or.inr (by simp))
      · rcases hlab b hb with ⟨y, m, hgu, rfl⟩ | h | h
        · refine Or.inl ⟨y, m, ?_, rfl⟩
          rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, -⟩
          · exact geU_oc.mpr (Or.inl (olt_of_succ_ge hs (geU_oc.mp hgu)))
          · exact absurd hgu geU_cl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      hcnt g hg, ← add_assoc]
    rw [leaf_eq_iff hwf h19 hg, leaf_eq_iff hwf h20 hg]
    refine ind3 (key_step hwf hnext hg) ?_ ?_ ?_
    · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩; rw [h1] at h2; simp at h2
    · rintro ⟨⟨-, hh⟩, hk⟩; exact key_excl hnext hh hk
    · rintro ⟨⟨-, hh⟩, hk⟩; exact key_excl hnext hh hk

end Hard
