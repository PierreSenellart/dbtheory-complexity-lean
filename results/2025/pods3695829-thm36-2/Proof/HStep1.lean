import Proof.HShape
import Proof.Tree

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

section Order

variable (hwf : QsatWf A)
include hwf

theorem qsucc_prec {x y w : A} (hs : QSucc x y) (hw : IsQVar w) (hwy : QPrec w y) :
    w = x ∨ QPrec w x := by
  by_cases hwx : w = x
  · exact Or.inl hwx
  · rcases hwf.total w x hw hs.1 hwx with h | h
    · exact Or.inr h
    · exact absurd hwy fun hwy => hs.2.2.2 w hw h hwy

theorem qlast_prec {x y : A} (hl : QLast x) (hy : IsQVar y) : y = x ∨ QPrec y x := by
  by_cases hyx : y = x
  · exact Or.inl hyx
  · rcases hwf.total y x hy hl.1 hyx with h | h
    · exact Or.inr h
    · exact absurd h (hl.2 y hy)

theorem qsucc_unique {x y y' : A} (h : QSucc x y) (h' : QSucc x y') : y = y' := by
  by_contra hne
  rcases hwf.total y y' h.2.1 h'.2.1 hne with hh | hh
  · exact h'.2.2.2 y h.2.1 h.2.2.1 hh
  · exact h.2.2.2 y' h'.2.1 h'.2.2.1 hh

theorem qsucc_not_last {x y : A} (h : QSucc x y) (hl : QLast x) : False :=
  hl.2 y h.2.1 h.2.2.1

end Order

theorem clStart_unique {u u' : Cst A} (h : ClStart u) (h' : ClStart u') : u = u' := by
  rcases h with ⟨c, rfl, hc⟩ | ⟨rfl, hn⟩ <;> rcases h' with ⟨c', rfl, hc'⟩ | ⟨rfl, hn'⟩
  · rw [le_antisymm (hc.2 c' hc'.1) (hc'.2 c hc.1)]
  · exact absurd hc.1 (hn' c)
  · exact absurd hc'.1 (hn c')
  · rfl

def AllP (S : List (GFact (Cst A))) : Prop :=
  ∀ y, IsQVar y → (⟨1, [.var y]⟩ : GFact (Cst A)) ∈ S
def HasStart (S : List (GFact (Cst A))) : Prop :=
  ∃ u, ClStart u ∧ (⟨3, [u]⟩ : GFact (Cst A)) ∈ S

def Inv (S : List (GFact (Cst A))) (f : GFact (Cst A)) : Prop :=
  (∀ x, f = ⟨1, [.var x]⟩ → ∀ y, IsQVar y → QPrec y x → (⟨1, [.var y]⟩ : GFact (Cst A)) ∈ S) ∧
  (∀ x b, f = ⟨2, [.var x, b]⟩ → ∀ y, IsQVar y → (QPrec y x ∨ y = x) →
    (⟨1, [.var y]⟩ : GFact (Cst A)) ∈ S) ∧
  (∀ u, f = ⟨3, [u]⟩ → AllP S ∧ (ClStart u ∨ HasStart S)) ∧
  (f.pred = 4 ∨ f.pred = 5 ∨ f.pred = 6 → AllP S ∧ HasStart S)

theorem inv_of_edb {S : List (GFact (Cst A))} {f : GFact (Cst A)} (hf : 10 ≤ f.pred) :
    Inv S f := by
  obtain ⟨p, l⟩ := f
  simp only at hf
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all <;> omega

theorem inv_P {S : List (GFact (Cst A))} {x : A}
    (h : ∀ y, IsQVar y → QPrec y x → (⟨1, [.var y]⟩ : GFact (Cst A)) ∈ S) :
    Inv S ⟨1, [.var x]⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x' hx'; simp at hx'; subst hx'; exact h
  · intro x' b hx'; simp at hx'
  · intro u hu; simp at hu
  · intro hp; simp at hp

theorem inv_A {S : List (GFact (Cst A))} {x : A} {b : Cst A}
    (h : ∀ y, IsQVar y → (QPrec y x ∨ y = x) → (⟨1, [.var y]⟩ : GFact (Cst A)) ∈ S) :
    Inv S ⟨2, [.var x, b]⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x' hx'; simp at hx'
  · intro x' b' hx'; simp at hx'; obtain ⟨rfl, rfl⟩ := hx'; exact h
  · intro u hu; simp at hu
  · intro hp; simp at hp

theorem inv_Chk {S : List (GFact (Cst A))} {u : Cst A} (h1 : AllP S)
    (h2 : ClStart u ∨ HasStart S) : Inv S ⟨3, [u]⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x' hx'; simp at hx'
  · intro x' b' hx'; simp at hx'
  · intro u' hu; simp at hu; subst hu; exact ⟨h1, h2⟩
  · intro hp; simp at hp

theorem inv_456 {S : List (GFact (Cst A))} {f : GFact (Cst A)}
    (hp : f.pred = 4 ∨ f.pred = 5 ∨ f.pred = 6) (h1 : AllP S) (h2 : HasStart S) : Inv S f := by
  obtain ⟨p, l⟩ := f
  simp only at hp
  refine ⟨?_, ?_, ?_, fun _ => ⟨h1, h2⟩⟩
  · intro x' hx'; simp at hx'; omega
  · intro x' b' hx'; simp at hx'; omega
  · intro u hu; simp at hu; omega

theorem AllP.cons {S : List (GFact (Cst A))} (a : GFact (Cst A)) (h : AllP S) :
    AllP (a :: S) := fun y hy => List.mem_cons_of_mem a (h y hy)

theorem HasStart.cons {S : List (GFact (Cst A))} (a : GFact (Cst A)) (h : HasStart S) :
    HasStart (a :: S) := let ⟨u, hu, hm⟩ := h; ⟨u, hu, List.mem_cons_of_mem a hm⟩

theorem pt_internal_pred {a : GFact (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node a cs)) (hne : cs ≠ []) : a.pred ≤ 6 := by
  cases hT with
  | leaf => exact absurd rfl hne
  | step _ _ σ h _ _ hσ ha _ _ =>
    subst ha
    simpa [ginst] using head_pred_le hσ

theorem inv_all (hwf : QsatWf A) {T : GTree (Cst A)} (hT : (absInst A).IsPT qH T)
    (hroot : T.label = ⟨0, [.s]⟩) {S : List (GFact (Cst A))} {v : GTree (Cst A)}
    (h : SubAt T S v) : Inv S v.label := by
  induction h with
  | root =>
    rw [hroot]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; simp at hx
    · intro x b hx; simp at hx
    · intro u hu; simp at hu
    · intro hp; simp at hp
  | @down S a cs c hsub hc ih =>
    have hv := hsub.pt hT
    have hne : cs ≠ [] := List.ne_nil_of_mem hc
    have hp := pt_internal_pred hv hne
    obtain ⟨p, l⟩ := a
    simp only [GTree.label_node] at ih hp
    interval_cases p
    · rcases shape_R hv with ⟨x, T', rfl, hx, rfl, hl, -⟩ | ⟨u, T', rfl, hnv, hu, rfl, hl, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl]; exact inv_P fun y hy hyx => absurd hyx (hx.2 y hy)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl]; exact inv_Chk (fun y hy => absurd hy (hnv y)) (Or.inl hu)
    · obtain ⟨x, rfl, hx, h⟩ := shape_P hv
      have hP := ih.1 x rfl
      have key : ∀ b : Cst A, Inv (⟨1, [.var x]⟩ :: S) ⟨2, [.var x, b]⟩ := by
        intro b
        refine inv_A fun y hy hyx => ?_
        rcases hyx with hyx | rfl
        · exact List.mem_cons_of_mem _ (hP y hy hyx)
        · exact List.mem_cons_self
      rcases h with ⟨-, b, T', -, rfl, hl, -⟩ | ⟨-, T1, T2, rfl, hl1, hl2, -, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl]; exact key b
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl1]; exact key _
        · rw [hl2]; exact key _
    · rcases shape_A hv with ⟨x, y, b, T', -, rfl, hs, rfl, hl, -⟩ |
        ⟨x, u, b, T', -, rfl, hlast, hu, rfl, hl, -⟩ | ⟨cc, x, n, rfl, -, rfl⟩
      · have hA := ih.2.1 x b rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl]
          refine inv_P fun w hw hwy => List.mem_cons_of_mem _ (hA w hw ?_)
          rcases qsucc_prec hwf hs hw hwy with rfl | h
          · exact Or.inr rfl
          · exact Or.inl h
      · have hA := ih.2.1 x b rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl]
          refine inv_Chk (fun w hw => List.mem_cons_of_mem _ (hA w hw ?_)) (Or.inl hu)
          rcases qlast_prec hwf hlast hw with rfl | h
          · exact Or.inr rfl
          · exact Or.inl h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact inv_of_edb (by simp)
    · rcases shape_Chk hv with ⟨cc, u, T1, T2, rfl, -, -, rfl, hl1, hl2, -, -⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hall, hst⟩ := ih.2.2.1 _ rfl
        have hst' : HasStart (⟨3, [.cl cc]⟩ :: S) := by
          rcases hst with hst | hst
          · exact ⟨_, hst, List.mem_cons_self⟩
          · exact hst.cons _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl1]; exact inv_456 (by simp) (hall.cons _) hst'
        · rw [hl2]; exact inv_Chk (hall.cons _) (Or.inr hst')
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact inv_of_edb (by simp)
    · obtain ⟨hall, hst⟩ := ih.2.2.2 (by simp)
      obtain ⟨cc, x, n, T', rfl, -, rfl, hl, -⟩ := shape_Sat hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact inv_of_edb (by simp)
      · rw [hl]; exact inv_456 (by simp) (hall.cons _) (hst.cons _)
    · obtain ⟨hall, hst⟩ := ih.2.2.2 (by simp)
      rcases shape_Sc hv with ⟨cc, x, n, u, T', rfl, -, -, rfl, hl, -⟩ |
        ⟨cc, x, n, u, T1, T2, rfl, -, -, rfl, hl1, hl2, -, -⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact inv_of_edb (by simp)
        · exact inv_of_edb (by simp)
        · rw [hl]; exact inv_456 (by simp) (hall.cons _) (hst.cons _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact inv_of_edb (by simp)
        · rw [hl1]; exact inv_A fun y hy _ => (hall.cons _) y hy
        · rw [hl2]; exact inv_456 (by simp) (hall.cons _) (hst.cons _)
    · obtain ⟨hall, hst⟩ := ih.2.2.2 (by simp)
      rcases shape_Sd hv with ⟨cc, x, n, u, T', rfl, -, -, rfl, hl, -⟩ | ⟨cc, rfl, -, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact inv_of_edb (by simp)
        · exact inv_of_edb (by simp)
        · rw [hl]; exact inv_456 (by simp) (hall.cons _) (hst.cons _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact inv_of_edb (by simp)

/-- **Step 1.** The `A`-child of a witness step (rule `r14`) is derived by the cheap rule. -/
theorem witness_cheap (hwf : QsatWf A) {T : GTree (Cst A)} (hT : (absInst A).IsPT qH T)
    (hroot : T.label = ⟨0, [.s]⟩) (hn : GNonRec T) {S : List (GFact (Cst A))}
    {l : List (Cst A)} {d T1 T2 : GTree (Cst A)} (h : SubAt T S (.node ⟨5, l⟩ [d, T1, T2]))
    (hl1 : T1.label.pred = 2) : T1.children.length = 1 := by
  have hinv := inv_all hwf hT hroot h
  obtain ⟨hall, hst⟩ := hinv.2.2.2 (by simp)
  have hctx := h.ctx hn
  have hT1 := (h.pt hT)
  have hT1' : (absInst A).IsPT qH T1 := by
    cases hT1 with
    | step _ _ _ _ _ _ _ _ _ hch => exact hch T1 (by simp)
  obtain ⟨⟨p, l1⟩, cs1⟩ := T1
  simp only [GTree.label_node] at hl1
  subst hl1
  have hocc : ∀ g ∈ cs1, ∀ b, GOccurs b g → GOccurs b (.node ⟨5, l⟩ [d, .node ⟨2, l1⟩ cs1, T2]) :=
    fun g hg b hb => .child b _ _ (.node ⟨2, l1⟩ cs1) (by simp) (.child b ⟨2, l1⟩ cs1 g hg hb)
  rcases shape_A hT1' with ⟨x, y, b, T', -, rfl, hs, rfl, hl, -⟩ |
    ⟨x, u, b, T', -, rfl, hlast, hu, rfl, hl, -⟩ | ⟨cc, x, n, rfl, -, rfl⟩
  · exfalso
    exact hctx _ (hall y hs.2.1) (hocc T' (by simp) _ (hl ▸ GOccurs.label_self T'))
  · exfalso
    obtain ⟨u0, hu0, hm⟩ := hst
    rw [clStart_unique hu0 hu] at hm
    exact hctx _ hm (hocc T' (by simp) _ (hl ▸ GOccurs.label_self T'))
  · rfl

end Hard
