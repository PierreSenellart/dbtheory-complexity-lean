import Proof.HFwd2

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem occWF [Finite A] : WellFounded (fun p q : A × Bool => OLt q.1 q.2 p.1 p.2) := by
  have : IsTrans (A × Bool) (fun p q => OLt q.1 q.2 p.1 p.2) :=
    ⟨fun _ _ _ h1 h2 => olt_trans h2 h1⟩
  have : Std.Irrefl (fun p q : A × Bool => OLt q.1 q.2 p.1 p.2) := ⟨fun p => olt_irrefl _ _⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem sd_exists [Finite A] (hwf : QsatWf A) {c : A} (hc : IsCl c) :
    ∀ x n, IsOcc c x n → ∃ T, SdOK c (.oc c x n) T := by
  suffices h : ∀ p : A × Bool, IsOcc c p.1 p.2 → ∃ T, SdOK c (.oc c p.1 p.2) T from
    fun x n => h (x, n)
  intro p
  refine (occWF (A := A)).induction
    (C := fun p => IsOcc c p.1 p.2 → ∃ T, SdOK c (.oc c p.1 p.2) T) p ?_
  intro p ih
  · intro hocc
    obtain ⟨u', hnext⟩ := ocNext_exists hocc
    rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, hmax⟩
    · obtain ⟨T', hT'⟩ := ih (x', n') hs.2.2.1 hs.2.1
      exact ⟨_, sd_step hwf hocc (Or.inl ⟨x', n', rfl, hs⟩) hT'⟩
    · exact ⟨_, sd_step hwf hocc (Or.inr ⟨rfl, hmax⟩) (sd_end hwf hc)⟩

theorem sd_exists' [Finite A] (hwf : QsatWf A) {c x : A} {n : Bool} (hocc : IsOcc c x n)
    {u : Cst A} (hnext : OcNext c x n u) : ∃ T, SdOK c u T := by
  rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, -⟩
  · exact sd_exists hwf hocc.1 x' n' hs.2.1
  · exact ⟨_, sd_end hwf hocc.1⟩

def ScL (τ : A → Prop) (c : A) (u : Cst A) (b : GFact (Cst A)) : Prop :=
  (∃ y m, GeU c u y m ∧ (b = ⟨5, [.oc c y m]⟩ ∨ b = ⟨6, [.oc c y m]⟩)) ∨ b = ⟨6, [.cl c]⟩ ∨
    10 ≤ b.pred ∨ WitOK τ b

def ScOK (τ : A → Prop) (c : A) (u : Cst A) (T : GTree (Cst A)) : Prop :=
  (absInst A).IsPT qH T ∧ T.label = ⟨5, [u]⟩ ∧ GNonRec T ∧ (∀ b, GOccurs b T → ScL τ c u b) ∧
    (∀ g, HDb g → T.leaves.count g = if Key c u g then 1 else 0)

theorem geU_mono {c x : A} {n : Bool} {u' : Cst A} (hnext : OcNext c x n u') {y : A} {m : Bool}
    (h : GeU c u' y m) : GeU c (.oc c x n) y m := by
  rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, -⟩
  · exact geU_oc.mpr (Or.inl (olt_of_succ_ge hs (geU_oc.mp h)))
  · exact absurd h geU_cl

theorem not_geU_self {c x : A} {n : Bool} {u' : Cst A} (hnext : OcNext c x n u') :
    ¬ GeU c u' x n := by
  rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, -⟩
  · intro h; exact olt_irrefl x n (olt_of_succ_ge hs (geU_oc.mp h))
  · exact geU_cl

theorem sc_witness_step (hwf : QsatWf A) {τ : A → Prop} {c x : A} {n : Bool}
    (hlit : LitTrue τ c x n) {u' : Cst A} (hnext : OcNext c x n u') {T' : GTree (Cst A)}
    (hT' : SdOK c u' T') :
    ScOK τ c (.oc c x n) (.node ⟨5, [.oc c x n]⟩
      [.node ⟨19, [.oc c x n, .var x, bn n, u']⟩ [],
       .node ⟨2, [.var x, bn n]⟩ [.node ⟨20, [.oc c x n, .var x, bn n]⟩ [] ], T']) := by
  have hocc := hlit.1
  obtain ⟨hpt, hl, hnr, hlab, hcnt⟩ := hT'
  have h19 : HDb (⟨19, [.oc c x n, .var x, bn n, u']⟩ : GFact (Cst A)) := .oc c x n u' hocc hnext
  have h20 : HDb (⟨20, [.oc c x n, .var x, bn n]⟩ : GFact (Cst A)) := .ocw c x n hocc
  let h : ℕ → Cst A := fun v => if v = 8 then .oc c x n else if v = 1 then .var x
    else if v = 6 then bn n else u'
  have hW : (absInst A).IsPT qH
      (.node ⟨2, [.var x, bn n]⟩ [.node ⟨20, [.oc c x n, .var x, bn n]⟩ [] ]) := by
    refine .step _ _ r17 h ⟨har2, ?_⟩ (by simp) r17_mem (by simp [ginst, r17, h])
      (by simp [ginst, r17, h]) ?_
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact inDom_var hocc.2.1
      · exact inDom_bn hocc.2.1 n
    · intro t ht; simp at ht; subst ht; exact pt_leaf h20
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine .step _ _ r14 h ⟨har5, by simpa using inDom_oc hocc⟩ (by simp) r14_mem
      (by simp [ginst, r14, h]) ?_ ?_
    · simp [ginst, r14, h, hl]
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact pt_leaf h19
      · exact hW
      · exact hpt
  · refine .node _ _ ?_ ?_
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf]; simp
      · rw [occ_node]; simp [occ_leaf]
      · intro ho
        rcases hlab _ ho with ⟨y, m, -, he⟩ | he | he <;> simp at he
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact nonrec_leaf _
      · refine .node _ _ ?_ ?_
        · intro t ht; simp at ht; subst ht; rw [occ_leaf]; simp
        · intro t ht; simp at ht; subst ht; exact nonrec_leaf _
      · exact hnr
  · intro b hb
    rw [occ_node] at hb
    rcases hb with rfl | ⟨t, ht, hb⟩
    · exact Or.inl ⟨x, n, geU_oc.mpr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf] at hb; subst hb; exact Or.inr (Or.inr (Or.inl (by simp)))
      · rw [occ_node] at hb
        rcases hb with rfl | ⟨t, ht, hb⟩
        · exact Or.inr (Or.inr (Or.inr ⟨x, n, rfl, hocc.2.1, litTrue_bn hlit⟩))
        · simp at ht; subst ht; rw [occ_leaf] at hb; subst hb
          exact Or.inr (Or.inr (Or.inl (by simp)))
      · rcases hlab b hb with ⟨y, m, hgu, rfl⟩ | h | h
        · exact Or.inl ⟨y, m, geU_mono hnext hgu, Or.inr rfl⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      hcnt g hg, ← add_assoc]
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf]
    rw [leaf_eq_iff hwf h19 hg, leaf_eq_iff hwf h20 hg]
    refine ind3 (key_step hwf hnext hg) ?_ ?_ ?_
    · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩; rw [h1] at h2; simp at h2
    · rintro ⟨⟨-, hh⟩, hk⟩; exact key_excl hnext hh hk
    · rintro ⟨⟨-, hh⟩, hk⟩; exact key_excl hnext hh hk

theorem sc_skip_step (hwf : QsatWf A) {τ : A → Prop} {c x : A} {n : Bool}
    (hocc : IsOcc c x n) {u' : Cst A} (hnext : OcNext c x n u') {T' : GTree (Cst A)}
    (hT' : ScOK τ c u' T') :
    ScOK τ c (.oc c x n) (.node ⟨5, [.oc c x n]⟩
      [.node ⟨19, [.oc c x n, .var x, bn n, u']⟩ [],
       .node ⟨20, [.oc c x n, .var x, bn n]⟩ [], T']) := by
  obtain ⟨hpt, hl, hnr, hlab, hcnt⟩ := hT'
  have h19 : HDb (⟨19, [.oc c x n, .var x, bn n, u']⟩ : GFact (Cst A)) := .oc c x n u' hocc hnext
  have h20 : HDb (⟨20, [.oc c x n, .var x, bn n]⟩ : GFact (Cst A)) := .ocw c x n hocc
  let h : ℕ → Cst A := fun v => if v = 8 then .oc c x n else if v = 1 then .var x
    else if v = 6 then bn n else u'
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · refine .step _ _ r13 h ⟨har5, by simpa using inDom_oc hocc⟩ (by simp) r13_mem
      (by simp [ginst, r13, h]) ?_ ?_
    · simp [ginst, r13, h, hl]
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
        rcases hlab _ ho with ⟨y, m, hgu, he | he⟩ | he | he | ⟨w, k, he, -⟩
        · simp only [GFact.mk.injEq, List.cons.injEq, Cst.oc.injEq, true_and, and_true] at he
          obtain ⟨rfl, rfl⟩ := he
          exact not_geU_self hnext hgu
        all_goals simp at he
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact nonrec_leaf _
      · exact nonrec_leaf _
      · exact hnr
  · intro b hb
    rw [occ_node] at hb
    rcases hb with rfl | ⟨t, ht, hb⟩
    · exact Or.inl ⟨x, n, geU_oc.mpr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · rw [occ_leaf] at hb; subst hb; exact Or.inr (Or.inr (Or.inl (by simp)))
      · rw [occ_leaf] at hb; subst hb; exact Or.inr (Or.inr (Or.inl (by simp)))
      · rcases hlab b hb with ⟨y, m, hgu, hh⟩ | h | h | h
        · exact Or.inl ⟨y, m, geU_mono hnext hgu, hh⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
  · intro g hg
    rw [count_node _ _ (by simp)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, count_leaf,
      hcnt g hg, ← add_assoc]
    rw [leaf_eq_iff hwf h19 hg, leaf_eq_iff hwf h20 hg]
    refine ind3 (key_step hwf hnext hg) ?_ ?_ ?_
    · rintro ⟨⟨h1, -⟩, ⟨h2, -⟩⟩; rw [h1] at h2; simp at h2
    · rintro ⟨⟨-, hh⟩, hk⟩; exact key_excl hnext hh hk
    · rintro ⟨⟨-, hh⟩, hk⟩; exact key_excl hnext hh hk

theorem sc_exists [Finite A] (hwf : QsatWf A) (τ : A → Prop) {c : A} :
    ∀ x n, IsOcc c x n → (∃ y m, OLe x n y m ∧ LitTrue τ c y m) →
      ∃ T, ScOK τ c (.oc c x n) T := by
  suffices h : ∀ p : A × Bool, IsOcc c p.1 p.2 → (∃ y m, OLe p.1 p.2 y m ∧ LitTrue τ c y m) →
      ∃ T, ScOK τ c (.oc c p.1 p.2) T from fun x n => h (x, n)
  intro p
  refine (occWF (A := A)).induction (C := fun p => IsOcc c p.1 p.2 →
    (∃ y m, OLe p.1 p.2 y m ∧ LitTrue τ c y m) → ∃ T, ScOK τ c (.oc c p.1 p.2) T) p ?_
  intro p ih
  · obtain ⟨x, n⟩ := p
    intro hocc ⟨y, m, hle, hlit⟩
    obtain ⟨u', hnext⟩ := ocNext_exists hocc
    by_cases hx : LitTrue τ c x n
    · obtain ⟨T', hT'⟩ := sd_exists' hwf hocc hnext
      exact ⟨_, sc_witness_step hwf hx hnext hT'⟩
    · have hlt : OLt x n y m := by
        rcases hle with h | ⟨rfl, rfl⟩
        · exact h
        · exact absurd hlit hx
      rcases hnext with ⟨x', n', rfl, hs⟩ | ⟨rfl, hmax⟩
      · have hle' : OLe x' n' y m := by
          by_contra hne
          unfold OLe at hne
          push Not at hne
          rcases olt_total (fun h => hne.2 h.1 h.2) with h | h
          · exact hne.1 h
          · exact hs.2.2.2 y m hlit.1 hlt h
        obtain ⟨T', hT'⟩ := ih (x', n') hs.2.2.1 hs.2.1 ⟨y, m, hle', hlit⟩
        exact ⟨_, sc_skip_step hwf hocc (Or.inl ⟨x', n', rfl, hs⟩) hT'⟩
      · exact absurd hlt (hmax.2 y m hlit.1)

end Hard
