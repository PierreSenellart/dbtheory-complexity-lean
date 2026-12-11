import Proof.HStep3

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

/-- The valuation read off a list of ancestors. -/
def tauS (S : List (GFact (Cst A))) : A → Prop := fun w => (⟨2, [.var w, .o]⟩ : GFact (Cst A)) ∈ S

def Assigned (S : List (GFact (Cst A))) (w : A) : Prop :=
  (⟨2, [.var w, .z]⟩ : GFact (Cst A)) ∈ S ∨ (⟨2, [.var w, .o]⟩ : GFact (Cst A)) ∈ S

theorem ctx_child {S : List (GFact (Cst A))} {a : GFact (Cst A)} {cs : List (GTree (Cst A))}
    (h : ∀ b ∈ S, ¬ GOccurs b (.node a cs)) {c : GTree (Cst A)} (hc : c ∈ cs) :
    ∀ b ∈ S, ¬ GOccurs b c := fun b hb ho => h b hb (.child b a cs c hc ho)

/-- E0': the scan of the occurrences of a clause finds a witness. -/
theorem sc_witness : ∀ v : GTree (Cst A), (absInst A).IsPT qH v → ∀ (S : List (GFact (Cst A)))
    (c x : A) (n : Bool), (∀ b ∈ S, ¬ GOccurs b v) → v.label = ⟨5, [.oc c x n]⟩ →
    ∃ x' n', IsOcc c x' n' ∧ (⟨2, [.var x', bn n']⟩ : GFact (Cst A)) ∉ S := by
  refine GTree.ind ?_
  intro a cs ih hv S c x n hctx hl
  simp only [GTree.label_node] at hl
  subst hl
  rcases shape_Sc hv with ⟨cc, x1, n1, u, ⟨g, cs'⟩, he, hocc, hnext, rfl, hl, hT'⟩ |
    ⟨cc, x1, n1, u, T1, T2, he, hocc, hnext, rfl, hl1, hl2, -, -⟩
  · simp only [List.cons.injEq, Cst.oc.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp only [GTree.label_node] at hl; subst hl
    rcases hnext with ⟨x', n', rfl, -⟩ | ⟨rfl, -⟩
    · exact ih _ (by simp) hT' S c x' n' (ctx_child hctx (by simp)) rfl
    · exfalso
      rcases shape_Sc hT' with ⟨_, _, _, _, _, he, _⟩ | ⟨_, _, _, _, _, _, he, _⟩ <;> simp at he
  · simp only [List.cons.injEq, Cst.oc.injEq, and_true] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨_, _, hocc, fun hm => hctx _ hm ?_⟩
    rw [← hl1]
    exact GOccurs.child_label (by simp)

theorem clause_sat {S : List (GFact (Cst A))} {c : A}
    (hass : ∀ w, IsQVar w → Assigned S w)
    (h : ∃ x' n', IsOcc c x' n' ∧ (⟨2, [.var x', bn n']⟩ : GFact (Cst A)) ∉ S) :
    ∃ x : A, IsQVar x ∧
      ((RelMap qsPosIn ![c, x] ∧ tauS S x) ∨ (RelMap qsNegIn ![c, x] ∧ ¬ tauS S x)) := by
  obtain ⟨x, n, ⟨-, hv, hlit⟩, hnot⟩ := h
  refine ⟨x, hv, ?_⟩
  cases n
  · left
    refine ⟨by simpa [Lit] using hlit, ?_⟩
    rcases hass x hv with h | h
    · exact absurd h (by simpa [bn] using hnot)
    · exact h
  · right
    exact ⟨by simpa [Lit] using hlit, by simpa [bn, tauS] using hnot⟩

/-- E1: the chain of clause checks. -/
theorem chk_sat : ∀ v : GTree (Cst A), (absInst A).IsPT qH v → ∀ (S : List (GFact (Cst A)))
    (u : Cst A), (∀ b ∈ S, ¬ GOccurs b v) → (∀ w, IsQVar w → Assigned S w) →
    v.label = ⟨3, [u]⟩ → ∀ d, IsCl d → (∃ c, u = .cl c ∧ c ≤ d) →
    ∃ x : A, IsQVar x ∧
      ((RelMap qsPosIn ![d, x] ∧ tauS S x) ∨ (RelMap qsNegIn ![d, x] ∧ ¬ tauS S x)) := by
  refine GTree.ind ?_
  intro a cs ih hv S u hctx hass hl d hd hcd
  simp only [GTree.label_node] at hl
  subst hl
  rcases shape_Chk hv with ⟨cc, u', ⟨g1, cs1⟩, ⟨g2, cs2⟩, he, hcl, hnext, rfl, hl1, hl2, h1, h2⟩ |
    ⟨he, rfl⟩
  · simp only [List.cons.injEq, and_true] at he
    subst he
    obtain ⟨c, hce, hcd⟩ := hcd
    simp only [Cst.cl.injEq] at hce
    subst hce
    simp only [GTree.label_node] at hl1 hl2
    subst hl1 hl2
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · refine clause_sat hass ?_
      obtain ⟨cc', x, n, T', he', hfirst, rfl, hl', hT'⟩ := shape_Sat h1
      simp only [List.cons.injEq, Cst.cl.injEq, and_true] at he'
      subst he'
      have hc1 := ctx_child hctx (c := .node ⟨4, [.cl cc]⟩
        [.node ⟨18, [.cl cc, .oc cc x n]⟩ [], T']) (by simp)
      have hc2 := ctx_child hc1 (c := T') (by simp)
      exact sc_witness T' hT' S cc x n hc2 hl'
    · rcases hnext with ⟨d', rfl, hs⟩ | ⟨rfl, hmax⟩
      · exact ih _ (by simp) h2 S _ (ctx_child hctx (by simp)) hass rfl d hd
          ⟨d', rfl, hs.2.2.2 d hd hlt⟩
      · exact absurd (hmax.2 d hd) (not_le.mpr hlt)
  · simp only [List.cons.injEq, and_true] at he
    subst he
    obtain ⟨c, hce, -⟩ := hcd
    simp at hce

end Hard

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

def Dx (x : A) : A → Prop := fun w => IsQVar w ∧ QPrec w x

theorem tauS_upd {S : List (GFact (Cst A))} {x : A} {b : Cst A}
    (hS : ∀ w b', (⟨2, [.var w, b']⟩ : GFact (Cst A)) ∈ S → w ≠ x) :
    tauS ((⟨2, [.var x, b]⟩ : GFact (Cst A)) :: ⟨1, [.var x]⟩ :: S) =
      qUpd (tauS S) x (decide (b = .o)) := by
  funext w
  apply propext
  by_cases hw : w = x
  · subst hw
    have : ¬ (⟨2, [.var w, .o]⟩ : GFact (Cst A)) ∈ S := fun h => hS _ _ h rfl
    simp [tauS, qUpd, this, eq_comm]
  · simp [tauS, qUpd, hw]

theorem e2 [Finite A] (hwf : QsatWf A) {T : GTree (Cst A)} (hT : (absInst A).IsPT qH T)
    (hroot : T.label = ⟨0, [.s]⟩) (hn : GNonRec T) (hbag : (absInst A).BagEq T) :
    ∀ v : GTree (Cst A), ∀ S, SubAt T S v →
      (∀ x, v.label = ⟨1, [.var x]⟩ → (∀ w, IsQVar w → QPrec w x → Assigned S w) →
        (∀ w b, (⟨2, [.var w, b]⟩ : GFact (Cst A)) ∈ S → QPrec w x) →
        QsatWins (Dx x) (tauS S)) ∧
      (∀ x b, v.label = ⟨2, [.var x, b]⟩ → v.children.length = 2 →
        (∀ w, IsQVar w → QPrec w x → Assigned S w) →
        (∀ w b', (⟨2, [.var w, b']⟩ : GFact (Cst A)) ∈ S → QPrec w x) →
        QsatWins (qAdd (Dx x) x) (tauS (v.label :: S))) := by
  refine GTree.ind ?_
  intro a cs ih S hsub
  have hv := hsub.pt hT
  refine ⟨?_, ?_⟩
  · intro x hl hass hS
    simp only [GTree.label_node] at hl
    subst hl
    have hnc := no_cheap hwf hT hroot hn hbag (x := x) ?_ hsub
    rotate_left
    · obtain ⟨x', he, hx', -⟩ := shape_P hv
      simp only [List.cons.injEq, Cst.var.injEq, and_true] at he
      exact he ▸ hx'
    obtain ⟨x', he, hx, h⟩ := shape_P hv
    simp only [List.cons.injEq, Cst.var.injEq, and_true] at he
    subst he
    have hleast : QLeast (Dx x) x :=
      ⟨hx, fun h => hwf.irrefl x h.2, fun y hy hD hyx => hD ⟨hy, hyx⟩⟩
    have hS' : ∀ w b', (⟨2, [.var w, b']⟩ : GFact (Cst A)) ∈ S → w ≠ x :=
      fun w b' hm hwx => hwf.irrefl x (hwx ▸ hS w b' hm)
    have hchild : ∀ c ∈ cs, ∀ b, c.label = ⟨2, [.var x, b]⟩ →
        QsatWins (qAdd (Dx x) x) (qUpd (tauS S) x (decide (b = .o))) := by
      intro c hc b hl
      have hlen : c.children.length = 2 := by
        rcases A_len ((hsub.down hc).pt hT) (by rw [hl]) with h | h
        · exact absurd h (hnc c hc)
        · exact h
      have := (ih c hc (_ :: S) (hsub.down hc)).2 x b hl hlen
        (fun w hw hwx => by
          rcases hass w hw hwx with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h))
        (fun w b' hm => by
          rcases List.mem_cons.mp hm with h | h
          · simp at h
          · exact hS w b' h)
      rwa [hl, tauS_upd hS'] at this
    rcases h with ⟨hq, b, T', hb, rfl, hl, -⟩ | ⟨hq, T1, T2, rfl, hl1, hl2, -, -⟩
    · exact .ex hleast hq _ (hchild T' (by simp) b hl)
    · refine .all hleast hq fun bb => ?_
      cases bb
      · simpa using hchild T1 (by simp) .z hl1
      · simpa using hchild T2 (by simp) .o hl2
  · intro x b hl hlen hass hS
    simp only [GTree.label_node] at hl hlen
    subst hl
    rcases shape_A hv with ⟨x', y, b', T', hb, he, hs, rfl, hl, -⟩ |
      ⟨x', u, b', T', hb, he, hlast, hu, rfl, hl, hT'⟩ | ⟨cc, x', n, he, -, rfl⟩
    · simp only [List.cons.injEq, Cst.var.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      have hD : Dx y = qAdd (Dx x) x := by
        funext w; apply propext
        simp only [Dx, qAdd]
        constructor
        · rintro ⟨hw, hwy⟩
          rcases qsucc_prec hwf hs hw hwy with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hw, h⟩
        · rintro (rfl | ⟨hw, hwx⟩)
          · exact ⟨hs.1, hs.2.2.1⟩
          · exact ⟨hw, hwf.trans _ _ _ hwx hs.2.2.1⟩
      have := (ih T' (by simp) (_ :: S) (hsub.down (by simp))).1 y hl
        (fun w hw hwy => by
          rcases qsucc_prec hwf hs hw hwy with rfl | h
          · rcases hb with rfl | rfl
            · exact Or.inl List.mem_cons_self
            · exact Or.inr List.mem_cons_self
          · rcases hass w hw h with h | h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr (List.mem_cons_of_mem _ h))
        (fun w b'' hm => by
          rcases List.mem_cons.mp hm with h | h
          · simp only [GFact.mk.injEq, List.cons.injEq, Cst.var.injEq, and_true, true_and] at h
            rw [h.1]; exact hs.2.2.1
          · exact hwf.trans _ _ _ (hS w b'' h) hs.2.2.1)
      rwa [hD] at this
    · simp only [List.cons.injEq, Cst.var.injEq, and_true] at he
      obtain ⟨rfl, rfl⟩ := he
      have hsub' := hsub.down (c := T') (by simp)
      have hass' : ∀ w, IsQVar w → Assigned (⟨2, [.var x, b]⟩ :: S) w := by
        intro w hw
        rcases qlast_prec hwf hlast hw with rfl | h
        · rcases hb with rfl | rfl
          · exact Or.inl List.mem_cons_self
          · exact Or.inr List.mem_cons_self
        · rcases hass w hw h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      refine .leaf (fun w hw => ?_) (fun d hd => ?_)
      · rcases qlast_prec hwf hlast hw with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨hw, h⟩
      · refine chk_sat T' hT' _ u (hsub'.ctx hn) hass' hl d hd ?_
        rcases hu with ⟨c, rfl, hc⟩ | ⟨rfl, hno⟩
        · exact ⟨c, rfl, hc.2 d hd⟩
        · exact absurd hd (hno d)
    · simp at hlen

/-- **The `⇐` direction of the abstract correctness.** -/
theorem back [Finite A] (hwf : QsatWf A) (hY : (absInst A).Yes qH) :
    QsatWins (fun _ : A => False) (fun _ : A => False) := by
  obtain ⟨t, ht, T, hT, hroot, hn, hbag⟩ := hY
  simp only [absInst] at ht
  subst ht
  have hroot' : T.label = ⟨0, [.s]⟩ := hroot
  have hτ : tauS ([⟨0, [.s]⟩] : List (GFact (Cst A))) = fun _ => False := by
    funext w; simp [tauS]
  obtain ⟨a, cs⟩ := T
  simp only [GTree.label_node] at hroot'
  subst hroot'
  rcases shape_R hT with ⟨x1, T', -, hx1, rfl, hl, -⟩ | ⟨u, T', -, hnv, hu, rfl, hl, hT'⟩
  · have hsub : SubAt (.node ⟨0, [.s]⟩ [.node ⟨10, [.s, .var x1]⟩ [], T']) [⟨0, [.s]⟩] T' :=
      SubAt.root.down (by simp)
    have := (e2 hwf hT rfl hn hbag T' _ hsub).1 x1 hl
      (fun w hw hwx => absurd hwx (hx1.2 w hw)) (fun w b hm => by simp at hm)
    have hD : Dx x1 = fun _ => False := by
      funext w; apply propext
      exact ⟨fun ⟨hw, hwx⟩ => hx1.2 w hw hwx, False.elim⟩
    rwa [hD, hτ] at this
  · have hsub : SubAt (.node ⟨0, [.s]⟩ [.node ⟨11, [.s, u]⟩ [], T']) [⟨0, [.s]⟩] T' :=
      SubAt.root.down (by simp)
    refine .leaf (fun x hx => absurd hx (hnv x)) ?_
    rw [← hτ]
    intro d hd
    refine chk_sat T' hT' _ u (hsub.ctx hn) (fun w hw => absurd hw (hnv w)) hl d hd ?_
    rcases hu with ⟨c, rfl, hc⟩ | ⟨rfl, hno⟩
    · exact ⟨c, rfl, hc.2 d hd⟩
    · exact absurd hd (hno d)

end Hard
