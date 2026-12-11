import Proof.Green.Basic

/-!
# (B1): from a green graph to a swarm (Lemma 32(ii) of the paper)

The swarm `E'` is the green graph plus, for every level-1 rule and every pair of green edges
matching its left hand side, a fresh vertex with the two red witnesses (one stage of chase).
We prove it satisfies the rules under abstract hypotheses on the list `P` of level-1 rules,
then check the hypotheses for `precompile T`.
-/

set_option linter.unusedSectionVars false

namespace Green

open Spider CQ3

variable {V : Type} (G : GG V) (P : List Rule)

/-- The green spider selected in an event. -/
def sel (b : Bool) (f : Q1) : Sp := ⟨.green, if b then f.I else none, none⟩

/-- Events: a rule, the shapes of the two green arguments, the two free vertices. -/
abbrev Ev : Type := {ρ // ρ ∈ P} × Bool × Bool × V × V

/-- The event happens in `G`. -/
def EvOK (ev : Ev P (V := V)) : Prop :=
  ∃ w, G (sel ev.2.1 ev.1.1.f1).up (ed ev.1.1.amp w ev.2.2.2.1).1 (ed ev.1.1.amp w ev.2.2.2.1).2 ∧
    G (sel ev.2.2.1 ev.1.1.f2).up (ed ev.1.1.amp w ev.2.2.2.2).1 (ed ev.1.1.amp w ev.2.2.2.2).2

abbrev W : Type := V ⊕ Ev P (V := V)

/-- The swarm. -/
def E' (S : Sp) (x y : W P (V := V)) : Prop :=
  (S.col = .green ∧ S.lo = none ∧ ∃ a b, x = .inl a ∧ y = .inl b ∧ G S.up a b) ∨
  (∃ ev : Ev P, EvOK G P ev ∧
    ((S = app ev.1.1.f1 (sel ev.2.1 ev.1.1.f1) ∧
        (x, y) = ed ev.1.1.amp (.inr ev) (.inl ev.2.2.2.1)) ∨
     (S = app ev.1.1.f2 (sel ev.2.2.1 ev.1.1.f2) ∧
        (x, y) = ed ev.1.1.amp (.inr ev) (.inl ev.2.2.2.2))))

/-- Two rules simulating the two sides of one green graph rule. -/
def Partner (ρ ρ' : Rule) : Prop :=
  ρ.amp = ρ'.amp ∧ ρ.f1.J = ρ'.f1.J ∧ ρ.f1.I ≠ ρ'.f1.I ∧ ρ.f2.I ≠ ρ'.f2.I ∧
    ∀ u u' w, G ρ.f1.I (ed ρ.amp w u).1 (ed ρ.amp w u).2 → G ρ.f2.I (ed ρ.amp w u').1 (ed ρ.amp w u').2 →
      ∃ w', G ρ'.f1.I (ed ρ.amp w' u).1 (ed ρ.amp w' u).2 ∧
        G ρ'.f2.I (ed ρ.amp w' u').1 (ed ρ.amp w' u').2

/-- The hypotheses on `P` (relative to `G`). -/
structure Hyp : Prop where
  h3 : ∀ x y, ¬ G (some 3) x y
  p1 : ∀ ρ ∈ P, ρ.f2.J ≠ none
  p2 : ∀ ρ ∈ P, ∀ ρ' ∈ P, ρ.f2.J ≠ ρ'.f1.J
  p3 : ∀ ρ ∈ P, ∀ ρ' ∈ P, ρ.f2.J = ρ'.f2.J → ρ = ρ' ∨ Partner G ρ ρ'
  p5 : ∀ ρ ∈ P, ρ.f1.J = none → ρ.f1.I = some 3
  p6 : ∀ ρ ∈ P, ρ.f2.I ≠ some 3

variable {G P}

theorem appl_sel (b : Bool) (f : Q1) : appl f (sel b f) := by
  refine ⟨?_, Or.inl rfl⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem odiff_odiff {u i : Option ℕ} (h : osub u i) : odiff i (odiff i u) = u := by
  rcases h with rfl | rfl
  · cases i <;> rfl
  · cases u <;> rfl

theorem app_app {f : Q1} {S : Sp} (h : appl f S) : app f (app f S) = S := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, u, l⟩ := S
  simp only [app, Color.flip_flip, odiff_odiff h1, odiff_odiff h2]

theorem genuine {f f' : Q1} {S : Sp} (h' : appl f' (app f S)) (h : appl f S) (hne : f'.I ≠ f.I) :
    S.up = f.I := by
  rcases h.1 with h1 | h1
  · have := h'.1
    simp only [app, odiff, h1, osub] at this
    rcases this with h2 | h2
    · rw [h1, h2]
    · exact absurd h2.symm hne
  · exact h1

theorem ed_inj' {X : Type} {amp : Bool} {w w' u u' : X} (h : ed amp w u = ed amp w' u') :
    w = w' ∧ u = u' := by
  cases amp
  · simp only [ed, Bool.false_eq_true, if_false, Prod.mk.injEq] at h; exact h
  · simp only [ed, if_true, Prod.mk.injEq] at h; exact ⟨h.2, h.1⟩

theorem sel_col (b : Bool) (f : Q1) : (sel b f).col = .green := rfl

theorem red_col (f : Q1) (b : Bool) : (app f (sel b f)).col = .red := rfl

theorem sel_of_appl {f : Q1} {S : Sp} (h : appl f S) (hc : S.col = .green) (hl : S.lo = none) :
    sel S.up.isSome f = S := by
  obtain ⟨c, u, l⟩ := S
  simp only at hc hl; subst hc hl
  rcases h.1 with h1 | h1 <;> simp only at h1 <;> subst h1
  · rfl
  · cases f with
    | mk I J => cases I <;> rfl

/-- `ed` with different `amp` and the shared vertex on the fresh side. -/
theorem ed_amp_eq {X Y : Type} {amp amp' : Bool} {w : X ⊕ Y} {u : X ⊕ Y} {e : Y} {p : X}
    (h : ed amp' w u = ed amp (.inr e) (.inl p)) :
    (amp = amp' ∧ w = .inr e ∧ u = .inl p) ∨ (w = .inl p ∧ u = .inr e) := by
  cases amp <;> cases amp' <;> simp only [ed, Bool.false_eq_true, if_false, if_true,
    Prod.mk.injEq] at h
  · exact Or.inl ⟨rfl, h.1, h.2⟩
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.1, h.2⟩
  · exact Or.inl ⟨rfl, h.2, h.1⟩

theorem odiff_self (i : Option ℕ) : odiff i i = none := by cases i <;> rfl

theorem app_red_gen {f g : Q1} {b : Bool} (hup : (sel b f).up = f.I) (hJ : g.J = f.J)
    (hJs : f.J ≠ none) : app g (app f (sel b f)) = ⟨.green, g.I, none⟩ := by
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hJs
  have e1 : app f (sel b f) = ⟨.red, none, f.J⟩ := by
    unfold app
    rw [hup, odiff_self]; rfl
  rw [e1]
  simp only [app, hJ, hj, odiff]
  rfl

theorem green_edge {l : Option ℕ} {amp : Bool} {w0 p : V}
    (h : G l (ed amp w0 p).1 (ed amp w0 p).2) :
    E' G P ⟨.green, l, none⟩ (ed amp (.inl w0) (.inl p)).1 (ed amp (.inl w0) (.inl p)).2 :=
  Or.inl ⟨rfl, rfl, _, _, by cases amp <;> rfl, by cases amp <;> rfl, h⟩

theorem E'_sat (hH : Hyp G P) : ∀ ρ ∈ P, Rule.Sat (E' G P) ρ := by
  intro ρ' hρ'
  rw [sat_iff_satU]
  intro S1 S2 u u' w h1 h2 hc ha1 ha2
  rcases h1 with ⟨g1, l1, a1, b1, e1, e1', G1⟩ | ⟨ev1, ok1, r1⟩
  · -- green arguments
    rcases h2 with ⟨g2, l2, a2, b2, e2, e2', G2⟩ | ⟨ev2, ok2, r2⟩
    · have hw : ∃ w0 u0 u0', w = .inl w0 ∧ u = .inl u0 ∧ u' = .inl u0' ∧
          G S1.up (ed ρ'.amp w0 u0).1 (ed ρ'.amp w0 u0).2 ∧
          G S2.up (ed ρ'.amp w0 u0').1 (ed ρ'.amp w0 u0').2 := by
        cases hamp : ρ'.amp <;> simp only [ed, hamp] at e1 e1' e2 e2' ⊢ <;>
          simp only [Bool.false_eq_true, if_false, if_true] at e1 e1' e2 e2' ⊢
        · subst e1 e1' e2'
          obtain rfl := Sum.inl_injective e2
          exact ⟨_, _, _, rfl, rfl, rfl, G1, G2⟩
        · subst e1 e1' e2
          obtain rfl := Sum.inl_injective e2'
          exact ⟨_, _, _, rfl, rfl, rfl, G1, G2⟩
      obtain ⟨w0, u0, u0', rfl, rfl, rfl, G1', G2'⟩ := hw
      let ev : Ev P := (⟨ρ', hρ'⟩, S1.up.isSome, S2.up.isSome, u0, u0')
      have hs1 := sel_of_appl ha1 g1 l1
      have hs2 := sel_of_appl ha2 (by rw [← hc]; exact g1) l2
      have ok : EvOK G P ev := ⟨w0, by simpa [ev, hs1] using G1', by simpa [ev, hs2] using G2'⟩
      refine ⟨.inr ev, Or.inr ⟨ev, ok, Or.inl ⟨by simp [ev, hs1], rfl⟩⟩,
        Or.inr ⟨ev, ok, Or.inr ⟨by simp [ev, hs2], rfl⟩⟩⟩
    · exfalso
      rcases r2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [red_col, g1] at hc
  · -- red arguments
    have hS1red : S1.col = .red := by rcases r1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    rcases h2 with ⟨g2, -, -⟩ | ⟨ev2, ok2, r2⟩
    · exfalso; rw [← hc, hS1red] at g2; cases g2
    obtain ⟨rfl, e1⟩ : S1 = app ev1.1.1.f1 (sel ev1.2.1 ev1.1.1.f1) ∧
        ed ρ'.amp w u = ed ev1.1.1.amp (.inr ev1) (.inl ev1.2.2.2.1) := by
      rcases r1 with h | ⟨rfl, -⟩
      · exact ⟨h.1, h.2⟩
      · exfalso
        have := ha1.2
        simp only [app, sel, odiff, osub] at this
        rcases this with h | h
        · exact hH.p1 _ ev1.1.2 h
        · exact hH.p2 _ ev1.1.2 _ hρ' h
    obtain ⟨rfl, e2⟩ : S2 = app ev2.1.1.f2 (sel ev2.2.2.1 ev2.1.1.f2) ∧
        ed ρ'.amp w u' = ed ev2.1.1.amp (.inr ev2) (.inl ev2.2.2.2.2) := by
      rcases r2 with ⟨rfl, -⟩ | h
      · exfalso
        have hlo := ha2.2
        simp only [app, sel, odiff, osub] at hlo
        rcases hlo with h | h
        · have hI := hH.p5 _ ev2.1.2 h
          have hup := ha2.1
          cases hb : ev2.2.1
          · simp only [app, sel, hb, odiff, osub, hI, Bool.false_eq_true, if_false] at hup
            rcases hup with h' | h'
            · cases h'
            · exact hH.p6 _ hρ' h'.symm
          · obtain ⟨w0, G1, -⟩ := ok2
            simp only [sel, hb, hI, if_true] at G1
            exact hH.h3 _ _ G1
        · exact hH.p2 _ hρ' _ ev2.1.2 h.symm
      · exact ⟨h.1, h.2⟩
    have hJ : ev2.1.1.f2.J = ρ'.f2.J := by
      have hlo := ha2.2
      simp only [app, sel, odiff, osub] at hlo
      rcases hlo with h | h
      · exact absurd h (hH.p1 _ ev2.1.2)
      · exact h
    have hcase := hH.p3 _ ev2.1.2 _ hρ' hJ
    have hamp : ev2.1.1.amp = ρ'.amp := by
      rcases hcase with h | h
      · rw [h]
      · exact h.1
    rw [hamp] at e2
    obtain ⟨rfl, rfl⟩ := ed_inj' e2
    rcases ed_amp_eq e1 with ⟨-, hw, rfl⟩ | ⟨hw, -⟩
    · obtain rfl := Sum.inr_injective hw
      obtain ⟨w0, G1, G2⟩ := ok1
      rcases hcase with heq | hpart
      · -- the same rule: give back the green arguments
        subst heq
        refine ⟨.inl w0, ?_, ?_⟩
        · rw [app_app (appl_sel _ _)]
          exact green_edge G1
        · rw [app_app (appl_sel _ _)]
          exact green_edge G2
      · -- the partner rule: the green graph rule
        obtain ⟨-, hJ1, hI1, hI2, hsat⟩ := hpart
        have u1 := genuine ha1 (appl_sel _ _) (Ne.symm hI1)
        have u2 := genuine ha2 (appl_sel _ _) (Ne.symm hI2)
        rw [u1] at G1; rw [u2] at G2
        obtain ⟨w'', k1, k2⟩ := hsat _ _ w0 G1 G2
        have hJ1' : ev2.1.1.f1.J ≠ none := by
          intro h0
          exact hI1 ((hH.p5 _ ev2.1.2 h0).trans (hH.p5 _ hρ' (hJ1 ▸ h0)).symm)
        rw [hamp] at k1 k2
        refine ⟨.inl w'', ?_, ?_⟩
        · rw [app_red_gen u1 hJ1.symm hJ1']
          exact green_edge k1
        · rw [app_red_gen u2 hJ.symm (hH.p1 _ ev2.1.2)]
          exact green_edge k2
    · cases hw

theorem E'_noRed (hH : Hyp G P) : ¬ ∃ x y, E' G P (full .red) x y := by
  rintro ⟨x, y, ⟨hc, -⟩ | ⟨ev, ok, h | h⟩⟩
  · cases hc
  · have h1 := congrArg Sp.lo h.1
    have h2 := congrArg Sp.up h.1
    simp only [full, app, sel, odiff] at h1 h2
    have hI := hH.p5 _ ev.1.2 h1.symm
    cases hb : ev.2.1
    · simp only [hb, hI, Bool.false_eq_true, if_false] at h2; cases h2
    · obtain ⟨w0, G1, -⟩ := ok
      simp only [sel, hb, hI, if_true] at G1
      exact hH.h3 _ _ G1
  · have h1 := congrArg Sp.lo h.1
    simp only [full, app, sel, odiff] at h1
    exact hH.p1 _ ev.1.2 h1.symm

/-- **(B1), abstract form.** -/
theorem not_finLeads_of [Finite V] (hH : Hyp G P) (hg : ∃ x y, G none x y) : ¬ FinLeads P := by
  intro h
  have : Finite (W P (V := V)) := by
    have : Finite {ρ // ρ ∈ P} := List.finite_toSet P |>.to_subtype
    infer_instance
  obtain ⟨x, y, hxy⟩ := hg
  exact E'_noRed hH (h (W P (V := V)) (E' G P) (E'_sat hH)
    ⟨.inl x, .inl y, Or.inl ⟨rfl, rfl, x, y, rfl, rfl, hxy⟩⟩)

/-! ## The hypotheses for `precompile T` -/

/-- Conditions on a list of green graph rules. -/
def GoodT (T : List GRule) : Prop :=
  ∀ r ∈ T, r.l1 ≠ r.l3 ∧ r.l2 ≠ r.l4 ∧ r.l2 ≠ some 3 ∧ r.l4 ≠ some 3

theorem partner_r12 (h12 : ¬ Pattern12 G) : Partner G r1 r2 := by
  refine ⟨rfl, rfl, by simp [r1, r2], by simp [r1, r2], fun u u' w g1 g2 => ?_⟩
  exact absurd ⟨u, u', w, g1, g2⟩ h12

theorem partner_r21 (h3 : ∀ x y, ¬ G (some 3) x y) : Partner G r2 r1 := by
  refine ⟨rfl, rfl, by simp [r1, r2], by simp [r1, r2], fun u u' w g1 g2 => ?_⟩
  exact absurd g1 (h3 _ _)

theorem partner_pre {r : GRule} (hr : r.l1 ≠ r.l3 ∧ r.l2 ≠ r.l4) (hs : r.Sat G) (j : ℕ) :
    Partner G ((pre j r)[0]'(by simp [pre])) ((pre j r)[1]'(by simp [pre])) ∧
      Partner G ((pre j r)[1]'(by simp [pre])) ((pre j r)[0]'(by simp [pre])) := by
  refine ⟨⟨rfl, rfl, hr.1, hr.2, fun u u' w g1 g2 => (hs u u').1 ⟨w, g1, g2⟩⟩,
    ⟨rfl, rfl, Ne.symm hr.1, Ne.symm hr.2, fun u u' w g1 g2 => (hs u u').2 ⟨w, g1, g2⟩⟩⟩

theorem hyp_precompile {T : List GRule} (hT : GoodT T) (hsat : ∀ r ∈ T, r.Sat G)
    (h12 : ¬ Pattern12 G) (h3 : ∀ x y, ¬ G (some 3) x y) : Hyp G (precompile T) := by
  -- description of the rules and their lower indices
  have hmem : ∀ ρ ∈ precompile T, ρ = r1 ∨ ρ = r2 ∨ ρ = r3 ∨
      ∃ j r, T[j]? = some r ∧ (ρ = (pre j r)[0]'(by simp [pre]) ∨ ρ = (pre j r)[1]'(by simp [pre])) := by
    intro ρ hρ
    rcases mem_precompile.1 hρ with h | h | h | ⟨j, r, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ⟨j, r, hj, ?_⟩))
      simpa [pre] using h
  have hrT : ∀ j r, T[j]? = some r → r ∈ T := fun j r h => List.mem_of_getElem? h
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    rcases hmem ρ hρ with rfl | rfl | rfl | ⟨j, r, -, rfl | rfl⟩ <;> simp [r1, r2, r3, pre]
  · intro ρ hρ ρ' hρ'
    rcases hmem ρ hρ with rfl | rfl | rfl | ⟨j, r, -, rfl | rfl⟩ <;>
    rcases hmem ρ' hρ' with rfl | rfl | rfl | ⟨j', r', -, rfl | rfl⟩ <;>
    simp [r1, r2, r3, pre, K] <;> omega
  · intro ρ hρ ρ' hρ' hJ
    rcases hmem ρ hρ with rfl | rfl | rfl | ⟨j, r, hj, rfl | rfl⟩ <;>
    rcases hmem ρ' hρ' with rfl | rfl | rfl | ⟨j', r', hj', rfl | rfl⟩ <;>
    simp [r1, r2, r3, pre, K] at hJ
    all_goals first
      | exact Or.inl rfl
      | omega
      | exact Or.inr (partner_r12 h12)
      | exact Or.inr (partner_r21 h3)
      | (subst hJ
         rw [hj] at hj'
         obtain rfl := Option.some_injective _ hj'
         first
           | exact Or.inl rfl
           | exact Or.inr (partner_pre ⟨(hT r (hrT _ r hj)).1, (hT r (hrT _ r hj)).2.1⟩
               (hsat r (hrT _ r hj)) _).1
           | exact Or.inr (partner_pre ⟨(hT r (hrT _ r hj)).1, (hT r (hrT _ r hj)).2.1⟩
               (hsat r (hrT _ r hj)) _).2)
  · intro ρ hρ h
    rcases hmem ρ hρ with rfl | rfl | rfl | ⟨j, r, -, rfl | rfl⟩ <;> simp [r1, r2, r3, pre] at h ⊢
  · intro ρ hρ
    rcases hmem ρ hρ with rfl | rfl | rfl | ⟨j, r, hj, rfl | rfl⟩ <;> simp [r1, r2, r3, pre]
    · exact (hT r (hrT j r hj)).2.2.1
    · exact (hT r (hrT j r hj)).2.2.2

end Green
