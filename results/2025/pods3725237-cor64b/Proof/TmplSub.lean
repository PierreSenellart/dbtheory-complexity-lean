import Proof.TmplFO

/-!
# Extents of regular expressions in the word of a template
-/

set_option linter.unusedSectionVars false

namespace Tmpl

open FirstOrder Language Structure Spec DescriptiveComplexity

variable {L : FirstOrder.Language.{0, 0}} {D : ℕ}
variable {A : Type} [L.Structure A] [LinearOrder A]
variable (els : List A) (m0 : A)

def trunc (k : ℕ) (v : Fin D → A) : Fin D → A := fun j => if j.val < k then v j else m0

def endElem {d : ℕ} (T : TT L D d) (e : Elem D A) : Elem D A :=
  (endPath T e.1, trunc m0 (depth T (endPath T e.1)) e.2)

/-- Every element starting a regular expression has, after it, the tokens of a regular
expression followed by an allowed continuation, ending at the element `en e`. -/
def SubOK (E : List (Elem D A)) (tok : Elem D A → Tok) (st : Elem D A → Bool)
    (en : Elem D A → Elem D A) (rest : List Tok) : Prop :=
  ∀ E1 e E2, E = E1 ++ e :: E2 → st e = true → ∃ (r : Reg.RE) (rest' : List Tok) (E3 E4 : List (Elem D A)),
    (e :: E2).map tok ++ rest = regToks r ++ rest' ∧ RegNext rest' ∧ e :: E2 = E3 ++ E4 ∧
      E3.length = (regToks r).length ∧ E3.getLast? = some (en e)

variable {tok tok' : Elem D A → Tok} {st st' : Elem D A → Bool} {en en' : Elem D A → Elem D A}

theorem subOK_nil (rest : List Tok) : SubOK ([] : List (Elem D A)) tok st en rest := by
  intro E1 e E2 h; simp at h

theorem subOK_append {E F : List (Elem D A)} {rest : List Tok}
    (hE : SubOK E tok st en (F.map tok ++ rest)) (hF : SubOK F tok st en rest) :
    SubOK (E ++ F) tok st en rest := by
  intro E1 e E2 h hst
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact hF a' e E2 h2 hst
  · rcases c' with _ | ⟨x, c''⟩
    · exact hF [] e E2 (by simpa using h2.symm) hst
    · simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨r, rest', E3, E4, h3, h4, h5, h6, h7⟩ := hE E1 e c'' h1 hst
      refine ⟨r, rest', E3, E4 ++ F, ?_, h4, ?_, h6, h7⟩
      · rw [← h3]; simp
      · rw [← List.append_assoc, ← h5]; simp

theorem subOK_cons {h : Elem D A} {E : List (Elem D A)} {rest : List Tok}
    (hh : st h = true → ∃ (r : Reg.RE) (rest' : List Tok),
      (h :: E).map tok ++ rest = regToks r ++ rest' ∧ RegNext rest' ∧
        (h :: E).length = (regToks r).length ∧ (h :: E).getLast? = some (en h))
    (hE : SubOK E tok st en rest) : SubOK (h :: E) tok st en rest := by
  intro E1 e E2 he hst
  rcases E1 with _ | ⟨x, E1⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨r, rest', h1, h2, h3, h4⟩ := hh hst
    exact ⟨r, rest', h :: E, [], h1, h2, by simp, h3, h4⟩
  · simp only [List.cons_append, List.cons.injEq] at he
    exact hE E1 e E2 he.2 hst

theorem subOK_map {E : List (Elem D A)} {rest : List Tok} (g : Elem D A → Elem D A)
    (hg : ∀ e ∈ E, tok' (g e) = tok e ∧ st' (g e) = st e ∧ en' (g e) = g (en e))
    (hE : SubOK E tok st en rest) : SubOK (E.map g) tok' st' en' rest := by
  intro E1' e' E2' he hst
  obtain ⟨E1, E2', h1, rfl, h2⟩ := List.map_eq_append_iff.mp he
  obtain ⟨e, E2, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h2
  subst h1
  have hmem : e ∈ E1 ++ e :: E2 := by simp
  obtain ⟨ht, hs, hn⟩ := hg e hmem
  rw [hs] at hst
  obtain ⟨r, rest', E3, E4, h3, h4, h5, h6, h7⟩ := hE E1 e E2 rfl hst
  have hall : ∀ x ∈ e :: E2, tok' (g x) = tok x := fun x hx =>
    (hg x (List.mem_append_right _ hx)).1
  refine ⟨r, rest', E3.map g, E4.map g, ?_, h4, ?_, by simp [h6], ?_⟩
  · rw [← h3, ← List.map_cons, List.map_map]
    congr 1
    exact List.map_congr_left hall
  · rw [← List.map_cons, h5, List.map_append]
  · rw [hn, List.getLast?_map, h7]; rfl

theorem subOK_nonstart {E : List (Elem D A)} {rest : List Tok} (h : ∀ e ∈ E, st e = false) :
    SubOK E tok st en rest := by
  intro E1 e E2 he hst
  have := h e (by rw [he]; simp)
  rw [this] at hst; cases hst

theorem regToks_pfold (b : Bool) {α : Type} (ps : List α) (f : α → Reg.RE) (last : Reg.RE) :
    regToks (Reg.pfold (opRE b) ps f last) =
      ps.flatMap (fun p => opTok b :: regToks (f p)) ++ regToks last := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [Reg.pfold_cons, List.flatMap_cons, List.append_assoc, ← ih]
    cases b <;> rfl

theorem toks_reg : ∀ {d : ℕ} (T : TT L D d), IsRegT T → ∀ w : Fin D → A,
    toks els T w = regToks (reg els T w) := by
  intro d T
  induction T with
  | raw t => intro h; exact h.elim
  | seq a b _ _ => intro h; exact h.elim
  | zero => intro _ w; rfl
  | eps => intro _ w; rfl
  | char hd a b φ => intro _ w; rfl
  | plus r s ihr ihs => intro h w; simp only [toks, reg, regToks, ihr h.1, ihs h.2]
  | comp r s ihr ihs => intro h w; simp only [toks, reg, regToks, ihr h.1, ihs h.2]
  | star r ihr => intro h w; simp only [toks, reg, regToks, ihr h]
  | fold isPlus hd φ body last ihb ihl =>
    intro h w
    simp only [toks, reg, regToks_pfold, ihl h.2]
    congr 1
    apply List.flatMap_congr
    intro p _
    rw [ihb h.1]

theorem lastPath_mem : ∀ {d : ℕ} (T : TT L D d), IsRegT T → ∀ w : Fin D → A,
    (elems els T w).getLast? = some (lastPath T, w) ∧ depth T (lastPath T) = d := by
  intro d T
  induction T with
  | raw t => intro h; exact h.elim
  | seq a b _ _ => intro h; exact h.elim
  | zero => intro _ w; exact ⟨rfl, rfl⟩
  | eps => intro _ w; exact ⟨rfl, rfl⟩
  | char hd a b φ =>
    intro _ w
    refine ⟨?_, rfl⟩
    have hpos : 0 < nd a := by
      unfold nd; exact List.length_pos_iff.mpr (binDigits_ne_nil a)
    simp only [elems, lastPath]
    obtain ⟨k, hk⟩ : ∃ k, nd a = k + 1 := ⟨nd a - 1, by omega⟩
    rw [hk, List.range_succ, List.map_append, ← List.cons_append, List.getLast?_append]
    simp
  | plus r s ihr ihs =>
    intro h w
    obtain ⟨h1, h2⟩ := ihs h.2 w
    refine ⟨?_, h2⟩
    simp only [elems, lastPath]
    rw [← List.cons_append, List.getLast?_append, List.getLast?_map, h1]
    rfl
  | comp r s ihr ihs =>
    intro h w
    obtain ⟨h1, h2⟩ := ihs h.2 w
    refine ⟨?_, h2⟩
    simp only [elems, lastPath]
    rw [← List.cons_append, List.getLast?_append, List.getLast?_map, h1]
    rfl
  | star r ihr =>
    intro h w
    obtain ⟨h1, h2⟩ := ihr h w
    refine ⟨?_, h2⟩
    simp only [elems, lastPath]
    rw [List.getLast?_cons, List.getLast?_map, h1]
    rfl
  | fold isPlus hd φ body last ihb ihl =>
    intro h w
    obtain ⟨h1, h2⟩ := ihl h.2 w
    refine ⟨?_, h2⟩
    simp only [elems, lastPath]
    rw [List.getLast?_append, List.getLast?_map, h1]
    rfl

theorem trunc_of_pad {d : ℕ} (w : Fin D → A) (hw : ∀ j : Fin D, d ≤ j.val → w j = m0) :
    trunc m0 d w = w := by
  funext j
  simp only [trunc]
  split
  · rfl
  · rw [hw j (by omega)]

theorem trunc_upd {d : ℕ} (hd : d < D) (w : Fin D → A) (p : A)
    (hw : ∀ j : Fin D, d ≤ j.val → w j = m0) : trunc m0 d (upd hd w p) = w := by
  funext j
  simp only [trunc]
  split
  · next h => exact upd_apply_lt hd w p j h
  · next h => rw [hw j (by omega)]

theorem subOK_reg (hall : ∀ a, a ∈ els) : ∀ {d : ℕ} (T : TT L D d), IsRegT T → WF T →
    ∀ w : Fin D → A, (∀ j : Fin D, d ≤ j.val → w j = m0) → ∀ rest, RegNext rest →
    SubOK (elems els T w) (fun e => tokAt T e.1 e.2) (fun e => isStart T e.1) (endElem m0 T)
      rest := by
  intro d T
  induction T with
  | raw t => intro h; exact h.elim
  | seq a b _ _ => intro h; exact h.elim
  | zero =>
    intro _ _ w hw rest hr
    refine subOK_cons (fun _ => ⟨.zero, rest, rfl, hr, rfl, ?_⟩) (subOK_nil rest)
    simp [endElem, endPath, depth, trunc_of_pad m0 w hw]
  | eps =>
    intro _ _ w hw rest hr
    refine subOK_cons (fun _ => ⟨.epsilon, rest, rfl, hr, rfl, ?_⟩) (subOK_nil rest)
    simp [endElem, endPath, depth, trunc_of_pad m0 w hw]
  | char hd a b φ =>
    intro hreg hwf w hw rest hr
    have htoks := elems_toks els (TT.char hd a b φ) hwf w
    have hlast := (lastPath_mem els (TT.char hd a b φ) hreg w).1
    simp only [elems] at htoks hlast ⊢
    refine subOK_cons (fun _ => ⟨reg els (TT.char hd a b φ) w, rest, ?_, hr, ?_, ?_⟩) ?_
    · rw [htoks]; rfl
    · rw [← List.length_map (f := fun e => tokAt (TT.char hd a b φ) e.1 e.2), htoks]
      rfl
    · rw [hlast]
      simp [endElem, endPath, lastPath, depth, trunc_of_pad m0 w hw]
    · apply subOK_nonstart
      intro e he
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨i, -, rfl⟩ := he
      rfl
  | plus r s ihr ihs =>
    intro hreg hwf w hw rest hr
    have htoks := elems_toks els (TT.plus r s) hwf w
    have hlast := (lastPath_mem els (TT.plus r s) hreg w)
    have hts := elems_toks els s hwf.2 w
    simp only [elems] at htoks hlast ⊢
    refine subOK_cons (fun _ => ⟨reg els (TT.plus r s) w, rest, ?_, hr, ?_, ?_⟩) ?_
    · rw [htoks, toks_reg els _ hreg]
    · rw [← List.length_map (f := fun e => tokAt (TT.plus r s) e.1 e.2), htoks,
        toks_reg els _ hreg]
    · rw [hlast.1]
      simp only [endElem, endPath, Option.some.injEq, Prod.mk.injEq, true_and]
      have := hlast.2
      simp only [lastPath] at this ⊢
      simp [this, trunc_of_pad m0 w hw]
    · refine subOK_append ?_ ?_
      · refine subOK_map (pre 1) (fun e _ => ⟨rfl, rfl, rfl⟩) (ihr hreg.1 hwf.1 w hw _ ?_)
        have : ((elems els s w).map (pre 2)).map (fun e => tokAt (TT.plus r s) e.1 e.2) =
            toks els s w := by rw [← hts, List.map_map]; rfl
        rw [this, toks_reg els _ hreg.2]
        exact RegNext.regToks _ _
      · exact subOK_map (pre 2) (fun e _ => ⟨rfl, rfl, rfl⟩) (ihs hreg.2 hwf.2 w hw _ hr)
  | comp r s ihr ihs =>
    intro hreg hwf w hw rest hr
    have htoks := elems_toks els (TT.comp r s) hwf w
    have hlast := (lastPath_mem els (TT.comp r s) hreg w)
    have hts := elems_toks els s hwf.2 w
    simp only [elems] at htoks hlast ⊢
    refine subOK_cons (fun _ => ⟨reg els (TT.comp r s) w, rest, ?_, hr, ?_, ?_⟩) ?_
    · rw [htoks, toks_reg els _ hreg]
    · rw [← List.length_map (f := fun e => tokAt (TT.comp r s) e.1 e.2), htoks,
        toks_reg els _ hreg]
    · rw [hlast.1]
      simp only [endElem, endPath, Option.some.injEq, Prod.mk.injEq, true_and]
      have := hlast.2
      simp only [lastPath] at this ⊢
      simp [this, trunc_of_pad m0 w hw]
    · refine subOK_append ?_ ?_
      · refine subOK_map (pre 1) (fun e _ => ⟨rfl, rfl, rfl⟩) (ihr hreg.1 hwf.1 w hw _ ?_)
        have : ((elems els s w).map (pre 2)).map (fun e => tokAt (TT.comp r s) e.1 e.2) =
            toks els s w := by rw [← hts, List.map_map]; rfl
        rw [this, toks_reg els _ hreg.2]
        exact RegNext.regToks _ _
      · exact subOK_map (pre 2) (fun e _ => ⟨rfl, rfl, rfl⟩) (ihs hreg.2 hwf.2 w hw _ hr)
  | star r ihr =>
    intro hreg hwf w hw rest hr
    have htoks := elems_toks els (TT.star r) hwf w
    have hlast := (lastPath_mem els (TT.star r) hreg w)
    simp only [elems] at htoks hlast ⊢
    refine subOK_cons (fun _ => ⟨reg els (TT.star r) w, rest, ?_, hr, ?_, ?_⟩) ?_
    · rw [htoks, toks_reg els _ hreg]
    · rw [← List.length_map (f := fun e => tokAt (TT.star r) e.1 e.2), htoks,
        toks_reg els _ hreg]
    · rw [hlast.1]
      simp only [endElem, endPath, Option.some.injEq, Prod.mk.injEq, true_and]
      have := hlast.2
      simp only [lastPath] at this ⊢
      simp [this, trunc_of_pad m0 w hw]
    · exact subOK_map (pre 1) (fun e _ => ⟨rfl, rfl, rfl⟩) (ihr hreg hwf w hw _ hr)
  | @fold d isPlus hd φ body last ihb ihl =>
    intro hreg hwf w hw rest hr
    have hwb : ∀ p, ∀ j : Fin D, d + 1 ≤ j.val → upd hd w p j = m0 := by
      intro p j hj
      rw [upd, Function.update_of_ne (fun h => by rw [h] at hj; simp at hj)]
      exact hw j (by omega)
    let T := TT.fold isPlus hd φ body last
    let tk := fun e : Elem D A => tokAt T e.1 e.2
    let E : List A → List (Elem D A) := fun ps =>
      ps.flatMap (fun p => ([0, 0], upd hd w p) :: (elems els body (upd hd w p)).map pre2) ++
        (elems els last w).map (pre 1)
    have hEt : ∀ ps, (E ps).map tk = regToks (Reg.pfold (opRE isPlus) ps
        (fun p => reg els body (upd hd w p)) (reg els last w)) := by
      intro ps
      rw [regToks_pfold, ← toks_reg els _ hreg.2, ← elems_toks els _ hwf.2]
      simp only [E, List.map_append, List.map_flatMap, List.map_cons, List.map_map]
      congr 1
      · apply List.flatMap_congr
        intro p _
        rw [← toks_reg els _ hreg.1, ← elems_toks els _ hwf.1]
        rfl
    have hlastE : ∀ ps, (E ps).getLast? = some (1 :: lastPath last, w) := by
      intro ps
      simp only [E]
      rw [List.getLast?_append, List.getLast?_map, (lastPath_mem els last hreg.2 w).1]
      rfl
    have key : ∀ ps, SubOK (E ps) tk (fun e => isStart T e.1) (endElem m0 T) rest := by
      intro ps
      induction ps with
      | nil =>
        exact subOK_map (pre 1) (fun e _ => ⟨rfl, rfl, rfl⟩) (ihl hreg.2 hwf.2 w hw _ hr)
      | cons p ps ihp =>
        have hsplit : E (p :: ps) = ([0, 0], upd hd w p) ::
            ((elems els body (upd hd w p)).map pre2 ++ E ps) := by
          simp [E]
        rw [hsplit]
        refine subOK_cons (fun _ => ⟨Reg.pfold (opRE isPlus) (p :: ps)
          (fun p => reg els body (upd hd w p)) (reg els last w), rest, ?_, hr, ?_, ?_⟩) ?_
        · rw [← hsplit, hEt]
        · rw [← hsplit, ← List.length_map (f := tk), hEt]
        · rw [← hsplit, hlastE]
          simp only [endElem, endPath, Option.some.injEq, Prod.mk.injEq, true_and, T]
          have := (lastPath_mem els last hreg.2 w).2
          simp only [depth] at this ⊢
          rw [this, trunc_upd m0 hd w p hw]
        · refine subOK_append ?_ ihp
          refine subOK_map pre2 (fun e _ => ⟨rfl, rfl, rfl⟩)
            (ihb hreg.1 hwf.1 (upd hd w p) (hwb p) _ ?_)
          rw [hEt]
          exact RegNext.regToks _ _
    exact key (range els hd φ w)

/-- The continuation conditions of the regular-expression parts of a template. -/
noncomputable def SubReady : ∀ {d : ℕ}, TT L D d → (Fin D → A) → List Tok → Prop
  | _, .raw _, _, _ => True
  | _, .seq a b, w, rest => SubReady a w (toks els b w ++ rest) ∧ SubReady b w rest
  | _, T, _, rest => IsRegT T ∧ RegNext rest

theorem subOK_top (hall : ∀ a, a ∈ els) : ∀ {d : ℕ} (T : TT L D d), WF T →
    ∀ w : Fin D → A, (∀ j : Fin D, d ≤ j.val → w j = m0) → ∀ rest, SubReady els T w rest →
    SubOK (elems els T w) (fun e => tokAt T e.1 e.2) (fun e => isStart T e.1) (endElem m0 T)
      rest := by
  intro d T
  induction T with
  | raw t =>
    intro _ w _ rest _
    exact subOK_nonstart (fun e _ => rfl)
  | seq a b iha ihb =>
    intro hwf w hw rest hr
    refine subOK_append ?_ ?_
    · refine subOK_map (pre 0) (fun e _ => ⟨rfl, rfl, rfl⟩) (iha hwf.1 w hw _ ?_)
      have : ((elems els b w).map (pre 1)).map (fun e => tokAt (TT.seq a b) e.1 e.2) =
          toks els b w := by rw [← elems_toks els b hwf.2 w, List.map_map]; rfl
      rw [this]; exact hr.1
    · exact subOK_map (pre 1) (fun e _ => ⟨rfl, rfl, rfl⟩) (ihb hwf.2 w hw _ hr.2)
  | zero => intro hwf w hw rest hr; exact subOK_reg els m0 hall _ hr.1 hwf w hw rest hr.2
  | eps => intro hwf w hw rest hr; exact subOK_reg els m0 hall _ hr.1 hwf w hw rest hr.2
  | char => intro hwf w hw rest hr; exact subOK_reg els m0 hall _ hr.1 hwf w hw rest hr.2
  | plus => intro hwf w hw rest hr; exact subOK_reg els m0 hall _ hr.1 hwf w hw rest hr.2
  | comp => intro hwf w hw rest hr; exact subOK_reg els m0 hall _ hr.1 hwf w hw rest hr.2
  | star => intro hwf w hw rest hr; exact subOK_reg els m0 hall _ hr.1 hwf w hw rest hr.2
  | fold => intro hwf w hw rest hr; exact subOK_reg els m0 hall _ hr.1 hwf w hw rest hr.2

/-- The index form: at a starting element, `termLen` reaches exactly its end element. -/
theorem subOK_index {E : List (Elem D A)} (hE : SubOK E tok st en []) (i : ℕ) (hi : i < E.length)
    (hst : st E[i] = true) :
    ∃ n, 0 < n ∧ i + n ≤ E.length ∧ termLen ((E.map tok).drop i) = n ∧
      ∃ h : i + n - 1 < E.length, E[i + n - 1] = en E[i] := by
  have hsplit : E = E.take i ++ E[i] :: E.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; simp
  obtain ⟨r, rest', E3, E4, h3, h4, h5, h6, h7⟩ := hE _ _ _ hsplit hst
  have hdrop : (E.map tok).drop i = (E[i] :: E.drop (i + 1)).map tok := by
    rw [← List.map_drop, List.drop_eq_getElem_cons hi]
  have hlen3 : 0 < E3.length := by
    rcases E3 with _ | ⟨x, E3⟩
    · simp at h7
    · simp
  have hdi : E.drop i = E3 ++ E4 := by rw [List.drop_eq_getElem_cons hi, h5]
  have hlenle : i + E3.length ≤ E.length := by
    have := congrArg List.length hdi
    simp at this; omega
  refine ⟨E3.length, hlen3, hlenle, ?_, by omega, ?_⟩
  · rw [hdrop, h6]
    rw [List.append_nil] at h3
    exact termLen_of_drop h3 h4
  · have hl := List.getLast?_eq_getElem? (l := E3)
    rw [h7, List.getElem?_eq_getElem (by omega)] at hl
    have : E3[E3.length - 1]'(by omega) = en E[i] := (Option.some.inj hl).symm
    rw [← this]
    have h' : (E.drop i)[E3.length - 1]'(by rw [hdi]; simp; omega) = E3[E3.length - 1] := by
      simp only [hdi]; rw [List.getElem_append_left]
    rw [← h', List.getElem_drop]
    congr 1
    omega

end Tmpl
