import Proof.MemRep

/-!
# The semantic kernel defines the problem: the theorem
-/

open Problem

namespace PF

namespace MT

open WPos MP MS MF MK MM MR

variable {w : List Spec.Tok}

/-! ### Heads -/

theorem represents_length_iff {hs ht : Pos w → Prop} {H H' : List (Tm w)} (hH : Represents hs H)
    (hH' : Represents ht H') :
    H.length = H'.length ↔ ∀ k : Pos w, (∃ p, hs p ∧ IxR w p k) ↔ (∃ p, ht p ∧ IxR w p k) := by
  have hnum : ∀ (hh : Pos w → Prop) (H : List (Tm w)), Represents hh H → ∀ k : Pos w,
      ((∃ p, hh p ∧ IxR w p k) ↔ (k : ℕ) < H.length) := by
    intro hh H hH k
    rw [← represents_len hH]
    constructor
    · rintro ⟨p, hp, -, hk⟩; exact ⟨p, hp, hk.symm⟩
    · rintro ⟨p, hp, hk⟩; exact ⟨p, hp, hH.1 p hp, hk.symm⟩
  constructor
  · intro h k; rw [hnum hs H hH, hnum ht H' hH', h]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := h ⟨H.length, hH.2.1⟩
      rw [hnum hs H hH, hnum ht H' hH'] at this; simp at this; omega
    · have := h ⟨H'.length, hH'.2.1⟩
      rw [hnum hs H hH, hnum ht H' hH'] at this; simp at this; omega

theorem represents_mem {hs : Pos w → Prop} {H : List (Tm w)} (hH : Represents hs H) (t : Tm w) :
    t ∈ H ↔ ∃ p, t = (p, p) ∧ hs p := by
  constructor
  · intro ht
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem ht
    obtain ⟨p, rfl, hp, -⟩ := (hH.2.2 k t).mp (by rw [List.getElem?_eq_getElem hk, he])
    exact ⟨p, rfl, hp⟩
  · rintro ⟨p, rfl, hp⟩
    have := (hH.2.2 (numIdx w p) (p, p)).mpr ⟨p, rfl, hp, rfl⟩
    exact List.mem_of_getElem? this

theorem represents_nodup_iff {hs : Pos w → Prop} {H : List (Tm w)} (hH : Represents hs H) :
    (H.map (name w)).Nodup ↔ ∀ p p', hs p → hs p' → NumEqS (OffR w) p p' → p = p' := by
  simp only [numEqS_iff]
  rw [List.nodup_iff_getElem?_ne_getElem?]
  constructor
  · intro h p p' hp hp' he
    by_contra hne
    have hi := (hH.2.2 (numIdx w p) (p, p)).mpr ⟨p, rfl, hp, rfl⟩
    have hj := (hH.2.2 (numIdx w p') (p', p')).mpr ⟨p', rfl, hp', rfl⟩
    have hij : numIdx w p ≠ numIdx w p' := by
      intro hk; rw [hk] at hi; rw [hi] at hj; simp at hj; exact hne hj
    rcases lt_or_gt_of_ne hij with hl | hl
    · refine h _ _ hl (by simp; exact (List.getElem?_eq_some_iff.mp hj).1) ?_
      simp [List.getElem?_map, hi, hj, name_diag, he]
    · refine h _ _ hl (by simp; exact (List.getElem?_eq_some_iff.mp hi).1) ?_
      simp [List.getElem?_map, hi, hj, name_diag, he]
  · intro h i j hij hj he
    simp only [List.length_map] at hj
    have hi' : i < H.length := lt_trans hij hj
    obtain ⟨p, hp1, hp, hpk⟩ := (hH.2.2 i _).mp (List.getElem?_eq_getElem hi')
    obtain ⟨p', hp1', hp', hpk'⟩ := (hH.2.2 j _).mp (List.getElem?_eq_getElem hj)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq, hp1, hp1', name_diag] at he
    have := h p p' hp hp' he
    subst this
    omega

/-! ### The parsed instance -/

variable (w) in
/-- The query and the candidate. -/
noncomputable abbrev qq : CQ := cqAt w (firstItem w 0)
variable (w) in
noncomputable abbrev qc : CQ := cqAt w (firstItem w 1)

theorem qq_head : (qq w).head = (HQL w).map (name w) := by
  have := congrArg Prod.snd (q_ex (w := w)); exact this.symm
theorem qc_head : (qc w).head = (HCL w).map (name w) := by
  have := congrArg Prod.snd (c_ex (w := w)); exact this.symm

theorem symbol_atomT (d : Pos w) (T : Pos w → Tm w) :
    (atomT w d T).symbol = (relV w d, (args w d).length) := by
  simp [atomT, Atom.symbol]

theorem mem_qq_body (α : Atom) : α ∈ (qq w).body ↔ ∃ d, QAtom d ∧ α = atomT w d fun j => (j, j) := by
  have := congrArg Prod.fst (q_ex (w := w))
  simp only [PQ.ex, CQ.canonical] at this
  rw [← List.mem_toFinset, ← this, qAtFams, famPQ_diag_atoms _ _ _ qAtom_iff]
  simp only [List.mem_toFinset, List.mem_map, ← qAtom_iff]
  exact ⟨fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩, fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩⟩

theorem mem_qc_body (α : Atom) : α ∈ (qc w).body ↔ ∃ d, CAtom d ∧ α = atomT w d fun j => (j, j) := by
  have := congrArg Prod.fst (c_ex (w := w))
  simp only [PQ.ex, CQ.canonical] at this
  rw [← List.mem_toFinset, ← this, cFams, famPQ_diag_atoms _ _ _ cAtom_iff]
  simp only [List.mem_toFinset, List.mem_map, ← cAtom_iff]
  exact ⟨fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩, fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩⟩

theorem mem_ex_facts (e : Pos w) (α : Atom) :
    α ∈ (exAt w e).facts ↔ ∃ d, AtomList d e ∧ α = atomT w d fun j => (j, j) := by
  simp only [exAt, itemBody_eq, List.mem_map, atomList_iff]
  exact ⟨fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩, fun ⟨d, hd, he⟩ => ⟨d, hd, he.symm⟩⟩

theorem mem_atomT_args (d : Pos w) (T : Pos w → Tm w) (v : ℕ) :
    v ∈ (atomT w d T).args ↔ ∃ j, ArgOf j d ∧ name w (T j) = v := by
  simp only [atomT, List.mem_map, argOf_iff]

theorem mem_pos_neg (e : DataExample) :
    e ∈ (Spec.parse w).pos ++ (Spec.parse w).neg ↔ ∃ e', (PItem e' ∨ NItem e') ∧ e = exAt w e' := by
  rw [parse_eq]
  simp only [List.mem_append, List.mem_map, PItem, NItem, itemOf_iff 2 (by norm_num),
    itemOf_iff 3 (by norm_num)]
  constructor
  · rintro (⟨e', h, rfl⟩ | ⟨e', h, rfl⟩)
    · exact ⟨e', Or.inl h, rfl⟩
    · exact ⟨e', Or.inr h, rfl⟩
  · rintro ⟨e', h | h, rfl⟩
    · exact Or.inl ⟨e', h, rfl⟩
    · exact Or.inr ⟨e', h, rfl⟩

theorem symbolOccurs_iff (d : Pos w) (T : Pos w → Tm w) :
    (Spec.parse w).SymbolOccurs (atomT w d T).symbol ↔ ∃ a, SymOcc a ∧ SymEq w d a := by
  have hq : (Spec.parse w).query = qq w := by rw [parse_eq]
  unfold Instance.SymbolOccurs
  rw [hq]
  simp only [symbol_atomT, SymEq]
  constructor
  · rintro (⟨α, hα, he⟩ | ⟨e, he, f, hf, hfe⟩)
    · obtain ⟨a, ha, rfl⟩ := (mem_qq_body α).mp hα
      rw [symbol_atomT] at he
      simp only [Prod.mk.injEq] at he
      exact ⟨a, Or.inl ha, he.1.symm, he.2.symm⟩
    · obtain ⟨e', he', rfl⟩ := (mem_pos_neg e).mp he
      obtain ⟨a, ha, rfl⟩ := (mem_ex_facts e' f).mp hf
      rw [symbol_atomT] at hfe
      simp only [Prod.mk.injEq] at hfe
      exact ⟨a, Or.inr ⟨e', he', ha⟩, hfe.1.symm, hfe.2.symm⟩
  · rintro ⟨a, ha | ⟨e', he', ha⟩, hrel, hlen⟩
    · exact Or.inl ⟨_, (mem_qq_body _).mpr ⟨a, ha, rfl⟩, by rw [symbol_atomT, hrel, hlen]⟩
    · exact Or.inr ⟨exAt w e', (mem_pos_neg _).mpr ⟨e', he', rfl⟩, _,
        (mem_ex_facts e' _).mpr ⟨a, ha, rfl⟩, by rw [symbol_atomT, hrel, hlen]⟩

theorem parse_query : (Spec.parse w).query = qq w := by rw [parse_eq]
theorem parse_cand : (Spec.parse w).candidate = qc w := by rw [parse_eq]

theorem mem_head_map {hs : Pos w → Prop} {H : List (Tm w)} (hH : Represents hs H) (v : ℕ) :
    v ∈ H.map (name w) ↔ ∃ p, hs p ∧ val w p = v := by
  simp only [List.mem_map, represents_mem hH]
  constructor
  · rintro ⟨t, ⟨p, rfl, hp⟩, rfl⟩; exact ⟨p, hp, (name_diag w p).symm⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨(p, p), ⟨p, rfl, hp⟩, name_diag w p⟩

theorem safe_iff {hs : Pos w → Prop} {H : List (Tm w)} (hH : Represents hs H) (A : Pos w → Prop)
    (body : List Atom) (hbody : ∀ α, α ∈ body ↔ ∃ d, A d ∧ α = atomT w d fun j => (j, j)) :
    (∀ x ∈ H.map (name w), ∃ α ∈ body, x ∈ α.args) ↔
      ∀ p, hs p → ∃ d j, A d ∧ ArgOf j d ∧ NumEqS (OffR w) j p := by
  constructor
  · intro h p hp
    obtain ⟨α, hα, hx⟩ := h _ ((mem_head_map hH _).mpr ⟨p, hp, rfl⟩)
    obtain ⟨d, hd, rfl⟩ := (hbody α).mp hα
    obtain ⟨j, hj, he⟩ := (mem_atomT_args d _ _).mp hx
    exact ⟨d, j, hd, hj, (numEqS_iff j p).mpr (by rw [← he, name_diag])⟩
  · intro h x hx
    obtain ⟨p, hp, rfl⟩ := (mem_head_map hH x).mp hx
    obtain ⟨d, j, hd, hj, he⟩ := h p hp
    exact ⟨_, (hbody _).mpr ⟨d, hd, rfl⟩, (mem_atomT_args d _ _).mpr ⟨j, hj, by
      rw [name_diag]; exact (numEqS_iff j p).mp he⟩⟩

/-- **Well-formedness**, by the kernel. -/
theorem wf_iff (hw : 0 < w.length) : (Spec.parse w).WellFormed ↔
    (∀ p p', HeadQ p → HeadQ p' → NumEqS (OffR w) p p' → p = p') ∧
    (∀ p, HeadQ p → ∃ d j, QAtom d ∧ ArgOf j d ∧ NumEqS (OffR w) j p) ∧
    (∀ e, PItem e ∨ NItem e → ∀ k, (∃ p, HeadOf p e ∧ IxR w p k) ↔ (∃ p, HeadQ p ∧ IxR w p k)) := by
  unfold Instance.WellFormed IsCQ
  rw [parse_query, qq_head]
  simp only [List.length_map, true_and, and_assoc]
  refine and_congr (represents_nodup_iff (represents_HQ hw))
    (and_congr (safe_iff (represents_HQ hw) QAtom _ mem_qq_body) ?_)
  constructor
  · intro h e he
    have := h (exAt w e) ((mem_pos_neg _).mpr ⟨e, he, rfl⟩)
    simp only [exAt, itemHead_eq, List.length_map] at this
    exact (represents_length_iff (represents_headT e) (represents_HQ hw)).mp this
  · intro h e he
    obtain ⟨e', he', rfl⟩ := (mem_pos_neg e).mp he
    simp only [exAt, itemHead_eq, List.length_map]
    exact (represents_length_iff (represents_headT e') (represents_HQ hw)).mpr (h e' he')

/-- **The language**, by the kernel. -/
theorem lang_iff (hw : 0 < w.length) : (Spec.parse w).InLanguage (qc w) ↔
    (∀ k, (∃ p, HeadC p ∧ IxR w p k) ↔ (∃ p, HeadQ p ∧ IxR w p k)) ∧
    (∀ p p', HeadC p → HeadC p' → NumEqS (OffR w) p p' → p = p') ∧
    (∀ p, HeadC p → ∃ d j, CAtom d ∧ ArgOf j d ∧ NumEqS (OffR w) j p) ∧
    (∀ d, CAtom d → ∃ a, SymOcc a ∧ SymEqS (OffR w) (IxR w) d a) := by
  unfold Instance.InLanguage IsCQ
  rw [parse_query, qq_head, qc_head]
  simp only [List.length_map]
  rw [represents_length_iff (represents_HC hw) (represents_HQ hw),
    represents_nodup_iff (represents_HC hw), safe_iff (represents_HC hw) CAtom _ mem_qc_body]
  simp only [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h d hd
    obtain ⟨a, ha, hs⟩ := (symbolOccurs_iff d _).mp (h _ ((mem_qc_body _).mpr ⟨d, hd, rfl⟩))
    exact ⟨a, ha, (symEqS_iff d a).mpr hs⟩
  · intro h α hα
    obtain ⟨d, hd, rfl⟩ := (mem_qc_body α).mp hα
    obtain ⟨a, ha, hs⟩ := h d hd
    exact (symbolOccurs_iff d _).mpr ⟨a, ha, (symEqS_iff d a).mp hs⟩

/-! ### Homomorphisms and fitting -/

theorem homTo_iff_homS (Fs Gs : List (Fam w)) (hFs : ∀ F ∈ Fs, F.OK) (hGs : ∀ G ∈ Gs, G.OK)
    {hs ht : Pos w → Prop} {H H' : List (Tm w)} (hH : Represents hs H) (hH' : Represents ht H') :
    HomTo (famPQ Fs H).ex (famPQ Gs H').ex ↔ ∃ M, HomS (OffR w) (IxR w) Fs Gs hs ht M := by
  rw [← homP_iff]
  exact exists_congr fun M => (homS_iff Fs Gs hFs hGs hs ht H H' hH hH' M).symm

theorem diag_OK (A : Pos w → Prop) : ∀ F ∈ [diagFam A], F.OK := by
  intro F hF; simp at hF; subst hF; exact diagFam_OK A

theorem answers_iff_homS (Fs : List (Fam w)) (hFs : ∀ F ∈ Fs, F.OK) {hs : Pos w → Prop}
    {H : List (Tm w)} (hH : Represents hs H) (p : CQ) (hp : p.canonical = (famPQ Fs H).ex) (e : Pos w) :
    Answers p (exAt w e).facts.toFinset (exAt w e).tuple ↔
      ∃ M, HomS (OffR w) (IxR w) Fs (eFams e) hs (fun p => HeadOf p e) M := by
  rw [answers_iff_homTo, hp, ← e_ex e]
  exact homTo_iff_homS Fs (eFams e) hFs (diag_OK _) hH (represents_headT e)

theorem fits_iff (Fs : List (Fam w)) (hFs : ∀ F ∈ Fs, F.OK) {hs : Pos w → Prop}
    {H : List (Tm w)} (hH : Represents hs H) (p : CQ) (hp : p.canonical = (famPQ Fs H).ex) :
    Fits p (Spec.parse w).pos (Spec.parse w).neg ↔
      (∀ e, PItem e → ∃ M, HomS (OffR w) (IxR w) Fs (eFams e) hs (fun p => HeadOf p e) M) ∧
      (∀ e, NItem e → ¬ ∃ M, HomS (OffR w) (IxR w) Fs (eFams e) hs (fun p => HeadOf p e) M) := by
  rw [parse_eq]
  unfold Fits
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, PItem, NItem,
    itemOf_iff 2 (by norm_num), itemOf_iff 3 (by norm_num)]
  refine and_congr (forall_congr' fun e => imp_congr_right fun _ => ?_)
    (forall_congr' fun e => imp_congr_right fun _ => not_congr ?_) <;>
  exact answers_iff_homS Fs hFs hH p hp e

theorem qc_canonical : (qc w).canonical = (famPQ cFams (HCL w)).ex := (c_ex).symm
theorem qq_canonical : (qq w).canonical = (famPQ qAtFams (HQL w)).ex := (q_ex).symm

theorem cqOf_famPQ (Fs : List (Fam w)) :
    (cqOf (qq w).head (famPQ Fs (HQL w)).atoms).canonical = (famPQ Fs (HQL w)).ex := by
  rw [cqOf_canonical, qq_head]; rfl

/-! ### Competitors -/

section Comp

variable (rc del sl : Pos w → Prop) (src : Pos w → Pos w → Prop) (arg : Pos w → Pos w → Tm w → Prop)

theorem symbolOccurs_iff' (sym : ℕ × ℕ) :
    (Spec.parse w).SymbolOccurs sym ↔ ∃ a, SymOcc a ∧ (relV w a, (args w a).length) = sym := by
  have hq : (Spec.parse w).query = qq w := parse_query
  unfold Instance.SymbolOccurs
  rw [hq]
  constructor
  · rintro (⟨α, hα, he⟩ | ⟨e, he, f, hf, hfe⟩)
    · obtain ⟨a, ha, rfl⟩ := (mem_qq_body α).mp hα
      exact ⟨a, Or.inl ha, by rw [← he, symbol_atomT]⟩
    · obtain ⟨e', he', rfl⟩ := (mem_pos_neg e).mp he
      obtain ⟨a, ha, rfl⟩ := (mem_ex_facts e' f).mp hf
      exact ⟨a, Or.inr ⟨e', he', ha⟩, by rw [← hfe, symbol_atomT]⟩
  · rintro ⟨a, ha | ⟨e', he', ha⟩, rfl⟩
    · exact Or.inl ⟨_, (mem_qq_body _).mpr ⟨a, ha, rfl⟩, symbol_atomT _ _⟩
    · exact Or.inr ⟨exAt w e', (mem_pos_neg _).mpr ⟨e', he', rfl⟩, _,
        (mem_ex_facts e' _).mpr ⟨a, ha, rfl⟩, symbol_atomT _ _⟩

theorem slot_src (hrep : RepOK rc del sl src arg) (s a : Pos w) (hs : sl s) :
    src s a ↔ (famPQ (qFams rc del sl src arg) (HQL w)).src ((1 : Fin 2), s) = a :=
  famPQ_src_iff (qFams rc del sl src arg) (qFams_OK rc del sl src arg hrep) (HQL w) (1 : Fin 2) s a hs

theorem slot_tm (hrep : RepOK rc del sl src arg) (s a j : Pos w) (t : Tm w) (hs : sl s) (ha : src s a)
    (hj : j ∈ args w a) :
    arg s j t ↔ (famPQ (qFams rc del sl src arg) (HQL w)).tm ((1 : Fin 2), s) j = t :=
  famPQ_tm_iff (qFams rc del sl src arg) (qFams_OK rc del sl src arg hrep) (HQL w) (1 : Fin 2) s a j t
    hs ha hj

/-- **The competitors**, by the kernel. -/
theorem good_iff (hw : 0 < w.length) (hwf : (Spec.parse w).WellFormed) (hrc : ∀ d, rc d → QAtom d)
    (hrep : RepOK rc del sl src arg) :
    Good (Spec.parse w) (famPQ (qFams rc del sl src arg) (HQL w)).atoms ↔
      Safe (OffR w) rc del sl src arg ∧
      ((∀ e, PItem e → ∃ M, HomS (OffR w) (IxR w) (qFams rc del sl src arg) (eFams e) HeadQ
          (fun p => HeadOf p e) M) ∧
        (∀ e, NItem e → ¬ ∃ M, HomS (OffR w) (IxR w) (qFams rc del sl src arg) (eFams e) HeadQ
          (fun p => HeadOf p e) M)) ∧
      (∀ M, HomS (OffR w) (IxR w) (qFams rc del sl src arg) (qFams rc del sl src arg) HeadQ HeadQ M →
        Surj (OffR w) (qFams rc del sl src arg) M) := by
  have hOK := qFams_OK rc del sl src arg hrep
  set P := famPQ (qFams rc del sl src arg) (HQL w) with hP
  unfold Good
  rw [parse_query]
  refine and_congr ?_ (and_congr ?_ ?_)
  · -- the language
    unfold Instance.InLanguage IsCQ
    rw [parse_query]
    have hnd : (qq w).head.Nodup := by
      have := hwf.1.2.1; rwa [parse_query] at this
    simp only [cqOf, Finset.mem_toList, true_and, hnd]
    constructor
    · rintro ⟨hsafe, -⟩ p hp
      obtain ⟨α, hα, hv⟩ := hsafe (val w p) (by rw [qq_head]; exact (mem_head_map (represents_HQ hw) _).mpr ⟨p, hp, rfl⟩)
      rcases (mem_Q rc del sl src arg (HQL w) α).mp hα with ⟨d, hd, rfl⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨j, hj, he⟩ := (mem_atomT_args d _ _).mp hv
        exact Or.inl ⟨d, j, hd, hj, (numEqS_iff j p).mpr (by rw [← he, name_diag])⟩
      · obtain ⟨j, hj, he⟩ := (mem_atomT_args _ _ _).mp hv
        have hsrc := (slot_src rc del sl src arg hrep s _ hs).mpr rfl
        exact Or.inr ⟨s, _, j, _, hs, hsrc, hj,
          (slot_tm rc del sl src arg hrep s _ j _ hs hsrc ((argOf_iff j _).mp hj)).mpr rfl,
          (tEq_iff _ _).mpr (by rw [he, name_diag])⟩
    · intro hsafe
      refine ⟨fun v hv => ?_, fun α hα => ?_⟩
      · rw [qq_head] at hv
        obtain ⟨p, hp, rfl⟩ := (mem_head_map (represents_HQ hw) v).mp hv
        rcases hsafe p hp with ⟨d, j, hd, hj, he⟩ | ⟨s, a, j, t, hs, ha, hj, hat, he⟩
        · exact ⟨_, (mem_Q rc del sl src arg (HQL w) _).mpr (Or.inl ⟨d, hd, rfl⟩),
            (mem_atomT_args _ _ _).mpr ⟨j, hj, by rw [name_diag]; exact (numEqS_iff j p).mp he⟩⟩
        · have ha' := (slot_src rc del sl src arg hrep s a hs).mp ha
          refine ⟨_, (mem_Q rc del sl src arg (HQL w) _).mpr (Or.inr ⟨s, hs, rfl⟩),
            (mem_atomT_args _ _ _).mpr ⟨j, by rw [ha']; exact hj, ?_⟩⟩
          rw [(slot_tm rc del sl src arg hrep s a j t hs ha ((argOf_iff j a).mp hj)).mp hat,
            (tEq_iff _ _).mp he, name_diag]
      · rcases (mem_Q rc del sl src arg (HQL w) α).mp hα with ⟨d, hd, rfl⟩ | ⟨s, hs, rfl⟩
        · exact (symbolOccurs_iff d _).mpr ⟨d, Or.inl (hrc d hd.1), rfl, rfl⟩
        · have hsrc := (slot_src rc del sl src arg hrep s _ hs).mpr rfl
          exact (symbolOccurs_iff _ _).mpr ⟨_, (hrep.2.2.2.1 s _ hsrc).2, rfl, rfl⟩
  · exact fits_iff _ hOK (represents_HQ hw) _ (cqOf_famPQ _)
  · have : ((famPQ (qFams rc del sl src arg) (HQL w)).atoms, (qq w).head) =
        (famPQ (qFams rc del sl src arg) (HQL w)).ex := by rw [qq_head]; rfl
    rw [this]
    exact isCoreEx_iff_KS _ hOK HeadQ (HQL w) (represents_HQ hw)

end Comp

/-! ### Counting -/

theorem in3_unique {d e e' : Pos w} (h : In w 3 d e) (h' : In w 3 d e') (he : IsD w 3 e) (he' : IsD w 3 e') :
    e = e' := by
  have hl : ∀ x, IsD w 3 x → lv w x = 3 := fun x hx => (lv_eq_iff_isD (by norm_num) (by norm_num) x).mpr hx
  rcases lt_trichotomy e e' with hlt | heq | hlt
  · have := h'.2 e (le_of_lt h.1) hlt; rw [hl e he] at this; omega
  · exact heq
  · have := h.2 e' (le_of_lt h'.1) hlt; rw [hl e' he'] at this; omega

theorem qAtom_cAtom_disjoint (d : Pos w) (hq : QAtom d) (hc : CAtom d) : False := by
  obtain ⟨e₀, h₀, ⟨hl₀, -⟩⟩ := hq
  obtain ⟨e₁, h₁, ⟨hl₁, -⟩⟩ := hc
  have := in3_unique hl₀.2 hl₁.2 h₀.1.1 h₁.1.1
  subst this
  have a := (GC_iff e₀ 0 (by norm_num)).mp h₀.1.2.1
  have b := (GC_iff e₀ 1 (by norm_num)).mp h₁.1.2.1
  omega

open Classical in
theorem card_atoms_le :
    (Finset.univ.filter (QAtom (w := w))).card + (Finset.univ.filter (CAtom (w := w))).card ≤
      (Finset.univ.filter fun s : Pos w => IsD w 2 s).card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
    qAtom_cAtom_disjoint x (by simpa using h1) (by simpa using h2))]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨_, _, hl, -⟩ | ⟨_, _, hl, -⟩ <;> exact hl.1

open Classical in
theorem card_C_le (rc : Pos w → Prop) (hrc : ∀ d, rc d → QAtom d) :
    (famPQ (CFams rc) (HQL w)).atoms.card ≤ (Finset.univ.filter (QAtom (w := w))).card := by
  classical
  calc _ ≤ ((Finset.univ.filter (QAtom (w := w))).image fun d => atomT w d fun j => (j, j)).card :=
        Finset.card_le_card fun α hα => by
          obtain ⟨d, hd, rfl⟩ := (mem_C rc (HQL w) α).mp hα
          exact Finset.mem_image_of_mem _ (by simpa using hrc d hd)
    _ ≤ _ := Finset.card_image_le

open Classical in
theorem card_core_le (Q' : Finset Atom) (hc : IsCoreEx (Q', (qq w).head))
    (h₁ : HomTo (Q', (qq w).head) (qc w).canonical) (h₂ : HomTo (qc w).canonical (Q', (qq w).head)) :
    Q'.card ≤ (Finset.univ.filter (CAtom (w := w))).card := by
  classical
  obtain ⟨C₂, hC₂⟩ := exists_core (qc w)
  obtain ⟨f, hf⟩ := hC₂.2.2.2.trans h₂
  obtain ⟨g, hg⟩ := h₁.trans hC₂.2.2.1
  obtain ⟨σ, -, hσ⟩ := core_iso_perm hC₂.2.1 hc hf hg
  rw [← hσ, Finset.card_image_of_injective _ (perm_rename_injective σ)]
  calc C₂.card ≤ (qc w).body.toFinset.card := Finset.card_le_card hC₂.1
    _ ≤ ((Finset.univ.filter (CAtom (w := w))).image fun d => atomT w d fun j => (j, j)).card :=
        Finset.card_le_card fun α hα => by
          obtain ⟨d, hd, rfl⟩ := (mem_qc_body α).mp (List.mem_toFinset.mp hα)
          exact Finset.mem_image_of_mem _ (by simpa using hd)
    _ ≤ _ := Finset.card_image_le

open Classical in
theorem exists_slots (hw : 0 < w.length) (S : Finset Atom) (h : S.card ≤ (Finset.univ.filter fun s : Pos w => IsD w 2 s).card) :
    ∃ ι : Atom → Pos w, Set.InjOn ι ↑S ∧ ∀ α ∈ S, IsD w 2 (ι α) := by
  classical
  obtain ⟨g⟩ : Nonempty (S ↪ (Finset.univ.filter fun s : Pos w => IsD w 2 s)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_coe]; exact h)
  refine ⟨fun α => if hα : α ∈ S then (g ⟨α, hα⟩ : Pos w) else ⟨0, hw⟩, ?_, ?_⟩
  · intro α hα β hβ he
    simp only [Finset.mem_coe] at hα hβ
    simp only [dif_pos hα, dif_pos hβ] at he
    have := g.injective (Subtype.ext he)
    simpa using this
  · intro α hα
    simp only [dif_pos hα]
    exact (Finset.mem_filter.mp (g ⟨α, hα⟩).2).2

/-! ### Equality of atoms -/

theorem atomT_diag_eq_iff (d d' : Pos w) :
    (atomT w d fun j => (j, j)) = (atomT w d' fun j => (j, j)) ↔
      SymEqS (OffR w) (IxR w) d d' ∧ ∀ j j', ArgPairS (IxR w) d j d' j' → NumEqS (OffR w) j j' := by
  simp only [symEqS_iff, argPairS_iff, numEqS_iff, SymEq, ArgPair, atomT, name_diag]
  constructor
  · intro h
    simp only [Atom.mk.injEq] at h
    refine ⟨⟨h.1, by simpa using congrArg List.length h.2⟩, fun j j' ⟨hj, hj', hidx⟩ => ?_⟩
    obtain ⟨m, hm, hjm⟩ := List.getElem_of_mem hj
    have h1 := (args_getElem w d m j).mp (by rw [List.getElem?_eq_getElem hm, hjm])
    have h2 := (args_getElem w d' m j').mpr ⟨hj', by omega⟩
    have := congrArg (fun l => l[m]?) h.2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hm, hjm, h2, Option.map_some,
      Option.some.injEq] at this
    exact this
  · rintro ⟨⟨hrel, hlen⟩, harg⟩
    simp only [Atom.mk.injEq]
    refine ⟨hrel, list_eq_of_getElem (by simpa using hlen) fun m a a' ha ha' => ?_⟩
    simp only [List.getElem?_map] at ha ha'
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp ha'
    have h1 := (args_getElem w d m j).mp hj
    have h2 := (args_getElem w d' m j').mp hj'
    exact harg j j' ⟨h1.1, h2.1, by rw [h1.2, h2.2]⟩

/-! ### Renaming and representing -/

theorem mem_HQL (t : Tm w) (ht : t ∈ HQL w) : ∃ p, t = (p, p) := by
  unfold HQL at ht
  rcases h : firstItem w 0 with _ | e
  · rw [h] at ht; simp at ht
  · rw [h] at ht
    simp only [Option.map_some, Option.getD_some] at ht
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem ht
    obtain ⟨p, rfl, -, -⟩ := (headT_getElem e k _).mp (by rw [List.getElem?_eq_getElem hk, he])
    exact ⟨p, rfl⟩

theorem head_fixed (π : Equiv.Perm ℕ) (hπ : ∀ p, π (val w p) = val w p) : (qq w).head.map π = (qq w).head := by
  rw [qq_head, List.map_map]
  apply List.map_congr_left
  intro t ht
  obtain ⟨p, rfl⟩ := mem_HQL t ht
  simp [name_diag, hπ]

theorem C_fixed (rc : Pos w → Prop) (π : Equiv.Perm ℕ) (hπ : ∀ p, π (val w p) = val w p) :
    (famPQ (CFams rc) (HQL w)).atoms.image (Atom.rename π) = (famPQ (CFams rc) (HQL w)).atoms := by
  conv_rhs => rw [← Finset.image_id (s := (famPQ (CFams rc) (HQL w)).atoms)]
  apply Finset.image_congr
  intro α hα
  obtain ⟨d, -, rfl⟩ := (mem_C rc (HQL w) α).mp hα
  simp only [id, atomT, Atom.rename, List.map_map]
  congr 1
  apply List.map_congr_left; intro j _; simp [name_diag, hπ]

theorem good_perm (π : Equiv.Perm ℕ) (hπ : ∀ p, π (val w p) = val w p) (Q : Finset Atom) :
    Good (Spec.parse w) (Q.image (Atom.rename π)) ↔ Good (Spec.parse w) Q := by
  have hfix := head_fixed π hπ
  unfold Good
  rw [parse_query]
  refine and_congr ?_ (and_congr ?_ ?_)
  · unfold Instance.InLanguage IsCQ
    rw [parse_query]
    simp only [cqOf, Finset.mem_toList]
    refine and_congr (and_congr Iff.rfl (and_congr Iff.rfl ?_)) ?_
    · refine forall_congr' fun v => imp_congr_right fun hv => ?_
      have hv' : π v = v := by
        rw [qq_head] at hv
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
        obtain ⟨p, rfl⟩ := mem_HQL t ht
        rw [name_diag, hπ]
      constructor
      · rintro ⟨α, hα, hvα⟩
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
        simp only [Atom.rename_args, List.mem_map] at hvα
        obtain ⟨u, hu, hue⟩ := hvα
        rw [← hv'] at hue
        exact ⟨β, hβ, π.injective hue ▸ hu⟩
      · rintro ⟨β, hβ, hvβ⟩
        exact ⟨_, Finset.mem_image_of_mem _ hβ, by
          simp only [Atom.rename_args, List.mem_map]; exact ⟨v, hvβ, hv'⟩⟩
    · constructor
      · intro h β hβ
        have := h _ (Finset.mem_image_of_mem (Atom.rename π) hβ)
        rwa [Atom.symbol_rename] at this
      · intro h α hα
        obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
        rw [Atom.symbol_rename]; exact h β hβ
  · have hans : ∀ I a, Answers (cqOf (qq w).head (Q.image (Atom.rename π))) I a ↔
        Answers (cqOf (qq w).head Q) I a := by
      intro I a
      rw [answers_iff_homTo, answers_iff_homTo, cqOf_canonical, cqOf_canonical]
      exact homTo_perm_left π _ _ _ hfix
    simp only [Fits, hans]
  · exact isCoreEx_perm_iff π Q _ hfix

theorem C_vals (rc : Pos w → Prop) : ∀ α ∈ (famPQ (CFams rc) (HQL w)).atoms, ∀ v ∈ α.args, ∃ p, val w p = v := by
  intro α hα v hv
  obtain ⟨d, -, rfl⟩ := (mem_C rc (HQL w) α).mp hα
  obtain ⟨j, -, he⟩ := (mem_atomT_args d _ _).mp hv
  exact ⟨j, by rw [← he, name_diag]⟩

open Classical in
/-- **Representing a set of atoms** relative to `C`, after renaming its new variables. -/
theorem represent (hw : 0 < w.length) (rc : Pos w → Prop)
    (hinj : ∀ d d', rc d → rc d' → (atomT w d fun j => (j, j)) = (atomT w d' fun j => (j, j)) → d = d')
    (Q : Finset Atom)
    (hsym : ∀ α ∈ Q \ (famPQ (CFams rc) (HQL w)).atoms,
      ∃ a, SymOcc a ∧ relV w a = α.rel ∧ (args w a).length = α.args.length)
    (hcard : (Q \ (famPQ (CFams rc) (HQL w)).atoms).card ≤
      (Finset.univ.filter fun s : Pos w => IsD w 2 s).card) :
    ∃ π : Equiv.Perm ℕ, (∀ p, π (val w p) = val w p) ∧
    ∃ (del sl : Pos w → Prop) (src : Pos w → Pos w → Prop) (arg : Pos w → Pos w → Tm w → Prop),
      RepOK rc del sl src arg ∧ (famPQ (qFams rc del sl src arg) (HQL w)).atoms = Q.image (Atom.rename π) ∧
      (Finset.univ.filter del).card + (Finset.univ.filter sl).card =
        (sd (famPQ (CFams rc) (HQL w)).atoms (Q.image (Atom.rename π))).card := by
  set C := (famPQ (CFams rc) (HQL w)).atoms with hC
  obtain ⟨ι, hι, hιD⟩ := exists_slots hw (Q \ C) hcard
  let σ : Atom → Pos w := fun α => if h : α ∈ Q \ C then (hsym α h).choose else ⟨0, hw⟩
  have hσ : ∀ α ∈ Q \ C, SymOcc (σ α) ∧ relV w (σ α) = α.rel ∧ (args w (σ α)).length = α.args.length :=
    fun α h => by simp only [σ, dif_pos h]; exact (hsym α h).choose_spec
  obtain ⟨π, hπ, hname⟩ := rename_exists C Q (C_vals rc) ι σ hι hιD (fun α h => (hσ α h).2.2)
  refine ⟨π, hπ, ?_⟩
  have hCfix : C.image (Atom.rename π) = C := C_fixed rc π hπ
  set Q₁ := Q.image (Atom.rename π) with hQ₁
  have hmem₁ : ∀ α, α ∈ Q₁ \ C ↔ ∃ β ∈ Q \ C, β.rename π = α := by
    intro α
    simp only [Finset.mem_sdiff, hQ₁, Finset.mem_image]
    constructor
    · rintro ⟨⟨β, hβ, rfl⟩, hn⟩
      refine ⟨β, ⟨hβ, fun hβC => hn ?_⟩, rfl⟩
      rw [← hCfix]; exact Finset.mem_image_of_mem _ hβC
    · rintro ⟨β, ⟨hβ, hn⟩, rfl⟩
      refine ⟨⟨β, hβ, rfl⟩, fun hC' => hn ?_⟩
      rw [← hCfix] at hC'
      obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp hC'
      rwa [perm_rename_injective π he] at hγ
  let back : Atom → Atom := Atom.rename π.symm
  have hback : ∀ β : Atom, back (β.rename π) = β := fun β => by
    simp only [back, Atom.rename_rename]
    have : ⇑π.symm ∘ ⇑π = id := by funext v; simp
    rw [this, Atom.rename_id']
  let τ : Atom → ℕ → Tm w := fun α k =>
    if h : ∃ t, name w t = α.args.getD k 0 then h.choose else (⟨0, hw⟩, ⟨0, hw⟩)
  obtain ⟨del, sl, src, arg, hrep, hatoms, hcnt⟩ := encode rc (HQL w) hinj Q₁ (ι ∘ back) (σ ∘ back) τ
    (by
      intro α hα α' hα' he
      obtain ⟨β, hβ, rfl⟩ := (hmem₁ α).mp hα
      obtain ⟨β', hβ', rfl⟩ := (hmem₁ α').mp hα'
      simp only [Function.comp, hback] at he
      rw [hι hβ hβ' he])
    (by
      intro α hα
      obtain ⟨β, hβ, rfl⟩ := (hmem₁ α).mp hα
      simp only [Function.comp, hback]
      obtain ⟨h1, h2, h3⟩ := hσ β hβ
      exact ⟨h1, by simp [h2], by simp [h3]⟩)
    (by
      intro α hα k hk
      obtain ⟨β, hβ, rfl⟩ := (hmem₁ α).mp hα
      have hk' : k < β.args.length := by simpa using hk
      have hex : ∃ t, name w t = (β.rename π).args.getD k 0 := by
        obtain ⟨t, ht⟩ := hname β hβ _ (List.getElem_mem hk')
        exact ⟨t, by simp [List.getD_eq_getElem?_getD, List.getElem?_map, hk', ht]⟩
      simp only [τ, dif_pos hex]
      rw [hex.choose_spec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      rfl)
  exact ⟨del, sl, src, arg, hrep, hatoms, hcnt⟩

end MT

end PF
