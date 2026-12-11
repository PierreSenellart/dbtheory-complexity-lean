import Proof.Sound

/-!
# The well-formedness check `WFB` reads `WellFormedBoolean`
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- Equal numbers of items in two sibling classes (possibly empty). -/
theorem sameLen_iff {D : ℕ → ℕ → Prop} (hD : DOK l D) {L1 L2 : List ℕ}
    (h1 : L1 = [] ∨ SibList l L1) (h2 : L2 = [] ∨ SibList l L2) :
    ((∀ p ∈ L1, ∃ q ∈ L2, D p q) ∧ (∀ q ∈ L2, ∃ p ∈ L1, D p q)) ↔ L1.length = L2.length := by
  rcases h1 with rfl | s1 <;> rcases h2 with rfl | s2
  · simp
  · constructor
    · rintro ⟨-, h⟩
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ s2.ne
      obtain ⟨p, hp, -⟩ := h q hq; simp at hp
    · intro h; have := List.length_pos_of_ne_nil s2.ne; simp only [List.length_nil] at h; omega
  · constructor
    · rintro ⟨h, -⟩
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ s1.ne
      obtain ⟨q, hq, -⟩ := h p hp; simp at hq
    · intro h; have := List.length_pos_of_ne_nil s1.ne; simp only [List.length_nil] at h; omega
  · have hn1 : L1.Nodup := s1.sorted.imp ne_of_lt
    have hn2 : L2.Nodup := s2.sorted.imp ne_of_lt
    constructor
    · rintro ⟨h, h'⟩
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        obtain ⟨q, hq, hD'⟩ := h (L1[L2.length]) (List.getElem_mem hlt)
        rw [dok_mem hD s1 s2 (List.getElem_mem hlt) hq, List.Nodup.idxOf_getElem hn1] at hD'
        have := List.idxOf_lt_length_of_mem hq; omega
      · by_contra hlt
        push Not at hlt
        obtain ⟨p, hp, hD'⟩ := h' (L2[L1.length]) (List.getElem_mem hlt)
        rw [dok_mem hD s1 s2 hp (List.getElem_mem hlt), List.Nodup.idxOf_getElem hn2] at hD'
        have := List.idxOf_lt_length_of_mem hp; omega
    · intro hlen
      constructor
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        exact ⟨L2[i]'(by omega), List.getElem_mem _, (dok_get hD s1 s2 i i hi (by omega)).mpr rfl⟩
      · intro q hq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        exact ⟨L1[i]'(by omega), List.getElem_mem _, (dok_get hD s1 s2 i i (by omega) hi).mpr rfl⟩

theorem sib_or_digs {m : ℕ} (hm : (kk l m).IsMarker = true) : digs l m = [] ∨ SibList l (digs l m) := by
  by_cases h : digs l m = []
  · exact Or.inl h
  · exact Or.inr (sibList_digs hm h)

theorem sib_or_heads {r : ℕ} (hr : kk l r = .rule) : heads l r = [] ∨ SibList l (heads l r) := by
  by_cases h : heads l r = []
  · exact Or.inl h
  · exact Or.inr (sibList_heads hr h)

theorem sib_or_args {a : ℕ} (ha : kk l a = .relAtom) : args l a = [] ∨ SibList l (args l a) := by
  by_cases h : args l a = []
  · exact Or.inl h
  · exact Or.inr (sibList_args ha h)

theorem digOf_iff_digs {m d : ℕ} (hm : (kk l m).IsMarker = true) : DigOf l m d ↔ d ∈ digs l m := by
  rw [digOf_iff, mem_digs]; simp [hm]

theorem length_digs_digEnd (d : ℕ) : (digs l (digEnd l d)).length = ticks l d := by
  simp [digs, ticks]

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem decl_arity {d : ℕ} (hd : kd l .decl d) :
    digEnd l d < l.length ∧ kk l (digEnd l d) = .arity := by
  have hdn : digEnd l d < l.length := by
    by_contra h
    have h' : digEnd l d = l.length := le_antisymm (digEnd_le d) (by omega)
    have := g_last hg hd.1 h'
    rw [hd.2] at this; exact absurd this (by decide)
  refine ⟨hdn, ?_⟩
  have := g_after hg hdn; rw [hd.2] at this; exact mn_decl _ this

theorem arityM_iff {d am : ℕ} : ArityM l d am ↔ kd l .decl d ∧ am = digEnd l d := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have := h2.1
    refine ⟨h1, ?_⟩
    symm
    apply firstFrom_eq_of (by omega) (le_of_lt h2.1)
    · intro j hj1 hj2
      have := h4 j (by omega) (by omega) hj2
      unfold kp at this
      cases hm : (kk l j).IsMarker
      · rfl
      · exact absurd ⟨by omega, hm⟩ this
    · intro _; rw [h2.2]; rfl
  · rintro ⟨h1, rfl⟩
    obtain ⟨hdn, hka⟩ := decl_arity hg hn h1
    refine ⟨h1, ⟨hdn, hka⟩, (m_lt_digEnd_le d h1.1).1, fun z hz h1' h2' hk => ?_⟩
    have := not_marker_of_lt_digEnd (l := l) h1' h2'
    rw [hk.2] at this; exact absurd this (by decide)

omit hn in
theorem hasArity_view {R k : ℕ} :
    (viewInst l).program.HasArity R k ↔ ∃ d, kd l .decl d ∧ nameAt l d = R ∧ ticks l d = k := by
  unfold Program.HasArity viewInst
  simp only [List.mem_map, Prod.mk.injEq, mem_posIn, beq_iff_eq]
  constructor
  · rintro ⟨d, ⟨-, h1, h2⟩, h3, h4⟩; exact ⟨d, ⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨d, ⟨h1, h2⟩, h3, h4⟩; exact ⟨d, ⟨Nat.zero_le _, h1, h2⟩, h3, h4⟩

theorem arity_check {D : ℕ → ℕ → Prop} (hD : DOK l D) {m : ℕ} {L : List ℕ}
    (hL : L = [] ∨ SibList l L) (Pm : ℕ → Prop) (hPm : ∀ p, p < l.length → (Pm p ↔ p ∈ L))
    (hm : (kk l m).IsMarker = true) :
    (∃ d, d < l.length ∧ ∃ am, am < l.length ∧ NameEq l D d m ∧ ArityM l d am ∧
      (∀ h, h < l.length → Pm h → ∃ t, t < l.length ∧ DigOf l am t ∧ D h t) ∧
      (∀ t, t < l.length → DigOf l am t → ∃ h, h < l.length ∧ Pm h ∧ D h t)) ↔
    (viewInst l).program.HasArity (nameAt l m) L.length := by
  rw [hasArity_view hg]
  have hLl : ∀ p ∈ L, p < l.length := fun p hp => by
    rcases hL with rfl | s
    · simp at hp
    · exact isItem_lt (s.item p hp)
  constructor
  · rintro ⟨d, hdl, am, haml, hne, har, h1, h2⟩
    obtain ⟨hdd, rfl⟩ := (arityM_iff hg hn).mp har
    have hamk := (decl_arity hg hn hdd).2
    have hamm : (kk l (digEnd l d)).IsMarker = true := by rw [hamk]; rfl
    refine ⟨d, hdd, (nameEq_iff hD (by rw [hdd.2]; rfl) hm).mp hne, ?_⟩
    rw [← length_digs_digEnd]
    symm
    apply (sameLen_iff hD hL (sib_or_digs hamm)).mp
    constructor
    · intro p hp
      obtain ⟨t, -, ht, hDt⟩ := h1 p (hLl p hp) ((hPm p (hLl p hp)).mpr hp)
      exact ⟨t, (digOf_iff_digs hamm).mp ht, hDt⟩
    · intro t ht
      have htd := (digOf_iff_digs hamm).mpr ht
      obtain ⟨p, hpl, hp, hDt⟩ := h2 t (digOf_lt htd) htd
      exact ⟨p, (hPm p hpl).mp hp, hDt⟩
  · rintro ⟨d, hdd, hname, hticks⟩
    obtain ⟨hdn, hamk⟩ := decl_arity hg hn hdd
    have hamm : (kk l (digEnd l d)).IsMarker = true := by rw [hamk]; rfl
    have hlen : L.length = (digs l (digEnd l d)).length := by rw [length_digs_digEnd, hticks]
    obtain ⟨h1, h2⟩ := (sameLen_iff hD hL (sib_or_digs hamm)).mpr hlen
    refine ⟨d, hdd.1, digEnd l d, hdn, (nameEq_iff hD (by rw [hdd.2]; rfl) hm).mpr hname,
      (arityM_iff hg hn).mpr ⟨hdd, rfl⟩, fun h hhl hh => ?_, fun t htl ht => ?_⟩
    · obtain ⟨t, ht, hDt⟩ := h1 h ((hPm h hhl).mp hh)
      exact ⟨t, digOf_lt ((digOf_iff_digs hamm).mpr ht), (digOf_iff_digs hamm).mpr ht, hDt⟩
    · obtain ⟨p, hp, hDt⟩ := h2 t ((digOf_iff_digs hamm).mp ht)
      exact ⟨p, hLl p hp, (hPm p (hLl p hp)).mpr hp, hDt⟩

theorem bodyvar_iff {r x : ℕ} (hr : kd l .rule r) :
    (∃ φ ∈ (ruleV l r).body, x ∈ φ.vars) ↔
      ∃ o, o < l.length ∧ InRule l r o ∧ kp l isBodyVarK o ∧ nameAt l o = x := by
  rw [ruleV_eq]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    obtain ⟨⟨hal, hak⟩, hra⟩ := (mem_atoms hr.2).mp ha
    unfold atomV at hx
    split at hx
    · rename_i he
      simp only [Atom.vars, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨a, hal, hra, ⟨hal, by rw [he]; rfl⟩, rfl⟩
      · simp only [patternVars, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := hx
        by_cases hst : kk l s = .term
        · simp [symV, hst] at hxs
        · simp only [symV, hst, if_false, List.mem_singleton] at hxs
          obtain ⟨⟨hsl, hss⟩, has⟩ := (mem_syms hak).mp hs
          have hv : kk l s = .var := by revert hss hst; cases kk l s <;> simp [isSymK]
          exact ⟨s, hsl, inRule_of_inAtom hra has, ⟨hsl, by rw [hv]; rfl⟩, hxs.symm⟩
    · simp only [Atom.vars, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨⟨hyl, hyk⟩, hay⟩ := (mem_args hak).mp hy
      exact ⟨y, hyl, inRule_of_inAtom hra hay, ⟨hyl, by rw [hyk]; rfl⟩, rfl⟩
  · rintro ⟨o, hol, hro, hob, rfl⟩
    have hk := hob.2
    by_cases he : kk l o = .eqAtom
    · refine ⟨_, ⟨o, (mem_atoms hr.2).mpr ⟨⟨hol, by rw [he]; rfl⟩, hro⟩, rfl⟩, ?_⟩
      rw [atomV_eq he]; simp [Atom.vars]
    · by_cases hv : kk l o = .var
      · obtain ⟨a, hra, hae, hao⟩ := sym_in_eqAtom hg o hro (by rw [hv]; rfl)
        refine ⟨_, ⟨a, (mem_atoms hr.2).mpr ⟨⟨inRule_lt hra, by rw [hae]; rfl⟩, hra⟩, rfl⟩, ?_⟩
        rw [atomV_eq hae]
        simp only [Atom.vars, List.mem_cons, patternVars, List.mem_flatMap, List.mem_map]
        right
        refine ⟨_, ⟨o, (mem_syms (by rw [hae]; rfl)).mpr ⟨⟨hol, by rw [hv]; rfl⟩, hao⟩, rfl⟩, ?_⟩
        simp [symV, hv]
      · have ha : kk l o = .arg := by
          revert hk he hv; cases kk l o <;> simp [isBodyVarK]
        obtain ⟨a, hra, har, hao⟩ := arg_in_relAtom hg o hro ha
        refine ⟨_, ⟨a, (mem_atoms hr.2).mpr ⟨⟨inRule_lt hra, by rw [har]; rfl⟩, hra⟩, rfl⟩, ?_⟩
        rw [atomV_rel har]
        simp only [Atom.vars, List.mem_map]
        exact ⟨o, (mem_args (by rw [har]; rfl)).mpr ⟨⟨hol, ha⟩, hao⟩, rfl⟩

theorem bodyvar_iff' {r x : ℕ} (hr : kd l .rule r) :
    (∃ φ, (∃ a ∈ atoms l r, atomV l a = φ) ∧ x ∈ φ.vars) ↔
      ∃ o, o < l.length ∧ InRule l r o ∧ kp l isBodyVarK o ∧ nameAt l o = x := by
  have := bodyvar_iff hg hn (x := x) hr
  simp only [ruleV_eq, List.mem_map] at this
  exact this

theorem rule_wf_iff {D : ℕ → ℕ → Prop} (hD : DOK l D) {r : ℕ} (hr : kd l .rule r) :
    ((∃ d, d < l.length ∧ ∃ am, am < l.length ∧ NameEq l D d r ∧ ArityM l d am ∧
      (∀ h, h < l.length → (kd l .head h ∧ InRule l r h) →
        ∃ t, t < l.length ∧ DigOf l am t ∧ D h t) ∧
      (∀ t, t < l.length → DigOf l am t →
        ∃ h, h < l.length ∧ (kd l .head h ∧ InRule l r h) ∧ D h t)) ∧
    (∃ a, a < l.length ∧ kp l isAtomK a ∧ InRule l r a) ∧
    (∀ h, h < l.length → kd l .head h → InRule l r h →
      ∃ o, o < l.length ∧ kp l isBodyVarK o ∧ InRule l r o ∧ NameEq l D h o) ∧
    (∀ a, a < l.length → InRule l r a → kd l .relAtom a →
      ∃ d, d < l.length ∧ ∃ am, am < l.length ∧ NameEq l D d a ∧ ArityM l d am ∧
        (∀ y, y < l.length → (kd l .arg y ∧ InAtom l a y) →
          ∃ t, t < l.length ∧ DigOf l am t ∧ D y t) ∧
        (∀ t, t < l.length → DigOf l am t →
          ∃ y, y < l.length ∧ (kd l .arg y ∧ InAtom l a y) ∧ D y t))) ↔
    (ruleV l r).WellFormed (viewInst l).program := by
  unfold Rule.WellFormed
  have hrm : (kk l r).IsMarker = true := by rw [hr.2]; rfl
  rw [arity_check hg hn hD (sib_or_heads hr.2) _ (fun p _ => (mem_heads hr.2).symm) hrm]
  apply and_congr (by rw [ruleV_eq, List.length_map])
  apply and_congr
  · rw [ruleV_eq]
    simp only [ne_eq, List.map_eq_nil_iff]
    constructor
    · rintro ⟨a, -, hak, hra⟩ he
      have := (mem_atoms hr.2).mpr ⟨hak, hra⟩; rw [he] at this; simp at this
    · intro hne
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hak, hra⟩ := (mem_atoms hr.2).mp ha
      exact ⟨a, hak.1, hak, hra⟩
  apply and_congr
  · rw [ruleV_eq]
    simp only [List.mem_map]
    constructor
    · rintro h x ⟨hh, hhm, rfl⟩
      obtain ⟨hhk, hrh⟩ := (mem_heads hr.2).mp hhm
      obtain ⟨o, hol, hob, hro, hne⟩ := h hh hhk.1 hhk hrh
      have hom : (kk l o).IsMarker = true := by have := hob.2; revert this; cases kk l o <;> decide
      rw [nameEq_iff hD (by rw [hhk.2]; rfl) hom] at hne
      exact (bodyvar_iff' hg hn hr).mpr ⟨o, hol, hro, hob, hne.symm⟩
    · intro h hh hhl hhk hrh
      have hhm := (mem_heads hr.2).mpr ⟨hhk, hrh⟩
      have := h (nameAt l hh) ⟨hh, hhm, rfl⟩
      rw [bodyvar_iff' hg hn hr] at this
      obtain ⟨o, hol, hro, hob, hne⟩ := this
      have hom : (kk l o).IsMarker = true := by have := hob.2; revert this; cases kk l o <;> decide
      exact ⟨o, hol, hob, hro, (nameEq_iff hD (by rw [hhk.2]; rfl) hom).mpr hne.symm⟩
  · rw [ruleV_eq]
    simp only [List.mem_map]
    constructor
    · rintro h R ys ⟨a, ha, hae⟩
      obtain ⟨⟨hal, hak⟩, hra⟩ := (mem_atoms hr.2).mp ha
      have hrel : kk l a = .relAtom := by
        by_contra hne
        have he : kk l a = .eqAtom := by revert hak hne; cases kk l a <;> simp [isAtomK]
        rw [atomV_eq he] at hae; exact absurd hae (by simp)
      rw [atomV_rel hrel, Atom.rel.injEq] at hae
      obtain ⟨rfl, rfl⟩ := hae
      rw [List.length_map]
      exact (arity_check hg hn hD (sib_or_args hrel) _ (fun p _ => (mem_args hak).symm)
        (by rw [hrel]; rfl)).mp (h a hal hra ⟨hal, hrel⟩)
    · intro h a hal hra hrel
      have hak : isAtomK (kk l a) = true := by rw [hrel.2]; rfl
      have := h _ _ ⟨a, (mem_atoms hr.2).mpr ⟨⟨hal, hak⟩, hra⟩, atomV_rel hrel.2⟩
      rw [List.length_map] at this
      exact (arity_check hg hn hD (sib_or_args hrel.2) _ (fun p _ => (mem_args hak).symm)
        (by rw [hrel.2]; rfl)).mpr this

/-- **The well-formedness check.** -/
theorem wfb_iff {D : ℕ → ℕ → Prop} (hD : DOK l D) :
    WFB l D ↔ (viewInst l).program.WellFormedBoolean := by
  unfold WFB Program.WellFormedBoolean
  apply and_congr
  · unfold viewInst
    simp only [List.map_map]
    rw [List.nodup_map_iff_inj_on (posIn_nodup _ _ _)]
    constructor
    · intro h x hx y hy hxy
      obtain ⟨-, hxl, hxk⟩ := mem_posIn.mp hx
      obtain ⟨-, hyl, hyk⟩ := mem_posIn.mp hy
      rw [beq_iff_eq] at hxk hyk
      exact h x hxl y hyl ⟨hxl, hxk⟩ ⟨hyl, hyk⟩
        ((nameEq_iff hD (by rw [hxk]; rfl) (by rw [hyk]; rfl)).mpr hxy)
    · intro h x hxl y hyl hx hy hxy
      exact h x (mem_posIn.mpr ⟨Nat.zero_le _, hxl, by rw [hx.2]; rfl⟩) y
        (mem_posIn.mpr ⟨Nat.zero_le _, hyl, by rw [hy.2]; rfl⟩)
        ((nameEq_iff hD (by rw [hx.2]; rfl) (by rw [hy.2]; rfl)).mp hxy)
  apply and_congr
  · rw [hasArity_view hg]
    show _ ↔ ∃ d, kd l .decl d ∧ nameAt l d = nameAt l (digEnd l 0) ∧ ticks l d = 0
    constructor
    · rintro ⟨d, -, pa, hpal, am, -, hpa, hne, har, hno⟩
      replace hpa : kd l .ans pa := ⟨hpal, hpa⟩
      obtain ⟨hdd, rfl⟩ := (arityM_iff hg hn).mp har
      refine ⟨d, hdd, ?_, ?_⟩
      · rw [(nameEq_iff hD (by rw [hdd.2]; rfl) (by rw [hpa.2]; rfl)).mp hne, ans_unique hg hn hpa]
      · rw [← length_digs_digEnd, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
        intro t ht
        have hamm : (kk l (digEnd l d)).IsMarker = true := by
          rw [(decl_arity hg hn hdd).2]; rfl
        exact hno t (digOf_lt ((digOf_iff_digs hamm).mpr ht)) ((digOf_iff_digs hamm).mpr ht)
    · rintro ⟨d, hdd, hname, hticks⟩
      have hpa : kd l .ans (digEnd l 0) := ⟨digEnd_zero_lt hg hn, kk_ans_pos hg hn⟩
      obtain ⟨hdn, hamk⟩ := decl_arity hg hn hdd
      refine ⟨d, hdd.1, digEnd l 0, hpa.1, digEnd l d, hdn, hpa.2,
        (nameEq_iff hD (by rw [hdd.2]; rfl) (by rw [hpa.2]; rfl)).mpr hname,
        (arityM_iff hg hn).mpr ⟨hdd, rfl⟩, fun t _ ht => ?_⟩
      have hamm : (kk l (digEnd l d)).IsMarker = true := by rw [hamk]; rfl
      have := (digOf_iff_digs hamm).mp ht
      rw [← length_digs_digEnd, List.length_eq_zero_iff] at hticks
      rw [hticks] at this; simp at this
  · unfold viewInst
    simp only [List.mem_map]
    constructor
    · rintro h _ ⟨r, hr, rfl⟩
      obtain ⟨-, hrl, hrk⟩ := mem_posIn.mp hr
      rw [beq_iff_eq] at hrk
      exact (rule_wf_iff hg hn hD ⟨hrl, hrk⟩).mp (h r hrl ⟨hrl, hrk⟩)
    · intro h r hrl hrk
      exact (rule_wf_iff hg hn hD hrk).mpr
        (h _ ⟨r, mem_posIn.mpr ⟨Nat.zero_le _, hrl, by rw [hrk.2]; rfl⟩, rfl⟩)

end WithGrammar

end FCD
