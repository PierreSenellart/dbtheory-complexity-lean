import Proof.Basic

/-!
# Hardness, part 1: from small fitting queries to repair verification

Given base examples `Pb` (positive) and `Nb` (negative) for Boolean CQs and a bound `d`, we build
an instance of repair verification whose candidate is `U₀(0), …, U_d(0)`, with fresh unary
relations `U_m` (names `4m + 3`). The instance is a yes-instance iff no CQ with at most `d` atoms
(equivalently, no subset of `Pb` with at most `d` facts) fits `(Pb, Nb)`.
-/

namespace Problem

open Finset

abbrev RA := ℕ × List ℕ

def toAtom (p : RA) : Atom := ⟨p.1, p.2⟩

@[simp] lemma toAtom_rel (p : RA) : (toAtom p).rel = p.1 := rfl
@[simp] lemma toAtom_args (p : RA) : (toAtom p).args = p.2 := rfl

lemma toAtom_injective : Function.Injective toAtom := by
  intro a b h; cases a; cases b; simp_all [toAtom]

/-- The empty Boolean CQ. -/
def qEmpty : CQ := ⟨[], []⟩

def uAtoms (D : ℕ) : List RA := (List.range D).map fun m => (4 * m + 3, [0])

/-- The instance built from base examples. -/
def buildInst (Pb : List RA) (Nb : List (List RA)) (d : ℕ) : Instance :=
  ⟨qEmpty, [⟨(Pb ++ uAtoms (d + 1)).map toAtom, []⟩],
    Nb.flatMap (fun N => (List.range (d + 1)).map fun l =>
      ⟨(N ++ (uAtoms (d + 1)).filter (fun a => decide (a.1 ≠ 4 * l + 3))).map toAtom, []⟩),
    ⟨[], (uAtoms (d + 1)).map toAtom⟩⟩

/-! ### Edit distance from the empty query -/

lemma isCoreOf_qEmpty {C : Finset Atom} : IsCoreOf C qEmpty ↔ C = ∅ := by
  constructor
  · intro h
    have := h.1
    simpa [qEmpty] using this
  · rintro rfl
    refine ⟨by simp, fun h _ v hv => by simp [adom] at hv, ⟨id, by simp [IsHom, qEmpty,
      CQ.canonical]⟩, ⟨id, by simp [IsHom, qEmpty, CQ.canonical]⟩⟩

lemma val_empty (C : Finset Atom) (ρ : Equiv.Perm ℕ) : val ∅ C ρ = C.card := by
  unfold val
  simp only [empty_sdiff, sdiff_empty, empty_union]
  exact card_image_of_injective _ (Atom.rename_injective_of_injective ρ.injective)

lemma mem_editDistValues_qEmpty {p : CQ} (hp : p.head = []) {n : ℕ} :
    n ∈ editDistValues qEmpty p ↔ ∃ C, IsCoreOf C p ∧ n = C.card := by
  constructor
  · rintro ⟨C₁, C₂, ρ, h1, h2, -, rfl⟩
    obtain rfl := isCoreOf_qEmpty.1 h1
    exact ⟨C₂, h2, val_empty C₂ ρ⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨∅, C, 1, isCoreOf_qEmpty.2 rfl, hC, by simp [hp, qEmpty], (val_empty C 1).symm⟩

lemma editDist_qEmpty_le {p : CQ} (hp : p.head = []) {C : Finset Atom} (hC : IsCoreOf C p) :
    editDist qEmpty p ≤ C.card :=
  Nat.sInf_le ((mem_editDistValues_qEmpty hp).2 ⟨C, hC, rfl⟩)

lemma editDist_qEmpty_mem {p : CQ} (hp : p.head = []) :
    ∃ C, IsCoreOf C p ∧ editDist qEmpty p = C.card := by
  obtain ⟨C, hC⟩ := exists_core p
  have hne : (editDistValues qEmpty p).Nonempty :=
    ⟨_, (mem_editDistValues_qEmpty hp).2 ⟨C, hC, rfl⟩⟩
  exact (mem_editDistValues_qEmpty hp).1 (Nat.sInf_mem hne)

lemma proxLT_iff {q p p' : CQ} : ProxLT q p p' ↔ editDist q p < editDist q p' := by
  unfold ProxLT ProxLE; omega

/-! ### Fitting Boolean queries -/

lemma answers_nil_iff {p : CQ} (hp : p.head = []) {I : Finset Atom} :
    Answers p I [] ↔ HomTo (p.body.toFinset, []) (I, []) := by
  simp [Answers, HomTo, IsHom, hp]

lemma homTo_core {p : CQ} {C : Finset Atom} (hC : IsCoreOf C p) (hp : p.head = [])
    {I : Finset Atom} : Answers p I [] ↔ HomTo (C, []) (I, []) := by
  rw [answers_iff_homTo]
  constructor
  · intro h
    have := hC.2.2.2.trans h
    simpa [hp] using this
  · intro h
    exact hC.2.2.1.trans (by simpa [hp] using h)

/-! ### The U atoms -/

lemma mem_uAtoms {D : ℕ} {a : RA} : a ∈ uAtoms D ↔ ∃ m < D, a = (4 * m + 3, [0]) := by
  simp [uAtoms, eq_comm]

lemma uAtoms_rel_inj {D : ℕ} {a b : RA} (ha : a ∈ uAtoms D) (hb : b ∈ uAtoms D)
    (h : a.1 = b.1) : a = b := by
  obtain ⟨m, -, rfl⟩ := mem_uAtoms.1 ha
  obtain ⟨m', -, rfl⟩ := mem_uAtoms.1 hb
  simp only at h
  have : m = m' := by omega
  subst this; rfl

lemma uAtoms_nodup (D : ℕ) : (uAtoms D).Nodup := by
  unfold uAtoms
  refine List.Nodup.map (fun a b h => ?_) (List.nodup_range)
  simp only [Prod.mk.injEq] at h
  omega

lemma card_uAtoms (D : ℕ) : ((uAtoms D).map toAtom).toFinset.card = D := by
  rw [List.toFinset_card_of_nodup ((uAtoms_nodup D).map toAtom_injective)]
  simp [uAtoms]

/-- The candidate query is its own unique core. -/
lemma isCoreOf_cand {D : ℕ} {C : Finset Atom} (hC : IsCoreOf C ⟨[], (uAtoms D).map toAtom⟩) :
    C = ((uAtoms D).map toAtom).toFinset := by
  apply Finset.Subset.antisymm hC.1
  intro α hα
  obtain ⟨h, hh⟩ := hC.2.2.1
  have hmem := hh.2 α hα
  have hsub := hC.1 hmem
  simp only [CQ.canonical, List.mem_toFinset, List.mem_map] at hα hsub
  obtain ⟨a, ha, rfl⟩ := hα
  obtain ⟨b, hb, hb'⟩ := hsub
  have : b = a := uAtoms_rel_inj hb ha (by rw [← toAtom_rel b, hb']; rfl)
  subst this
  rw [← hb'] at hmem
  exact hmem

lemma editDist_cand (D : ℕ) : editDist qEmpty ⟨[], (uAtoms D).map toAtom⟩ = D := by
  obtain ⟨C, hC, h⟩ := editDist_qEmpty_mem (p := ⟨[], (uAtoms D).map toAtom⟩) rfl
  rw [h, isCoreOf_cand hC, card_uAtoms]

/-! ### The main equivalence -/

section
variable {Pb : List RA} {Nb : List (List RA)} {d : ℕ}

lemma mem_neg_buildInst {e : DataExample} :
    e ∈ (buildInst Pb Nb d).neg ↔ ∃ N ∈ Nb, ∃ l < d + 1,
      e = ⟨(N ++ (uAtoms (d + 1)).filter (fun a => decide (a.1 ≠ 4 * l + 3))).map toAtom, []⟩ := by
  simp [buildInst, eq_comm]

lemma isCQ_nil {p : CQ} (hp : p.head = []) : IsCQ 0 p ↔ True := by
  simp [IsCQ, hp]

lemma isCQ_iff_zero {p : CQ} : IsCQ 0 p ↔ p.head = [] := by
  constructor
  · intro h; exact List.length_eq_zero_iff.1 h.1
  · intro h; simp [IsCQ, h]

theorem buildInst_isYes_iff (h1 : ∀ a ∈ Pb, a.1 % 4 ≠ 3) (h2 : ∀ N ∈ Nb, ∀ a ∈ N, a.1 % 4 ≠ 3)
    (h3 : ∀ a ∈ Pb, 0 ∉ a.2) (h4 : Nb ≠ []) :
    IsYes (buildInst Pb Nb d) ↔ ¬∃ S : Finset Atom, S ⊆ (Pb.map toAtom).toFinset ∧
      S.card ≤ d ∧ ∀ N ∈ Nb, ¬HomTo (S, []) ((N.map toAtom).toFinset, []) := by
  classical
  -- the facts of the examples
  set P' : Finset Atom := ((Pb ++ uAtoms (d + 1)).map toAtom).toFinset with hP'
  have hpos : (buildInst Pb Nb d).pos = [⟨(Pb ++ uAtoms (d + 1)).map toAtom, []⟩] := rfl
  have hq : (buildInst Pb Nb d).query = qEmpty := rfl
  have hcand : (buildInst Pb Nb d).candidate = ⟨[], (uAtoms (d + 1)).map toAtom⟩ := rfl
  have hmemP' : ∀ α ∈ P', (∃ a ∈ Pb, α = toAtom a) ∨ ∃ m < d + 1, α = toAtom (4 * m + 3, [0]) := by
    intro α hα
    simp only [hP', List.mem_toFinset, List.mem_map, List.mem_append] at hα
    obtain ⟨a, ha | ha, rfl⟩ := hα
    · exact .inl ⟨a, ha, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := mem_uAtoms.1 ha
      exact .inr ⟨m, hm, rfl⟩
  have hmemN : ∀ N l α, α ∈ ((N ++ (uAtoms (d + 1)).filter
      (fun a => decide (a.1 ≠ 4 * l + 3))).map toAtom).toFinset →
      (∃ a ∈ N, α = toAtom a) ∨ ∃ m < d + 1, m ≠ l ∧ α = toAtom (4 * m + 3, [0]) := by
    intro N l α hα
    simp only [List.mem_toFinset, List.mem_map, List.mem_append, List.mem_filter] at hα
    obtain ⟨a, ha | ⟨ha, hne⟩, rfl⟩ := hα
    · exact .inl ⟨a, ha, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := mem_uAtoms.1 ha
      refine .inr ⟨m, hm, fun e => ?_, rfl⟩
      subst e; simp at hne
  have hwf : (buildInst Pb Nb d).WellFormed := by
    refine ⟨isCQ_iff_zero.2 rfl, fun e he => ?_⟩
    simp only [buildInst, List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap,
      List.mem_map, List.mem_range] at he
    rcases he with rfl | ⟨N, -, l, -, rfl⟩ <;> rfl
  have hinlang_cand : (buildInst Pb Nb d).InLanguage (buildInst Pb Nb d).candidate := by
    refine ⟨isCQ_iff_zero.2 rfl, fun α hα => .inr ⟨⟨(Pb ++ uAtoms (d + 1)).map toAtom, []⟩,
      List.mem_append_left _ (by rw [hpos]; exact List.mem_singleton_self _), α, ?_, rfl⟩⟩
    simp only [hcand, List.mem_map] at hα
    obtain ⟨a, ha, rfl⟩ := hα
    exact List.mem_map_of_mem (List.mem_append_right _ ha)
  have hfits_cand : Fits (buildInst Pb Nb d).candidate (buildInst Pb Nb d).pos
      (buildInst Pb Nb d).neg := by
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [hpos, List.mem_singleton] at he
      subst he
      exact ⟨fun x => x, by simp [hcand], fun α hα => by
        simp only [hcand, List.mem_map] at hα
        obtain ⟨a, ha, rfl⟩ := hα
        rw [Atom.rename_id', List.mem_toFinset]
        exact List.mem_map_of_mem (List.mem_append_right _ ha)⟩
    · obtain ⟨N, hN, l, hl, rfl⟩ := mem_neg_buildInst.1 he
      rintro ⟨h, -, hh⟩
      have := hh (toAtom (4 * l + 3, [0])) (by
        simp only [hcand, List.mem_map]
        exact ⟨_, mem_uAtoms.2 ⟨l, hl, rfl⟩, rfl⟩)
      rcases hmemN N l _ (by simpa using this) with ⟨a, ha, e⟩ | ⟨m, -, hml, e⟩
      · have := congrArg Atom.rel e
        simp only [Atom.rename_rel, toAtom_rel] at this
        exact h2 N hN a ha (by omega)
      · have := congrArg Atom.rel e
        simp only [Atom.rename_rel, toAtom_rel] at this
        exact hml (by omega)
  have hcandD : editDist (buildInst Pb Nb d).query (buildInst Pb Nb d).candidate = d + 1 := by
    rw [hq, hcand]; exact editDist_cand _
  unfold IsYes Instance.IsRepair
  simp only [hwf, hinlang_cand, hfits_cand, true_and, proxLT_iff, hcandD]
  apply not_congr
  constructor
  · rintro ⟨p, ⟨hpCQ, -⟩, ⟨hpPos, hpNeg⟩, hlt⟩
    have hph : p.head = [] := isCQ_iff_zero.1 (by simpa [hq, qEmpty] using hpCQ)
    obtain ⟨C, hC, hCd⟩ := editDist_qEmpty_mem hph
    rw [hq, hCd] at hlt
    have hposC : HomTo (C, []) (P', []) :=
      (homTo_core hC hph).1 (hpPos _ (by rw [hpos]; exact List.mem_singleton_self _))
    have hnegC : ∀ N ∈ Nb, ∀ l < d + 1, ¬HomTo (C, []) (((N ++ (uAtoms (d + 1)).filter
        (fun a => decide (a.1 ≠ 4 * l + 3))).map toAtom).toFinset, []) := by
      intro N hN l hl hh
      exact hpNeg _ (mem_neg_buildInst.2 ⟨N, hN, l, hl, rfl⟩) ((homTo_core hC hph).2 hh)
    -- a label not used by `C`
    obtain ⟨l, hl, hlC⟩ : ∃ l < d + 1, ∀ α ∈ C, α.rel ≠ 4 * l + 3 := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.range (d + 1)).image (fun l => 4 * l + 3) ⊆ C.image Atom.rel := by
        intro r hr
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨α, hα, e⟩ := hcon l (Finset.mem_range.1 hl)
        exact Finset.mem_image.2 ⟨α, hα, e⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b (e : 4 * a + 3 = 4 * b + 3) => by omega),
        Finset.card_range] at this
      have := Finset.card_image_le (s := C) (f := Atom.rel)
      omega
    obtain ⟨h, hh⟩ := hposC
    set C₀ := C.filter (fun α => α.rel % 4 ≠ 3) with hC₀
    refine ⟨C₀.image (Atom.rename h), ?_, ?_, ?_⟩
    · intro β hβ
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hβ
      rw [Finset.mem_filter] at hα
      rcases hmemP' _ (hh.2 α hα.1) with ⟨a, ha, e⟩ | ⟨m, -, e⟩
      · rw [e]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩
      · have := congrArg Atom.rel e
        simp only [Atom.rename_rel, toAtom_rel] at this
        exact absurd (by omega) hα.2
    · calc (C₀.image (Atom.rename h)).card ≤ C₀.card := Finset.card_image_le
        _ ≤ C.card := Finset.card_filter_le _ _
        _ ≤ d := by omega
    · intro N hN ⟨g, hg⟩
      apply hnegC N hN l hl
      refine ⟨fun v => if v ∈ adom C₀ then g (h v) else 0, by simp, fun α hα => ?_⟩
      by_cases hα3 : α.rel % 4 = 3
      · rcases hmemP' _ (hh.2 α hα) with ⟨a, ha, e⟩ | ⟨m, hm, e⟩
        · have := congrArg Atom.rel e
          simp only [Atom.rename_rel, toAtom_rel] at this
          exact absurd (this ▸ hα3) (h1 a ha)
        · have erel := congrArg Atom.rel e
          have eargs := congrArg Atom.args e
          simp only [Atom.rename_rel, Atom.rename_args, toAtom_rel, toAtom_args] at erel eargs
          obtain ⟨v, hv⟩ : ∃ v, α.args = [v] := by
            have hlen := congrArg List.length eargs
            simp only [List.length_map, List.length_cons, List.length_nil] at hlen
            exact List.length_eq_one_iff.1 hlen
          rw [hv] at eargs
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eargs
          have hvC₀ : v ∉ adom C₀ := by
            intro hvC
            obtain ⟨β, hβ, hvβ⟩ := mem_adom.1 hvC
            rw [Finset.mem_filter] at hβ
            rcases hmemP' _ (hh.2 β hβ.1) with ⟨b, hb, e'⟩ | ⟨m', -, e'⟩
            · have := congrArg Atom.args e'
              simp only [Atom.rename_args, toAtom_args] at this
              exact h3 b hb (this ▸ eargs ▸ List.mem_map_of_mem hvβ)
            · have := congrArg Atom.rel e'
              simp only [Atom.rename_rel, toAtom_rel] at this
              exact hβ.2 (by omega)
          have : α.rename (fun v => if v ∈ adom C₀ then g (h v) else 0) =
              toAtom (4 * m + 3, [0]) := by
            apply Atom.ext'
            · simp [erel]
            · simp [hv, hvC₀]
          rw [this]
          simp only [List.mem_toFinset, List.mem_map, List.mem_append, List.mem_filter]
          refine ⟨_, .inr ⟨mem_uAtoms.2 ⟨m, hm, rfl⟩, ?_⟩, rfl⟩
          have := hlC α hα
          simp only [ne_eq, decide_eq_true_eq]
          omega
      · have hαC₀ : α ∈ C₀ := Finset.mem_filter.2 ⟨hα, hα3⟩
        have e : α.rename (fun v => if v ∈ adom C₀ then g (h v) else 0) =
            (α.rename h).rename g := by
          rw [Atom.rename_rename]
          apply Atom.rename_congr
          intro x hx
          simp [mem_adom.2 ⟨α, hαC₀, hx⟩]
        rw [e]
        have := hg.2 _ (Finset.mem_image_of_mem _ hαC₀)
        simp only [List.mem_toFinset, List.mem_map] at this ⊢
        obtain ⟨a, ha, e'⟩ := this
        exact ⟨a, List.mem_append_left _ ha, e'⟩
  · rintro ⟨S, hSP, hSd, hSN⟩
    refine ⟨⟨[], S.toList⟩, ⟨isCQ_iff_zero.2 rfl, fun α hα => ?_⟩, ⟨fun e he => ?_, fun e he => ?_⟩,
      ?_⟩
    · refine .inr ⟨⟨(Pb ++ uAtoms (d + 1)).map toAtom, []⟩,
        List.mem_append_left _ (by rw [hpos]; exact List.mem_singleton_self _), α, ?_, rfl⟩
      have := hSP (Finset.mem_toList.1 hα)
      simp only [List.mem_toFinset, List.mem_map] at this ⊢
      obtain ⟨a, ha, e⟩ := this
      exact ⟨a, List.mem_append_left _ ha, e⟩
    · rw [hpos, List.mem_singleton] at he
      subst he
      refine ⟨fun x => x, rfl, fun α hα => ?_⟩
      have := hSP (Finset.mem_toList.1 hα)
      rw [Atom.rename_id']
      simp only [List.mem_toFinset, List.mem_map] at this ⊢
      obtain ⟨a, ha, e⟩ := this
      exact ⟨a, List.mem_append_left _ ha, e⟩
    · obtain ⟨N, hN, l, hl, rfl⟩ := mem_neg_buildInst.1 he
      rintro ⟨g, -, hg⟩
      apply hSN N hN
      refine ⟨g, rfl, fun α hα => ?_⟩
      have hαP := hSP hα
      simp only [List.mem_toFinset, List.mem_map] at hαP
      obtain ⟨a, ha, rfl⟩ := hαP
      rcases hmemN N l _ (by simpa using hg _ (Finset.mem_toList.2 hα)) with
        ⟨b, hb, e⟩ | ⟨m, -, -, e⟩
      · rw [e]; simp only [List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩
      · have := congrArg Atom.rel e
        simp only [Atom.rename_rel, toAtom_rel] at this
        exact absurd (by omega) (h1 a ha)
    · obtain ⟨C, hC⟩ := exists_core ⟨[], S.toList⟩
      have := editDist_qEmpty_le (p := ⟨[], S.toList⟩) rfl hC
      have hCS : C.card ≤ S.card := by
        have := Finset.card_le_card hC.1
        simpa using this
      rw [hq]
      omega

end

end Problem
