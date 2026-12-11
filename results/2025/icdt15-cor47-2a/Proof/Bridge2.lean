import Proof.Bridge1

/-!
# From instances to structures, part 2: the product

The homomorphism from the product query into the candidate, restated on the structure, and
the resulting characterization `IsYes x ↔ SYes A`.
-/

namespace Bridge

open FirstOrder Language Structure DescriptiveComplexity Problem Spec Read SY

set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section

open Classical

variable {A : Type} [L.Structure A] [Finite A]

section Codes

variable {m : ℕ} (σ : Fin m ≃ {e : A // Ex e})

/-- The position of an example element in the list of examples. -/
def exIdx (k : A) : ℕ := if hk : Ex k then (σ.symm ⟨k, hk⟩).1 else 0

theorem exIdx_lt {k : A} (hk : Ex k) : exIdx σ k < m := by
  simp only [exIdx, dif_pos hk]; exact (σ.symm ⟨k, hk⟩).2

theorem sigma_exIdx {k : A} (hk : Ex k) : (σ ⟨exIdx σ k, exIdx_lt σ hk⟩).1 = k := by
  have : (⟨exIdx σ k, exIdx_lt σ hk⟩ : Fin m) = σ.symm ⟨k, hk⟩ := by
    ext; simp [exIdx, dif_pos hk]
  rw [this, Equiv.apply_symm_apply]

theorem exIdx_sigma (k : Fin m) : exIdx σ (σ k).1 = k.1 := by
  simp only [exIdx, dif_pos (σ k).2]
  simp

/-- The product element coded by a list of values. -/
def relOf (l : List ℕ) : A → A → Prop := fun k n =>
  (Ex k ∧ NumIs n (l.getD (exIdx σ k + 1) 0)) ∨ (Num k ∧ k = n ∧ NumIs n (l.getD 0 0))

/-- The value of the `e_q` component of a product element. -/
def vq (R : A → A → Prop) : ℕ := if h : ∃ n, Num n ∧ R n n then numVal (choose h) else 0

/-- The value of the component of a product element at an example. -/
def vex (R : A → A → Prop) (e : A) : ℕ := if h : ∃ n, R e n then numVal (choose h) else 0

/-- The code of a product element. -/
def codeOf (R : A → A → Prop) : ℕ :=
  Core.code (vq R :: List.ofFn fun k : Fin m => vex R (σ k).1)

theorem vq_eq {R : A → A → Prop} {n0 : A} (h0 : Num n0 ∧ R n0 n0)
    (hu : ∀ n, Num n → R n n → n = n0) : vq R = numVal n0 := by
  have h : ∃ n, Num n ∧ R n n := ⟨n0, h0⟩
  simp only [vq, dif_pos h]
  rw [hu _ (choose_spec h).1 (choose_spec h).2]

theorem vex_eq {R : A → A → Prop} {e n0 : A} (h0 : R e n0) (hu : ∀ n, R e n → n = n0) :
    vex R e = numVal n0 := by
  have h : ∃ n, R e n := ⟨n0, h0⟩
  simp only [vex, dif_pos h]
  rw [hu _ (choose_spec h)]

end Codes

theorem map_factors {β : Type} (q : CQ) (pos : List DataExample) (f : DataExample → β) :
    (Core.factors q pos).map f = f (Core.canonEx q) :: List.ofFn fun k : Fin pos.length => f pos[k] := by
  simp only [Core.factors, List.map_cons]
  congr 1
  conv_lhs => rw [← List.ofFn_getElem (xs := pos)]
  rw [List.map_ofFn]
  rfl

theorem getD_ofFn {β : Type} {m : ℕ} (f : Fin m → β) (j : ℕ) (hj : j < m) (d : β) :
    (List.ofFn f).getD j d = f ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

variable (hW : WFProp A)
include hW

theorem not_num_of_ex {k : A} (h : Ex k) : ¬Num k := fun h' => ((c02 hW k).2.1 h').2.2.1 h

theorem not_qatom_of_ex {k : A} (h : Ex k) : ¬QAtom k := fun h' => ((c02 hW k).2.2.1 h').2.1 h

/-- The value at a position of a list read on the structure, as a reading of the element. -/
theorem numIs_listIs_iff {R : A → A → Prop} {l : List ℕ} (hl : ListIs R l) {i : A} (hi : Idx i)
    (hr : rank i < l.length) (n : A) : R i n ↔ NumIs n (l.getD (rank i) 0) := by
  rw [List.getD_eq_getElem _ _ hr]
  constructor
  · intro h
    obtain ⟨_, hn⟩ := listIs_get hW hl h
    exact hn
  · intro hn
    obtain ⟨n', hn'⟩ := (listIs_mem_iff hW hl hi).mpr hr
    obtain ⟨_, hn''⟩ := listIs_get hW hl hn'
    rw [numIs_inj hW hn hn'']
    exact hn'

variable [Nonempty A]

section Product

variable {x : Instance} (hx : Reads A x) (hwf : WellFormed x)
  (σ : Fin x.pos.length ≃ {e : A // Ex e}) (hσ : ∀ k, ExIs (σ k).1 x.pos[k])
include hx hwf hσ

/-- Atoms occurring in `(q, E, q')` with the same relation symbol have the same arity. -/
theorem arity_of_rel {a b : A} (ha : Atm a) (hb : Atm b) (hr : (atomOf a).rel = (atomOf b).rel) :
    (atomOf a).args.length = (atomOf b).args.length :=
  hwf.2.2.2.2 _ _ ((occurs_iff hW hx _).mpr ⟨a, ha, atomIs_atomOf hW ha⟩)
    ((occurs_iff hW hx _).mpr ⟨b, hb, atomIs_atomOf hW hb⟩) hr

theorem sprod_of_answers (h0 : ℕ → ℕ)
    (hh : (Core.qstar x.q x.pos).head.map h0 = x.cand.head)
    (hb : ∀ α ∈ (Core.qstar x.q x.pos).body,
      (⟨α.rel, α.args.map h0⟩ : Fact) ∈ x.cand.body.toFinset) : SProd (A := A) := by
  obtain ⟨hq, hqb, hpos, hc, hcb⟩ := hx
  let d : A := Classical.arbitrary A
  refine ⟨fun R => numOf d (h0 (codeOf σ R)), fun F hF => ?_, fun i hi => ?_⟩
  · obtain ⟨hF1, hF2, hF3, ⟨a, ha, hFa⟩, hF5, hF6⟩ := hF
    have hfex : ∀ k : Fin x.pos.length, ∃ f, F (σ k).1 f := fun k => hF2 _ (σ k).2
    choose f hf using hfex
    have hfo : ∀ k, FactOf (f k) (σ k).1 := by
      intro k
      rcases hF1 _ _ (hf k) with h | h
      · exact h.2
      · exact absurd h.1 (not_qatom_of_ex hW (σ k).2)
    have hfa : ∀ k, Atm (f k) := fun k => Or.inr (Or.inr (c24 hW _ _ (hfo k)).1)
    have haa : Atm a := Or.inl ha
    have hrel : ∀ k, (atomOf (f k)).rel = (atomOf a).rel := fun k =>
      (rel_eq_iff hW (atomIs_atomOf hW (hfa k)) (atomIs_atomOf hW haa)).mp (hF6 _ _ _ _ (hf k) hFa)
    have hlen : ∀ k, (atomOf (f k)).args.length = (atomOf a).args.length := fun k =>
      arity_of_rel hW ⟨hq, hqb, hpos, hc, hcb⟩ hwf σ hσ (hfa k) haa (hrel k)
    let sec : List Fact := atomOf a :: List.ofFn fun k => atomOf (f k)
    let α : Atom := ⟨(atomOf a).rel, (List.range (atomOf a).args.length).map (Core.col sec)⟩
    have hsec : sec ∈ List.sections ((Core.factors x.q x.pos).map fun e => e.facts.toList) := by
      rw [List.mem_sections, map_factors]
      refine List.Forall₂.cons ?_ ?_
      · simp only [Core.canonEx, Finset.mem_toList, List.mem_toFinset]
        exact (mem_body_iff hqb _).mpr ⟨a, ha, atomIs_atomOf hW haa⟩
      · rw [List.forall₂_iff_get]
        refine ⟨by simp, fun j h1 h2 => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn, Finset.mem_toList]
        exact ((hσ ⟨j, by simpa using h1⟩).1 _).mpr ⟨f _, hfo _, atomIs_atomOf hW (hfa _)⟩
    have hαmem : α ∈ (Core.qstar x.q x.pos).body := by
      change α ∈ Core.prodBody _
      unfold Core.prodBody
      rw [List.mem_filterMap]
      refine ⟨sec, hsec, ?_⟩
      simp only [sec, Core.secAtom]
      rw [if_pos]
      rw [List.all_eq_true]
      intro g hg
      simp only [List.mem_cons, List.mem_ofFn] at hg
      rcases hg with rfl | ⟨k, rfl⟩
      · simp
      · simp [hrel k, hlen k]
    have hcm := hb α hαmem
    rw [List.mem_toFinset] at hcm
    obtain ⟨c, hc', hcα⟩ := rep_of_mem hW hcb hcm
    have haα := atomIs_atomOf hW haa
    refine ⟨c, hc', fun a' ha' hFa' => ?_, fun i ⟨a', n0, ha', hFa', hn0⟩ => ?_⟩
    · rw [hF5 a' a ha' ha hFa' hFa]
      exact ⟨(rel_eq_iff hW haα hcα).mpr rfl, (arity_eq_iff hW haα hcα).mpr (by simp [α])⟩
    · rw [hF5 a' a ha' ha hFa' hFa] at hn0
      have hi : Idx i := (c18 hW _ _ _ hn0).2.1
      obtain ⟨hr, hv⟩ := listIs_val hW haα.2.2 hn0
      have hrc : rank i < (List.map h0 α.args).length := by simpa [α] using hr
      obtain ⟨n', hn'⟩ := (listIs_mem_iff hW hcα.2.2 hi).mpr hrc
      obtain ⟨_, hn''⟩ := listIs_get hW hcα.2.2 hn'
      simp only [α, List.getElem_map, List.getElem_range] at hn''
      have hcode : codeOf σ (argvec F i) = Core.col sec (rank i) := by
        simp only [codeOf, Core.col, sec, List.map_cons, List.map_ofFn]
        congr 2
        · rw [vq_eq (n0 := n0) ⟨(c18 hW _ _ _ hn0).2.2, Or.inr ⟨(c18 hW _ _ _ hn0).2.2, rfl, a, ha,
            hFa, hn0⟩⟩]
          · rw [List.getD_eq_getElem _ _ hr, hv]
          · rintro n hn (⟨hex, -⟩ | ⟨-, -, a'', ha'', hFa'', hn⟩)
            · exact absurd hn (not_num_of_ex hW hex)
            · rw [hF5 a'' a ha'' ha hFa'' hFa] at hn
              exact c19 hW _ _ _ _ hn hn0
        · congr 1
          funext k
          have hrk : rank i < (atomOf (f k)).args.length := by rw [hlen k]; exact hr
          obtain ⟨nk, hnk⟩ := (listIs_mem_iff hW (atomIs_atomOf hW (hfa k)).2.2 hi).mpr hrk
          obtain ⟨_, hvk⟩ := listIs_val hW (atomIs_atomOf hW (hfa k)).2.2 hnk
          rw [vex_eq (n0 := nk) (Or.inl ⟨(σ k).2, f k, hf k, hnk⟩)]
          · (try simp only [Function.comp_apply])
            rw [List.getD_eq_getElem _ _ hrk, hvk]
          · rintro n (⟨-, f', hf', hn⟩ | ⟨hnum, -⟩)
            · rw [hF3 _ _ _ hf' (hf k)] at hn
              exact c19 hW _ _ _ _ hn hnk
            · exact absurd hnum (not_num_of_ex hW (σ k).2)
      show Arg c i (numOf d (h0 (codeOf σ (argvec F i))))
      rw [hcode, numOf_of_numIs hW hn'']
      exact hn'
  · obtain ⟨n0, hn0⟩ := hi
    have hii : Idx i := (c12 hW _ _ hn0).1
    obtain ⟨hr, hv⟩ := listIs_val hW hq hn0
    have hrc : rank i < x.cand.head.length := by rw [hwf.2.2.1]; exact hr
    obtain ⟨n', hn'⟩ := (listIs_mem_iff hW hc hii).mpr hrc
    obtain ⟨_, hn''⟩ := listIs_get hW hc hn'
    have hhd : x.cand.head[rank i] = h0 ((Core.qstar x.q x.pos).head[rank i]'(by
        simpa [Core.qstar, Core.prodHead] using hr)) := by
      simp only [← hh, List.getElem_map]
    rw [hhd] at hn''
    have hcode : codeOf σ (headvec i) = (Core.qstar x.q x.pos).head[rank i]'(by
        simpa [Core.qstar, Core.prodHead] using hr) := by
      simp only [Core.qstar, Core.prodHead, List.getElem_map, List.getElem_range, codeOf]
      rw [map_factors]
      congr 2
      · rw [vq_eq (n0 := n0) ⟨(c12 hW _ _ hn0).2, Or.inr ⟨(c12 hW _ _ hn0).2, rfl, hn0⟩⟩]
        · simp only [Core.canonEx]
          rw [List.getD_eq_getElem _ _ hr, hv]
        · rintro n hn (⟨hex, -⟩ | ⟨-, -, hn⟩)
          · exact absurd hn (not_num_of_ex hW hex)
          · exact c13 hW _ _ _ hn hn0
      · congr 1
        funext k
        have hlk : x.pos[k].tuple.length = x.q.head.length :=
          hwf.2.2.2.1 _ (List.getElem_mem _)
        have hrk : rank i < x.pos[k].tuple.length := by rw [hlk]; exact hr
        obtain ⟨nk, hnk⟩ := (listIs_mem_iff hW (hσ k).2 hii).mpr hrk
        obtain ⟨_, hvk⟩ := listIs_val hW (hσ k).2 hnk
        rw [vex_eq (n0 := nk) (Or.inl ⟨(σ k).2, hnk⟩)]
        · (try simp only [Function.comp_apply])
          rw [List.getD_eq_getElem _ _ hrk, hvk]
        · rintro n (⟨-, hn⟩ | ⟨hnum, -⟩)
          · exact c22 hW _ _ _ _ hn hnk
          · exact absurd hnum (not_num_of_ex hW (σ k).2)
    show CHead i (numOf d (h0 (codeOf σ (headvec i))))
    rw [hcode, numOf_of_numIs hW hn'']
    exact hn'

theorem answers_of_sprod (hP : SProd (A := A)) :
    (Core.qstar x.q x.pos).Answers x.cand.body.toFinset x.cand.head := by
  obtain ⟨hq, hqb, hpos, hc, hcb⟩ := hx
  obtain ⟨h, hPF, hPH⟩ := hP
  refine ⟨fun v => numVal (h (relOf σ (Core.uncode v))), ?_, fun α hα => ?_⟩
  · apply List.ext_getElem (by simp [Core.qstar, Core.prodHead, hwf.2.2.1])
    intro r h1 h2
    have hr : r < x.q.head.length := by simpa [Core.qstar, Core.prodHead] using h1
    obtain ⟨i, n0, hii, hir, hn0⟩ := hq.2 r hr
    subst hir
    obtain ⟨_, hv⟩ := listIs_val hW hq hn0
    obtain ⟨_, hv'⟩ := listIs_val hW hc (hPH i ⟨n0, hn0⟩)
    rw [hv']
    simp only [Core.qstar, Core.prodHead, List.getElem_map, List.getElem_range, Core.uncode_code]
    congr 2
    funext k n
    apply propext
    rw [map_factors]
    simp only [relOf, headvec, Core.canonEx, List.getD_cons_zero, List.getD_cons_succ]
    apply or_congr
    · constructor
      · rintro ⟨hk, hn⟩
        refine ⟨hk, ?_⟩
        have hj := exIdx_lt σ hk
        rw [getD_ofFn _ _ hj] at hn
        have hed := hσ ⟨_, hj⟩
        rw [sigma_exIdx σ hk] at hed
        have hlk : x.pos[exIdx σ k].tuple.length = x.q.head.length :=
          hwf.2.2.2.1 _ (List.getElem_mem _)
        exact (numIs_listIs_iff hW hed.2 hii (by simp only [Fin.getElem_fin]; rw [hlk]; exact hr)
          n).mpr hn
      · rintro ⟨hk, hn⟩
        refine ⟨hk, ?_⟩
        have hj := exIdx_lt σ hk
        rw [getD_ofFn _ _ hj]
        have hed := hσ ⟨_, hj⟩
        rw [sigma_exIdx σ hk] at hed
        have hlk : x.pos[exIdx σ k].tuple.length = x.q.head.length :=
          hwf.2.2.2.1 _ (List.getElem_mem _)
        exact (numIs_listIs_iff hW hed.2 hii (by simp only [Fin.getElem_fin]; rw [hlk]; exact hr)
          n).mp hn
    · apply and_congr Iff.rfl
      apply and_congr Iff.rfl
      exact (numIs_listIs_iff hW hq hii hr n).symm
  · change α ∈ Core.prodBody _ at hα
    unfold Core.prodBody at hα
    rw [List.mem_filterMap] at hα
    obtain ⟨sec, hsec, hα⟩ := hα
    obtain ⟨s0, rest, rfl, hall, rfl⟩ := Core.mem_secAtom hα
    rw [List.mem_sections, map_factors] at hsec
    obtain ⟨hs0, hrest⟩ := List.forall₂_cons.mp hsec
    simp only [Core.canonEx, Finset.mem_toList, List.mem_toFinset] at hs0
    rw [List.forall₂_iff_get] at hrest
    obtain ⟨hlr, hrest⟩ := hrest
    simp only [List.length_ofFn] at hlr
    obtain ⟨a, ha, has0⟩ := rep_of_mem hW hqb hs0
    have hfex : ∀ k : Fin x.pos.length, ∃ f, FactOf f (σ k).1 ∧ AtomIs f (rest[k.1]'(by omega)) := by
      intro k
      have := hrest k.1 (by omega) (by simp)
      simp only [List.get_eq_getElem, List.getElem_ofFn, Finset.mem_toList] at this
      exact ((hσ k).1 _).mp this
    choose f hfo hfr using hfex
    let F : A → A → Prop := fun k g => (∃ hk : Ex k, g = f (σ.symm ⟨k, hk⟩)) ∨ (k = a ∧ g = a)
    have hFatom : ∀ k g, F k g → ∃ γ ∈ s0 :: rest, AtomIs g γ := by
      rintro k g (⟨hk, rfl⟩ | ⟨-, rfl⟩)
      · exact ⟨_, List.mem_cons_of_mem _ (List.getElem_mem _), hfr _⟩
      · exact ⟨s0, List.mem_cons_self, has0⟩
    have hPFF : IsPF F := by
      refine ⟨?_, ?_, ?_, ⟨a, ha, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
      · rintro k g (⟨hk, rfl⟩ | ⟨rfl, rfl⟩)
        · refine Or.inl ⟨hk, ?_⟩
          have := hfo (σ.symm ⟨k, hk⟩)
          rwa [Equiv.apply_symm_apply] at this
        · exact Or.inr ⟨ha, rfl⟩
      · intro e he
        exact ⟨_, Or.inl ⟨he, rfl⟩⟩
      · rintro k g g' (⟨hk, hg⟩ | ⟨hk, hg⟩) (⟨hk', hg'⟩ | ⟨hk', hg'⟩)
        · rw [hg, hg']
        · exact absurd (show QAtom k by rw [hk']; exact ha) (not_qatom_of_ex hW hk)
        · exact absurd (show QAtom k by rw [hk]; exact ha) (not_qatom_of_ex hW hk')
        · rw [hg, hg']
      · rintro a1 a2 h1 h2 (⟨hk, -⟩ | ⟨rfl, -⟩) (⟨hk', -⟩ | ⟨rfl, -⟩)
        · exact absurd h1 (not_qatom_of_ex hW hk)
        · exact absurd h1 (not_qatom_of_ex hW hk)
        · exact absurd h2 (not_qatom_of_ex hW hk')
        · rfl
      · intro k g k' g' hkg hkg'
        obtain ⟨γ, hγ, hgγ⟩ := hFatom k g hkg
        obtain ⟨γ', hγ', hgγ'⟩ := hFatom k' g' hkg'
        exact (rel_eq_iff hW hgγ hgγ').mpr ((hall γ hγ).1.trans (hall γ' hγ').1.symm)
    obtain ⟨c, hc', hca, hcarg⟩ := hPF F hPFF
    obtain ⟨hrel, har⟩ := hca a ha (Or.inr ⟨rfl, rfl⟩)
    have hcα := atomIs_atomOf hW (a := c) (Or.inr (Or.inl hc'))
    rw [List.mem_toFinset, mem_body_iff hcb]
    refine ⟨c, hc', ?_⟩
    have hl := (arity_eq_iff hW has0 hcα).mp har
    cases hφ : atomOf c with
    | mk r args =>
      rw [hφ] at hcα hl
      have heq : (⟨s0.rel, ((List.range s0.args.length).map (Core.col (s0 :: rest))).map
          fun v => numVal (h (relOf σ (Core.uncode v)))⟩ : Fact) = ⟨r, args⟩ := by
        congr 1
        · exact (rel_eq_iff hW has0 hcα).mp hrel
        · apply List.ext_getElem (by simpa using hl)
          intro j h1 h2
          have hj : j < s0.args.length := by simpa using h1
          obtain ⟨i, n0, hii, hij, hn0⟩ := has0.2.2.2 j hj
          subst hij
          obtain ⟨_, hv⟩ := listIs_val hW hcα.2.2 (hcarg i ⟨a, n0, ha, Or.inr ⟨rfl, rfl⟩, hn0⟩)
          simp only at hv
          rw [hv]
          simp only [List.getElem_map, List.getElem_range, Core.col, Core.uncode_code]
          congr 2
          funext k n
          apply propext
          simp only [relOf, argvec, List.map_cons, List.getD_cons_zero, List.getD_cons_succ]
          apply or_congr
          · apply and_congr_right
            intro hk
            have hj' := exIdx_lt σ hk
            have hrl : exIdx σ k < rest.length := by omega
            rw [List.getD_eq_getElem _ _ (by simpa using hrl), List.getElem_map]
            have hfk := hfr ⟨exIdx σ k, hj'⟩
            have hlen : (rest[exIdx σ k]).args.length = s0.args.length :=
              (hall _ (List.mem_cons_of_mem _ (List.getElem_mem _))).2
            rw [← numIs_listIs_iff hW hfk.2.2 hii (by rw [hlen]; exact hj) n]
            constructor
            · intro hn
              refine ⟨_, Or.inl ⟨hk, rfl⟩, ?_⟩
              have : σ.symm ⟨k, hk⟩ = ⟨exIdx σ k, hj'⟩ := by
                ext; simp [exIdx, dif_pos hk]
              rw [this]; exact hn
            · rintro ⟨g, (⟨hk', hgeq⟩ | ⟨hka, -⟩), hg⟩
              · have : σ.symm ⟨k, hk'⟩ = ⟨exIdx σ k, hj'⟩ := by
                  ext; simp [exIdx, dif_pos hk']
                rw [hgeq, this] at hg; exact hg
              · rw [hka] at hk; exact absurd ha (not_qatom_of_ex hW hk)
          · apply and_congr_right
            intro _
            apply and_congr_right
            intro _
            rw [← numIs_listIs_iff hW has0.2.2 hii hj n]
            constructor
            · intro hn; exact ⟨a, ha, Or.inr ⟨rfl, rfl⟩, hn⟩
            · rintro ⟨a', ha', (⟨hk, -⟩ | ⟨rfl, -⟩), hn⟩
              · exact absurd ha' (not_qatom_of_ex hW hk)
              · exact hn
      rw [heq]
      exact hcα

end Product

/-- **The yes-instances, read on the structure.** -/
theorem isYes_iff_sYes {x : Instance} (hx : Reads A x) : IsYes x ↔ SYes (A := A) := by
  obtain ⟨σ, hσ⟩ := exists_sigma hx.2.2.1
  rw [Core.isYes_iff]
  constructor
  · rintro ⟨hwf, hL, ⟨hF, hC⟩, ⟨h0, hh, hb⟩⟩
    exact ⟨(wellFormed_iff hW hx).mp hwf, (inLanguage_iff hW hx hwf).mp hL,
      (fitsPos_iff hW hx hwf).mp hF, (contained_iff' hW hx hwf).mp hC,
      sprod_of_answers hW hx hwf σ hσ h0 hh hb⟩
  · rintro ⟨hS, hL, hF, hC, hP⟩
    have hwf := (wellFormed_iff hW hx).mpr hS
    exact ⟨hwf, (inLanguage_iff hW hx hwf).mpr hL,
      ⟨(fitsPos_iff hW hx hwf).mpr hF, (contained_iff' hW hx hwf).mpr hC⟩,
      answers_of_sprod hW hx hwf σ hσ hP⟩

end

end Bridge
