import Proof.HSem

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

theorem gC_of_s {e : Out A} (h : tg e = .s) : gC e = .s := by simp [gC, h]
theorem gC_of_z {e : Out A} (h : tg e = .z) : gC e = .z := by simp [gC, h]
theorem gC_of_o {e : Out A} (h : tg e = .o) : gC e = .o := by simp [gC, h]
theorem gC_of_e {e : Out A} (h : tg e = .e) : gC e = .e := by simp [gC, h]
theorem gC_of_var {e : Out A} (h : tg e = .var) : gC e = .var (co e 0) := by simp [gC, h]
theorem gC_of_cl {e : Out A} (h : tg e = .cl) : gC e = .cl (co e 0) := by simp [gC, h]
theorem gC_of_oc {e : Out A} {n : Bool} (h : tg e = ocTag n) :
    gC e = .oc (co e 0) (co e 1) n := by cases n <;> simp [gC, h, ocTag]
theorem gC_of_bn {e : Out A} {n : Bool} (h : tg e = bnTag n) : gC e = bn n := by
  cases n <;> simp [gC, h, bnTag, bn]

theorem nonPos_of {e : Out A} (h : tg e = .s ∨ tg e = .z ∨ tg e = .o ∨ tg e = .e ∨ tg e = .var ∨
    tg e = .cl ∨ tg e = .ocP ∨ tg e = .ocN) : NonPos e := by
  unfold NonPos; rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> simp

theorem nonPos_oc {e : Out A} {n : Bool} (h : tg e = ocTag n) : NonPos e := by
  cases n <;> simp [NonPos, h, ocTag]
theorem nonPos_bn {e : Out A} {n : Bool} (h : tg e = bnTag n) : NonPos e := by
  cases n <;> simp [NonPos, h, bnTag]

theorem clStart_gC {e : Out A} : ClStart (gC e) ↔
    (tg e = .cl ∧ ClMin (co e 0)) ∨ (tg e = .e ∧ ∀ c : A, ¬ IsCl c) := by
  unfold ClStart
  constructor
  · rintro (⟨c, hc, hm⟩ | ⟨he, hn⟩)
    · obtain ⟨h1, rfl⟩ := gC_cl.mp hc; exact Or.inl ⟨h1, hm⟩
    · exact Or.inr ⟨gC_e.mp he, hn⟩
  · rintro (⟨h1, hm⟩ | ⟨h1, hn⟩)
    · exact Or.inl ⟨_, gC_of_cl h1, hm⟩
    · exact Or.inr ⟨gC_of_e h1, hn⟩

theorem db_iff (p : Edb qH) (l : List (Out A)) :
    RelOn (rDb p) l ↔ (∀ e ∈ l, NonPos e) ∧ HDb ⟨p.1, l.map gC⟩ := by
  obtain ⟨p, hp⟩ := p
  have hp' := hp
  rw [edb_eq] at hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
  rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [db10, hdb10]
    constructor
    · rintro ⟨x0, x1, rfl, h0, h1, hq⟩
      refine ⟨by simp [nonPos_of, h0, h1], co x1 0, ?_, hq⟩
      simp [gC_of_s h0, gC_of_var h1]
    · rintro ⟨hnp, x, hl, hq⟩
      obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, l = [x0, x1] := List.length_eq_two.mp (by
        simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnp
      obtain ⟨h0, h1⟩ := hl
      obtain ⟨h1a, rfl⟩ := gC_var.mp h1
      exact ⟨x0, x1, rfl, (gC_s hnp.1).mp h0, h1a, hq⟩
  · rw [db11, hdb11]
    constructor
    · rintro ⟨x0, x1, rfl, h0, hnv, h1⟩
      have hnp1 : NonPos x1 := by
        rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact nonPos_of (by simp [h])
      refine ⟨by simp [nonPos_of, h0, hnp1], gC x1, ?_, hnv, clStart_gC.mpr h1⟩
      simp [gC_of_s h0]
    · rintro ⟨hnp, u, hl, hnv, hu⟩
      obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, l = [x0, x1] := List.length_eq_two.mp (by
        simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnp
      obtain ⟨h0, rfl⟩ := hl
      exact ⟨x0, x1, rfl, (gC_s hnp.1).mp h0, hnv, clStart_gC.mp hu⟩
  · rw [db12, hdb12]
    constructor
    · rintro ⟨x0, x1, x2, rfl, h0, h1, h2, hv, hq⟩
      refine ⟨by simp [nonPos_of, h0, h1, h2], co x0 0, ?_, hv, hq⟩
      simp [gC_of_var h0, gC_of_z h1, gC_of_o h2]
    · rintro ⟨hnp, x, hl, hv, hq⟩
      obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, l = [x0, x1, x2] := List.length_eq_three.mp (by
        simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, h1, h2⟩ := hl
      obtain ⟨h0a, rfl⟩ := gC_var.mp h0
      exact ⟨x0, x1, x2, rfl, h0a, gC_z.mp h1, gC_o.mp h2, hv, hq⟩
  · rw [db13, hdb13]
    constructor
    · rintro ⟨x0, x1, x2, rfl, h0, h1, h2, hv, hq⟩
      refine ⟨by simp [nonPos_of, h0, h1, h2], co x0 0, ?_, hv, hq⟩
      simp [gC_of_var h0, gC_of_z h1, gC_of_o h2]
    · rintro ⟨hnp, x, hl, hv, hq⟩
      obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, l = [x0, x1, x2] := List.length_eq_three.mp (by
        simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, h1, h2⟩ := hl
      obtain ⟨h0a, rfl⟩ := gC_var.mp h0
      exact ⟨x0, x1, x2, rfl, h0a, gC_z.mp h1, gC_o.mp h2, hv, hq⟩
  · rw [db14, hdb14]
    constructor
    · rintro ⟨x0, x1, x2, x3, rfl, h0, h1, h2, h3, hs⟩
      refine ⟨by simp [nonPos_of, h0, h1, h2, h3], co x0 0, co x3 0, ?_, hs⟩
      simp [gC_of_var h0, gC_of_z h1, gC_of_o h2, gC_of_var h3]
    · rintro ⟨hnp, x, y, hl, hs⟩
      obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four (by simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, h1, h2, h3⟩ := hl
      obtain ⟨h0a, rfl⟩ := gC_var.mp h0
      obtain ⟨h3a, rfl⟩ := gC_var.mp h3
      exact ⟨x0, x1, x2, x3, rfl, h0a, gC_z.mp h1, gC_o.mp h2, h3a, hs⟩
  · rw [db15, hdb15]
    constructor
    · rintro ⟨x0, x1, x2, x3, rfl, h0, h1, h2, hl, h3⟩
      have hnp3 : NonPos x3 := by
        rcases h3 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact nonPos_of (by simp [h])
      refine ⟨by simp [nonPos_of, h0, h1, h2, hnp3], co x0 0, gC x3, ?_, hl, clStart_gC.mpr h3⟩
      simp [gC_of_var h0, gC_of_z h1, gC_of_o h2]
    · rintro ⟨hnp, x, u, hl, hlast, hu⟩
      obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four (by simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, h1, h2, rfl⟩ := hl
      obtain ⟨h0a, rfl⟩ := gC_var.mp h0
      exact ⟨x0, x1, x2, x3, rfl, h0a, gC_z.mp h1, gC_o.mp h2, hlast, clStart_gC.mp hu⟩
  · rw [db16, hdb16]
    constructor
    · rintro ⟨x0, x1, rfl, h0, hc, h1⟩
      have hnp1 : NonPos x1 := by
        rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact nonPos_of (by simp [h])
      refine ⟨by simp [nonPos_of, h0, hnp1], co x0 0, gC x1, ?_, hc, ?_⟩
      · simp [gC_of_cl h0]
      · rcases h1 with ⟨h, hs⟩ | ⟨h, hm⟩
        · exact Or.inl ⟨_, gC_of_cl h, hs⟩
        · exact Or.inr ⟨gC_of_e h, hm⟩
    · rintro ⟨hnp, c, u, hl, hc, hn⟩
      obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, l = [x0, x1] := List.length_eq_two.mp (by
        simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, rfl⟩ := hl
      obtain ⟨h0a, rfl⟩ := gC_cl.mp h0
      refine ⟨x0, x1, rfl, h0a, hc, ?_⟩
      rcases hn with ⟨d, hd, hs⟩ | ⟨he, hm⟩
      · obtain ⟨h1, rfl⟩ := gC_cl.mp hd; exact Or.inl ⟨h1, hs⟩
      · exact Or.inr ⟨gC_e.mp he, hm⟩
  · rw [db17, hdb17]
    constructor
    · rintro ⟨x0, rfl, h0⟩
      exact ⟨by simp [nonPos_of, h0], by simp [gC_of_e h0]⟩
    · rintro ⟨hnp, hl⟩
      obtain ⟨x0, rfl⟩ := length_eq_one' (by simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      exact ⟨x0, rfl, gC_e.mp hl⟩
  · rw [db18, hdb18]
    constructor
    · rintro ⟨x0, x1, rfl, h0, n, h1, heq, hf⟩
      refine ⟨by simp [nonPos_of, h0, nonPos_oc h1], co x0 0, co x1 1, n, ?_, ?_⟩
      · simp [gC_of_cl h0, gC_of_oc h1, heq]
      · rw [heq]; exact hf
    · rintro ⟨hnp, c, x, n, hl, hf⟩
      obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, l = [x0, x1] := List.length_eq_two.mp (by
        simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, h1⟩ := hl
      obtain ⟨h0a, rfl⟩ := gC_cl.mp h0
      obtain ⟨h1a, h1b, rfl⟩ := gC_oc.mp h1
      exact ⟨x0, x1, rfl, h0a, n, h1a, h1b.symm, by rw [h1b]; exact hf⟩
  · rw [db19, hdb19]
    constructor
    · rintro ⟨x0, x1, x2, x3, rfl, n, h0, h1, h2, ho, heq, h3⟩
      have hnp3 : NonPos x3 := by
        rcases h3 with ⟨h, -, -⟩ | ⟨n', h, -, -⟩
        · exact nonPos_of (by simp [h])
        · exact nonPos_oc h
      refine ⟨by simp [nonPos_oc h0, nonPos_of, h1, nonPos_bn h2, hnp3], co x0 0, co x0 1, n,
        gC x3, ?_, ho, ?_⟩
      · simp [gC_of_oc h0, gC_of_var h1, gC_of_bn h2, heq]
      · rcases h3 with ⟨h, he, hm⟩ | ⟨n', h, he, hs⟩
        · exact Or.inr ⟨by rw [gC_of_cl h, he], hm⟩
        · exact Or.inl ⟨co x3 1, n', by rw [gC_of_oc h, he], hs⟩
    · rintro ⟨hnp, c, x, n, u, hl, ho, hn⟩
      obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four (by simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, h1, h2, rfl⟩ := hl
      obtain ⟨h0a, rfl, rfl⟩ := gC_oc.mp h0
      obtain ⟨h1a, h1b⟩ := gC_var.mp h1
      refine ⟨x0, x1, x2, x3, rfl, n, h0a, h1a, gC_bn.mp h2, ho, h1b, ?_⟩
      rcases hn with ⟨x', n', hu, hs⟩ | ⟨hu, hm⟩
      · obtain ⟨h3a, h3b, h3c⟩ := gC_oc.mp hu
        exact Or.inr ⟨n', h3a, h3b, by rw [h3c]; exact hs⟩
      · obtain ⟨h3a, h3b⟩ := gC_cl.mp hu
        exact Or.inl ⟨h3a, h3b, hm⟩
  · rw [db20, hdb20]
    constructor
    · rintro ⟨x0, x1, x2, rfl, n, h0, h1, h2, ho, heq⟩
      refine ⟨by simp [nonPos_oc h0, nonPos_of, h1, nonPos_bn h2], co x0 0, co x0 1, n, ?_, ho⟩
      simp [gC_of_oc h0, gC_of_var h1, gC_of_bn h2, heq]
    · rintro ⟨hnp, c, x, n, hl, ho⟩
      obtain ⟨x0, x1, x2, rfl⟩ : ∃ x0 x1 x2, l = [x0, x1, x2] := List.length_eq_three.mp (by
        simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, h1, h2⟩ := hl
      obtain ⟨h0a, rfl, rfl⟩ := gC_oc.mp h0
      obtain ⟨h1a, h1b⟩ := gC_var.mp h1
      exact ⟨x0, x1, x2, rfl, n, h0a, h1a, gC_bn.mp h2, ho, h1b⟩
  · rw [db21, hdb21]
    constructor
    · rintro ⟨x0, rfl, h0, hc⟩
      exact ⟨by simp [nonPos_of, h0], co x0 0, by simp [gC_of_cl h0], hc⟩
    · rintro ⟨hnp, c, hl, hc⟩
      obtain ⟨x0, rfl⟩ := length_eq_one' (by simpa using congrArg List.length hl)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl
      obtain ⟨h0, rfl⟩ := gC_cl.mp hl
      exact ⟨x0, rfl, h0, hc⟩

end Hard
