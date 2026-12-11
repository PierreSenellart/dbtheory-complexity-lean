import Proof.HInv

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]


theorem edb_child {c : GTree (Cst A)} {g : GFact (Cst A)} (hc : (absInst A).IsPT qH c) (hl : c.label = g)
    (hp : 10 ≤ g.pred) : c = .node g [] ∧ HDb g := by
  have := pt_edb hc (hl ▸ hp)
  rw [hl] at this
  exact this

theorem shape_P {l : List (Cst A)} {cs : List (GTree (Cst A))} (hT : (absInst A).IsPT qH (.node ⟨1, l⟩ cs)) :
    ∃ x, l = [.var x] ∧ IsQVar x ∧
      ((¬ IsQAll x ∧ ∃ b T', (b = .z ∨ b = .o) ∧ cs = [.node ⟨12, [.var x, .z, .o]⟩ [], T'] ∧
          T'.label = ⟨2, [.var x, b]⟩ ∧ (absInst A).IsPT qH T') ∨
       (IsQAll x ∧ ∃ T1 T2, cs = [.node ⟨13, [.var x, .z, .o]⟩ [], T1, T2] ∧
          T1.label = ⟨2, [.var x, .z]⟩ ∧ T2.label = ⟨2, [.var x, .o]⟩ ∧ (absInst A).IsPT qH T1 ∧ (absInst A).IsPT qH T2)) := by
  obtain ⟨σ, hσ, h, ha, hcs, hch⟩ := pt_step hT (by simp)
  rcases prog_mem.mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [ginst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, List.map_cons, List.map_nil, GFact.mk.injEq] at ha hcs
  all_goals first | exact absurd ha.1 (by decide) | obtain ⟨-, rfl⟩ := ha
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, hx, hv, hq⟩ := hdb12.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h1, h3, h4, -⟩ := hx
    refine ⟨x, by rw [h1], hv, Or.inl ⟨hq, .z, d, Or.inl rfl, by rw [h1, h3, h4], ?_, hch d (by simp)⟩⟩
    rw [hd, h1, h3]
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, hx, hv, hq⟩ := hdb12.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h1, h3, h4, -⟩ := hx
    refine ⟨x, by rw [h1], hv, Or.inl ⟨hq, .o, d, Or.inr rfl, by rw [h1, h3, h4], ?_, hch d (by simp)⟩⟩
    rw [hd, h1, h4]
  · obtain ⟨c, d, d', rfl, hc, hd, hd'⟩ := map_label_three.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, hx, hv, hq⟩ := hdb13.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h1, h3, h4, -⟩ := hx
    refine ⟨x, by rw [h1], hv, Or.inr ⟨hq, d, d', by rw [h1, h3, h4], ?_, ?_,
      hch d (by simp), hch d' (by simp)⟩⟩
    · rw [hd, h1, h3]
    · rw [hd', h1, h4]


@[simp] theorem bn_inj {n m : Bool} : (bn n : Cst A) = bn m ↔ n = m := by
  cases n <;> cases m <;> simp [bn]

@[simp] theorem bn_ne_s {n : Bool} : (bn n : Cst A) ≠ .s := by cases n <;> simp [bn]
@[simp] theorem bn_ne_e {n : Bool} : (bn n : Cst A) ≠ .e := by cases n <;> simp [bn]
@[simp] theorem bn_ne_var {n : Bool} {x : A} : (bn n : Cst A) ≠ .var x := by cases n <;> simp [bn]
@[simp] theorem bn_ne_cl {n : Bool} {x : A} : (bn n : Cst A) ≠ .cl x := by cases n <;> simp [bn]
@[simp] theorem bn_ne_oc {n m : Bool} {x y : A} : (bn n : Cst A) ≠ .oc x y m := by
  cases n <;> simp [bn]

theorem shape_R {l : List (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node ⟨0, l⟩ cs)) :
    (∃ x T', l = [.s] ∧ QFirst x ∧ cs = [.node ⟨10, [.s, .var x]⟩ [], T'] ∧
        T'.label = ⟨1, [.var x]⟩ ∧ (absInst A).IsPT qH T') ∨
    (∃ u T', l = [.s] ∧ NoVar A ∧ ClStart u ∧ cs = [.node ⟨11, [.s, u]⟩ [], T'] ∧
        T'.label = ⟨3, [u]⟩ ∧ (absInst A).IsPT qH T') := by
  obtain ⟨σ, hσ, h, ha, hcs, hch⟩ := pt_step hT (by simp)
  rcases prog_mem.mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [ginst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, List.map_cons, List.map_nil, GFact.mk.injEq] at ha hcs
  all_goals first | exact absurd ha.1 (by decide) | obtain ⟨-, rfl⟩ := ha
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, hx, hv⟩ := hdb10.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h0, h1, -⟩ := hx
    refine Or.inl ⟨x, d, by rw [h0], hv, by rw [h0, h1], by rw [hd, h1], hch d (by simp)⟩
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨u, hx, hv, hu⟩ := hdb11.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h0, h2, -⟩ := hx
    refine Or.inr ⟨u, d, by rw [h0], hv, hu, by rw [h0, h2], by rw [hd, h2], hch d (by simp)⟩

theorem shape_A {l : List (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node ⟨2, l⟩ cs)) :
    (∃ x y b T', (b = .z ∨ b = .o) ∧ l = [.var x, b] ∧ QSucc x y ∧
        cs = [.node ⟨14, [.var x, .z, .o, .var y]⟩ [], T'] ∧
        T'.label = ⟨1, [.var y]⟩ ∧ (absInst A).IsPT qH T') ∨
    (∃ x u b T', (b = .z ∨ b = .o) ∧ l = [.var x, b] ∧ QLast x ∧ ClStart u ∧
        cs = [.node ⟨15, [.var x, .z, .o, u]⟩ [], T'] ∧
        T'.label = ⟨3, [u]⟩ ∧ (absInst A).IsPT qH T') ∨
    (∃ c x n, l = [.var x, bn n] ∧ IsOcc c x n ∧
        cs = [.node ⟨20, [.oc c x n, .var x, bn n]⟩ [] ]) := by
  obtain ⟨σ, hσ, h, ha, hcs, hch⟩ := pt_step hT (by simp)
  rcases prog_mem.mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [ginst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, List.map_cons, List.map_nil, GFact.mk.injEq] at ha hcs
  all_goals first | exact absurd ha.1 (by decide) | obtain ⟨-, rfl⟩ := ha
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, y, hx, hv⟩ := hdb14.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h1, h3, h4, h5, -⟩ := hx
    refine Or.inl ⟨x, y, .z, d, Or.inl rfl, by rw [h1, h3], hv, by rw [h1, h3, h4, h5],
      by rw [hd, h5], hch d (by simp)⟩
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, y, hx, hv⟩ := hdb14.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h1, h3, h4, h5, -⟩ := hx
    refine Or.inl ⟨x, y, .o, d, Or.inr rfl, by rw [h1, h4], hv, by rw [h1, h3, h4, h5],
      by rw [hd, h5], hch d (by simp)⟩
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, u, hx, hv, hu⟩ := hdb15.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h1, h3, h4, h2, -⟩ := hx
    refine Or.inr (Or.inl ⟨x, u, .z, d, Or.inl rfl, by rw [h1, h3], hv, hu,
      by rw [h1, h3, h4, h2], by rw [hd, h2], hch d (by simp)⟩)
  · obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨x, u, hx, hv, hu⟩ := hdb15.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h1, h3, h4, h2, -⟩ := hx
    refine Or.inr (Or.inl ⟨x, u, .o, d, Or.inr rfl, by rw [h1, h4], hv, hu,
      by rw [h1, h3, h4, h2], by rw [hd, h2], hch d (by simp)⟩)
  · obtain ⟨c, rfl, hc⟩ := map_label_one.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨cc, x, n, hx, hv⟩ := hdb20.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h8, h1, h6, -⟩ := hx
    refine Or.inr (Or.inr ⟨cc, x, n, by rw [h1, h6], hv, by rw [h8, h1, h6]⟩)

theorem shape_Chk {l : List (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node ⟨3, l⟩ cs)) :
    (∃ c u T1 T2, l = [.cl c] ∧ IsCl c ∧ ClNext c u ∧
        cs = [.node ⟨16, [.cl c, u]⟩ [], T1, T2] ∧ T1.label = ⟨4, [.cl c]⟩ ∧
        T2.label = ⟨3, [u]⟩ ∧ (absInst A).IsPT qH T1 ∧ (absInst A).IsPT qH T2) ∨
    (l = [.e] ∧ cs = [.node ⟨17, [.e]⟩ [] ]) := by
  obtain ⟨σ, hσ, h, ha, hcs, hch⟩ := pt_step hT (by simp)
  rcases prog_mem.mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [ginst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, List.map_cons, List.map_nil, GFact.mk.injEq] at ha hcs
  all_goals first | exact absurd ha.1 (by decide) | obtain ⟨-, rfl⟩ := ha
  · obtain ⟨c, d, d', rfl, hc, hd, hd'⟩ := map_label_three.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨cc, u, hx, hv, hu⟩ := hdb16.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h2, h7, -⟩ := hx
    refine Or.inl ⟨cc, u, d, d', by rw [h2], hv, hu, by rw [h2, h7], by rw [hd, h2],
      by rw [hd', h7], hch d (by simp), hch d' (by simp)⟩
  · obtain ⟨c, rfl, hc⟩ := map_label_one.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    have hx := hdb17.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h2, -⟩ := hx
    exact Or.inr ⟨by rw [h2], by rw [h2]⟩

theorem shape_Sat {l : List (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node ⟨4, l⟩ cs)) :
    ∃ c x n T', l = [.cl c] ∧ OcFirst c x n ∧ cs = [.node ⟨18, [.cl c, .oc c x n]⟩ [], T'] ∧
        T'.label = ⟨5, [.oc c x n]⟩ ∧ (absInst A).IsPT qH T' := by
  obtain ⟨σ, hσ, h, ha, hcs, hch⟩ := pt_step hT (by simp)
  rcases prog_mem.mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [ginst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, List.map_cons, List.map_nil, GFact.mk.injEq] at ha hcs
  all_goals first | exact absurd ha.1 (by decide) | obtain ⟨-, rfl⟩ := ha
  obtain ⟨c, d, rfl, hc, hd⟩ := map_label_two.mp hcs
  obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
  obtain ⟨cc, x, n, hx, hv⟩ := hdb18.mp hdb
  simp only [List.cons.injEq] at hx
  obtain ⟨h2, h8, -⟩ := hx
  exact ⟨cc, x, n, d, by rw [h2], hv, by rw [h2, h8], by rw [hd, h8], hch d (by simp)⟩

theorem shape_Sc {l : List (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node ⟨5, l⟩ cs)) :
    (∃ c x n u T', l = [.oc c x n] ∧ IsOcc c x n ∧ OcNext c x n u ∧
        cs = [.node ⟨19, [.oc c x n, .var x, bn n, u]⟩ [],
          .node ⟨20, [.oc c x n, .var x, bn n]⟩ [], T'] ∧
        T'.label = ⟨5, [u]⟩ ∧ (absInst A).IsPT qH T') ∨
    (∃ c x n u T1 T2, l = [.oc c x n] ∧ IsOcc c x n ∧ OcNext c x n u ∧
        cs = [.node ⟨19, [.oc c x n, .var x, bn n, u]⟩ [], T1, T2] ∧
        T1.label = ⟨2, [.var x, bn n]⟩ ∧ T2.label = ⟨6, [u]⟩ ∧
        (absInst A).IsPT qH T1 ∧ (absInst A).IsPT qH T2) := by
  obtain ⟨σ, hσ, h, ha, hcs, hch⟩ := pt_step hT (by simp)
  rcases prog_mem.mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [ginst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, List.map_cons, List.map_nil, GFact.mk.injEq] at ha hcs
  all_goals first | exact absurd ha.1 (by decide) | obtain ⟨-, rfl⟩ := ha
  · obtain ⟨c, d, d', rfl, hc, hd, hd'⟩ := map_label_three.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨rfl, hdb'⟩ := edb_child (hch d (by simp)) hd (by simp)
    obtain ⟨cc, x, n, u, hx, hv, hu⟩ := hdb19.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h8, h1, h6, h9, -⟩ := hx
    refine Or.inl ⟨cc, x, n, u, d', by rw [h8], hv, hu, by rw [h8, h1, h6, h9], by rw [hd', h9],
      hch d' (by simp)⟩
  · obtain ⟨c, d, d', rfl, hc, hd, hd'⟩ := map_label_three.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨cc, x, n, u, hx, hv, hu⟩ := hdb19.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h8, h1, h6, h9, -⟩ := hx
    refine Or.inr ⟨cc, x, n, u, d, d', by rw [h8], hv, hu, by rw [h8, h1, h6, h9],
      by rw [hd, h1, h6], by rw [hd', h9], hch d (by simp), hch d' (by simp)⟩

theorem shape_Sd {l : List (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node ⟨6, l⟩ cs)) :
    (∃ c x n u T', l = [.oc c x n] ∧ IsOcc c x n ∧ OcNext c x n u ∧
        cs = [.node ⟨19, [.oc c x n, .var x, bn n, u]⟩ [],
          .node ⟨20, [.oc c x n, .var x, bn n]⟩ [], T'] ∧
        T'.label = ⟨6, [u]⟩ ∧ (absInst A).IsPT qH T') ∨
    (∃ c, l = [.cl c] ∧ IsCl c ∧ cs = [.node ⟨21, [.cl c]⟩ [] ]) := by
  obtain ⟨σ, hσ, h, ha, hcs, hch⟩ := pt_step hT (by simp)
  rcases prog_mem.mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [ginst, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    r16, r17, List.map_cons, List.map_nil, GFact.mk.injEq] at ha hcs
  all_goals first | exact absurd ha.1 (by decide) | obtain ⟨-, rfl⟩ := ha
  · obtain ⟨c, d, d', rfl, hc, hd, hd'⟩ := map_label_three.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨rfl, hdb'⟩ := edb_child (hch d (by simp)) hd (by simp)
    obtain ⟨cc, x, n, u, hx, hv, hu⟩ := hdb19.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h8, h1, h6, h9, -⟩ := hx
    refine Or.inl ⟨cc, x, n, u, d', by rw [h8], hv, hu, by rw [h8, h1, h6, h9], by rw [hd', h9],
      hch d' (by simp)⟩
  · obtain ⟨c, rfl, hc⟩ := map_label_one.mp hcs
    obtain ⟨rfl, hdb⟩ := edb_child (hch c (by simp)) hc (by simp)
    obtain ⟨cc, hx, hv⟩ := hdb21.mp hdb
    simp only [List.cons.injEq] at hx
    obtain ⟨h2, -⟩ := hx
    exact Or.inr ⟨cc, by rw [h2], hv, by rw [h2]⟩

end Hard
