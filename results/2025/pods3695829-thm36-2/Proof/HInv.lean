import Proof.HAbs

open FirstOrder Language Structure DescriptiveComplexity Problem Spec

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

section HDbInv

theorem hdb_pred {f : GFact (Cst A)} (h : HDb f) : 10 ≤ f.pred := by
  cases h <;> simp

theorem hdb10 {l : List (Cst A)} : HDb ⟨10, l⟩ ↔ ∃ x, l = [.s, .var x] ∧ QFirst x := by
  constructor
  · intro h; cases h; exact ⟨_, rfl, by assumption⟩
  · rintro ⟨x, rfl, hx⟩; exact .st x hx

theorem hdb11 {l : List (Cst A)} : HDb ⟨11, l⟩ ↔ ∃ u, l = [.s, u] ∧ NoVar A ∧ ClStart u := by
  constructor
  · intro h; cases h; exact ⟨_, rfl, by assumption, by assumption⟩
  · rintro ⟨u, rfl, h1, h2⟩; exact .st0 u h1 h2

theorem hdb12 {l : List (Cst A)} :
    HDb ⟨12, l⟩ ↔ ∃ x, l = [.var x, .z, .o] ∧ IsQVar x ∧ ¬ IsQAll x := by
  constructor
  · intro h; cases h; exact ⟨_, rfl, by assumption, by assumption⟩
  · rintro ⟨x, rfl, h1, h2⟩; exact .qe x h1 h2

theorem hdb13 {l : List (Cst A)} :
    HDb ⟨13, l⟩ ↔ ∃ x, l = [.var x, .z, .o] ∧ IsQVar x ∧ IsQAll x := by
  constructor
  · intro h; cases h; exact ⟨_, rfl, by assumption, by assumption⟩
  · rintro ⟨x, rfl, h1, h2⟩; exact .qa x h1 h2

theorem hdb14 {l : List (Cst A)} :
    HDb ⟨14, l⟩ ↔ ∃ x y, l = [.var x, .z, .o, .var y] ∧ QSucc x y := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, by assumption⟩
  · rintro ⟨x, y, rfl, h1⟩; exact .f x y h1

theorem hdb15 {l : List (Cst A)} :
    HDb ⟨15, l⟩ ↔ ∃ x u, l = [.var x, .z, .o, u] ∧ QLast x ∧ ClStart u := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, by assumption, by assumption⟩
  · rintro ⟨x, u, rfl, h1, h2⟩; exact .fl x u h1 h2

theorem hdb16 {l : List (Cst A)} :
    HDb ⟨16, l⟩ ↔ ∃ c u, l = [.cl c, u] ∧ IsCl c ∧ ClNext c u := by
  constructor
  · intro h; cases h; exact ⟨_, _, rfl, by assumption, by assumption⟩
  · rintro ⟨c, u, rfl, h1, h2⟩; exact .chkn c u h1 h2

theorem hdb17 {l : List (Cst A)} : HDb ⟨17, l⟩ ↔ l = [.e] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .chke

theorem hdb18 {l : List (Cst A)} :
    HDb ⟨18, l⟩ ↔ ∃ c x n, l = [.cl c, .oc c x n] ∧ OcFirst c x n := by
  constructor
  · intro h; cases h; exact ⟨_, _, _, rfl, by assumption⟩
  · rintro ⟨c, x, n, rfl, h1⟩; exact .occf c x n h1

theorem hdb19 {l : List (Cst A)} :
    HDb ⟨19, l⟩ ↔ ∃ c x n u, l = [.oc c x n, .var x, bn n, u] ∧ IsOcc c x n ∧ OcNext c x n u := by
  constructor
  · intro h; cases h; exact ⟨_, _, _, _, rfl, by assumption, by assumption⟩
  · rintro ⟨c, x, n, u, rfl, h1, h2⟩; exact .oc c x n u h1 h2

theorem hdb20 {l : List (Cst A)} :
    HDb ⟨20, l⟩ ↔ ∃ c x n, l = [.oc c x n, .var x, bn n] ∧ IsOcc c x n := by
  constructor
  · intro h; cases h; exact ⟨_, _, _, rfl, by assumption⟩
  · rintro ⟨c, x, n, rfl, h1⟩; exact .ocw c x n h1

theorem hdb21 {l : List (Cst A)} : HDb ⟨21, l⟩ ↔ ∃ c, l = [.cl c] ∧ IsCl c := by
  constructor
  · intro h; cases h; exact ⟨_, rfl, by assumption⟩
  · rintro ⟨c, rfl, h1⟩; exact .cend c h1

end HDbInv

section Lists

variable {α : Type}

theorem map_label_one {cs : List (GTree α)} {a : GFact α} :
    cs.map GTree.label = [a] ↔ ∃ c, cs = [c] ∧ c.label = a := by
  constructor
  · intro h
    match cs, h with
    | [c], h => exact ⟨c, rfl, by simpa using h⟩
  · rintro ⟨c, rfl, rfl⟩; rfl

theorem map_label_two {cs : List (GTree α)} {a b : GFact α} :
    cs.map GTree.label = [a, b] ↔ ∃ c d, cs = [c, d] ∧ c.label = a ∧ d.label = b := by
  constructor
  · intro h
    match cs, h with
    | [c, d], h => simp at h; exact ⟨c, d, rfl, h.1, h.2⟩
  · rintro ⟨c, d, rfl, rfl, rfl⟩; rfl

theorem map_label_three {cs : List (GTree α)} {a b b' : GFact α} :
    cs.map GTree.label = [a, b, b'] ↔
      ∃ c d d', cs = [c, d, d'] ∧ c.label = a ∧ d.label = b ∧ d'.label = b' := by
  constructor
  · intro h
    match cs, h with
    | [c, d, d'], h => simp at h; exact ⟨c, d, d', rfl, h.1, h.2.1, h.2.2⟩
  · rintro ⟨c, d, d', rfl, rfl, rfl, rfl⟩; rfl

end Lists

section PT



theorem prog_mem {σ : Rule} : σ ∈ prog ↔ σ = r1 ∨ σ = r2 ∨ σ = r3 ∨ σ = r4 ∨ σ = r5 ∨ σ = r6 ∨
    σ = r7 ∨ σ = r8 ∨ σ = r9 ∨ σ = r10 ∨ σ = r11 ∨ σ = r12 ∨ σ = r13 ∨ σ = r14 ∨ σ = r15 ∨
    σ = r16 ∨ σ = r17 := by
  simp [prog]

theorem head_pred_le {σ : Rule} (h : σ ∈ prog) : σ.head.pred ≤ 6 := by
  rcases prog_mem.mp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide

theorem pt_edb {T : GTree (Cst A)} (hT : (absInst A).IsPT qH T) (hp : 10 ≤ T.label.pred) :
    T = .node T.label [] ∧ HDb T.label := by
  cases hT with
  | leaf a _ hd => exact ⟨rfl, hd⟩
  | step a cs σ h _ _ hσ ha _ _ =>
    exfalso
    have := head_pred_le hσ
    simp only [GTree.label] at hp
    subst ha
    simp [ginst] at hp
    omega

theorem pt_step {a : GFact (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node a cs)) (hp : a.pred ≤ 6) :
    ∃ σ ∈ prog, ∃ h : ℕ → Cst A, a = ginst h σ.head ∧
      cs.map GTree.label = σ.body.map (ginst h) ∧ (∀ c ∈ cs, (absInst A).IsPT qH c) := by
  cases hT with
  | leaf _ _ hd =>
    have := hdb_pred (A := A) hd
    omega
  | step _ _ σ h _ _ hσ ha hcs hch => exact ⟨σ, hσ, h, ha, hcs, hch⟩

theorem pt_inBase {a : GFact (Cst A)} {cs : List (GTree (Cst A))}
    (hT : (absInst A).IsPT qH (.node a cs)) : (absInst A).InBase qH a := by
  cases hT with
  | leaf _ hb _ => exact hb
  | step _ _ _ _ hb _ _ _ _ _ => exact hb

end PT

end Hard
