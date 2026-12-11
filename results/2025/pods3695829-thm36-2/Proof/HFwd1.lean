import Proof.HFwd0

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

/-! ### Generic helpers -/

theorem count_leaf (l g : GFact (Cst A)) :
    (GTree.node l []).leaves.count g = if l = g then 1 else 0 := by
  simp [GTree.leaves, List.count_singleton]

theorem count_node (a g : GFact (Cst A)) {cs : List (GTree (Cst A))} (h : cs ≠ []) :
    (GTree.node a cs).leaves.count g = (cs.map fun c => c.leaves.count g).sum := by
  rw [GTree.leaves_flat a cs h, List.count_flatMap]; rfl

theorem occ_node {a b : GFact (Cst A)} {cs : List (GTree (Cst A))} :
    GOccurs b (.node a cs) ↔ b = a ∨ ∃ c ∈ cs, GOccurs b c := by
  constructor
  · intro h
    cases h with
    | root => exact Or.inl rfl
    | child _ _ c hc ho => exact Or.inr ⟨c, hc, ho⟩
  · rintro (rfl | ⟨c, hc, ho⟩)
    · exact .root _ _
    · exact .child _ _ _ c hc ho

theorem occ_leaf {l b : GFact (Cst A)} : GOccurs b (.node l []) ↔ b = l := by
  simp [occ_node]

theorem ind3 {P1 P2 K' K : Prop} (h : K ↔ P1 ∨ P2 ∨ K') (h12 : ¬(P1 ∧ P2)) (h13 : ¬(P1 ∧ K'))
    (h23 : ¬(P2 ∧ K')) :
    (if P1 then 1 else 0) + (if P2 then 1 else 0) + (if K' then 1 else 0) = (if K then 1 else 0) := by
  by_cases hk : K <;> simp only [hk, ite_true, ite_false] <;> split_ifs <;> tauto

theorem ind2 {P1 K' K : Prop} (h : K ↔ P1 ∨ K') (h13 : ¬(P1 ∧ K')) :
    (if P1 then 1 else 0) + (if K' then 1 else 0) = (if K then 1 else 0) := by
  by_cases hk : K <;> simp only [hk, ite_true, ite_false] <;> split_ifs <;> tauto

theorem leaf_eq_iff (hwf : QsatWf A) {l g : GFact (Cst A)} (hl : HDb l) (hg : HDb g) :
    l = g ↔ (g.pred = l.pred ∧ g.args.head? = l.args.head?) := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact hdb_key hwf hl hg h1.symm h2.symm

/-! ### Domain and base -/

theorem inDom_of {f : GFact (Cst A)} (hf : HDb f) {c : Cst A} (hc : c ∈ f.args) :
    (absInst A).InDom c := ⟨f, hf, hc⟩

theorem inDom_var {x : A} (hx : IsQVar x) : (absInst A).InDom (.var x) :=
  inDom_of (hdb_Qf hx) (by unfold Qf; split_ifs <;> simp)

theorem inDom_z {x : A} (hx : IsQVar x) : (absInst A).InDom .z :=
  inDom_of (hdb_Qf hx) (by unfold Qf; split_ifs <;> simp)

theorem inDom_o {x : A} (hx : IsQVar x) : (absInst A).InDom .o :=
  inDom_of (hdb_Qf hx) (by unfold Qf; split_ifs <;> simp)

theorem inDom_bn {x : A} (hx : IsQVar x) (n : Bool) : (absInst A).InDom (bn n) := by
  cases n
  · exact inDom_z hx
  · exact inDom_o hx

theorem inDom_cl {c : A} (hc : IsCl c) : (absInst A).InDom (.cl c) :=
  inDom_of (.cend c hc) (by simp)

theorem inDom_oc {c x : A} {n : Bool} (h : IsOcc c x n) : (absInst A).InDom (.oc c x n) :=
  inDom_of (.ocw c x n h) (by simp)

theorem inDom_e : (absInst A).InDom (.e : Cst A) := inDom_of .chke (by simp)

theorem inBase_mk {p : ℕ} {l : List (Cst A)} (har : HasArity qH p l.length)
    (hd : ∀ c ∈ l, (absInst A).InDom c) : (absInst A).InBase qH ⟨p, l⟩ := ⟨har, hd⟩

theorem pt_leaf {g : GFact (Cst A)} (hg : HDb g) : (absInst A).IsPT qH (.node g []) := by
  refine .leaf g ⟨?_, fun c hc => inDom_of hg hc⟩ hg
  cases hg <;> har_tac

/-! ### Clause part -/

noncomputable def enc (p : Prop) : Cst A := if p then .o else .z

def WitOK (τ : A → Prop) (b : GFact (Cst A)) : Prop :=
  ∃ w m, b = ⟨2, [.var w, bn m]⟩ ∧ IsQVar w ∧ (bn m : Cst A) ≠ enc (τ w)

def LitTrue (τ : A → Prop) (c x : A) (n : Bool) : Prop :=
  IsOcc c x n ∧ (if n then ¬ τ x else τ x)

theorem litTrue_bn {τ : A → Prop} {c x : A} {n : Bool} (h : LitTrue τ c x n) :
    (bn n : Cst A) ≠ enc (τ x) := by
  obtain ⟨-, h⟩ := h
  cases n <;> simp_all [bn, enc]

def CL (τ : A → Prop) (b : GFact (Cst A)) : Prop :=
  (b.pred = 3 ∨ b.pred = 4 ∨ b.pred = 5 ∨ b.pred = 6) ∨ 10 ≤ b.pred ∨ WitOK τ b

def OLe (x : A) (n : Bool) (y : A) (m : Bool) : Prop := OLt x n y m ∨ (x = y ∧ n = m)

/-- `GeU c u y m`: the occurrence `(y, m)` of `c` is at or after the occurrence `u`. -/
def GeU (c : A) (u : Cst A) (y : A) (m : Bool) : Prop := ∃ x n, u = .oc c x n ∧ OLe x n y m

/-- The facts used by the scan of the occurrences of `c` from `u`. -/
def Key (c : A) (u : Cst A) (g : GFact (Cst A)) : Prop :=
  ((g.pred = 19 ∨ g.pred = 20) ∧ ∃ y m, GeU c u y m ∧ g.args.head? = some (.oc c y m)) ∨
    (g.pred = 21 ∧ g.args.head? = some (.cl c))

theorem geU_oc {c x y : A} {n m : Bool} : GeU c (.oc c x n) y m ↔ OLe x n y m := by
  constructor
  · rintro ⟨x', n', he, h⟩
    simp only [Cst.oc.injEq, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  · intro h; exact ⟨x, n, rfl, h⟩

theorem geU_of_succ {c x x' : A} {n n' : Bool} (hs : OcSucc c x n x' n') {y : A} {m : Bool}
    (hy : IsOcc c y m) : GeU c (.oc c x n) y m ↔ (y = x ∧ m = n) ∨ GeU c (.oc c x' n') y m := by
  rw [geU_oc, geU_oc]
  unfold OLe
  constructor
  · rintro (h | ⟨rfl, rfl⟩)
    · right
      by_contra hne
      push_neg at hne
      have hne' : ¬ (x' = y ∧ n' = m) := fun h' => hne.2 h'.1 h'.2
      rcases olt_total hne' with h1 | h1
      · exact hne.1 h1
      · exact hs.2.2.2 y m hy h h1
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl (olt_trans hs.2.2.1 h)
      · exact Or.inl hs.2.2.1

theorem geU_of_max {c x : A} {n : Bool} (hmax : OcMax c x n) {y : A} {m : Bool}
    (hy : IsOcc c y m) : GeU c (.oc c x n) y m ↔ (y = x ∧ m = n) := by
  rw [geU_oc]
  unfold OLe
  constructor
  · rintro (h | ⟨rfl, rfl⟩)
    · exact absurd h (hmax.2 y m hy)
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩

theorem geU_cl {c : A} {y : A} {m : Bool} : ¬ GeU c (.cl c) y m := by
  rintro ⟨x, n, h, -⟩; simp at h

end Hard
