import Proof.HStep1

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Hard

variable {A : Type} [Language.qsat.Structure A] [LinearOrder A]

noncomputable def Qf (x : A) : GFact (Cst A) :=
  if IsQAll x then ⟨13, [.var x, .z, .o]⟩ else ⟨12, [.var x, .z, .o]⟩

variable (A) in
noncomputable def startU : Cst A := if h : ∃ u : Cst A, ClStart u then h.choose else .e

noncomputable def Ff (x : A) : GFact (Cst A) :=
  if h : ∃ y, QSucc x y then ⟨14, [.var x, .z, .o, .var h.choose]⟩
  else ⟨15, [.var x, .z, .o, startU A]⟩

noncomputable def kOf (x : A) : ℕ := if IsQAll x then 2 else 1

def cheapCnt (cs : List (GTree (Cst A))) : ℕ := cs.countP (fun c => c.children.length = 1)

mutual
noncomputable def chT (x : A) : GTree (Cst A) → ℕ
  | .node a cs => (if a = ⟨1, [.var x]⟩ then cheapCnt cs else 0) + chL x cs
noncomputable def chL (x : A) : List (GTree (Cst A)) → ℕ
  | [] => 0
  | c :: cs => chT x c + chL x cs
end

noncomputable def mainRoot (x : A) (v : GTree (Cst A)) : ℕ :=
  if v.label.pred = 2 ∧ v.label.args.head? = some (.var x) ∧ v.children.length = 2 then 1 else 0

noncomputable def isLeafOf (g : GFact (Cst A)) (v : GTree (Cst A)) : ℕ :=
  if v = .node g [] then 1 else 0

theorem Ff_succ (hwf : QsatWf A) {x y : A} (h : QSucc x y) :
    Ff x = ⟨14, [.var x, .z, .o, .var y]⟩ := by
  have he : ∃ y, QSucc x y := ⟨y, h⟩
  rw [Ff, dif_pos he, qsucc_unique hwf he.choose_spec h]

theorem Ff_last {x : A} {u : Cst A} (hl : QLast x) (hu : ClStart u) :
    Ff x = ⟨15, [.var x, .z, .o, u]⟩ := by
  have he : ¬ ∃ y, QSucc x y := fun ⟨y, hy⟩ => hl.2 y hy.2.1 hy.2.2.1
  have hs : startU A = u := by
    have h' : ∃ u : Cst A, ClStart u := ⟨u, hu⟩
    rw [startU, dif_pos h', clStart_unique h'.choose_spec hu]
  rw [Ff, dif_neg he, hs]

theorem Qf_pred (x : A) : (Qf x).pred = 12 ∨ (Qf x).pred = 13 := by
  unfold Qf; split_ifs <;> simp

theorem Ff_pred (x : A) : (Ff x).pred = 14 ∨ (Ff x).pred = 15 := by
  unfold Ff; split_ifs <;> simp

theorem Qf_head (x : A) : (Qf x).args.head? = some (.var x) := by
  unfold Qf; split_ifs <;> simp

theorem Ff_head (x : A) : (Ff x).args.head? = some (.var x) := by
  unfold Ff; split_ifs <;> simp

theorem chL_eq (x : A) : ∀ cs : List (GTree (Cst A)), chL x cs = (cs.map (chT x)).sum
  | [] => rfl
  | c :: cs => by simp [chL, chL_eq x cs]

theorem isLeafOf_leaf (g a : GFact (Cst A)) :
    isLeafOf g (.node a []) = if a = g then 1 else 0 := by
  simp [isLeafOf]

theorem isLeafOf_ne_nil (g a : GFact (Cst A)) {cs : List (GTree (Cst A))} (h : cs ≠ []) :
    isLeafOf g (.node a cs) = 0 := by
  simp [isLeafOf, h]

theorem isLeafOf_pred (g : GFact (Cst A)) {v : GTree (Cst A)} (h : v.label.pred ≠ g.pred) :
    isLeafOf g v = 0 := by
  unfold isLeafOf
  rw [if_neg]
  rintro rfl
  exact h rfl

theorem mainRoot_pred (x : A) {v : GTree (Cst A)} (h : v.label.pred ≠ 2) : mainRoot x v = 0 := by
  unfold mainRoot; rw [if_neg]; tauto

theorem mainRoot_leaf (x : A) (a : GFact (Cst A)) : mainRoot x (.node a []) = 0 := by
  unfold mainRoot; rw [if_neg]; simp

/-- The count identity at a node. -/
def Claim (x : A) (v : GTree (Cst A)) : Prop :=
  v.leaves.count (Ff x) + chT x v + kOf x * isLeafOf (Qf x) v =
    kOf x * v.leaves.count (Qf x) + mainRoot x v + isLeafOf (Ff x) v

theorem claim_leaf (x : A) (a : GFact (Cst A)) : Claim x (.node a []) := by
  unfold Claim
  simp only [GTree.leaves, chT, chL, isLeafOf_leaf, mainRoot_leaf, List.count_singleton]
  simp only [cheapCnt, List.countP_nil, ite_self, add_zero, beq_iff_eq]
  split_ifs <;> omega

theorem sum_claim (x : A) : ∀ cs : List (GTree (Cst A)), (∀ c ∈ cs, Claim x c) →
    (cs.map fun c => c.leaves.count (Ff x)).sum + (cs.map (chT x)).sum +
        (cs.map fun c => kOf x * isLeafOf (Qf x) c).sum =
      kOf x * (cs.map fun c => c.leaves.count (Qf x)).sum +
        (cs.map fun c => mainRoot x c + isLeafOf (Ff x) c).sum
  | [] => by simp
  | c :: cs => by
    intro h
    have h1 := h c (by simp)
    have h2 := sum_claim x cs fun d hd => h d (by simp [hd])
    unfold Claim at h1
    simp only [List.map_cons, List.sum_cons, mul_add]
    omega

theorem claim_step (x : A) {a : GFact (Cst A)} {cs : List (GTree (Cst A))} (hne : cs ≠ [])
    (ih : ∀ c ∈ cs, Claim x c)
    (hloc : (if a = ⟨1, [.var x]⟩ then cheapCnt cs else 0) +
        (cs.map fun c => mainRoot x c + isLeafOf (Ff x) c).sum =
      (cs.map fun c => kOf x * isLeafOf (Qf x) c).sum + mainRoot x (.node a cs)) :
    Claim x (.node a cs) := by
  have hs := sum_claim x cs ih
  unfold Claim
  rw [GTree.leaves_flat a cs hne, List.count_flatMap, List.count_flatMap, chT, chL_eq,
    isLeafOf_ne_nil _ _ hne, isLeafOf_ne_nil _ _ hne]
  simp only [Function.comp_def] at *
  omega

end Hard
