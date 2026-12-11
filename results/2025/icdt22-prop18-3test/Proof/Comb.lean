import Proof.Template

/-!
# Combs: the constant relations of an input structure

For a finite linearly ordered `A`, the element `a` is the value `valOf a = 2^|{b ≤ a}| - 1`
(written in binary with ones only), and a `k`-ary relation of `A` is the union, over all
`k`-tuples in lexicographic order, of the constant tuple when it belongs to the relation and of
an empty expression otherwise.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Proof

open Problem Spec FirstOrder Language Structure DescriptiveComplexity

section Comb

variable {A : Type} [LinearOrder A] [Fintype A]

/-- The number of elements up to `a`. -/
def rk (a : A) : ℕ := (Finset.univ.filter (· ≤ a)).card

/-- The value of an element. -/
def valOf (a : A) : ℕ := 2 ^ rk a - 1

theorem rk_strictMono : StrictMono (rk (A := A)) := by
  intro a b hab
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.mpr ⟨b, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc.trans hab.le
  · simp
  · simp [not_le.mpr hab]

theorem valOf_injective : Function.Injective (valOf (A := A)) := by
  intro a b h
  have h' : 2 ^ rk a = 2 ^ rk b := by
    have := Nat.one_le_two_pow (n := rk a)
    have := Nat.one_le_two_pow (n := rk b)
    simp only [valOf] at h; omega
  exact rk_strictMono.injective (Nat.pow_right_injective le_rfl h')

theorem bits_two_pow_sub_one : ∀ n : ℕ, (2 ^ n - 1).bits = List.replicate n true
  | 0 => by simp
  | n + 1 => by
    have : 2 ^ (n + 1) - 1 = Nat.bit true (2 ^ n - 1) := by
      rw [Nat.bit_val]; have := Nat.one_le_two_pow (n := n); simp [pow_succ]; omega
    rw [this, Nat.bits_append_bit _ _ (fun _ => rfl), bits_two_pow_sub_one n]
    rfl

theorem numRT_valOf (a : A) :
    numRT (valOf a) = .node .num (List.replicate (rk a) (.node .b1 [])) := by
  simp [numRT, valOf, bits_two_pow_sub_one, bitRT]

/-- An empty expression of arity `k`. -/
def emptyE (k : ℕ) : Expr := .diff (.const (List.replicate k 0)) (.const (List.replicate k 0))

theorem sem_emptyE (k : ℕ) lam D : (emptyE k).sem lam D = ∅ := by
  simp [emptyE, Expr.sem]

end Comb

section CombG

variable {ι : Type} (k : ℕ) (P : ι → Prop) (w : ι → List ℕ)

open Classical in
/-- The tuple `w a` if `P a`, the empty relation otherwise. -/
noncomputable def vG (a : ι) : Expr := if P a then .const (w a) else emptyE k

/-- The comb of a list. -/
noncomputable def combG : List ι → Expr
  | [] => emptyE k
  | a :: l => .union (combG l) (vG k P w a)

theorem mem_sem_combG lam D (c : List ℕ) :
    ∀ l : List ι, c ∈ (combG k P w l).sem lam D ↔ ∃ a ∈ l, P a ∧ c = w a
  | [] => by simp [combG, sem_emptyE]
  | a :: l => by
    rw [combG, Expr.sem, Set.mem_union, mem_sem_combG lam D c l]
    unfold vG
    split_ifs with hP
    · simp only [Expr.sem, Set.mem_singleton_iff, List.mem_cons, exists_eq_or_imp, hP,
        true_and]
      exact or_comm
    · simp only [sem_emptyE, Set.mem_empty_iff_false, or_false, List.mem_cons,
        exists_eq_or_imp, hP, false_and, false_or]

theorem arity_combG (hw : ∀ a, (w a).length = k) (x : Instance) :
    ∀ l : List ι, (combG k P w l).arity x = some k
  | [] => by simp [combG, emptyE, Expr.arity]
  | a :: l => by
    have : (vG k P w a).arity x = some k := by
      unfold vG; split_ifs <;> simp [emptyE, Expr.arity, hw]
    simp [combG, Expr.arity, arity_combG hw x l, this]

theorem noExt_combG : ∀ l : List ι, NoExt (combG k P w l)
  | [] => ⟨trivial, trivial⟩
  | a :: l => ⟨noExt_combG l, by unfold vG; split_ifs <;> simp [NoExt, emptyE]⟩

theorem idxLe_combG (B : ℕ) : ∀ l : List ι, IdxLe B (combG k P w l)
  | [] => ⟨trivial, trivial⟩
  | a :: l => ⟨idxLe_combG B l, by unfold vG; split_ifs <;> simp [IdxLe, emptyE]⟩

end CombG

/-! ## The instance and the tree of an input structure -/

section Inst

variable {L : FirstOrder.Language.{0, 0}} [L.IsRelational] (B : SOBlock) {nB : ℕ}
  (eB : B.ι ≃ Fin nB) (φ : (KL L B).Sentence)

/-- The top expression `π₁(L₀) × F`, with holes. -/
def topH : HExpr (Hole L) := .prod (.proj [1] (.ext 0)) (kernelH B eB φ)

/-- The cap of the predicate indices. -/
def capB (nB : ℕ) : ℕ := nB + 1

/-- **The template**. -/
def tmpl : HRT (Hole L) :=
  .node .inst [HRT.ofRT (numsRT (schemaOf B eB)),
    HRT.ofRT (.node .accList [entryRT (2, [])]), hexprRT (capB nB) (topH B eB φ)]

variable (f : Hole L → Expr)

/-- The instance with the holes filled by `f`. -/
def instOf : Instance := mkInst (schemaOf B eB) ((kernelH B eB φ).fill f)

/-- **The answer**: the instance is testable iff the kernel has no model. -/
theorem isYes_instOf (A : Type) [L.Structure A] [Fintype A] (val : A → ℕ)
    (hval : Function.Injective val) (hf : FillOK val f) :
    IsYes (instOf B eB φ f) ↔ ¬ ∃ m, SORealize (newLang L) (A ⊕ Fin m) [B] φ true := by
  rw [instOf, isYes_mkInst_iff _ _ (fun lam lam' D => sem_noExt lam lam' D _
    (kernel_noExt B eB φ _ _ hf)) (kernel_arity B eB φ _ _ hf),
    kernel_sat_iff B eB φ _ _ hval hf]

/-- The hole filler, as a tree. -/
def gOf : Hole L → RT := fun h => exprRT (capB nB) (f h)

theorem fill_tmpl :
    (tmpl B eB φ).fill (gOf (nB := nB) f) =
      .node .inst [numsRT (schemaOf B eB), .node .accList [entryRT (2, [])],
        exprRT (capB nB) ((topH B eB φ).fill f)] := by
  rw [show gOf (nB := nB) f = fun h => exprRT (capB nB) (f h) from rfl]
  simp [tmpl, HRT.fill_ofRT, fill_hexprRT]

theorem idxLe_top (hf : ∀ h, IdxLe (capB nB) (f h)) :
    IdxLe (capB nB) ((topH B eB φ).fill f) := by
  refine idxLe_fill _ _ hf _ ?_
  simp only [topH, kernelH, HIdxLe]
  refine ⟨Nat.zero_le _, hIdxLe_trans _ _ ?_ φ, trivial, Nat.zero_le _⟩
  intro k R r hr
  cases R with
  | inl R => simp [kindOf] at hr
  | inr R =>
    simp only [kindOf, Sum.inr.injEq] at hr
    subst hr
    have := (eB R.1).2
    simp [capB]; omega

theorem fromRT_fill_tmpl (hf : ∀ h, IdxLe (capB nB) (f h)) :
    fromRT ((tmpl B eB φ).fill (gOf (nB := nB) f)) = instOf B eB φ f := by
  rw [fill_tmpl]
  simp only [fromRT, numsOf_numsRT, RT.cs, List.map_cons, List.map_nil, entryOf_entryRT,
    exprOf_exprRT, capExpr_of_idxLe _ _ (idxLe_top B eB φ f hf)]
  rfl

theorem allOK_fill_tmpl : AllOK ((tmpl B eB φ).fill (gOf (nB := nB) f)) := by
  rw [fill_tmpl, allOK_node]
  refine ⟨⟨_, _, _, rfl, by simp [numsRT, RT.tok], by simp [RT.tok], tok_exprRT _ _⟩, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact allOK_numsRT _
  · rw [allOK_node]
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;> simp at hc <;> subst hc
    · simp [entryRT, RT.tok]
    · exact allOK_entryRT _
  · exact allOK_exprRT _ _

end Inst

end Proof
