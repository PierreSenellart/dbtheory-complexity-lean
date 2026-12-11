import Proof.Weights

/-!
# The pre-activations of the nodes of the interpreted structure
-/

open FirstOrder Language Structure DescriptiveComplexity Spec

set_option linter.unusedSectionVars false

noncomputable section

namespace FNNRed

variable {A : Type} [Language.markedArcGraph.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

/-- The pre-activation as a sum over an explicit family of in-edges. -/
theorem preact_eq {ι : Type} [Fintype ι] (u : M A) (ψ ρ : ι → M A)
    (hinj : Function.Injective ψ)
    (hmem : ∀ i, FNEdge (ψ i) ∧ FNSrc (ψ i) (ρ i) ∧ FNTgt (ψ i) u)
    (hcov : ∀ e, FNTgt e u → ∃ i, ψ i = e) (g : M A → ℝ) :
    preact g u = weightVal u + ∑ i, weightVal (ψ i) * g (ρ i) := by
  unfold preact
  congr 1
  have hset : {q : M A × M A | FNEdge q.1 ∧ FNSrc q.1 q.2 ∧ FNTgt q.1 u} =
      Set.range fun i => (ψ i, ρ i) := by
    ext ⟨e, s⟩
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨-, hs, ht⟩
      obtain ⟨i, rfl⟩ := hcov e ht
      refine ⟨i, rfl, ?_⟩
      have h1 := (hmem i).2.1
      rw [src_iff'] at h1 hs
      exact Subtype.ext (Option.some.inj (h1.symm.trans hs))
    · rintro ⟨i, rfl, rfl⟩
      exact hmem i
  rw [hset, finsum_mem_range, finsum_eq_sum_of_fintype]
  intro i j h
  exact hinj (Prod.mk.inj h).1

/-- The pre-activation as a sum over an explicit family of in-edges, with the
weights read off the tags. -/
theorem preact_eq' {ι : Type} [Fintype ι] (u : M A) (hu : (tg u).isNode = true) (ψ ρ : ι → M A)
    (hinj : Function.Injective ψ)
    (hmem : ∀ i, FNEdge (ψ i) ∧ FNSrc (ψ i) (ρ i) ∧ FNTgt (ψ i) u)
    (hcov : ∀ e, FNTgt e u → ∃ i, ψ i = e) (g : M A → ℝ) :
    preact g u = wv (tg u) (co u) + ∑ i, wv (tg (ψ i)) (co (ψ i)) * g (ρ i) := by
  rw [preact_eq u ψ ρ hinj hmem hcov g, weightVal_node u hu]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightVal_edge _ ((edge_iff _).mp (hmem i).1)]

/-! ### Named nodes and edges -/

/-- The arcs of `A` between distinct elements. -/
abbrev AdjP (A : Type) [Language.markedArcGraph.Structure A] : Type :=
  {p : A × A // MAGAdj p.1 p.2 ∧ p.1 ≠ p.2}

/-- The marked pairs of `A`. -/
abbrev MarkP (A : Type) [Language.markedArcGraph.Structure A] : Type :=
  {p : A × A // MAGMarked p.1 p.2}

/-- The node `C a b`. -/
def cutN (p : AdjP A) : M A := mkPt .cut ![p.1.1, p.1.2] p.2

/-- The node `M a b`. -/
def mkN (p : MarkP A) : M A := mkPt .mk ![p.1.1, p.1.2] p.2

theorem eq_cutN {x : M A} (h : tg x = .cut) :
    ∃ p : AdjP A, x = cutN p := by
  have hd := mem_dom x
  rw [h] at hd
  refine ⟨⟨(co x 0, co x 1), hd⟩, ext_iff'.mpr ⟨h, ?_⟩⟩
  funext j
  fin_cases j <;> rfl

theorem eq_mkN {x : M A} (h : tg x = .mk) :
    ∃ p : MarkP A, x = mkN p := by
  have hd := mem_dom x
  rw [h] at hd
  refine ⟨⟨(co x 0, co x 1), hd⟩, ext_iff'.mpr ⟨h, ?_⟩⟩
  funext j
  fin_cases j <;> rfl

@[simp] theorem tg_cutN (p : AdjP A) : tg (cutN p) = .cut := rfl
@[simp] theorem tg_mkN (p : MarkP A) : tg (mkN p) = .mk := rfl

theorem two_pow_rk_cast (v : A) : ((2 ^ rk v - 1 : ℕ) : ℝ) = (2 : ℝ) ^ rk v - 1 := by
  rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
  norm_num

/-! ### The output node -/

theorem preact_out (g : M A → ℝ) : preact g (outN A) = g (hidN A) := by
  rw [preact_eq' (ι := Unit) (outN A) rfl (fun _ => mkPt .eHO (fun _ => m0 A) single_dom)
    (fun _ => hidN A)]
  · simp [mkPt, outN, wv, Tag.neg, Tag.numK, numNat]
  · intro i j _
    rfl
  · intro i
    exact ⟨(edge_iff _).mpr rfl, (src_iff' _ _).mpr rfl, (tgt_iff' _ _).mpr rfl⟩
  · intro e ht
    refine ⟨(), ?_⟩
    rw [tgt_iff'] at ht
    have hd := mem_dom e
    obtain ⟨⟨t, w⟩, hx⟩ := e
    simp only [tg, co] at hd
    cases t <;> simp [endPt, Tag.tgtSpec, outN, mkPt] at ht
    exact Subtype.ext (Prod.ext rfl (single_co hd).symm)

/-! ### The marked-pair nodes -/

theorem preact_mk (p : MarkP A) (g : M A → ℝ) : preact g (mkN p) = 1 := by
  rw [preact_eq' (ι := Unit) (mkN p) rfl (fun _ => mkPt .eInM ![p.1.1, p.1.2] p.2)
    (fun _ => inpN A)]
  · simp [mkPt, mkN, wv, Tag.neg, Tag.numK, numNat]
  · intro i j _
    rfl
  · intro i
    exact ⟨(edge_iff _).mpr rfl, (src_iff' _ _).mpr rfl, (tgt_iff' _ _).mpr rfl⟩
  · intro e ht
    refine ⟨(), ?_⟩
    rw [tgt_iff'] at ht
    obtain ⟨⟨t, w⟩, hx⟩ := e
    cases t <;> simp [endPt, Tag.tgtSpec, mkN, mkPt] at ht
    exact Subtype.ext (Prod.ext rfl ht.symm)

/-! ### The cut nodes -/

/-- The in-edges of a cut node. -/
def cutE (p : AdjP A) (i : Bool × Bool) : M A := mkPt (.eC i.1 i.2) ![p.1.1, p.1.2] p.2

theorem preact_cut (p : AdjP A) (g : M A → ℝ) :
    preact g (cutN p) = (g (pqN false p.1.1) - g (pqN true p.1.1)) -
      (g (pqN false p.1.2) - g (pqN true p.1.2)) := by
  rw [preact_eq' (cutN p) rfl (cutE p) (fun i => pqN i.1 (if i.2 then p.1.2 else p.1.1))]
  · simp [mkPt, cutN, cutE, wv, Tag.neg, Tag.numK, numNat, Fintype.sum_prod_type]
    ring
  · rintro ⟨q, s⟩ ⟨q', s'⟩ h
    have : Tag.eC q s = Tag.eC q' s' := congrArg tg h
    simp only [Tag.eC.injEq] at this
    rw [this.1, this.2]
  · rintro ⟨q, s⟩
    refine ⟨(edge_iff _).mpr rfl, (src_iff' _ _).mpr ?_, (tgt_iff' _ _).mpr rfl⟩
    cases s <;> rfl
  · intro e ht
    rw [tgt_iff'] at ht
    obtain ⟨⟨t, w⟩, hx⟩ := e
    cases t <;> simp [endPt, Tag.tgtSpec, cutN, mkPt] at ht
    rename_i q s
    exact ⟨(q, s), Subtype.ext (Prod.ext rfl ht.symm)⟩

/-! ### The hidden node -/

/-- The index type of the in-edges of the hidden node. -/
abbrev HidI (A : Type) [Language.markedArcGraph.Structure A] : Type :=
  (AdjP A ⊕ MarkP A) ⊕ (A × Bool)

/-- The in-edges of the hidden node. -/
def hidE : HidI A → M A
  | .inl (.inl p) => mkPt .eCH ![p.1.1, p.1.2] p.2
  | .inl (.inr p) => mkPt .eMH ![p.1.1, p.1.2] p.2
  | .inr (v, q) => mkPt (.ePQH q) (fun _ => v) rfl

/-- The sources of the in-edges of the hidden node. -/
def hidS : HidI A → M A
  | .inl (.inl p) => cutN p
  | .inl (.inr p) => mkN p
  | .inr (v, q) => pqN q v

open Classical in
theorem preact_hid [Fintype A] (g : M A → ℝ) :
    preact g (hidN A) = 1 + ∑ p : AdjP A, g (cutN p) - ∑ p : MarkP A, g (mkN p) := by
  rw [preact_eq' (hidN A) rfl hidE hidS]
  · simp [mkPt, hidN, hidE, hidS, wv, Tag.neg, Tag.numK, numNat, Fintype.sum_sum_type]
    ring
  · rintro ((p | p) | ⟨v, q⟩) ((p' | p') | ⟨v', q'⟩) h <;>
      have h1 := congrArg (fun x : M A => x.1) h <;> dsimp only [hidE, mkPt] at h1 <;>
      simp only [Prod.mk.injEq, Tag.ePQH.injEq, reduceCtorEq, false_and, true_and] at h1
    · have hc := h1
      congr 2
      apply Subtype.ext
      exact Prod.ext (congrFun hc 0) (congrFun hc 1)
    · have hc := h1
      congr 2
      apply Subtype.ext
      exact Prod.ext (congrFun hc 0) (congrFun hc 1)
    · rw [congrFun h1.2 0, h1.1]
  · rintro ((p | p) | ⟨v, q⟩) <;>
      exact ⟨(edge_iff _).mpr rfl, (src_iff' _ _).mpr rfl, (tgt_iff' _ _).mpr rfl⟩
  · intro e ht
    rw [tgt_iff'] at ht
    have hd := mem_dom e
    obtain ⟨⟨t, w⟩, hx⟩ := e
    simp only [tg, co] at hd
    cases t <;> simp [endPt, Tag.tgtSpec, hidN, mkPt] at ht
    · refine ⟨.inl (.inl ⟨(w 0, w 1), hd⟩), Subtype.ext (Prod.ext rfl ?_)⟩
      funext j; fin_cases j <;> rfl
    · refine ⟨.inl (.inr ⟨(w 0, w 1), hd⟩), Subtype.ext (Prod.ext rfl ?_)⟩
      funext j; fin_cases j <;> rfl
    · rename_i q
      refine ⟨.inr (w 0, q), Subtype.ext (Prod.ext rfl ?_)⟩
      exact (diag_co hd).symm

/-! ### The nodes `P v` and `Q v` -/

/-- The index type of the in-edges of `P v` and `Q v`. -/
abbrev PQI (v : A) : Type := Option ({w : A // v < w} × Bool)

/-- The in-edges of `P v` (`r = false`) and `Q v` (`r = true`). -/
def pqE (r : Bool) (v : A) : PQI v → M A
  | none => mkPt (.eInPQ r) (fun _ => v) rfl
  | some (w, q) => mkPt (.ePQ q r) ![w.1, v] w.2

/-- The sources of the in-edges of `P v` and `Q v`. -/
def pqS (v : A) : PQI v → M A
  | none => inpN A
  | some (w, q) => pqN q w.1

@[simp] theorem tg_pqE_none (r : Bool) (v : A) : tg (pqE r v none) = .eInPQ r := rfl
@[simp] theorem co_pqE_none (r : Bool) (v : A) : co (pqE r v none) = fun _ => v := rfl
@[simp] theorem tg_pqE_some (r : Bool) (v : A) (w : {w : A // v < w}) (q : Bool) :
    tg (pqE r v (some (w, q))) = .ePQ q r := rfl
@[simp] theorem co_pqE_some (r : Bool) (v : A) (w : {w : A // v < w}) (q : Bool) :
    co (pqE r v (some (w, q))) = ![w.1, v] := rfl
@[simp] theorem tg_pqN' (q : Bool) (v : A) : (pqN q v).1.1 = .pq q := rfl
@[simp] theorem co_pqN' (q : Bool) (v : A) : (pqN q v).1.2 = fun _ => v := rfl

/-- The bias of `P v` and `Q v`. -/
def pqBias (r : Bool) (v : A) : ℝ := if r then -(2 : ℝ) ^ rk v else 1 - (2 : ℝ) ^ rk v

theorem preact_pq [Fintype A] (r : Bool) (v : A) (g : M A → ℝ) :
    preact g (pqN r v) = pqBias r v + g (inpN A) -
      ∑ w : {w : A // v < w}, (2 : ℝ) ^ rk w.1 * (g (pqN false w.1) - g (pqN true w.1)) := by
  rw [preact_eq' (pqN r v) rfl (pqE r v) (pqS v)]
  · simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [pqS, tg_pqE_none, co_pqE_none, tg_pqE_some, co_pqE_some, tg_pqN, co_pqN, wv,
      Tag.neg, Tag.numK, numNat, pqBias, Matrix.cons_val_zero]
    cases r <;> simp [mul_sub] <;> rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> ring
  · rintro (_ | ⟨w, q⟩) (_ | ⟨w', q'⟩) h <;>
      have h1 := congrArg (fun x : M A => x.1) h <;> dsimp only [pqE, mkPt] at h1 <;>
      simp only [Prod.mk.injEq, Tag.ePQ.injEq, reduceCtorEq, false_and] at h1
    · rfl
    · rw [h1.1.1]
      congr 2
      exact Subtype.ext (congrFun h1.2 0)
  · rintro (_ | ⟨w, q⟩) <;>
      exact ⟨(edge_iff _).mpr rfl, (src_iff' _ _).mpr rfl, (tgt_iff' _ _).mpr rfl⟩
  · intro e ht
    rw [tgt_iff'] at ht
    have hd := mem_dom e
    obtain ⟨⟨t, w⟩, hx⟩ := e
    simp only [tg, co] at hd
    cases t <;> simp [endPt, Tag.tgtSpec, pqN, mkPt] at ht
    · obtain ⟨rfl, rfl⟩ := ht
      exact ⟨none, rfl⟩
    · rename_i q r'
      obtain ⟨rfl, h1⟩ := ht
      have h1 : w 1 = v := congrFun h1 0
      simp only [Tag.domK, domSem] at hd
      refine ⟨some (⟨w 0, h1 ▸ hd⟩, q), Subtype.ext (Prod.ext rfl ?_)⟩
      funext j; fin_cases j
      · rfl
      · exact h1.symm

end FNNRed

end
