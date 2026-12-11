import Proof.HardSem

/-!
# PTIME-hardness (Lemmas 4.4 and 4.5 of the paper, specialized to circuit evaluation)

* `der_goal_iff`: `Goal` is derivable from `D⋆` iff the circuit accepts (Lemma 4.5 (1)).
* `cover`: any subset of `D⋆` from which `Goal` is derivable is all of `D⋆`, i.e., every
  proof tree has support `D⋆` (Lemma 4.5 (2)).
* `cvp_reduction`: hence an ordered first-order reduction from CVP, for each class `PT`.
-/

set_option linter.deprecated false

namespace WhyMin.Hard
open Problem Spec DescriptiveComplexity FirstOrder Language Structure

variable {A : Type} [Language.circuit.Structure A] [LinearOrder A] {e : A → ℕ}

/-! ### Order lemmas -/

omit [Language.circuit.Structure A] in
theorem cover_unique {w z z' : A} (hz : w < z) (hcz : ∀ c, ¬(w < c ∧ c < z)) (hz' : w < z')
    (hcz' : ∀ c, ¬(w < c ∧ c < z')) : z = z' := by
  rcases lt_trichotomy z z' with h | h | h
  · exact absurd ⟨hz, h⟩ (hcz' z)
  · exact h
  · exact absurd ⟨hz', h⟩ (hcz z')

omit [Language.circuit.Structure A] in
theorem le_of_cover {w z b : A} (hcz : ∀ c, ¬(w < c ∧ c < z)) (hb : w < b) : z ≤ b := by
  by_contra h
  exact hcz b ⟨hb, lt_of_not_ge h⟩

/-! ### Membership in `D⋆` -/

/-- The database `D⋆`. -/
def Dst (e : A → ℕ) : Set Fact := {f | InD e f}

theorem pos_mem {i : ℕ} (hi : i < 8) {a b : A} (hs : sem i a b) :
    (⟨posP i, [e a, e b]⟩ : Fact) ∈ Dst e := Or.inl ⟨i, hi, a, b, rfl, hs⟩

theorem neg_mem {i : ℕ} (hi : i < 8) {a b : A} (hs : ¬sem i a b) :
    (⟨negP i, [e a, e b]⟩ : Fact) ∈ Dst e := Or.inr (Or.inl ⟨i, hi, a, b, rfl, hs⟩)

theorem nx_mem {a b : A} (h : a < b) (hc : ∀ c, ¬(a < c ∧ c < b)) :
    (⟨nxP, [e a, e b]⟩ : Fact) ∈ Dst e := Or.inr (Or.inr (Or.inl ⟨a, b, rfl, h, hc⟩))

theorem fst_mem {a : A} (h : ∀ c, a ≤ c) : (⟨fstP, [e a]⟩ : Fact) ∈ Dst e :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl, h⟩)))

theorem lst_mem {a : A} (h : ∀ c, c ≤ a) : (⟨lstP, [e a]⟩ : Fact) ∈ Dst e :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl, h⟩)))

/-! ### Completeness -/

theorem app {S : Set Fact} {r : Rule} (hr : r ∈ prog) (g : ℕ → ℕ)
    (hb : ∀ b ∈ r.body, Der prog S (b.inst g)) {f : Fact} (hf : r.head.inst g = f) :
    Der prog S f := hf ▸ Der.rule g hr hb

theorem gate_mem {r : Rule} (h : r ∈ gateRules) : r ∈ prog :=
  mem_prog.mpr (List.mem_append_left _ (List.mem_append_right _ h))

theorem chain_mem {r : Rule} (h : r ∈ chainRules) : r ∈ prog :=
  mem_prog.mpr (List.mem_append_left _ (List.mem_append_left _ h))

/-- A valuation of the variables `0, 1, 2`. -/
def val (x y z : ℕ) : ℕ → ℕ := fun v => [x, y, z].getD v 0


theorem h_der {i : ℕ} (hi : i < 8) (a b : A) : Der prog (Dst e) ⟨hP i, [e a, e b]⟩ := by
  by_cases hs : sem i a b
  · refine app (hPos_mem hi) (val (e a) (e b) 0) ?_ rfl
    intro x hx
    simp only [hPosRule, List.mem_singleton] at hx
    subst hx
    exact .base (pos_mem hi hs)
  · refine app (hNeg_mem hi) (val (e a) (e b) 0) ?_ rfl
    intro x hx
    simp only [hNegRule, List.mem_singleton] at hx
    subst hx
    exact .base (neg_mem hi hs)

theorem all_der (a b : A) : Der prog (Dst e) ⟨allP, [e a, e b]⟩ := by
  refine app (chain_mem (by simp [chainRules])) (r := allRule) (val (e a) (e b) 0) ?_ rfl
  intro x hx
  simp only [allRule, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact h_der hi a b

theorem row_der [Finite A] (a b : A) : Der prog (Dst e) ⟨rowP, [e a, e b]⟩ := by
  induction b using order_induction_down with
  | hmax z hz =>
    refine app (chain_mem (by simp [chainRules])) (r := row2) (val (e a) (e z) 0) ?_ rfl
    intro x hx
    simp only [row2, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact all_der a z
    · exact .base (lst_mem hz)
  | hstep w z hwz hc ih =>
    refine app (chain_mem (by simp [chainRules])) (r := row1) (val (e a) (e w) (e z)) ?_ rfl
    intro x hx
    simp only [row1, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact all_der a w
    · exact .base (nx_mem hwz hc)
    · exact ih

theorem col_der [Finite A] {m : A} (hm : ∀ c, m ≤ c) (a : A) : Der prog (Dst e) ⟨colP, [e a]⟩ := by
  induction a using order_induction_down with
  | hmax z hz =>
    refine app (chain_mem (by simp [chainRules])) (r := col2) (val (e z) (e m) 0) ?_ rfl
    intro x hx
    simp only [col2, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .base (fst_mem hm)
    · exact row_der z m
    · exact .base (lst_mem hz)
  | hstep w z hwz hc ih =>
    refine app (chain_mem (by simp [chainRules])) (r := col1) (val (e w) (e m) (e z)) ?_ rfl
    intro x hx
    simp only [col1, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact .base (fst_mem hm)
    · exact row_der w m
    · exact .base (nx_mem hwz hc)
    · exact ih

/-- The rail of a truth value. -/
def rail : Bool → Pred
  | true => tP
  | false => fP

set_option hygiene false in
macro "gate_app" r:ident x:term : tactic => `(tactic| (
  refine app (gate_mem (by simp [gateRules])) (r := $r) $x ?_ rfl
  intro x hx
  simp only [$r:ident, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact .base (pos_mem (by norm_num) (by assumption))
  | assumption))

theorem gate_complete {v : Bool} {x : A} (h : GateVal v x) : Der prog (Dst e) ⟨rail v, [e x]⟩ := by
  induction h with
  | @constTrue g hg => gate_app gr1 (val (e g) 0 0)
  | @constFalse g hg => gate_app gr2 (val (e g) 0 0)
  | @andTrue g l r hg hl hr _ _ ihl ihr => gate_app gr3 (val (e g) (e l) (e r))
  | @andFalseLeft g l hg hl _ ihl => gate_app gr4 (val (e g) (e l) 0)
  | @andFalseRight g r hg hr _ ihr => gate_app gr5 (val (e g) 0 (e r))
  | @orTrueLeft g l hg hl _ ihl => gate_app gr6 (val (e g) (e l) 0)
  | @orTrueRight g r hg hr _ ihr => gate_app gr7 (val (e g) 0 (e r))
  | @orFalse g l r hg hl hr _ _ ihl ihr => gate_app gr8 (val (e g) (e l) (e r))
  | @notTrue g i hg hi _ ihi => gate_app gr9 (val (e g) (e i) 0)
  | @notFalse g i hg hi _ ihi => gate_app gr10 (val (e g) (e i) 0)

theorem goal_der [Finite A] [Nonempty A] (h : CircuitAccepts A) : Der prog (Dst e) ⟨goalP, []⟩ := by
  obtain ⟨x, hout, hv⟩ := h
  obtain ⟨m, -, hm⟩ := Set.Finite.exists_minimal (s := (Set.univ : Set A)) Set.finite_univ
    Set.univ_nonempty
  have hm' : ∀ c, m ≤ c := fun c => by
    rcases le_total m c with h | h
    · exact h
    · exact hm (Set.mem_univ c) h
  refine app (mem_prog.mpr (List.mem_append_right _ (List.mem_singleton_self _))) (r := goalRule)
    (val (e x) (e m) 0) ?_ rfl
  intro y hy
  simp only [goalRule, List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact .base (pos_mem (i := 5) (b := x) (by norm_num) hout)
  · exact gate_complete hv
  · exact .base (fst_mem hm')
  · exact col_der hm' m

/-! ### Every fact of `D⋆` is needed -/

section Cover

variable {S : Set Fact} (hS : S ⊆ Dst e) (he : Function.Injective e)
include hS he

theorem row_cover [Finite A] (a b : A) (h : Der prog S ⟨rowP, [e a, e b]⟩) :
    ∀ b', b ≤ b' → Der prog S ⟨allP, [e a, e b']⟩ ∧
      ((∀ c, c ≤ b') → (⟨lstP, [e b']⟩ : Fact) ∈ S) ∧
      (∀ z, b' < z → (∀ c, ¬(b' < c ∧ c < z)) → (⟨nxP, [e b', e z]⟩ : Fact) ∈ S) := by
  have hlow := low_mono hS low_inD
  induction b using order_induction_down with
  | hmax z hz =>
    intro b' hb'
    obtain rfl := le_antisymm (hz b') hb'
    obtain ⟨hall, hnext⟩ := inv_Row hlow h
    refine ⟨hall, fun _ => ?_, fun z' hz' _ => absurd (hz z') (not_le.mpr hz')⟩
    rcases hnext with ⟨k, hk, -⟩ | hl
    · obtain ⟨a1, b1, h1, -, hlt, -⟩ := inD_nx (hS hk)
      obtain rfl := he h1
      exact absurd (hz b1) (not_le.mpr hlt)
    · exact hl
  | hstep w z hwz hc ih =>
    obtain ⟨hall, hnext⟩ := inv_Row hlow h
    have hnx : (⟨nxP, [e w, e z]⟩ : Fact) ∈ S ∧ Der prog S ⟨rowP, [e a, e z]⟩ := by
      rcases hnext with ⟨k, hk, hrow⟩ | hl
      · obtain ⟨a1, b1, h1, h2, hlt, hc1⟩ := inD_nx (hS hk)
        obtain rfl := he h1
        obtain rfl := cover_unique hwz hc hlt hc1
        subst h2
        exact ⟨hk, hrow⟩
      · obtain ⟨a1, h1, hmax⟩ := inD_lst (hS hl)
        obtain rfl := he h1
        exact absurd (hmax z) (not_le.mpr hwz)
    intro b' hb'
    rcases hb'.lt_or_eq with hlt | rfl
    · exact ih hnx.2 b' (le_of_cover hc hlt)
    · refine ⟨hall, fun hmax => absurd (hmax z) (not_le.mpr hwz), fun z' hz' hc' => ?_⟩
      obtain rfl := cover_unique hwz hc hz' hc'
      exact hnx.1

theorem col_cover [Finite A] (a : A) (h : Der prog S ⟨colP, [e a]⟩) :
    ∀ a', a ≤ a' → ∃ y, (∀ c, y ≤ c) ∧ Der prog S ⟨rowP, [e a', e y]⟩ := by
  have hlow := low_mono hS low_inD
  induction a using order_induction_down with
  | hmax z hz =>
    intro a' ha'
    obtain rfl := le_antisymm (hz a') ha'
    obtain ⟨y, hy, hrow, -⟩ := inv_Col hlow h
    obtain ⟨m, rfl, hm⟩ := inD_fst (hS hy)
    exact ⟨m, hm, hrow⟩
  | hstep w z hwz hc ih =>
    obtain ⟨y, hy, hrow, hnext⟩ := inv_Col hlow h
    obtain ⟨m, rfl, hm⟩ := inD_fst (hS hy)
    have hz : Der prog S ⟨colP, [e z]⟩ := by
      rcases hnext with ⟨k, hk, hcol⟩ | hl
      · obtain ⟨a1, b1, h1, h2, hlt, hc1⟩ := inD_nx (hS hk)
        obtain rfl := he h1
        obtain rfl := cover_unique hwz hc hlt hc1
        subst h2
        exact hcol
      · obtain ⟨a1, h1, hmax⟩ := inD_lst (hS hl)
        obtain rfl := he h1
        exact absurd (hmax z) (not_le.mpr hwz)
    intro a' ha'
    rcases ha'.lt_or_eq with hlt | rfl
    · exact ih hz a' (le_of_cover hc hlt)
    · exact ⟨m, hm, hrow⟩

theorem all_cover {a b : A} (h : Der prog S ⟨allP, [e a, e b]⟩) {i : ℕ} (hi : i < 8) :
    (sem i a b → (⟨posP i, [e a, e b]⟩ : Fact) ∈ S) ∧
      (¬sem i a b → (⟨negP i, [e a, e b]⟩ : Fact) ∈ S) := by
  have hlow := low_mono hS low_inD
  rcases inv_H hlow hi (inv_All hlow h i hi) with hp | hn
  · obtain ⟨a1, b1, h1, h2, hs⟩ := inD_pos hi (hS hp)
    obtain rfl := he h1
    obtain rfl := he h2
    exact ⟨fun _ => hp, fun hns => absurd hs hns⟩
  · obtain ⟨a1, b1, h1, h2, hs⟩ := inD_neg hi (hS hn)
    obtain rfl := he h1
    obtain rfl := he h2
    exact ⟨fun hps => absurd hps hs, fun _ => hn⟩

/-- **Lemma 4.5 (2)**: `Goal` derivable from `S ⊆ D⋆` forces `S = D⋆`. -/
theorem cover [Finite A] (h : Der prog S ⟨goalP, []⟩) : Dst e ⊆ S := by
  have hlow := low_mono hS low_inD
  obtain ⟨n, y, -, -, hfst, hcol⟩ := inv_Goal hlow h
  obtain ⟨m, rfl, hm⟩ := inD_fst (hS hfst)
  have hrow : ∀ a, ∃ y, (∀ c, y ≤ c) ∧ Der prog S ⟨rowP, [e a, e y]⟩ :=
    fun a => col_cover hS he m hcol a (hm a)
  have hcell : ∀ a b, Der prog S ⟨allP, [e a, e b]⟩ ∧
      ((∀ c, c ≤ b) → (⟨lstP, [e b]⟩ : Fact) ∈ S) ∧
      (∀ z, b < z → (∀ c, ¬(b < c ∧ c < z)) → (⟨nxP, [e b, e z]⟩ : Fact) ∈ S) := by
    intro a b
    obtain ⟨y', hy', hr⟩ := hrow a
    exact row_cover hS he a y' hr b (hy' b)
  rintro f (⟨i, hi, a, b, rfl, hs⟩ | ⟨i, hi, a, b, rfl, hs⟩ | ⟨a, b, rfl, hlt, hc⟩ |
    ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩)
  · exact (all_cover hS he (hcell a b).1 hi).1 hs
  · exact (all_cover hS he (hcell a b).1 hi).2 hs
  · exact (hcell a a).2.2 b hlt hc
  · obtain rfl := le_antisymm (hm a) (ha m)
    exact hfst
  · exact (hcell a a).2.1 ha

/-- Soundness of `Goal`. -/
theorem goal_sound (h : Der prog S ⟨goalP, []⟩) : CircuitAccepts A := by
  have hlow := low_mono hS low_inD
  obtain ⟨n, y, hout, hT, -, -⟩ := inv_Goal hlow h
  obtain ⟨a, b, h1, h2, hs⟩ := inD_pos (by norm_num) (hS hout)
  obtain ⟨x, hx, hv⟩ := (gate_sound hS he hT).1 n rfl
  obtain rfl := he (hx.symm.trans h1)
  exact ⟨x, hs, hv⟩

end Cover

/-- **Lemma 4.5 (1)**. -/
theorem der_goal_iff [Finite A] [Nonempty A] (he : Function.Injective e) :
    Der prog (Dst e) ⟨goalP, []⟩ ↔ CircuitAccepts A :=
  ⟨goal_sound subset_rfl he, goal_der⟩

end WhyMin.Hard
