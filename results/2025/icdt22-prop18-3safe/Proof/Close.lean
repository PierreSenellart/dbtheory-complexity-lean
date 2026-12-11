import Spec

/-!
# Tokens of expressions and the ends of their subexpressions

`etoks` writes an expression without capping its names, and `cl e` gives, for each token of
`etoks e`, the offset to the last token of the subexpression it starts (for expression nodes),
or `none`.
-/

namespace Proof

open Problem Spec

/-- The tokens of an expression, names uncapped. -/
def etoks : Expr → List Tok
  | .db R => .nDb :: List.replicate R .unit
  | .ext l => .nExt :: List.replicate l .unit
  | .const α => .nConst :: listToks .cval .cv α
  | .union e₁ e₂ => .nUnion :: (etoks e₁ ++ etoks e₂)
  | .diff e₁ e₂ => .nDiff :: (etoks e₁ ++ etoks e₂)
  | .prod e₁ e₂ => .nProd :: (etoks e₁ ++ etoks e₂)
  | .select i j e => .nSelect :: (numToks .selA i ++ (numToks .selB j ++ etoks e))
  | .proj s e => .nProj :: (listToks .pval .pv s ++ etoks e)

/-- The largest name of an expression. -/
def maxName : Expr → ℕ
  | .db R => R
  | .ext l => l
  | .const _ => 0
  | .union e₁ e₂ => max (maxName e₁) (maxName e₂)
  | .diff e₁ e₂ => max (maxName e₁) (maxName e₂)
  | .prod e₁ e₂ => max (maxName e₁) (maxName e₂)
  | .select _ _ e => maxName e
  | .proj _ e => maxName e

theorem exprToks_eq_etoks (B : ℕ) : ∀ (e : Expr), maxName e ≤ B → exprToks B e = etoks e
  | .db R, h => by simp only [maxName] at h; simp [exprToks, etoks, min_eq_left h]
  | .ext l, h => by simp only [maxName] at h; simp [exprToks, etoks, min_eq_left h]
  | .const α, _ => rfl
  | .union e₁ e₂, h => by
    simp only [maxName, max_le_iff] at h
    simp [exprToks, etoks, exprToks_eq_etoks B e₁ h.1, exprToks_eq_etoks B e₂ h.2]
  | .diff e₁ e₂, h => by
    simp only [maxName, max_le_iff] at h
    simp [exprToks, etoks, exprToks_eq_etoks B e₁ h.1, exprToks_eq_etoks B e₂ h.2]
  | .prod e₁ e₂, h => by
    simp only [maxName, max_le_iff] at h
    simp [exprToks, etoks, exprToks_eq_etoks B e₁ h.1, exprToks_eq_etoks B e₂ h.2]
  | .select i j e, h => by
    simp only [maxName] at h
    simp [exprToks, etoks, exprToks_eq_etoks B e h]
  | .proj s e, h => by
    simp only [maxName] at h
    simp [exprToks, etoks, exprToks_eq_etoks B e h]

/-- Offsets to the ends of subexpressions. -/
def cl : Expr → List (Option ℕ)
  | .db R => some R :: List.replicate R none
  | .ext l => some l :: List.replicate l none
  | .const α => some (listToks .cval .cv α).length :: List.replicate (listToks .cval .cv α).length none
  | .union e₁ e₂ => some ((etoks e₁).length + (etoks e₂).length) :: (cl e₁ ++ cl e₂)
  | .diff e₁ e₂ => some ((etoks e₁).length + (etoks e₂).length) :: (cl e₁ ++ cl e₂)
  | .prod e₁ e₂ => some ((etoks e₁).length + (etoks e₂).length) :: (cl e₁ ++ cl e₂)
  | .select i j e =>
    some ((numToks .selA i).length + (numToks .selB j).length + (etoks e).length) ::
      (List.replicate ((numToks .selA i).length + (numToks .selB j).length) none ++ cl e)
  | .proj s e =>
    some ((listToks .pval .pv s).length + (etoks e).length) ::
      (List.replicate (listToks .pval .pv s).length none ++ cl e)

theorem length_cl : ∀ e : Expr, (cl e).length = (etoks e).length
  | .db _ | .ext _ | .const _ => by simp [cl, etoks]
  | .union e₁ e₂ | .diff e₁ e₂ | .prod e₁ e₂ => by simp [cl, etoks, length_cl e₁, length_cl e₂]
  | .select i j e => by simp [cl, etoks, length_cl e]; omega
  | .proj s e => by simp [cl, etoks, length_cl e]

theorem cl_head (e : Expr) : (cl e)[0]? = some (some ((etoks e).length - 1)) := by
  cases e <;> simp [cl, etoks] <;> omega

theorem head_etoks (e : Expr) (r : List Tok) : HeadSat (fun t => isNode t = true) (etoks e ++ r) := by
  cases e <;> exact head_cons rfl

theorem isNode_etoks_zero (e : Expr) (h : 0 < (etoks e).length) : isNode (etoks e)[0] = true := by
  cases e <;> rfl

theorem span_etoks (e : Expr) (r : List Tok) (hr : HeadSat (fun t => isNode t = true) r) :
    span (etoks e ++ r) = (etoks e).length := by
  rw [← exprToks_eq_etoks (maxName e) e le_rfl]
  exact span_eq _ e r hr

/-- A list of tokens that are not nodes, with `none` offsets. -/
def NoNodes (l : List Tok) : Prop := ∀ t ∈ l, isNode t = false

theorem noNodes_replicate (n : ℕ) : NoNodes (List.replicate n .unit) := by
  intro t ht; rw [List.eq_of_mem_replicate ht]; rfl

theorem noNodes_numToks (c : BitCtx) (n : ℕ) : NoNodes (numToks c n) := by
  intro t ht
  have := mem_numToks ht
  cases t <;> simp_all [isNode, isBit]

theorem noNodes_listToks (m : Tok) (hm : isNode m = false) (c : BitCtx) (l : List ℕ) :
    NoNodes (listToks m c l) := by
  intro t ht
  rcases mem_listToks ht with rfl | h
  · exact hm
  · cases t <;> simp_all [isNode, isBit]

/-- The property of `cl` at a position of a token list. -/
def ClAt (toks : List Tok) (cls : List (Option ℕ)) (r : List Tok) (i : ℕ) : Prop :=
  ∀ (hi : i < toks.length),
    (isNode toks[i] = true ↔ ∃ d, cls[i]? = some (some d)) ∧
      ∀ d, cls[i]? = some (some d) → span ((toks ++ r).drop i) = d + 1

theorem clAt_append_left {T₁ T₂ : List Tok} {C₁ C₂ : List (Option ℕ)} (hC : C₁.length = T₁.length)
    {r : List Tok} {i : ℕ} (hi : i < T₁.length) (h : ClAt T₁ C₁ (T₂ ++ r) i) :
    ClAt (T₁ ++ T₂) (C₁ ++ C₂) r i := by
  intro _
  obtain ⟨h1, h2⟩ := h hi
  rw [List.getElem_append_left hi, List.getElem?_append_left (by omega), List.append_assoc]
  exact ⟨h1, h2⟩

theorem clAt_append_right {T₁ T₂ : List Tok} {C₁ C₂ : List (Option ℕ)} (hC : C₁.length = T₁.length)
    {r : List Tok} {i : ℕ} (h : ClAt T₂ C₂ r i) : ClAt (T₁ ++ T₂) (C₁ ++ C₂) r (T₁.length + i) := by
  intro hi
  have hi' : i < T₂.length := by simp at hi; omega
  obtain ⟨h1, h2⟩ := h hi'
  rw [List.getElem_append_right (by omega), List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, hC]
  refine ⟨h1, fun d hd => ?_⟩
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]
  exact h2 d hd

theorem clAt_noNodes {T : List Tok} (hT : NoNodes T) {n : ℕ} (hn : n = T.length) (r : List Tok) (i : ℕ) :
    ClAt T (List.replicate n none) r i := by
  intro hi
  refine ⟨?_, fun d hd => ?_⟩
  · rw [hT _ (List.getElem_mem hi)]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro d hd
    rw [List.getElem?_replicate] at hd
    split_ifs at hd <;> simp at hd
  · rw [List.getElem?_replicate] at hd
    split_ifs at hd <;> simp at hd

theorem clAt_cons {t : Tok} {T : List Tok} {c : Option ℕ} {C : List (Option ℕ)} {r : List Tok} {i : ℕ}
    (h : ClAt T C r i) : ClAt (t :: T) (c :: C) r (i + 1) := by
  intro hi
  obtain ⟨h1, h2⟩ := h (by simpa using hi)
  simpa using ⟨h1, h2⟩

/-- **The ends of subexpressions** are given by `cl`. -/
theorem clAt_etoks : ∀ (e : Expr) (r : List Tok), HeadSat (fun t => isNode t = true) r →
    ∀ i, ClAt (etoks e) (cl e) r i := by
  intro e r hr i
  cases i with
  | zero =>
    intro hi
    refine ⟨⟨fun _ => ⟨_, cl_head e⟩, fun _ => isNode_etoks_zero e hi⟩, fun d hd => ?_⟩
    rw [cl_head e, Option.some.injEq, Option.some.injEq] at hd
    rw [List.drop_zero, span_etoks e r hr]
    omega
  | succ i =>
    induction e generalizing r i with
    | db R => exact clAt_cons (clAt_noNodes (noNodes_replicate R) (by simp) r i)
    | ext l => exact clAt_cons (clAt_noNodes (noNodes_replicate l) (by simp) r i)
    | const α => exact clAt_cons (clAt_noNodes (noNodes_listToks _ rfl _ α) rfl r i)
    | union e₁ e₂ ih₁ ih₂ | diff e₁ e₂ ih₁ ih₂ | prod e₁ e₂ ih₁ ih₂ =>
      apply clAt_cons
      by_cases h : i < (etoks e₁).length
      · apply clAt_append_left (length_cl e₁) h
        cases i with
        | zero => exact (clAt_etoks_zero e₁ _ (head_etoks e₂ r))
        | succ i => exact ih₁ _ (head_etoks e₂ r) i
      · obtain ⟨i', rfl⟩ : ∃ i', i = (etoks e₁).length + i' := ⟨i - (etoks e₁).length, by omega⟩
        apply clAt_append_right (length_cl e₁)
        cases i' with
        | zero => exact clAt_etoks_zero e₂ r hr
        | succ i' => exact ih₂ r hr i'
    | select a b e ih =>
      apply clAt_cons
      rw [← List.append_assoc]
      by_cases h : i < (numToks .selA a ++ numToks .selB b).length
      · apply clAt_append_left (by simp) h
        apply clAt_noNodes _ (by simp) _ i
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact noNodes_numToks _ _ t ht
        · exact noNodes_numToks _ _ t ht
      · obtain ⟨i', rfl⟩ : ∃ i', i = (numToks .selA a ++ numToks .selB b).length + i' :=
          ⟨i - (numToks .selA a ++ numToks .selB b).length, by omega⟩
        apply clAt_append_right (by simp)
        cases i' with
        | zero => exact clAt_etoks_zero e r hr
        | succ i' => exact ih r hr i'
    | proj s e ih =>
      apply clAt_cons
      by_cases h : i < (listToks .pval .pv s).length
      · exact clAt_append_left (by simp) h (clAt_noNodes (noNodes_listToks _ rfl _ s) rfl _ i)
      · obtain ⟨i', rfl⟩ : ∃ i', i = (listToks .pval .pv s).length + i' :=
          ⟨i - (listToks .pval .pv s).length, by omega⟩
        apply clAt_append_right (by simp)
        cases i' with
        | zero => exact clAt_etoks_zero e r hr
        | succ i' => exact ih r hr i'
where
  clAt_etoks_zero (e : Expr) (r : List Tok) (hr : HeadSat (fun t => isNode t = true) r) :
      ClAt (etoks e) (cl e) r 0 := by
    intro hi
    refine ⟨⟨fun _ => ⟨_, cl_head e⟩, fun _ => isNode_etoks_zero e hi⟩, fun d hd => ?_⟩
    rw [cl_head e, Option.some.injEq, Option.some.injEq] at hd
    rw [List.drop_zero, span_etoks e r hr]
    omega

theorem cl_bound : ∀ (e : Expr) (i d : ℕ), (cl e)[i]? = some (some d) → i + d < (etoks e).length := by
  intro e
  induction e with
  | db R | ext R =>
    intro i d h
    cases i with
    | zero => simp [cl] at h; simp [etoks]; omega
    | succ i => simp [cl, List.getElem?_replicate] at h
  | const α =>
    intro i d h
    cases i with
    | zero => simp [cl] at h; simp [etoks]; omega
    | succ i => simp [cl, List.getElem?_replicate] at h
  | union e₁ e₂ ih₁ ih₂ | diff e₁ e₂ ih₁ ih₂ | prod e₁ e₂ ih₁ ih₂ =>
    intro i d h
    cases i with
    | zero => simp [cl] at h; simp [etoks]; omega
    | succ i =>
      simp only [cl, List.getElem?_cons_succ] at h
      simp only [etoks, List.length_cons, List.length_append]
      by_cases hi : i < (cl e₁).length
      · rw [List.getElem?_append_left hi] at h
        have := ih₁ i d h; omega
      · rw [List.getElem?_append_right (by omega)] at h
        have := ih₂ _ d h; rw [length_cl] at hi this; omega
  | select a b e ih =>
    intro i d h
    cases i with
    | zero => simp [cl] at h; simp [etoks]; omega
    | succ i =>
      simp only [cl, List.getElem?_cons_succ] at h
      simp only [etoks, List.length_cons, List.length_append]
      by_cases hi : i < (numToks .selA a).length + (numToks .selB b).length
      · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_replicate] at h
        split_ifs at h <;> simp at h
      · rw [List.getElem?_append_right (by simp; omega)] at h
        have := ih _ d h; simp at hi this; omega
  | proj s e ih =>
    intro i d h
    cases i with
    | zero => simp [cl] at h; simp [etoks]; omega
    | succ i =>
      simp only [cl, List.getElem?_cons_succ] at h
      simp only [etoks, List.length_cons, List.length_append]
      by_cases hi : i < (listToks .pval .pv s).length
      · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_replicate] at h
        split_ifs at h <;> simp at h
      · rw [List.getElem?_append_right (by simp; omega)] at h
        have := ih _ d h; simp at hi this; omega

end Proof
