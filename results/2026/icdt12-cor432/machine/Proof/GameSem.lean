import Proof.GameDefs
import Proof.Abstract

/-!
# Semantics of the computable ingredients of the game
-/

namespace ProofDL

open Problem

/-! ### Lists -/

theorem mem_tuples (D : List ℕ) : ∀ (k : ℕ) (t : List ℕ),
    t ∈ tuples D k ↔ t.length = k ∧ ∀ c ∈ t, c ∈ D
  | 0, t => by
    simp only [tuples, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, -⟩; rfl
  | k + 1, t => by
    simp only [tuples, List.mem_flatMap, List.mem_map, mem_tuples D k]
    constructor
    · rintro ⟨d, hd, s, ⟨hs, hsD⟩, rfl⟩
      refine ⟨by simp [hs], fun c hc => ?_⟩
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hd
      · exact hsD c hc
    · rintro ⟨hl, hD⟩
      cases t with
      | nil => simp at hl
      | cons d s =>
        exact ⟨d, hD d (by simp), s, ⟨by simpa using hl, fun c hc => hD c (by simp [hc])⟩, rfl⟩

theorem mem_atoms (sch : Schema) (D : List ℕ) (f : Fact) :
    f ∈ atoms sch D ↔ FactWellFormed sch f ∧ ∀ c ∈ f.2, c ∈ D := by
  obtain ⟨R, t⟩ := f
  simp only [atoms, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
    FactWellFormed]
  constructor
  · rintro ⟨R', hR', t', ht', rfl, rfl⟩
    rw [mem_tuples] at ht'
    refine ⟨⟨sch.getD R' 0, ?_, ht'.1⟩, ht'.2⟩
    simp [List.getElem?_eq_getElem hR']
  · rintro ⟨⟨k, hk, hl⟩, hD⟩
    obtain ⟨hR, hk2⟩ := List.getElem?_eq_some_iff.mp hk
    have hk' : sch.getD R 0 = k := by
      rw [List.getD_eq_getElem _ _ hR]; exact hk2
    exact ⟨R, hR, t, (mem_tuples D _ t).mpr ⟨by rw [hk', hl], hD⟩, rfl, rfl⟩

theorem mem_atomsX_iff {sch : Schema} {x : Problem.Instance} {f : Fact} :
    f ∈ atomsX sch x ↔ InD sch (dom x).toFinset f := by
  simp only [atomsX, mem_atoms, InD, List.mem_toFinset]

/-! ### Syntax -/

theorem litTerms_eq (l : Literal) : litTerms l = Literal.terms l := by
  cases l <;> rfl

theorem termVarsL_eq (t : Term) : termVarsL t = t.vars := by
  cases t <;> rfl

theorem termConsts_eq (t : Term) : termConsts t = match t with | .var _ => [] | .const c => [c] := by
  cases t <;> rfl

theorem termVarsL_fun : termVarsL = Term.vars := funext termVarsL_eq

theorem litVars_eq (l : Literal) : l.vars = (litTerms l).flatMap termVarsL := by
  rw [termVarsL_fun]
  cases l <;> simp [Problem.Literal.vars, litTerms, Literal.elim]

theorem ruleVarsL_eq (r : Rule) : ruleVarsL r = r.vars := by
  simp only [ruleVarsL, Rule.vars]
  congr 1
  exact List.flatMap_congr fun l _ => (litVars_eq l).symm

theorem evalT_eq (al : List (ℕ × ℕ)) (t : Term) : evalT al t = t.eval (lookupD al) := by
  cases t <;> rfl

theorem constsIn_cstList (x : Problem.Instance) : ConstsIn x.query (cstList x).toFinset := by
  intro r hr l hl c hc
  simp only [List.mem_toFinset, cstList, progConsts, List.mem_append, List.mem_flatMap]
  left
  refine ⟨r, hr, l, hl, Term.const c, by rw [litTerms_eq]; exact hc, ?_⟩
  simp [termConsts, Term.elim]

theorem tuple_sub_cstList (x : Problem.Instance) : ∀ c ∈ x.tuple, c ∈ cstList x := by
  intro c hc
  simp [cstList, hc]

theorem mem_fresh {x : Problem.Instance} {v : ℕ} :
    v ∈ freshList x ↔ ∃ i < nK x, v = (cstList x).sum + 1 + i := by
  simp only [freshList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem fresh_disjoint (x : Problem.Instance) :
    Disjoint (freshList x).toFinset (cstList x).toFinset := by
  rw [Finset.disjoint_left]
  intro v hv hvC
  simp only [List.mem_toFinset] at hv hvC
  obtain ⟨i, -, rfl⟩ := mem_fresh.mp hv
  have := List.le_sum_of_mem hvC
  omega

theorem fresh_card (x : Problem.Instance) : (freshList x).toFinset.card = nK x := by
  rw [List.toFinset_card_of_nodup]
  · simp [freshList]
  · simp only [freshList]
    exact (List.nodup_range).map (fun a b h => by simpa using h)

theorem rule_vars_card (x : Problem.Instance) :
    ∀ r ∈ x.query.rules, r.vars.toFinset.card ≤ (freshList x).toFinset.card := by
  intro r hr
  rw [fresh_card]
  refine (List.toFinset_card_le _).trans ?_
  simp only [nK, varList]
  rw [← ruleVarsL_eq, List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map_of_mem hr)

theorem cst_sub_dom (x : Problem.Instance) : (cstList x).toFinset ⊆ (dom x).toFinset := by
  intro c hc
  simp only [List.mem_toFinset, dom, List.mem_append] at hc ⊢
  exact Or.inl hc

theorem fresh_sub_dom (x : Problem.Instance) : (freshList x).toFinset ⊆ (dom x).toFinset := by
  intro c hc
  simp only [List.mem_toFinset, dom, List.mem_append] at hc ⊢
  exact Or.inr hc


/-! ### `firstTrue` -/

theorem find_zipIdx (l : List Bool) : ∀ n : ℕ,
    ((l.zipIdx n).find? (fun p => p.1)).map Prod.snd = (l.findIdx? id).map (· + n) := by
  induction l with
  | nil => intro n; rfl
  | cons a l ih =>
    intro n
    rw [List.zipIdx_cons, List.find?_cons, List.findIdx?_cons]
    cases a
    · simp only [id, Bool.false_eq_true, ↓reduceIte, Option.map_map]
      rw [ih (n + 1)]
      congr 1
      funext i; simp [Function.comp]; omega
    · simp

theorem firstTrue_eq (l : List Bool) : firstTrue l = (l.findIdx? id).getD l.length := by
  rw [firstTrue, find_zipIdx l 0]
  cases l.findIdx? id <;> rfl

@[simp] theorem firstTrue_nil : firstTrue [] = 0 := rfl

@[simp] theorem firstTrue_cons_true (l : List Bool) : firstTrue (true :: l) = 0 := by
  rw [firstTrue_eq, List.findIdx?_cons]; rfl

@[simp] theorem firstTrue_cons_false (l : List Bool) :
    firstTrue (false :: l) = firstTrue l + 1 := by
  rw [firstTrue_eq, firstTrue_eq, List.findIdx?_cons]
  simp only [id, Bool.false_eq_true, ↓reduceIte, List.length_cons]
  cases l.findIdx? id <;> rfl

theorem firstTrue_le (l : List Bool) : firstTrue l ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp [ih]

theorem getElem_firstTrue (l : List Bool) (h : firstTrue l < l.length) :
    l[firstTrue l] = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases a
    · simp only [firstTrue_cons_false, List.length_cons] at h ⊢
      simp only [List.getElem_cons_succ]
      exact ih (by omega)
    · simp

theorem firstTrue_eq_of (l : List Bool) (i : ℕ) (hi : i < l.length) (hti : l[i] = true)
    (hlt : ∀ t (ht : t < i), l[t]'(by omega) = false) : firstTrue l = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hti
      rw [hti]; simp
    | succ i =>
      have ha : a = false := hlt 0 (by omega)
      subst ha
      rw [firstTrue_cons_false, ih i (by simpa using hi) (by simpa using hti)
        (fun t ht => by simpa using hlt (t + 1) (by omega))]

theorem firstTrue_mask (n i : ℕ) (hi : i < n) :
    firstTrue ((List.range n).map (fun t => decide (t = i))) = i :=
  firstTrue_eq_of _ i (by simpa using hi) (by simp) (fun t ht => by simp; omega)

/-! ### Association lists -/

theorem lookupD_cons (a b v : ℕ) (l : List (ℕ × ℕ)) :
    lookupD ((a, b) :: l) v = if a = v then b else lookupD l v := by
  by_cases h : a = v
  · subst h; simp [lookupD, List.find?_cons]
  · have hb : (a == v) = false := beq_eq_false_iff_ne.mpr h
    simp only [lookupD, List.find?_cons, hb, h, ↓reduceIte]

theorem lookupD_zip (V vals : List ℕ) (hl : V.length ≤ vals.length) (v : ℕ) (hv : v ∈ V) :
    lookupD (V.zip vals) v = vals.getD (V.idxOf v) 0 := by
  induction V generalizing vals with
  | nil => simp at hv
  | cons a V ih =>
    cases vals with
    | nil => simp at hl
    | cons b vals =>
      rw [List.zip_cons_cons, lookupD_cons, List.idxOf_cons]
      by_cases h : a = v
      · simp [h]
      · simp only [h, ↓reduceIte, beq_iff_eq, Bool.false_eq_true, List.getD_cons_succ]
        exact ih vals (by simpa using hl) (by simpa [Ne.symm h] using hv)

theorem lookupD_zip_mem (V vals : List ℕ) (hl : V.length ≤ vals.length) (v : ℕ) (hv : v ∈ V) :
    lookupD (V.zip vals) v ∈ vals := by
  rw [lookupD_zip V vals hl v hv, List.getD_eq_getElem?_getD]
  have : V.idxOf v < vals.length := lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr hv) hl
  rw [List.getElem?_eq_getElem this]
  exact List.getElem_mem this

/-! ### Decoding -/

theorem decRule_mem {x : Problem.Instance} {buf : List Bool} {r : Rule}
    (h : decRule x buf = some r) : r ∈ x.query.rules :=
  List.mem_of_getElem? h

theorem dom_ne_nil_of_var {x : Problem.Instance} {v : ℕ} (hv : v ∈ varList x) : dom x ≠ [] := by
  intro h
  have h1 : freshList x = [] := by
    simp only [dom, List.append_eq_nil_iff] at h; exact h.2
  have h2 : (freshList x).length = nK x := by simp [freshList]
  rw [h1] at h2
  have : 0 < nK x := List.length_pos_of_mem hv
  simp at h2; omega

theorem getD_mem_of_ne_nil {D : List ℕ} (hD : D ≠ []) (i : ℕ) : D.getD i (D.headD 0) ∈ D := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < D.length
  · rw [List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  · rw [List.getElem?_eq_none (by omega)]
    cases D with
    | nil => exact absurd rfl hD
    | cons a D => simp

theorem decVals_length (x : Problem.Instance) (buf : List Bool) :
    (decVals x buf).length = nK x := by
  simp [decVals, blockVals]

theorem decNu_mem {x : Problem.Instance} (buf : List Bool) {v : ℕ} (hv : v ∈ varList x) :
    lookupD (decNu x buf) v ∈ dom x := by
  have h := lookupD_zip_mem (varList x) (decVals x buf) (by rw [decVals_length]; rfl) v hv
  simp only [decVals, blockVals, List.mem_map] at h
  obtain ⟨i, -, hi⟩ := h
  simp only [decNu, decVals, blockVals]
  rw [← hi]
  exact getD_mem_of_ne_nil (dom_ne_nil_of_var hv) _

theorem mem_selectBits {A : List Fact} {bits : List Bool} {f : Fact} :
    f ∈ selectBits A bits ↔ ∃ (t : ℕ) (h1 : t < A.length) (h2 : t < bits.length),
      A[t] = f ∧ bits[t] = true := by
  rw [selectBits, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_filter] at hp
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp.1
    simp only [List.length_zip] at ht
    refine ⟨t, by omega, by omega, ?_, ?_⟩
    · simp [List.getElem_zip]
    · have := hp.2; simpa [List.getElem_zip] using this
  · rintro ⟨t, h1, h2, rfl, hb⟩
    refine ⟨(A.zip bits)[t]'(by simp; omega), ?_, by simp [List.getElem_zip]⟩
    rw [List.mem_filter]
    exact ⟨List.getElem_mem _, by simpa [List.getElem_zip] using hb⟩

theorem decP_sub {sch : Schema} {x : Problem.Instance} {buf : List Bool} {f : Fact}
    (h : f ∈ decP sch x buf) : f ∈ atomsX sch x := by
  obtain ⟨t, h1, -, rfl, -⟩ := mem_selectBits.mp h
  exact List.getElem_mem h1


/-! ### Encoding a choice -/

theorem range_map_drop_take {α : Type} (f : ℕ → α) (N a b : ℕ) (h : a + b ≤ N) :
    (((List.range N).map f).drop a).take b = (List.range b).map (fun t => f (a + t)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp

theorem range_map_drop {α : Type} (f : ℕ → α) (N a : ℕ) :
    ((List.range N).map f).drop a = (List.range (N - a)).map (fun t => f (a + t)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem exists_buf (sch : Schema) (x : Problem.Instance) (r : Rule) (hr : r ∈ x.query.rules)
    (ν : ℕ → ℕ) (hν : ∀ v ∈ varList x, ν v ∈ dom x) (P : Fact → Prop) [DecidablePred P] :
    ∃ buf : List Bool, buf.length = max (Bsz sch x) 1 ∧ decRule x buf = some r ∧
      (∀ v ∈ varList x, lookupD (decNu x buf) v = ν v) ∧
      (∀ f, f ∈ decP sch x buf ↔ f ∈ atomsX sch x ∧ P f) := by
  set iR := x.query.rules.idxOf r
  set V := varList x
  set A := atomsX sch x
  have hiR : iR < nR x := List.idxOf_lt_length_iff.mpr hr
  let idx : ℕ → ℕ := fun j => (dom x).idxOf (ν (V.getD j 0))
  let bitAt : ℕ → Bool := fun t =>
    if t < nR x then decide (t = iR)
    else if t < nR x + nK x * (dom x).length then decide ((t - nR x) % (dom x).length = idx ((t - nR x) / (dom x).length))
    else decide (P (A.getD (t - nR x - nK x * (dom x).length) (0, [])))
  have hN : nR x + nK x * (dom x).length + A.length ≤ max (Bsz sch x) 1 := by
    simp only [Bsz, nD]; exact le_max_left _ _
  refine ⟨(List.range (max (Bsz sch x) 1)).map bitAt, by simp, ?_, ?_, ?_⟩
  · -- the rule
    simp only [decRule]
    have : List.take (nR x) ((List.range (max (Bsz sch x) 1)).map bitAt) =
        (List.range (nR x)).map (fun t => decide (t = iR)) := by
      have := range_map_drop_take bitAt (max (Bsz sch x) 1) 0 (nR x) (by omega)
      simp only [List.drop_zero, zero_add] at this
      rw [this]
      refine List.map_congr_left fun t ht => ?_
      simp only [List.mem_range] at ht
      simp [bitAt, ht]
    rw [this, firstTrue_mask _ _ hiR]
    exact List.getElem?_eq_some_iff.mpr ⟨hiR, List.getElem_idxOf hiR⟩
  · -- the assignment
    intro v hv
    have hvals : decVals x ((List.range (max (Bsz sch x) 1)).map bitAt) = (List.range (nK x)).map
        (fun j => ν (V.getD j 0)) := by
      simp only [decVals, blockVals]
      refine List.map_congr_left fun j hj => ?_
      simp only [List.mem_range] at hj
      have hjD : ν (V.getD j 0) ∈ dom x := by
        apply hν
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [nK] using hj)]
        exact List.getElem_mem _
      have hidx : idx j < (dom x).length := List.idxOf_lt_length_iff.mpr hjD
      have hblock : List.take (dom x).length (List.drop (nR x + j * (dom x).length)
          ((List.range (max (Bsz sch x) 1)).map bitAt)) = (List.range ((dom x).length)).map (fun t => decide (t = idx j)) := by
        rw [range_map_drop_take bitAt (max (Bsz sch x) 1) _ _ (by
          have : j * (dom x).length + (dom x).length ≤ nK x * (dom x).length := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
          omega)]
        refine List.map_congr_left fun t ht => ?_
        simp only [List.mem_range] at ht
        have h1 : ¬ (nR x + j * (dom x).length + t < nR x) := by omega
        have h2 : nR x + j * (dom x).length + t < nR x + nK x * (dom x).length := by
          have : j * (dom x).length + (dom x).length ≤ nK x * (dom x).length := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
          omega
        have h3 : (nR x + j * (dom x).length + t - nR x) % (dom x).length = t := by
          rw [show nR x + j * (dom x).length + t - nR x = t + (dom x).length * j by ring_nf; omega]
          rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ht
        have h4 : (nR x + j * (dom x).length + t - nR x) / (dom x).length = j := by
          rw [show nR x + j * (dom x).length + t - nR x = t + (dom x).length * j by ring_nf; omega]
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht]; simp
        simp only [bitAt, h1, h2, ↓reduceIte, h3, h4]
      rw [hblock, firstTrue_mask _ _ hidx, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx]
      exact List.getElem_idxOf hidx
    simp only [decNu]
    rw [hvals, lookupD_zip V _ (by simp [nK, V]) v hv, List.getD_eq_getElem?_getD]
    have hlt : V.idxOf v < nK x := List.idxOf_lt_length_iff.mpr hv
    rw [List.getElem?_eq_getElem (by simpa using hlt)]
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some]
    congr 1
    exact List.getElem_idxOf (by simpa [nK] using hlt)
  · -- the facts
    intro f
    unfold decP nD
    rw [mem_selectBits]
    rw [range_map_drop bitAt (max (Bsz sch x) 1)]
    constructor
    · rintro ⟨t, h1, h2, rfl, hb⟩
      refine ⟨List.getElem_mem h1, ?_⟩
      simp only [List.getElem_map, List.getElem_range] at hb
      have e1 : ¬ (nR x + nK x * (dom x).length + t < nR x) := by omega
      have e2 : ¬ (nR x + nK x * (dom x).length + t < nR x + nK x * (dom x).length) := by omega
      simp only [bitAt, e1, e2, ↓reduceIte, decide_eq_true_eq] at hb
      rw [show nR x + nK x * (dom x).length + t - nR x - nK x * (dom x).length = t by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hb
      exact hb
    · rintro ⟨hfA, hP⟩
      obtain ⟨t, h1, rfl⟩ := List.mem_iff_getElem.mp hfA
      refine ⟨t, h1, by simp; omega, rfl, ?_⟩
      simp only [List.getElem_map, List.getElem_range]
      have e1 : ¬ (nR x + nK x * (dom x).length + t < nR x) := by omega
      have e2 : ¬ (nR x + nK x * (dom x).length + t < nR x + nK x * (dom x).length) := by omega
      simp only [bitAt, e1, e2, ↓reduceIte, decide_eq_true_eq]
      rw [show nR x + nK x * (dom x).length + t - nR x - nK x * (dom x).length = t by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      exact hP


/-! ### Checks -/

theorem evalT_fun (al : List (ℕ × ℕ)) : evalT al = Term.eval (lookupD al) :=
  funext (evalT_eq al)

theorem litOK_iff (al : List (ℕ × ℕ)) (P : List Fact) (l : Literal) :
    litOK al P l = true ↔ l.HoldsExt (↑P.toFinset : Set Fact) (lookupD al) := by
  cases l <;> simp [litOK, Literal.elim, Problem.Literal.HoldsExt, evalT_fun]

theorem holdsExt_congr {J J' : Set Fact} {ν ν' : ℕ → ℕ} (l : Literal)
    (hJ : ∀ f, f ∈ J ↔ f ∈ J') (hν : ∀ t ∈ Literal.terms l, t.eval ν = t.eval ν') :
    l.HoldsExt J ν ↔ l.HoldsExt J' ν' := by
  have hmap : ∀ ts : List Term, (∀ t ∈ ts, t ∈ Literal.terms l) →
      ts.map (Term.eval ν) = ts.map (Term.eval ν') :=
    fun ts hts => List.map_congr_left fun t ht => hν t (hts t ht)
  cases l with
  | edb R ts => simp only [Problem.Literal.HoldsExt, hmap ts (fun t ht => ht), hJ]
  | idb S ts => simp [Problem.Literal.HoldsExt]
  | eq s t =>
    simp only [Problem.Literal.HoldsExt, hν s (by simp [Literal.terms]),
      hν t (by simp [Literal.terms])]
  | negEdb R ts => simp only [Problem.Literal.HoldsExt, hmap ts (fun t ht => ht), hJ]
  | neq s t =>
    simp only [Problem.Literal.HoldsExt, hν s (by simp [Literal.terms]),
      hν t (by simp [Literal.terms])]

theorem mem_premsOf {r : Rule} {al : List (ℕ × ℕ)} {P : List Fact} {g : Goal} :
    g ∈ premsOf r al P ↔ ∃ S ts, Literal.idb S ts ∈ r.body ∧
      g = (S, ts.map (Term.eval (lookupD al)), some P) := by
  simp only [premsOf, List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, hg⟩
    cases l <;> simp only [Literal.elim, List.not_mem_nil, List.mem_singleton] at hg
    case idb S ts => exact ⟨S, ts, hl, by rw [hg, evalT_fun]⟩
  · rintro ⟨S, ts, hl, rfl⟩
    exact ⟨_, hl, by simp [Literal.elim, evalT_fun]⟩

theorem agreeB_iff (sch : Schema) (x : Problem.Instance) (H : List ℕ) (Pg P : List Fact) :
    agreeB (atomsX sch x) H (some Pg) P = true ↔
      Agree sch (dom x).toFinset (fun c => c ∈ H) Pg.toFinset P.toFinset := by
  simp only [agreeB, Option.elim_some, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_false, decide_eq_true_eq, beq_iff_eq, Agree, List.mem_toFinset]
  constructor
  · intro h f hf hH
    rcases h f (mem_atomsX_iff.mpr hf) with ⟨c, hc, hcH⟩ | h
    · exact absurd (hH c hc) hcH
    · simpa using h
  · intro h f hf
    by_cases hH : ∀ c ∈ f.2, c ∈ H
    · right
      have := h f (mem_atomsX_iff.mp hf) hH
      simp [this]
    · left
      push_neg at hH
      exact hH

/-! ### Depth-bounded abstract derivations through choices -/

/-- Abstract derivations of depth at most `n`, through the choices of the game. -/
def AbsDerG (sch : Schema) (x : Problem.Instance) : ℕ → Goal → Prop
  | 0, _ => False
  | n + 1, g => ∃ buf : List Bool, buf.length = max (Bsz sch x) 1 ∧ ∃ r, decRule x buf = some r ∧
      validB sch x g r (decNu x buf) (decP sch x buf) = true ∧
      ∀ p ∈ premsOf r (decNu x buf) (decP sch x buf), AbsDerG sch x n p

theorem AbsDerG.mono {sch : Schema} {x : Problem.Instance} :
    ∀ {n m : ℕ} {g : Goal}, n ≤ m → AbsDerG sch x n g → AbsDerG sch x m g
  | 0, _, _, _, h => h.elim
  | n + 1, m + 1, g, hnm, ⟨buf, hl, r, hr, hv, hp⟩ =>
    ⟨buf, hl, r, hr, hv, fun p hpm => AbsDerG.mono (by omega) (hp p hpm)⟩
  | _ + 1, 0, _, hnm, _ => absurd hnm (by omega)

theorem AbsDerG.exists_bound {sch : Schema} {x : Problem.Instance} :
    ∀ {L : List Goal}, (∀ p ∈ L, ∃ n, AbsDerG sch x n p) → ∃ N, ∀ p ∈ L, AbsDerG sch x N p
  | [], _ => ⟨0, by simp⟩
  | p :: L, h => by
    obtain ⟨n, hn⟩ := h p (by simp)
    obtain ⟨N, hN⟩ := AbsDerG.exists_bound (L := L) (fun q hq => h q (by simp [hq]))
    refine ⟨max n N, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hn.mono (le_max_left _ _)
    · exact (hN q hq).mono (le_max_right _ _)

theorem vars_sub_varList {x : Problem.Instance} {r : Rule} (hr : r ∈ x.query.rules) {v : ℕ}
    (hv : v ∈ r.vars) : v ∈ varList x := by
  simp only [varList, List.mem_flatMap]
  exact ⟨r, hr, by rw [ruleVarsL_eq]; exact hv⟩

theorem absDerG_imp (sch : Schema) (x : Problem.Instance) :
    ∀ (n : ℕ) (S : IdbSym) (a : List ℕ) (Pg : Option (List Fact)), AbsDerG sch x n (S, a, Pg) →
      AbsDer sch x.query (cstList x).toFinset (dom x).toFinset S a (Pg.map List.toFinset)
  | 0, _, _, _, h => h.elim
  | n + 1, S, a, Pg, ⟨buf, _, r, hr, hv, hp⟩ => by
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    obtain ⟨⟨⟨hS, ha⟩, hlit⟩, hag⟩ := hv
    subst hS ha
    have hrm := decRule_mem hr
    refine AbsDer.mk r hrm (lookupD (decNu x buf)) (fun v hv => List.mem_toFinset.mpr
      (decNu_mem buf (vars_sub_varList hrm hv))) (decP sch x buf).toFinset
      (fun f hf => mem_atomsX_iff.mp (decP_sub (List.mem_toFinset.mp hf)))
      (fun l hl => (litOK_iff _ _ l).mp (hlit l hl)) (fun S ts hl => ?_) _ ?_
    · have := absDerG_imp sch x n S _ _ (hp _ (mem_premsOf.mpr ⟨S, ts, hl, rfl⟩))
      simpa using this
    · intro Pg' hPg'
      cases Pg with
      | none => simp at hPg'
      | some Pg0 =>
        simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hPg'
        subst hPg'
        have := (agreeB_iff sch x _ Pg0 _).mp hag
        intro f hf hH
        exact this f hf (fun c hc => by
          rcases hH c hc with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_toFinset.mp h))

theorem imp_absDerG (sch : Schema) (x : Problem.Instance) {S : IdbSym} {a : List ℕ}
    {Pgf : Option (Finset Fact)}
    (h : AbsDer sch x.query (cstList x).toFinset (dom x).toFinset S a Pgf) :
    ∀ Pg : Option (List Fact), Pg.map List.toFinset = Pgf → ∃ n, AbsDerG sch x n (S, a, Pg) := by
  classical
  induction h with
  | mk r hr ν hν P hP hlit hprem Pgf hag ih =>
  intro Pg hPg
  set ν' : ℕ → ℕ := fun v => if ν v ∈ dom x then ν v else (dom x).headD 0 with hν'
  have hν'D : ∀ v ∈ varList x, ν' v ∈ dom x := by
    intro v hv
    simp only [hν']
    split_ifs with h
    · exact h
    · have := getD_mem_of_ne_nil (dom_ne_nil_of_var hv) 0
      cases hd : dom x with
      | nil => exact absurd hd (dom_ne_nil_of_var hv)
      | cons d D => simp
  obtain ⟨buf, hlen, hrule, hnu, hP'⟩ := exists_buf sch x r hr ν' hν'D (fun f => f ∈ P)
  set al := decNu x buf
  set P' := decP sch x buf
  have hνeq : ∀ v ∈ r.vars, lookupD al v = ν v := by
    intro v hv
    rw [hnu v (vars_sub_varList hr hv)]
    simp [hν', List.mem_toFinset.mp (hν v hv)]
  have hPP' : ∀ f, f ∈ P'.toFinset ↔ f ∈ P := by
    intro f
    rw [List.mem_toFinset, hP']
    exact ⟨fun h => h.2, fun h => ⟨mem_atomsX_iff.mpr (hP f h), h⟩⟩
  have hPeq : P'.toFinset = P := Finset.ext hPP'
  have hevalr : ∀ l ∈ r.body, ∀ t ∈ Literal.terms l, t.eval (lookupD al) = t.eval ν := by
    intro l hl t ht
    rcases eval_cases hl ht ν with ⟨v, hv, -, rfl⟩ | ⟨c, rfl, -⟩
    · exact hνeq v hv
    · rfl
  have hhead : r.headVars.map (lookupD al) = r.headVars.map ν :=
    List.map_congr_left fun v hv => hνeq v (Rule.mem_vars_of_head hv)
  -- premises
  have hprems : ∀ p ∈ premsOf r al P', ∃ n, AbsDerG sch x n p := by
    intro p hp
    obtain ⟨S, ts, hl, rfl⟩ := mem_premsOf.mp hp
    have hts : ts.map (Term.eval (lookupD al)) = ts.map (Term.eval ν) :=
      List.map_congr_left fun t ht => hevalr _ hl t ht
    rw [hts]
    exact ih S ts hl (some P') (by simp [hPeq])
  obtain ⟨N, hN⟩ := AbsDerG.exists_bound hprems
  refine ⟨N + 1, buf, hlen, r, hrule, ?_, hN⟩
  have h3 : r.body.all (litOK al P') = true := by
    rw [List.all_eq_true]
    intro l hl
    rw [litOK_iff]
    exact (holdsExt_congr l (J' := ↑P) (fun f => by rw [Finset.mem_coe, Finset.mem_coe, hPP'])
      (hevalr l hl)).mpr (hlit l hl)
  have h4 : agreeB (atomsX sch x) (r.headVars.map ν ++ cstList x) Pg P' = true := by
    cases Pg with
    | none => rfl
    | some Pg0 =>
      rw [agreeB_iff]
      have := hag Pg0.toFinset (by rw [← hPg]; rfl)
      intro f hf hH
      rw [this f hf (fun c hc => by
        rcases List.mem_append.mp (hH c hc) with h | h
        · left; exact h
        · right; exact List.mem_toFinset.mpr h), hPP']
  show validB sch x (r.headSym, r.headVars.map ν, Pg) r al P' = true
  simp only [validB, hhead, decide_true, Bool.true_and, h3, h4, Bool.and_self]

theorem exists_absDerG_iff (sch : Schema) (x : Problem.Instance) (S : IdbSym) (a : List ℕ)
    (Pg : Option (List Fact)) :
    (∃ n, AbsDerG sch x n (S, a, Pg)) ↔
      AbsDer sch x.query (cstList x).toFinset (dom x).toFinset S a (Pg.map List.toFinset) :=
  ⟨fun ⟨n, h⟩ => absDerG_imp sch x n S a Pg h, fun h => imp_absDerG sch x h Pg rfl⟩

end ProofDL
