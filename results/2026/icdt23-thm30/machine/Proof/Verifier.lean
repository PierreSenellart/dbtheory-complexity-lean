import Proof.Charact

/-!
# The verifier, as list programs

List programs computing the unification and the unfoldings of `Proof.Charact`, the test of a
candidate homomorphism, and the verifier of the NP certificate. This file proves their
correctness; `Proof.PolyTime` proves that they run in polynomial time.
-/

open Problem

namespace Problem

instance : Inhabited Atom := ⟨⟨0, []⟩⟩
instance : Inhabited Term := ⟨Term.const 0⟩

/-- Is a term a variable? -/
def Term.isVarB : Term → Bool
  | .var _ => true
  | .const _ => false

@[simp] theorem Term.isVarB_var (v : ℕ) : (Term.var v).isVarB = true := rfl
@[simp] theorem Term.isVarB_const (c : ℕ) : (Term.const c).isVarB = false := rfl

/-! ### Unification on lists of terms -/

/-- Replace the term `v` by `r`. -/
def sub1 (v r u : Term) : Term := if u = v then r else u

/-- The image of `u` in the state `st`, read at the first occurrence of `u` in `T₀`. -/
def img (T₀ st : List Term) (u : Term) : Term :=
  ((T₀.zip st).find? (fun p => decide (p.1 = u))).elim u Prod.snd

/-- One step of the unification algorithm on the images of the terms of `T₀`. -/
def ustep (T₀ : List Term) (st : Bool × List Term) (e : Term × Term) : Bool × List Term :=
  if st.1 then
    if img T₀ st.2 e.1 = img T₀ st.2 e.2 then st
    else if (img T₀ st.2 e.1).isVarB then
      (true, st.2.map (sub1 (img T₀ st.2 e.1) (img T₀ st.2 e.2)))
    else if (img T₀ st.2 e.2).isVarB then
      (true, st.2.map (sub1 (img T₀ st.2 e.2) (img T₀ st.2 e.1)))
    else (false, st.2)
  else st

/-- Unification of `E` on the terms `T₀`: success flag and images. -/
def unifyL (T₀ : List Term) (E : List (Term × Term)) : Bool × List Term :=
  E.foldl (ustep T₀) (true, T₀)

theorem img_map (T₀ : List Term) (f : Term → Term) {u : Term} (hu : u ∈ T₀) :
    img T₀ (T₀.map f) u = f u := by
  induction T₀ with
  | nil => simp at hu
  | cons x T ih =>
    by_cases hx : x = u
    · subst hx; simp [img]
    · have hu' : u ∈ T := by
        rcases List.mem_cons.1 hu with h | h
        · exact absurd h.symm hx
        · exact h
      have := ih hu'
      simp only [img] at this ⊢
      simp [List.find?_cons, hx, this]

theorem sub1_subst (v : ℕ) (r y : Term) : sub1 (Term.var v) r y = y.subst (single v r) := by
  cases y with
  | var u => by_cases h : u = v <;> simp [sub1, single, h]
  | const c => simp [sub1]

theorem foldl_ustep_false (T₀ : List Term) (E : List (Term × Term)) (st : List Term) :
    E.foldl (ustep T₀) (false, st) = (false, st) := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [ustep, ih]

theorem foldl_ustep (T₀ : List Term) : ∀ (E : List (Term × Term)) (θ₀ : ℕ → Term),
    (∀ e ∈ E, e.1 ∈ T₀ ∧ e.2 ∈ T₀) →
    (E.foldl (ustep T₀) (true, T₀.map (Term.subst θ₀))).1 = (unifyF E θ₀).isSome ∧
    ∀ θ, unifyF E θ₀ = some θ →
      (E.foldl (ustep T₀) (true, T₀.map (Term.subst θ₀))).2 = T₀.map (Term.subst θ)
  | [], θ₀, _ => by simp [unifyF]
  | e :: E, θ₀, hE => by
    have h1 := (hE e List.mem_cons_self).1
    have h2 := (hE e List.mem_cons_self).2
    have hE' : ∀ e ∈ E, e.1 ∈ T₀ ∧ e.2 ∈ T₀ := fun e' he' => hE e' (List.mem_cons_of_mem _ he')
    have hi1 := img_map T₀ (Term.subst θ₀) h1
    have hi2 := img_map T₀ (Term.subst θ₀) h2
    have hmap : ∀ v r, (T₀.map (Term.subst θ₀)).map (sub1 (Term.var v) r) =
        T₀.map (Term.subst (bind1 θ₀ v r)) := by
      intro v r
      rw [List.map_map]
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, sub1_subst, subst_bind1]
    simp only [List.foldl_cons]
    by_cases heq : e.1.subst θ₀ = e.2.subst θ₀
    · have hst : ustep T₀ (true, T₀.map (Term.subst θ₀)) e = (true, T₀.map (Term.subst θ₀)) := by
        simp [ustep, hi1, hi2, heq]
      rw [hst, unifyF, if_pos heq]
      exact foldl_ustep T₀ E θ₀ hE'
    rw [unifyF, if_neg heq]
    rcases hs : e.1.subst θ₀ with v | c
    · have hst : ustep T₀ (true, T₀.map (Term.subst θ₀)) e =
          (true, T₀.map (Term.subst (bind1 θ₀ v (e.2.subst θ₀)))) := by
        simp only [ustep, hi1, hi2, if_true, hs]
        rw [if_neg (by rw [← hs]; exact heq), Term.isVarB_var, if_pos rfl, hmap]
      rw [hst]
      exact foldl_ustep T₀ E _ hE'
    · rcases ht : e.2.subst θ₀ with w | d
      · have hst : ustep T₀ (true, T₀.map (Term.subst θ₀)) e =
            (true, T₀.map (Term.subst (bind1 θ₀ w (Term.const c)))) := by
          simp only [ustep, hi1, hi2, if_true, hs, ht, Term.isVarB_const, Term.isVarB_var]
          simp [hmap]
        rw [hst]
        exact foldl_ustep T₀ E _ hE'
      · have hcd : c ≠ d := by
          intro h; apply heq; rw [hs, ht, h]
        have hst : ustep T₀ (true, T₀.map (Term.subst θ₀)) e =
            (false, T₀.map (Term.subst θ₀)) := by
          simp [ustep, hi1, hi2, hs, ht, hcd]
        rw [hst, foldl_ustep_false]
        simp

theorem unifyL_spec {T₀ : List Term} {E : List (Term × Term)} (hE : ∀ e ∈ E, e.1 ∈ T₀ ∧ e.2 ∈ T₀) :
    (unifyL T₀ E).1 = (unifyF E Term.var).isSome ∧
    ∀ θ, unifyF E Term.var = some θ → (unifyL T₀ E).2 = T₀.map (Term.subst θ) := by
  have h := foldl_ustep T₀ E Term.var hE
  rw [Term.subst_var_eq_id, List.map_id] at h
  exact h

/-! ### Unfoldings on lists -/

/-- All terms of a list of atoms and of a list of equations. -/
def termsOf (B : List Atom) (E : List (Term × Term)) : List Term :=
  B.flatMap Atom.args ++ E.flatMap (fun e => [e.1, e.2])

/-- Apply the images `st` of `T₀` to an atom. -/
def applyImg (T₀ st : List Term) (a : Atom) : Atom := ⟨a.pred, a.args.map (img T₀ st)⟩

/-- The arities of the unfolded atoms agree with the head. -/
def okB (n : Atom) (Sl : List (Atom × ℕ)) : Bool :=
  Sl.all (fun p => decide (p.1.pred = n.pred) && decide (p.1.args.length = n.args.length))

theorem okB_iff (n : Atom) (Sl : List (Atom × ℕ)) : okB n Sl = true ↔ uok n Sl := by
  simp [okB, uok]

/-- The value of a candidate homomorphism at a term. -/
def lookupW (W : List (Term × Term)) (t : Term) : Term :=
  ((W.find? (fun p => decide (p.1 = t))).elim t Prod.snd)

/-- Apply a candidate homomorphism, given by a list of pairs, to an atom. -/
def substW (W : List (Term × Term)) (a : Atom) : Atom :=
  ⟨a.pred, a.args.map (fun t => if t.isVarB then lookupW W t else t)⟩

theorem substW_eq (W : List (Term × Term)) (a : Atom) :
    substW W a = a.subst (fun v => lookupW W (Term.var v)) := by
  simp only [substW, Atom.subst]
  congr 1
  apply List.map_congr_left
  intro t _
  cases t <;> rfl

/-- The computed unfolding, if the unified atoms have the right arities and unify. -/
def unfoldB (Pl : List Atom) (n : Atom) (Sl : List (Atom × ℕ)) : Bool × List Atom × Atom :=
  let B := ubody Pl Sl
  let E := ueqs n Sl
  let T₀ := termsOf (uhead n :: B) E
  let r := unifyL T₀ E
  (okB n Sl && r.1, B.map (applyImg T₀ r.2), applyImg T₀ r.2 (uhead n))

/-- The test of an unfolding with a candidate homomorphism `W`. -/
def goodB (Pl : List Atom) (n : Atom) (Sl : List (Atom × ℕ)) (W : List (Term × Term)) : Bool :=
  let u := unfoldB Pl n Sl
  !u.1 || (decide (u.2.2 ∈ u.2.1) ||
    (Pl.all (fun a => decide (substW W a ∈ u.2.1)) && decide (substW W n = u.2.2)))

theorem applyImg_eq {T₀ : List Term} {θ : ℕ → Term} {a : Atom} (ha : ∀ t ∈ a.args, t ∈ T₀) :
    applyImg T₀ (T₀.map (Term.subst θ)) a = a.subst θ := by
  simp only [applyImg, Atom.subst]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact img_map T₀ _ (ha t ht)

theorem unfoldB_spec (Pl : List Atom) (n : Atom) (Sl : List (Atom × ℕ)) :
    (unfoldB Pl n Sl).1 = true ↔ uok n Sl ∧ (unifyF (ueqs n Sl) Term.var).isSome := by
  have hE : ∀ e ∈ ueqs n Sl, e.1 ∈ termsOf (uhead n :: ubody Pl Sl) (ueqs n Sl) ∧
      e.2 ∈ termsOf (uhead n :: ubody Pl Sl) (ueqs n Sl) := by
    intro e he
    simp only [termsOf, List.mem_append, List.mem_flatMap]
    exact ⟨Or.inr ⟨e, he, by simp⟩, Or.inr ⟨e, he, by simp⟩⟩
  simp only [unfoldB, Bool.and_eq_true, okB_iff, (unifyL_spec hE).1, Option.isSome_iff_ne_none,
    ne_eq]

theorem unfoldB_eq (Pl : List Atom) (n : Atom) (Sl : List (Atom × ℕ)) (θ : ℕ → Term)
    (hθ : unifyF (ueqs n Sl) Term.var = some θ) :
    (unfoldB Pl n Sl).2 = ((ubody Pl Sl).map (·.subst θ), (uhead n).subst θ) := by
  have hE : ∀ e ∈ ueqs n Sl, e.1 ∈ termsOf (uhead n :: ubody Pl Sl) (ueqs n Sl) ∧
      e.2 ∈ termsOf (uhead n :: ubody Pl Sl) (ueqs n Sl) := by
    intro e he
    simp only [termsOf, List.mem_append, List.mem_flatMap]
    exact ⟨Or.inr ⟨e, he, by simp⟩, Or.inr ⟨e, he, by simp⟩⟩
  have hst := (unifyL_spec hE).2 θ hθ
  have hmem : ∀ a ∈ uhead n :: ubody Pl Sl, ∀ t ∈ a.args,
      t ∈ termsOf (uhead n :: ubody Pl Sl) (ueqs n Sl) := by
    intro a ha t ht
    simp only [termsOf, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨a, ha, ht⟩
  simp only [unfoldB, hst]
  congr 1
  · apply List.map_congr_left
    intro a ha
    exact applyImg_eq (hmem a (List.mem_cons_of_mem _ ha))
  · exact applyImg_eq (hmem _ List.mem_cons_self)

theorem goodB_sound {Pl : List Atom} {n : Atom} {Sl : List (Atom × ℕ)} {W : List (Term × Term)}
    (h : goodB Pl n Sl W = true) : Good Pl n Sl := by
  intro hok θ hθ
  have h1 : (unfoldB Pl n Sl).1 = true := (unfoldB_spec Pl n Sl).2 ⟨hok, by simp [hθ]⟩
  have h2 := unfoldB_eq Pl n Sl θ hθ
  simp only [goodB, h1, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, List.all_eq_true, h2] at h
  rcases h with h | ⟨ha, hn⟩
  · exact Or.inl h
  · refine Or.inr ⟨fun v => lookupW W (Term.var v), fun a haP => ?_, ?_⟩
    · rw [← substW_eq]; exact ha a haP
    · rw [← substW_eq]; exact hn

/-- The vertices of a candidate homomorphism: pairs `(v, σ v)` for the listed variables. -/
def witOf (Vs : List ℕ) (σ : ℕ → Term) : List (Term × Term) := Vs.map fun v => (Term.var v, σ v)

theorem lookupW_witOf {Vs : List ℕ} {σ : ℕ → Term} {v : ℕ} (hv : v ∈ Vs) :
    lookupW (witOf Vs σ) (Term.var v) = σ v := by
  induction Vs with
  | nil => simp at hv
  | cons x Vs ih =>
    by_cases hx : x = v
    · subst hx; simp [lookupW, witOf]
    · have hv' : v ∈ Vs := by
        rcases List.mem_cons.1 hv with h | h
        · exact absurd h.symm hx
        · exact h
      have := ih hv'
      simp only [lookupW, witOf, List.map_cons, List.find?_cons] at this ⊢
      have hd : decide (Term.var x = Term.var v) = false := by simp [hx]
      rw [hd]
      exact this

theorem substW_witOf {Vs : List ℕ} {σ : ℕ → Term} {a : Atom}
    (ha : ∀ v, Term.var v ∈ a.args → v ∈ Vs) : substW (witOf Vs σ) a = a.subst σ := by
  rw [substW_eq]
  exact Atom.subst_congr fun v hv => lookupW_witOf (ha v hv)

theorem goodB_complete {Pl : List Atom} {n : Atom} {Sl : List (Atom × ℕ)} (Vs : List ℕ)
    (hVs : ∀ a ∈ n :: Pl, ∀ v, Term.var v ∈ a.args → v ∈ Vs)
    (hPn : ∀ v, Term.var v ∈ n.args → ∃ a ∈ Pl, Term.var v ∈ a.args)
    (h : Good Pl n Sl) : ∃ σ : ℕ → Term, goodB Pl n Sl (witOf Vs σ) = true ∧
      ∀ v ∈ Vs, σ v = Term.var v ∨ ∃ a ∈ (unfoldB Pl n Sl).2.1, σ v ∈ a.args := by
  by_cases h1 : (unfoldB Pl n Sl).1 = true
  · obtain ⟨hok, hsome⟩ := (unfoldB_spec Pl n Sl).1 h1
    obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 hsome
    have h2 := unfoldB_eq Pl n Sl θ hθ
    rcases h hok θ hθ with hin | ⟨σ, hσ1, hσ2⟩
    · refine ⟨Term.var, ?_, fun v _ => Or.inl rfl⟩
      simp [goodB, h1, h2, hin]
    · -- restrict `σ` to the variables of `Pl`
      classical
      let σ' : ℕ → Term := fun v => if ∃ a ∈ Pl, Term.var v ∈ a.args then σ v else Term.var v
      have hagree : ∀ a ∈ Pl, a.subst σ' = a.subst σ := by
        intro a ha
        exact Atom.subst_congr fun v hv => by simp only [σ']; rw [if_pos ⟨a, ha, hv⟩]
      have hagree' : n.subst σ' = n.subst σ := by
        exact Atom.subst_congr fun v hv => by simp only [σ']; rw [if_pos (hPn v hv)]
      refine ⟨σ', ?_, fun v _ => ?_⟩
      · simp only [goodB, h1, h2, Bool.not_true, Bool.false_or, Bool.or_eq_true,
          decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true]
        right
        refine ⟨fun a ha => ?_, ?_⟩
        · rw [substW_witOf (hVs a (List.mem_cons_of_mem _ ha)), hagree a ha]
          exact hσ1 a ha
        · rw [substW_witOf (hVs n List.mem_cons_self), hagree']
          exact hσ2
      · by_cases hv : ∃ a ∈ Pl, Term.var v ∈ a.args
        · right
          obtain ⟨a, ha, hva⟩ := hv
          refine ⟨a.subst σ, by rw [h2]; exact hσ1 a ha, ?_⟩
          simp only [σ']
          rw [if_pos ⟨a, ha, hva⟩]
          simp only [Atom.subst_args, List.mem_map]
          exact ⟨_, hva, rfl⟩
        · left
          simp only [σ']
          rw [if_neg hv]
  · refine ⟨Term.var, ?_, fun v _ => Or.inl rfl⟩
    simp [goodB, h1]

/-! ### Unifiability -/

theorem exists_ren_subst (f : ℕ → ℕ → Term) : ∃ ρ : ℕ → Term, ∀ c v, ρ (ren c v) = f c v := by
  classical
  refine ⟨fun u => if h : ∃ p : ℕ × ℕ, ren p.1 p.2 = u then
    f (Classical.choose h).1 (Classical.choose h).2 else Term.var u, fun c v => ?_⟩
  have h : ∃ p : ℕ × ℕ, ren p.1 p.2 = ren c v := ⟨(c, v), rfl⟩
  simp only [dif_pos h]
  obtain ⟨h1, h2⟩ := ren_inj (Classical.choose_spec h)
  rw [h1, h2]

/-- Decide whether `a` can unify with `n`. -/
def canUnifyB (n a : Atom) : Bool := (unfoldB [] n [(a, 1)]).1

theorem canUnifyB_iff (n a : Atom) : canUnifyB n a = true ↔ CanUnify a n := by
  rw [canUnifyB, unfoldB_spec]
  constructor
  · rintro ⟨hok, hsome⟩
    obtain ⟨θ, hθ⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨hU, -, -⟩ := unifyF_spec _ _ _ hθ
    have := unif_atoms hok hU (a, 1) List.mem_cons_self
    refine ⟨fun v => θ (ren 0 v), fun v => θ (ren 1 v), ?_⟩
    rw [renA_subst, renA_subst] at this
    exact this
  · rintro ⟨σ, τ, h⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      have h1 := congrArg Atom.pred h
      have h2 := congrArg (fun b => b.args.length) h
      simp only [Atom.subst_pred, Atom.subst_args, List.length_map] at h1 h2
      exact ⟨h1, h2⟩
    · obtain ⟨ρ, hρ⟩ := exists_ren_subst fun c v => if c = 0 then σ v else τ v
      cases hu : unifyF (ueqs n [(a, 1)]) Term.var with
      | some θ => rfl
      | none =>
        exfalso
        apply unifyF_none _ _ hu ρ (fun _ => rfl)
        intro e he
        simp only [ueqs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at he
        have heq : (renA 0 a).subst ρ = (renA 1 n).subst ρ := by
          rw [renA_subst, renA_subst]
          simp only [hρ, if_true, one_ne_zero, if_false]
          exact h
        have := congrArg Atom.args heq
        simp only [Atom.subst_args] at this
        exact map_eq_map_zip this e he

/-! ### The verifier -/

/-- The unfolded atoms selected by the index list `I` among `U`, with copy indices. -/
def selI (U : List Atom) (I : List ℕ) : List (Atom × ℕ) :=
  (I.filter (fun i => decide (i < U.length))).map (fun i => (U.getD i default, i + 1))

/-- Safe negation. -/
def safeB (Pl Nl : List Atom) : Bool :=
  Nl.all (fun b => b.args.all (fun t => !t.isVarB || Pl.any (fun a => decide (t ∈ a.args))))

/-- The atoms of `Pl` that can unify with `n`. -/
def unifL (Pl : List Atom) (n : Atom) : List Atom := Pl.filter (canUnifyB n)

/-- The variable of a term, if it is one. -/
def varOf : Term → Option ℕ
  | .var v => some v
  | .const _ => none

/-- The variables of the atoms of `Pl`. -/
def varsOf (Pl : List Atom) : List ℕ :=
  Pl.flatMap fun a => a.args.filterMap varOf

theorem mem_varsOf {Pl : List Atom} {v : ℕ} : v ∈ varsOf Pl ↔ ∃ a ∈ Pl, Term.var v ∈ a.args := by
  simp only [varsOf, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, t, ht, he⟩
    cases t with
    | var w => simp only [varOf, Option.some.injEq] at he; exact ⟨a, ha, he ▸ ht⟩
    | const c => simp [varOf] at he
  · rintro ⟨a, ha, hv⟩
    exact ⟨a, ha, _, hv, rfl⟩

/-- The verifier on lists: `x = ((Pl, Nl), W)`. -/
def checkL (k : ℕ) (x : (List Atom × List Atom) × List (List (Term × Term))) : Bool :=
  safeB x.1.1 x.1.2 && decide (x.1.2.length ≤ 1) &&
    (x.1.2.isEmpty ||
      (decide ((unifL x.1.1 (x.1.2.headD default)).length ≤ k) &&
        ((List.range k).sublists.zipIdx.all fun p =>
          goodB x.1.1 (x.1.2.headD default) (selI (unifL x.1.1 (x.1.2.headD default)) p.1)
            (x.2.getD p.2 []))))

/-! ### Correctness of the verifier -/

theorem safeB_iff {q : Query} {Pl Nl : List Atom} (hPl : ∀ a, a ∈ Pl ↔ a ∈ q.pos)
    (hNl : ∀ a, a ∈ Nl ↔ a ∈ q.neg) : safeB Pl Nl = true ↔ q.Safe := by
  simp only [safeB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.any_eq_true, decide_eq_true_eq, Query.Safe]
  constructor
  · intro h b hb v hv
    rcases h b ((hNl b).2 hb) _ hv with h | ⟨a, ha, hva⟩
    · simp at h
    · exact ⟨a, (hPl a).1 ha, hva⟩
  · intro h b hb t ht
    cases t with
    | const c => left; rfl
    | var v =>
      right
      obtain ⟨a, ha, hva⟩ := h b ((hNl b).1 hb) v ht
      exact ⟨a, (hPl a).2 ha, hva⟩

theorem filter_range_lt {k L : ℕ} (h : L ≤ k) :
    (List.range k).filter (fun i => decide (i < L)) = List.range L := by
  induction k with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    rcases Nat.lt_or_ge L (k + 1) with hL | hL
    · rw [List.range_succ, List.filter_append, ih (by omega)]
      simp [show ¬ k < L by omega]
    · have : L = k + 1 := by omega
      subst this
      rw [List.filter_eq_self.2]
      intro i hi
      simpa using List.mem_range.1 hi

theorem selI_of_sublist {U : List Atom} {I : List ℕ} (hI : I.Sublist (List.range U.length)) :
    selI U I = I.map fun i => (U.getD i default, i + 1) := by
  rw [selI, List.filter_eq_self.2]
  intro i hi
  simpa using List.mem_range.1 (hI.subset hi)

theorem selI_eq_filter {U : List Atom} {J : List ℕ} :
    selI U J = (J.filter fun i => decide (i < U.length)).map fun i => (U.getD i default, i + 1) :=
  rfl

end Problem
