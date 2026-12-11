import Proof.Basic
import Proof.Interp

/-!
# Shifting the aggregated column by one

For the aggregation functions of Corollary 7.2, `α(B + 1) = α(B) + 1` on nonempty bags
(`Agg.eval_map_add_one`, a special case of Lemma F.2). Shifting by `1` every position of a fact
that holds the aggregated head variable `x_i` (Observation F.3, `Param.shiftFact`) shifts the bag
by one (`Param.bag_image_shiftFact`). Hence the Shapley value on the shifted instance minus the
Shapley value on the original instance is the Shapley value of the Boolean query
(`Param.shapley_shift_sub`), the reduction of Theorem 7.1 for `γ ≡ 1`.
-/

namespace Problem

open Finset

/-! ### Aggregates commute with `+ 1` -/

theorem sort_map_add_one (B : Multiset ℚ) :
    (B.map (· + 1)).sort (· ≤ ·) = (B.sort (· ≤ ·)).map (· + 1) := by
  rw [Multiset.map_sort (r := (· ≤ ·)) (r' := (· ≤ ·)) (f := (· + 1)) B]
  intro a _ b _
  simp

theorem getD_map_add_one {l : List ℚ} {i : ℕ} (hi : i < l.length) :
    (l.map (· + 1)).getD i 0 = l.getD i 0 + 1 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

theorem Agg.eval_map_add_one (α : Agg) (hα : α.WellFormed) (B : Multiset ℚ) :
    α.eval (B.map (· + 1)) = α.eval B + (if B = 0 then 0 else 1) := by
  by_cases hB : B = 0
  · subst hB
    cases α <;> simp [Agg.eval]
  simp only [hB, ite_false]
  have hsort := sort_map_add_one B
  have hne : B.sort (· ≤ ·) ≠ [] := by
    intro h
    apply hB
    rw [← Multiset.sort_eq B (· ≤ ·), h]
    rfl
  cases α with
  | min =>
    simp only [Agg.eval, hsort]
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]
    simp
  | max =>
    simp only [Agg.eval, hsort]
    rw [List.getLast?_map]
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
      (by rwa [ne_eq, List.getLast?_eq_none_iff] : (B.sort (· ≤ ·)).getLast? ≠ none)
    rw [ha]
    simp
  | avg =>
    have hc : B.card ≠ 0 := by simpa using hB
    simp only [Agg.eval, Multiset.card_map, hc, ite_false]
    rw [Multiset.sum_map_add]
    simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
      mul_one]
    have : (B.card : ℚ) ≠ 0 := by exact_mod_cast hc
    field_simp
  | qnt q =>
    obtain ⟨hq0, hq1⟩ := hα
    have hc : B.card ≠ 0 := by simpa using hB
    have hlen : (B.sort (· ≤ ·)).length = B.card := Multiset.length_sort _
    simp only [Agg.eval, Multiset.card_map, hc, ite_false, hsort]
    set n : ℚ := (B.card : ℚ)
    have hn : (0 : ℚ) < n := by
      simp only [n]
      exact_mod_cast Nat.pos_of_ne_zero hc
    have h1 : ⌈q * n⌉₊ - 1 < (B.sort (· ≤ ·)).length := by
      rw [hlen]
      have : ⌈q * n⌉₊ ≤ B.card := by
        rw [Nat.ceil_le]
        simp only [n]
        nlinarith
      omega
    have h2 : ⌊q * n + 1⌋₊ - 1 < (B.sort (· ≤ ·)).length := by
      rw [hlen]
      have : ⌊q * n + 1⌋₊ < B.card + 1 := by
        rw [Nat.floor_lt (by positivity)]
        push_cast
        simp only [n] at hn ⊢
        nlinarith
      omega
    rw [getD_map_add_one h1, getD_map_add_one h2]
    ring

/-! ### Shifting the aggregated positions of facts -/

/-- Add one at the positions `j` of `vs` such that `ts[j] = var x`. -/
def shiftArgs (x : ℕ) (ts : List Term) (vs : List Const) : List Const :=
  vs.mapIdx fun j v => if ts[j]? = some (Term.var x) then v + 1 else v

theorem shiftArgs_injective (x : ℕ) (ts : List Term) : Function.Injective (shiftArgs x ts) := by
  intro vs ws h
  have hlen : vs.length = ws.length := by
    have := congrArg List.length h
    simpa [shiftArgs] using this
  refine List.ext_getElem hlen fun j h1 h2 => ?_
  have := congrArg (fun l => l[j]?) h
  simp only [shiftArgs, List.getElem?_mapIdx, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] at this
  split_ifs at this <;> linarith

/-- The assignment `h` with `1` added at `x`. -/
def bump (x : ℕ) (h : ℕ → Const) (v : ℕ) : Const := if v = x then h v + 1 else h v

theorem shiftArgs_map_eval (x : ℕ) (ts : List Term) (h : ℕ → Const) :
    shiftArgs x ts (ts.map (Term.eval h)) = ts.map (Term.eval (bump x h)) := by
  refine List.ext_getElem (by simp [shiftArgs]) fun j h1 h2 => ?_
  have hj : j < ts.length := by simpa [shiftArgs] using h1
  simp only [shiftArgs, List.getElem_mapIdx, List.getElem_map, List.getElem?_eq_getElem hj,
    Option.some.injEq]
  cases hts : ts[j] with
  | var v =>
    simp only [Term.var.injEq, Term.eval, bump]
  | const c => simp [Term.eval]

namespace Param

variable (P : Param)

/-- The aggregated head variable `x_i`. -/
def xi : ℕ := P.query.head.getD P.idx 0

/-- The terms of the atom of `Q` with relation `r` (empty if there is none). -/
def termsOf (r : ℕ) : List Term :=
  ((P.query.body.find? (fun a => a.rel == r)).map Atom.args).getD []

/-- The shift `π` of Observation F.3 (with `γ = id + 1`): in a fact whose relation is that of an
atom of `Q`, add one at the positions of `x_i` in that atom. -/
def shiftFact (F : Fact) : Fact := ⟨F.rel, shiftArgs P.xi (P.termsOf F.rel) F.args⟩

theorem shiftFact_injective : Function.Injective P.shiftFact := by
  intro F G h
  obtain ⟨r, vs⟩ := F
  obtain ⟨r', ws⟩ := G
  simp only [shiftFact, Fact.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp [shiftArgs_injective _ _ h]

theorem atom_eq_of_rel_eq {a b : Atom} (ha : a ∈ P.query.body) (hb : b ∈ P.query.body)
    (h : a.rel = b.rel) : a = b :=
  List.inj_on_of_nodup_map P.noSelfJoins ha hb h

theorem termsOf_rel {a : Atom} (ha : a ∈ P.query.body) : P.termsOf a.rel = a.args := by
  unfold termsOf
  have hfind : P.query.body.find? (fun b => b.rel == a.rel) = some a := by
    obtain ⟨b, hb⟩ : ∃ b, P.query.body.find? (fun b => b.rel == a.rel) = some b := by
      refine Option.ne_none_iff_exists'.1 ?_
      rw [ne_eq, List.find?_eq_none]
      intro hall
      exact absurd (hall a ha) (by simp)
    have hbmem := List.mem_of_find?_eq_some hb
    have hbrel := List.find?_some hb
    simp only [beq_iff_eq] at hbrel
    rw [hb, P.atom_eq_of_rel_eq hbmem ha hbrel]
  rw [hfind]
  rfl

theorem shiftFact_ground {a : Atom} (ha : a ∈ P.query.body) (h : ℕ → Const) :
    P.shiftFact (a.ground h) = a.ground (bump P.xi h) := by
  simp only [shiftFact, Atom.ground, P.termsOf_rel ha, shiftArgs_map_eval]

/-- The shift on head tuples. -/
def shiftHead : List Const → List Const := shiftArgs P.xi (P.query.head.map Term.var)

theorem shiftHead_map (h : ℕ → Const) :
    P.shiftHead (P.query.head.map h) = P.query.head.map (bump P.xi h) := by
  have := shiftArgs_map_eval P.xi (P.query.head.map Term.var) h
  simp only [List.map_map] at this
  exact this

theorem bump_bump_neg (h : ℕ → Const) :
    bump P.xi (fun v => if v = P.xi then h v - 1 else h v) = h := by
  funext v
  simp only [bump]
  split_ifs <;> ring

theorem answers_image_shiftFact (D : Finset Fact) :
    P.query.answers (D.image P.shiftFact) = (P.query.answers D).image P.shiftHead := by
  ext t
  rw [mem_answers_iff P.query_safe, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    set h₀ : ℕ → Const := fun v => if v = P.xi then h v - 1 else h v
    have hb : bump P.xi h₀ = h := P.bump_bump_neg h
    refine ⟨P.query.head.map h₀, (mem_answers_iff P.query_safe D _).2 ⟨h₀, fun a ha => ?_, rfl⟩,
      by rw [shiftHead_map, hb]⟩
    obtain ⟨F, hF, hFe⟩ := Finset.mem_image.1 (hh a ha)
    rw [← hb, ← P.shiftFact_ground ha] at hFe
    rwa [← P.shiftFact_injective hFe]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h, hh, rfl⟩ := (mem_answers_iff P.query_safe D s).1 hs
    refine ⟨bump P.xi h, fun a ha => ?_, (P.shiftHead_map h)⟩
    rw [← P.shiftFact_ground ha]
    exact Finset.mem_image_of_mem _ (hh a ha)

theorem length_of_mem_answers {D : Finset Fact} {t : List Const} (ht : t ∈ P.query.answers D) :
    t.length = P.query.head.length := by
  obtain ⟨h, -, rfl⟩ := (mem_answers_iff P.query_safe D t).1 ht
  simp

theorem getD_shiftHead {t : List Const} (ht : t.length = P.query.head.length) :
    (P.shiftHead t).getD P.idx 0 = t.getD P.idx 0 + 1 := by
  have hi : P.idx < t.length := ht ▸ P.idx_lt
  rw [List.getD_eq_getElem _ _ (by simpa [shiftHead, shiftArgs] using hi),
    List.getD_eq_getElem _ _ hi]
  simp only [shiftHead, shiftArgs, List.getElem_mapIdx, List.getElem?_map,
    List.getElem?_eq_getElem P.idx_lt, Option.map_some, xi,
    List.getD_eq_getElem _ _ P.idx_lt, ite_true]

theorem shiftHead_injective : Function.Injective P.shiftHead := shiftArgs_injective _ _

theorem bag_image_shiftFact (D : Finset Fact) :
    P.bag (D.image P.shiftFact) = (P.bag D).map (· + 1) := by
  simp only [bag, answers_image_shiftFact]
  rw [Finset.image_val_of_injOn (fun a _ b _ h => P.shiftHead_injective h), Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun t ht => ?_
  simp only [Function.comp_apply]
  exact P.getD_shiftHead (P.length_of_mem_answers ht)

/-- The Boolean query, as a number. -/
def qb (D : Finset Fact) : ℚ := if P.bag D = 0 then 0 else 1

theorem eval_image_shiftFact (D : Finset Fact) :
    P.eval (D.image P.shiftFact) = P.eval D + P.qb D := by
  simp only [eval, bag_image_shiftFact, qb]
  exact Agg.eval_map_add_one _ P.agg_wf _

/-- The Shapley value of the Boolean query `Q_bool`. -/
def boolShapley (Dn Dx : Finset Fact) (f : Fact) : ℚ :=
  ∑ C ∈ (Dn.erase f).powerset, wt Dn.card C.card * (P.qb (insert f C ∪ Dx) - P.qb (C ∪ Dx))

theorem shapley_eq (Dn Dx : Finset Fact) (f : Fact) :
    P.shapley Dn Dx f = ∑ C ∈ (Dn.erase f).powerset,
      wt Dn.card C.card * (P.eval (insert f C ∪ Dx) - P.eval (C ∪ Dx)) := by
  simp only [shapley, wt]
  refine Finset.sum_congr rfl fun C _ => ?_
  ring

/-- **The reduction of Theorem 7.1 for `γ ≡ 1`**: the Shapley value on the shifted database
minus the Shapley value on the database is the Shapley value of the Boolean query. -/
theorem shapley_shift_sub (Dn Dx : Finset Fact) (f : Fact) :
    P.shapley (Dn.image P.shiftFact) (Dx.image P.shiftFact) (P.shiftFact f) -
      P.shapley Dn Dx f = P.boolShapley Dn Dx f := by
  have hinj := P.shiftFact_injective
  have herase : (Dn.image P.shiftFact).erase (P.shiftFact f) = (Dn.erase f).image P.shiftFact :=
    (Finset.image_erase hinj _ _).symm
  have hcard : (Dn.image P.shiftFact).card = Dn.card := Finset.card_image_of_injective _ hinj
  rw [shapley_eq, shapley_eq, herase, hcard, boolShapley, Finset.powerset_image,
    Finset.sum_image (fun C _ D _ h => Finset.image_injective hinj h), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.card_image_of_injective _ hinj]
  have e1 : insert (P.shiftFact f) (C.image P.shiftFact) ∪ Dx.image P.shiftFact =
      (insert f C ∪ Dx).image P.shiftFact := by
    rw [Finset.image_union, Finset.image_insert]
  have e2 : C.image P.shiftFact ∪ Dx.image P.shiftFact = (C ∪ Dx).image P.shiftFact := by
    rw [Finset.image_union]
  rw [e1, e2, eval_image_shiftFact, eval_image_shiftFact]
  ring

end Param

end Problem
