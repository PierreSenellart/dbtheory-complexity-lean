import Spec
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Undecidability

/-!
# Translation of first-order formulas into RA expressions

For a raw first-order formula `ψ` (library's `Cslib.Logic.FO.RawFormula`), a list `A` of
relation symbols with arities, and a number `V` of variables, `trans A V ψ` is an RA expression
(without external predicates) of arity `V`. Over a database whose relation `0` is a unary
"domain" relation, its value is the set of `V`-tuples over the domain that satisfy `ψ`
(standard translation of FO into RA, [2, Ch. 5]); this is `mem_trans`.
-/

namespace Proof

open Problem Cslib.Logic.FO RawFormula

/-- `Dom^n`, where `Dom` is the database predicate `0`. -/
def domPow (n : ℕ) : Expr := (fun e => Expr.prod (.db 0) e)^[n] (.const [])

theorem domPow_zero : domPow 0 = .const [] := rfl

theorem domPow_succ (n : ℕ) : domPow (n + 1) = .prod (.db 0) (domPow n) := by
  simp only [domPow, Function.iterate_succ', Function.comp_apply]

/-- Intersection with `Dom^V`. -/
def inter (V : ℕ) (e : Expr) : Expr := .diff (domPow V) (.diff (domPow V) e)

/-- Iterated selections. -/
def selAll (ps : List (ℕ × ℕ)) (e : Expr) : Expr := ps.foldr (fun p e => .select p.1 p.2 e) e

/-- Selections identifying argument `i` of an atom with position `V + i + 1`. -/
def relPairs (V : ℕ) (args : List ℕ) : List (ℕ × ℕ) :=
  (List.range args.length).map fun i => (args.getD i 0 + 1, V + i + 1)

/-- The positions `1, …, V`. -/
def firstPos (V : ℕ) : List ℕ := (List.range V).map (· + 1)

/-- The positions `1, …, V`, with position `x + 1` replaced by `V + 1`. -/
def setPos (V x : ℕ) : List ℕ := (List.range V).map fun j => if j = x then V + 1 else j + 1

/-- The database predicate coding the relation symbol `r` used with arity `k`. -/
def relIdx (A : List (ℕ × ℕ)) (r k : ℕ) : ℕ := A.idxOf (r, k) + 1

/-- The translation of a formula. -/
def trans (A : List (ℕ × ℕ)) (V : ℕ) : RawFormula → Expr
  | falsum => .diff (domPow V) (domPow V)
  | equal x y => .select (x + 1) (y + 1) (domPow V)
  | rel r args => .proj (firstPos V)
      (selAll (relPairs V args) (.prod (domPow V) (.db (relIdx A r args.length))))
  | imp φ ψ => .diff (domPow V) (.diff (trans A V φ) (trans A V ψ))
  | all x φ => .diff (domPow V) (.proj (setPos V x) (.prod (.diff (domPow V) (trans A V φ)) (.db 0)))

/-! ## Semantics -/

section Semantics

variable {M : Type} (ι : M → ℕ) (lam D : ℕ → Set Tuple)

theorem mem_domPow (hD0 : ∀ t, t ∈ D 0 ↔ ∃ m, t = [ι m]) :
    ∀ (n : ℕ) (t : Tuple), t ∈ eval lam D (domPow n) ↔ ∃ a : List M, a.length = n ∧ t = a.map ι
  | 0, t => by
    simp [domPow_zero, eval]
  | n + 1, t => by
    rw [domPow_succ]
    simp only [eval, Set.mem_ofPred_eq, hD0, mem_domPow hD0 n]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨m :: a, by simp [ha], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      cases a with
      | nil => simp at ha
      | cons m a => exact ⟨_, ⟨m, rfl⟩, _, ⟨a, by simpa using ha, rfl⟩, rfl⟩

theorem mem_selAll (e : Expr) :
    ∀ (ps : List (ℕ × ℕ)) (t : Tuple), t ∈ eval lam D (selAll ps e) ↔
      t ∈ eval lam D e ∧ ∀ p ∈ ps, t[p.1 - 1]? = t[p.2 - 1]?
  | [], t => by simp [selAll]
  | p :: ps, t => by
    have := mem_selAll e ps t
    simp only [selAll, List.foldr_cons] at this ⊢
    simp only [eval, Set.mem_ofPred_eq, this, List.mem_cons, forall_eq_or_imp]
    tauto

/-- The interpretation of relation symbols induced by a database. -/
def interp (A : List (ℕ × ℕ)) : ℕ → List M → Prop :=
  fun r l => l.map ι ∈ D (relIdx A r l.length)

theorem map_firstPos (b w : Tuple) :
    (firstPos b.length).map (fun k => (b ++ w).getD (k - 1) 0) = b := by
  apply List.ext_getElem
  · simp [firstPos]
  · intro i h1 h2
    simp [firstPos, List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
      List.getElem?_eq_getElem h2]

theorem map_setPos {a : List M} {x : ℕ} (hx : x < a.length) (m : M) :
    (setPos a.length x).map (fun k => (a.map ι ++ [ι m]).getD (k - 1) 0) = (a.set x m).map ι := by
  apply List.ext_getElem
  · simp [setPos]
  · intro i h1 h2
    simp only [setPos, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
      List.getElem_set]
    have hi' : i < a.length := by simpa using h2
    by_cases hi : i = x
    · subst hi
      simp [List.getD_eq_getElem?_getD]
    · simp only [hi, ite_false, Ne.symm hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi'),
        List.getElem?_map, Nat.add_sub_cancel, List.getElem?_eq_getElem hi']
      simp

theorem update_getD {a : List M} {x : ℕ} (hx : x < a.length) (d m : M) :
    Function.update (fun i => a.getD i d) x m = fun i => (a.set x m).getD i d := by
  funext i
  by_cases hi : i = x
  · subst hi; simp [List.getD_eq_getElem?_getD, hx]
  · simp [Function.update, hi, List.getD_eq_getElem?_getD, Ne.symm hi]

theorem lt_of_varBound_rel {r : ℕ} {args : List ℕ} {V : ℕ} (h : (rel r args).varBound ≤ V) :
    ∀ x ∈ args, x < V := by
  simp only [varBound] at h
  induction args with
  | nil => simp
  | cons y l ih =>
    simp only [List.map_cons, List.foldr_cons] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact ih (le_trans (le_max_right _ _) h) x hx

theorem mem_trans_rel (hD0 : ∀ t, t ∈ D 0 ↔ ∃ m, t = [ι m]) (hι : Function.Injective ι)
    {V R : ℕ} {args : List ℕ} (hargs : ∀ x ∈ args, x < V) (hR : ∀ t ∈ D R, t.length = args.length)
    (a : List M) (ha : a.length = V) (d : M) :
    a.map ι ∈ eval lam D (.proj (firstPos V) (selAll (relPairs V args) (.prod (domPow V) (.db R))))
      ↔ (args.map (fun i => a.getD i d)).map ι ∈ D R := by
  simp only [eval, Set.mem_ofPred_eq, mem_selAll, mem_domPow ι lam D hD0]
  have key : ∀ w : Tuple, (∀ p ∈ relPairs V args, (a.map ι ++ w)[p.1 - 1]? = (a.map ι ++ w)[p.2 - 1]?)
      ↔ ∀ i (hi : i < args.length), w[i]? = some (ι (a.getD args[i] d)) := by
    intro w
    simp only [relPairs, List.mem_map, List.mem_range, forall_exists_index, and_imp]
    constructor
    · intro h i hi
      have := h _ i hi rfl
      have hlt : args[i] < (a.map ι).length := by simpa [ha] using hargs _ (List.getElem_mem hi)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        Nat.add_sub_cancel, List.getElem?_append_left hlt] at this
      rw [show V + i = (a.map ι).length + i by simp [ha],
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
      rw [← this, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hlt)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
    · rintro h p i hi rfl
      have hlt : args[i] < (a.map ι).length := by simpa [ha] using hargs _ (List.getElem_mem hi)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        Nat.add_sub_cancel, List.getElem?_append_left hlt]
      rw [show V + i = (a.map ι).length + i by simp [ha],
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h i hi,
        List.getElem?_map, List.getElem?_eq_getElem (by simpa using hlt)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hlt)]
  constructor
  · rintro ⟨_, ⟨⟨_, ⟨b, hb, rfl⟩, w, hw, rfl⟩, hsel⟩, heq⟩
    have hV : V = (b.map ι).length := by simp [hb]
    rw [hV, map_firstPos, List.map_inj_right hι] at heq
    subst heq
    have hw' := (key w).1 hsel
    convert hw using 1
    apply List.ext_getElem?
    intro i
    by_cases hi : i < args.length
    · rw [hw' i hi]; simp [List.getElem?_eq_getElem hi]
    · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by rw [hR w hw]; omega)]
  · intro h
    refine ⟨_, ⟨⟨_, ⟨a, ha, rfl⟩, _, h, rfl⟩, (key _).2 fun i hi => by simp [hi]⟩, ?_⟩
    have hV : V = (a.map ι).length := by simp [ha]
    rw [hV, map_firstPos]

theorem mem_trans (A : List (ℕ × ℕ)) (hD0 : ∀ t, t ∈ D 0 ↔ ∃ m, t = [ι m])
    (hι : Function.Injective ι)
    (hDA : ∀ j (h : j < A.length), ∀ t ∈ D (j + 1), t.length = A[j].2) (V : ℕ) :
    ∀ (ψ : RawFormula), ψ.varBound ≤ V → (∀ p ∈ ψ.atoms, p ∈ A) →
      ∀ (a : List M), a.length = V → ∀ d : M,
        (a.map ι ∈ eval lam D (trans A V ψ) ↔ ψ.Realize (interp ι D A) (fun i => a.getD i d))
  | falsum, _, _, a, ha, d => by simp [trans, eval]
  | equal x y, hV, _, a, ha, d => by
    simp only [varBound] at hV
    have hx : x < a.length := by omega
    have hy : y < a.length := by omega
    simp only [trans, eval, Set.mem_ofPred_eq, mem_domPow ι lam D hD0, realize_equal,
      Nat.add_sub_cancel, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.map_some,
      Option.getD_some, Option.some_inj, hι.eq_iff]
    exact and_iff_right ⟨a, ha, rfl⟩
  | rel r args, hV, hA, a, ha, d => by
    have hmem : (r, args.length) ∈ A := hA _ (by simp [atoms])
    have hj := List.idxOf_lt_length_iff.2 hmem
    have hR : ∀ t ∈ D (relIdx A r args.length), t.length = args.length := by
      intro t ht
      rw [hDA _ hj t ht, List.getElem_idxOf hj]
    rw [trans, mem_trans_rel ι lam D hD0 hι (lt_of_varBound_rel hV) hR a ha d, realize_rel,
      interp]
    simp
  | imp φ ψ, hV, hA, a, ha, d => by
    simp only [varBound] at hV
    simp only [atoms, List.mem_append] at hA
    have h1 := mem_trans A hD0 hι hDA V φ (le_trans (le_max_left _ _) hV)
      (fun p hp => hA p (Or.inl hp)) a ha d
    have h2 := mem_trans A hD0 hι hDA V ψ (le_trans (le_max_right _ _) hV)
      (fun p hp => hA p (Or.inr hp)) a ha d
    simp only [trans, eval, Set.mem_sdiff, mem_domPow ι lam D hD0, h1, h2, realize_imp]
    have : ∃ b : List M, b.length = V ∧ a.map ι = b.map ι := ⟨a, ha, rfl⟩
    tauto
  | all x φ, hV, hA, a, ha, d => by
    simp only [varBound] at hV
    simp only [atoms] at hA
    have hx : x < a.length := by omega
    have IH : ∀ m : M, (a.set x m).map ι ∈ eval lam D (trans A V φ) ↔
        φ.Realize (interp ι D A) (Function.update (fun i => a.getD i d) x m) := by
      intro m
      rw [update_getD hx]
      exact mem_trans A hD0 hι hDA V φ (le_trans (le_max_right _ _) hV) hA _ (by simp [ha]) d
    simp only [realize_all, ← IH]
    simp only [trans, eval, Set.mem_sdiff, Set.mem_ofPred_eq, mem_domPow ι lam D hD0, hD0]
    constructor
    · rintro ⟨-, h⟩ m
      by_contra hm
      refine h ⟨_, ⟨_, ⟨⟨a.set x m, by simp [ha], rfl⟩, hm⟩, _,
        ⟨a[x], rfl⟩, rfl⟩, ?_⟩
      · rw [← ha, show (a.set x m).map ι ++ [ι a[x]] = ((a.set x m).map ι) ++ [ι a[x]] from rfl]
        have := map_setPos ι (a := a.set x m) (x := x) (by simpa using hx) a[x]
        rw [List.length_set] at this
        rw [this, List.set_set, List.set_getElem_self]
    · intro h
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rintro ⟨_, ⟨_, ⟨⟨b, hb, rfl⟩, hbn⟩, _, ⟨m, rfl⟩, rfl⟩, heq⟩
      rw [← hb, map_setPos ι (by omega) m, List.map_inj_right hι] at heq
      apply hbn
      have hbx : x < b.length := by omega
      have : b = a.set x b[x] := by rw [heq, List.set_set, List.set_getElem_self]
      rw [this]
      exact h _

end Semantics

end Proof
