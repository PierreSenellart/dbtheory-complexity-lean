import Proof.View
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# The checks performed by the verifier, and their polynomial-time certificates
-/

namespace ProofQR

open Problem Turing.MultiTapeTM

/-! ### Iterated product with a bounded number of factors -/

/-- At most `n` products with the first examples of the list. -/
def iterProd : ℕ → Ex → List Ex → Ex
  | 0, X, _ => X
  | _ + 1, X, [] => X
  | n + 1, X, e :: L => iterProd n (prod2 X e) L

theorem iterProd_succ (n : ℕ) (X : Ex) (L : List Ex) :
    iterProd (n + 1) X L =
      if L.isEmpty then X else iterProd n (prod2 X (L.headD default)) L.tail := by
  cases L <;> simp [iterProd]

theorem iterProd_eq_foldl : ∀ (n : ℕ) (X : Ex) (L : List Ex), L.length ≤ n →
    iterProd n X L = L.foldl prod2 X
  | 0, X, [], _ => rfl
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, X, [], _ => rfl
  | n + 1, X, e :: L, h => by
    simp only [iterProd, List.foldl_cons]
    exact iterProd_eq_foldl n _ L (by simpa using h)

theorem prod2_poly :
    ComputableInPolyTime (fun p : Ex × Ex => prod2 p.1 p.2) (encPair encEx encEx) encEx := by
  unfold prod2 zipP; fun_prop

theorem iterProd_poly (n : ℕ) :
    ComputableInPolyTime (fun p : Ex × List Ex => iterProd n p.1 p.2)
      (encPair encEx (encList encEx)) encEx := by
  induction n with
  | zero => simp only [iterProd]; fun_prop
  | succ n ih =>
    simp only [iterProd_succ]
    have h2 := prod2_poly
    have : ComputableInPolyTime (fun p : Ex × List Ex => (prod2 p.1 (p.2.headD default), p.2.tail))
      (encPair encEx (encList encEx)) (encPair encEx (encList encEx)) := by fun_prop
    have h3 := ih.comp this
    fun_prop

/-! ### Homomorphisms given by a list of pairs -/

/-- The map described by a list of pairs (first matching pair, default `0`). -/
def hf (w : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  ((w.find? fun p => decide (p.1 = a)).map Prod.snd).getD 0

theorem hf_poly :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => hf p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold hf; fun_prop

theorem hf_map (h : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ), a ∈ l → hf (l.map fun a => (a, h a)) a = h a
  | [], _, ha => by simp at ha
  | b :: l, a, ha => by
    by_cases hb : b = a
    · subst hb; simp [hf]
    · have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with h' | h'
        · exact absurd h'.symm hb
        · exact h'
      have := hf_map h l a ha'
      unfold hf at this ⊢
      rw [List.map_cons, List.find?_cons_of_neg (by simpa using hb)]
      exact this

/-- Some negative example receives a homomorphism described by `w`. -/
def homB (P : Ex) (neg : List Ex) (w : List (ℕ × ℕ)) : Bool :=
  neg.any fun e => decide (P.2.map (hf w) = e.2) &&
    P.1.all fun f => decide ((f.1, f.2.map (hf w)) ∈ e.1)

theorem homB_poly :
    ComputableInPolyTime (fun p : (Ex × List Ex) × List (ℕ × ℕ) => homB p.1.1 p.1.2 p.2)
      (encPair (encPair encEx (encList encEx)) (encList (encPair encNat encNat))) encBool := by
  have := hf_poly
  unfold homB; fun_prop

theorem homB_sound {P : Ex} {neg : List Ex} {w : List (ℕ × ℕ)} (h : homB P neg w = true) :
    ∃ s ∈ neg, Hm P.1 P.2 (· ∈ s.1) s.2 := by
  simp only [homB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs, hf w, h1, h2⟩

/-- The values occurring in a structure. -/
def vals (P : Ex) : List ℕ := P.2 ++ P.1.flatMap Prod.snd

theorem homB_complete {P : Ex} {neg : List Ex} {s : Ex} (hs : s ∈ neg) {h : ℕ → ℕ}
    (hh : P.2.map h = s.2) (hb : ∀ f ∈ P.1, (f.1, f.2.map h) ∈ s.1) :
    homB P neg ((vals P).map fun a => (a, h a)) = true := by
  simp only [homB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨s, hs, ?_, ?_⟩
  · rw [← hh]
    exact List.map_congr_left fun a ha => hf_map h _ a (by simp [vals, ha])
  · intro f hf'
    rw [List.map_congr_left fun a ha => hf_map h _ a
      (by simp only [vals, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨f, hf', ha⟩)]
    exact hb f hf'

/-! ### Safety -/

def safeB (P : Ex) : Bool := P.2.all fun a => P.1.any fun f => decide (a ∈ f.2)

theorem safeB_poly : ComputableInPolyTime safeB encEx encBool := by unfold safeB; fun_prop

theorem safeB_iff (P : Ex) : safeB P = true ↔ Safe P := by
  simp [safeB, Safe]

/-! ### Well-formedness -/

/-- The schema, as a list of (symbol, arity) pairs. -/
def schL (v : View) : List (ℕ × ℕ) :=
  v.1.2.map (fun α => (α.1, α.2.length)) ++
    (v.2.1 ++ v.2.2).flatMap (fun e => e.1.map (fun f => (f.1, f.2.length)))

def wfB (v : View) : Bool :=
  ((schL v).all fun p => (schL v).all fun p' => !(decide (p.1 = p'.1)) || decide (p.2 = p'.2)) &&
    (v.1.1.all fun y => v.1.2.any fun α => decide (y ∈ α.2)) &&
    ((v.2.1 ++ v.2.2).all fun e => decide (e.2.length = v.1.1.length))

theorem wfB_poly : ComputableInPolyTime wfB encView encBool := by
  unfold wfB schL; fun_prop

theorem mem_schL_view (x : Instance) (p : ℕ × ℕ) : p ∈ schL (view x) ↔ p ∈ x.schema := by
  simp only [schL, view, List.mem_append, List.mem_map, List.mem_flatMap,
    Instance.schema, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro (⟨α, hα, rfl⟩ | ⟨t, (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩), f, hf, rfl⟩)
    · exact Or.inl ⟨α, hα, rfl⟩
    · exact Or.inr ⟨d, Or.inl ((mem_sortedElems _ _ _).mp hd), f,
        (mem_sortedElems _ _ _).mp hf, rfl⟩
    · exact Or.inr ⟨d, Or.inr ((mem_sortedElems _ _ _).mp hd), f,
        (mem_sortedElems _ _ _).mp hf, rfl⟩
  · rintro (⟨α, hα, rfl⟩ | ⟨d, (hd | hd), f, hf, rfl⟩)
    · exact Or.inl ⟨α, hα, rfl⟩
    · exact Or.inr ⟨exView d, Or.inl ⟨d, (mem_sortedElems _ _ _).mpr hd, rfl⟩, f,
        (mem_sortedElems _ _ _).mpr hf, rfl⟩
    · exact Or.inr ⟨exView d, Or.inr ⟨d, (mem_sortedElems _ _ _).mpr hd, rfl⟩, f,
        (mem_sortedElems _ _ _).mpr hf, rfl⟩

theorem wfB_iff (x : Instance) : wfB (view x) = true ↔ x.WellFormed := by
  have hsch := mem_schL_view x
  simp only [wfB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true]
  unfold Instance.WellFormed Schema.Functional CQ.IsCQ
  constructor
  · rintro ⟨⟨hfun, hsafe⟩, hlen⟩
    refine ⟨fun p hp p' hp' h => ?_, ⟨rfl, fun α hα => Or.inl ⟨α, hα, rfl⟩, hsafe⟩, ?_⟩
    · rcases hfun p ((hsch p).mpr hp) p' ((hsch p').mpr hp') with h' | h'
      · exact absurd h h'
      · exact h'
    · intro d hd
      have := hlen (exView d) (by
        simp only [view, List.mem_append, mem_view_list]
        rcases Finset.mem_union.mp hd with hd | hd
        · exact Or.inl ⟨d, hd, rfl⟩
        · exact Or.inr ⟨d, hd, rfl⟩)
      exact this
  · rintro ⟨hfun, ⟨-, -, hsafe⟩, hlen⟩
    refine ⟨⟨fun p hp p' hp' => ?_, hsafe⟩, ?_⟩
    · by_cases h : p.1 = p'.1
      · exact Or.inr (hfun p ((hsch p).mp hp) p' ((hsch p').mp hp') h)
      · exact Or.inl h
    · intro t ht
      simp only [view, List.mem_append, mem_view_list] at ht
      rcases ht with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact hlen d (Finset.mem_union_left _ hd)
      · exact hlen d (Finset.mem_union_right _ hd)

/-! ### The verifier -/

/-- The product computed by the verifier. -/
def Pv (b : ℕ) (v : View) : Ex := iterProd b (v.1.2, v.1.1) v.2.1

/-- The check of the verifier for the complement of `IsYes b`. -/
def check (b : ℕ) (p : View × List (ℕ × ℕ)) : Bool :=
  !(decide (p.1.2.1.length + p.1.2.2.length ≤ b)) || !(wfB p.1) || !(safeB (Pv b p.1)) ||
    homB (Pv b p.1) p.1.2.2 p.2

theorem Pv_poly (b : ℕ) : ComputableInPolyTime (Pv b) encView encEx := by
  have := iterProd_poly b
  unfold Pv; fun_prop

theorem check_poly (b : ℕ) :
    ComputableInPolyTime (check b) (encPair encView (encList (encPair encNat encNat))) encBool := by
  have h1 := Pv_poly b
  have h2 := homB_poly
  have h3 := safeB_poly
  have h4 := wfB_poly
  unfold check
  have h5 : ComputableInPolyTime (fun p : View × List (ℕ × ℕ) =>
      decide (p.1.2.1.length + p.1.2.2.length ≤ b))
      (encPair encView (encList (encPair encNat encNat))) encBool := by fun_prop
  have h6 : ComputableInPolyTime (fun p : View × List (ℕ × ℕ) => !wfB p.1)
      (encPair encView (encList (encPair encNat encNat))) encBool := by fun_prop
  have h7 : ComputableInPolyTime (fun p : View × List (ℕ × ℕ) => !safeB (Pv b p.1))
      (encPair encView (encList (encPair encNat encNat))) encBool := by fun_prop
  have h8 : ComputableInPolyTime (fun p : View × List (ℕ × ℕ) => homB (Pv b p.1) p.1.2.2 p.2)
      (encPair encView (encList (encPair encNat encNat))) encBool := by
    have : ComputableInPolyTime (fun p : View × List (ℕ × ℕ) => ((Pv b p.1, p.1.2.2), p.2))
        (encPair encView (encList (encPair encNat encNat)))
        (encPair (encPair encEx (encList encEx)) (encList (encPair encNat encNat))) := by
      fun_prop
    exact h2.comp this
  fun_prop

theorem valsPv_poly (b : ℕ) :
    ComputableInPolyTime (fun v => vals (Pv b v)) encView (encList encNat) := by
  have h1 := Pv_poly b
  unfold vals; fun_prop

end ProofQR
