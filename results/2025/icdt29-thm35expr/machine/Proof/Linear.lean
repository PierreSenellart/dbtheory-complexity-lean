import Proof.Checks
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Deciding linearity in polynomial time
-/

open Turing.MultiTapeTM Problem

namespace Proof

/-- The edges `R ⇝ R'` of the dependency graph. -/
def edgesC (P : Program) : List (ℕ × ℕ) :=
  P.rules.flatMap fun ρ =>
    (ρ.body.filter fun φ => (relC φ).isSome).map fun φ => (ρ.headRel, ((relC φ).getD (0, [])).1)

theorem mem_edgesC {P : Program} {a b : ℕ} : (a, b) ∈ edgesC P ↔ Problem.DependsOn P a b := by
  simp only [edgesC, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, Problem.DependsOn]
  constructor
  · rintro ⟨ρ, hρ, φ, ⟨hφ, hs⟩, rfl, rfl⟩
    cases φ with
    | eq x α => simp at hs
    | rel R ys => exact ⟨ρ, hρ, rfl, ys, by simpa using hφ⟩
  · rintro ⟨ρ, hρ, rfl, ys, hys⟩
    exact ⟨ρ, hρ, .rel b ys, ⟨hys, by simp⟩, rfl, by simp⟩

/-- One saturation step of the set of symbols reachable from `a` in at least one step. -/
def stepR (E : List (ℕ × ℕ)) (a : ℕ) (S : List ℕ) : List ℕ :=
  (E.map Prod.snd).filter fun b => E.any fun e => e.2 == b && (e.1 == a || S.contains e.1)

/-- The symbols reachable from `a` in at least one step. -/
def reachC (E : List (ℕ × ℕ)) (a : ℕ) : List ℕ := (stepR E a)^[E.length + 1] []

theorem mem_stepR {E : List (ℕ × ℕ)} {a b : ℕ} {S : List ℕ} :
    b ∈ stepR E a S ↔ ∃ c, (c, b) ∈ E ∧ (c = a ∨ c ∈ S) := by
  simp only [stepR, List.mem_filter, List.mem_map, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨-, ⟨c, b'⟩, he, rfl, h⟩
    exact ⟨c, he, h⟩
  · rintro ⟨c, he, h⟩
    exact ⟨⟨(c, b), he, rfl⟩, (c, b), he, rfl, h⟩

theorem transGen_of_mem_iterate {E : List (ℕ × ℕ)} {a : ℕ} :
    ∀ k b, b ∈ (stepR E a)^[k] [] → Relation.TransGen (fun x y => (x, y) ∈ E) a b := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro b hb
    rw [Function.iterate_succ_apply', mem_stepR] at hb
    obtain ⟨c, he, rfl | hc⟩ := hb
    · exact .single he
    · exact .tail (ih c hc) he

theorem mem_iterate_of_relatesInSteps {E : List (ℕ × ℕ)} {a c : ℕ} (hac : (a, c) ∈ E) :
    ∀ {b n}, Relation.RelatesInSteps (fun x y => (x, y) ∈ E) c b n →
      ∀ k, n + 1 ≤ k → b ∈ (stepR E a)^[k] [] := by
  intro b n h
  induction h with
  | refl =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', mem_stepR]
    exact ⟨a, hac, .inl rfl⟩
  | tail t' t'' n _ h₂ ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', mem_stepR]
    exact ⟨t', h₂, .inr (ih k (by omega))⟩

theorem mem_reachC {E : List (ℕ × ℕ)} {a b : ℕ} :
    b ∈ reachC E a ↔ Relation.TransGen (fun x y => (x, y) ∈ E) a b := by
  constructor
  · exact transGen_of_mem_iterate _ b
  · intro h
    obtain ⟨c, hac, hcb⟩ := Relation.TransGen.head'_iff.1 h
    have hfin : {x | Relation.ReflTransGen (fun x y => (x, y) ∈ E) c x}.encard ≤ E.length + 1 := by
      have hsub : {x | Relation.ReflTransGen (fun x y => (x, y) ∈ E) c x} ⊆
          (insert c ((E.map Prod.snd).toFinset) : Finset ℕ) := by
        intro x hx
        induction hx with
        | refl => simp
        | tail _ hyz _ =>
          simp only [Finset.coe_insert, List.coe_toFinset, Set.mem_insert_iff,
            Set.mem_ofPred_eq, List.mem_map]
          exact .inr ⟨_, hyz, rfl⟩
      refine (Set.encard_le_encard hsub).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
      have h1 := Finset.card_insert_le c ((E.map Prod.snd).toFinset)
      have h2 := List.toFinset_card_le (E.map Prod.snd)
      simp only [List.length_map] at h2
      exact_mod_cast h1.trans (by omega)
    obtain ⟨n, hn, hlt⟩ := hcb.relatesWithinSteps_of_encard_le hfin
    exact mem_iterate_of_relatesInSteps hac hlt _ (by omega)

/-- Mutual recursion of `H` and `R`, computed. -/
def mutC (E : List (ℕ × ℕ)) (H R : ℕ) : Bool := (reachC E R).contains H && (reachC E H).contains R

/-- Whether an atom has a relation symbol mutually recursive with `H`. -/
def isMutC (E : List (ℕ × ℕ)) (H : ℕ) (φ : Atom) : Bool :=
  ((relC φ).map fun p => mutC E H p.1).getD false

/-- **The linearity test.** -/
def linC (P : Program) : Bool :=
  P.rules.all fun ρ => (ρ.body.filter fun φ => isMutC (edgesC P) ρ.headRel φ).tail.isEmpty

theorem transGen_edges_iff {P : Program} {a b : ℕ} :
    Relation.TransGen (fun x y => (x, y) ∈ edgesC P) a b ↔ Relation.TransGen (Problem.DependsOn P) a b := by
  have : (fun x y => (x, y) ∈ edgesC P) = Problem.DependsOn P := by
    funext x y; exact propext mem_edgesC
  rw [this]

theorem isMutC_iff {P : Program} {H : ℕ} {φ : Atom} :
    isMutC (edgesC P) H φ = true ↔ φ.IsMutRecWith P H := by
  cases φ with
  | eq x α => simp [isMutC, Atom.IsMutRecWith]
  | rel R ys =>
    simp only [isMutC, relC_rel, Option.map_some, Option.getD_some, mutC, Bool.and_eq_true,
      List.contains_iff_mem, mem_reachC, transGen_edges_iff, Atom.IsMutRecWith,
      MutuallyRecursive]
    exact And.comm

theorem pairwise_unique_iff_countP_le_one {α : Type} (l : List α) (p : α → Bool) :
    (∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), p l[i] → p l[j] → i = j) ↔
      l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons]
    constructor
    · intro h
      have hl : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), p l[i] → p l[j] → i = j :=
        fun i j hi hj h1 h2 => by
          have := h (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (by simpa using h1) (by simpa using h2)
          omega
      have := ih.1 hl
      by_cases ha : p a
      · have h0 : l.countP p = 0 := by
          rw [List.countP_eq_zero]
          intro x hx hpx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have := h 0 (i + 1) (by simp) (by simp; omega) (by simpa using ha) (by simpa using hpx)
          omega
        simp [ha, h0]
      · simp [ha]; omega
    · intro h i j hi hj h1 h2
      by_cases ha : p a
      · have h0 : l.countP p = 0 := by rw [if_pos ha] at h; omega
        rw [List.countP_eq_zero] at h0
        rcases i with _ | i <;> rcases j with _ | j
        · rfl
        · simp only [List.getElem_cons_succ] at h2
          exact absurd h2 (h0 _ (List.getElem_mem _))
        · simp only [List.getElem_cons_succ] at h1
          exact absurd h1 (h0 _ (List.getElem_mem _))
        · simp only [List.getElem_cons_succ] at h1
          exact absurd h1 (h0 _ (List.getElem_mem _))
      · have hl := ih.2 (by rw [if_neg ha] at h; omega)
        rcases i with _ | i <;> rcases j with _ | j
        · rfl
        · simp only [List.getElem_cons_zero] at h1; exact absurd h1 ha
        · simp only [List.getElem_cons_zero] at h2; exact absurd h2 ha
        · simp only [List.getElem_cons_succ] at h1 h2
          exact congrArg (· + 1) (hl i j (by simp at hi; omega) (by simp at hj; omega) h1 h2)

theorem tail_isEmpty_iff {α : Type} (l : List α) : l.tail.isEmpty = true ↔ l.length ≤ 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp

theorem linC_iff (P : Program) : linC P = true ↔ IsLinear P := by
  simp only [linC, List.all_eq_true, IsLinear, Rule.IsLinear]
  refine forall₂_congr fun ρ _ => ?_
  rw [tail_isEmpty_iff, ← List.countP_eq_length_filter, ← pairwise_unique_iff_countP_le_one]
  simp only [isMutC_iff]

/-! ### Polynomial time -/

/-- The test of `stepR`. -/
def predR (E : List (ℕ × ℕ)) (a : ℕ) (S : List ℕ) (b : ℕ) : Bool :=
  E.any fun e => e.2 == b && (e.1 == a || S.contains e.1)

set_option maxHeartbeats 2000000 in
theorem predR_pt : ComputableInPolyTime
    (fun p : ((List (ℕ × ℕ) × ℕ) × List ℕ) × ℕ => predR p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair (encList (encPair encNat encNat)) encNat) (encList encNat)) encNat)
    encBool := by
  unfold predR
  polytime

theorem stepR_pt : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × List ℕ => stepR p.1.1 p.1.2 p.2)
    (encPair (encPair (encList (encPair encNat encNat)) encNat) (encList encNat))
    (encList encNat) := by
  have h := predR_pt
  have : (fun p : (List (ℕ × ℕ) × ℕ) × List ℕ => stepR p.1.1 p.1.2 p.2) =
      fun p => (p.1.1.map Prod.snd).filter fun b => predR p.1.1 p.1.2 p.2 b := rfl
  rw [this]
  polytime

theorem length_stepR_le (E : List (ℕ × ℕ)) (a : ℕ) (S : List ℕ) :
    (encList encNat (stepR E a S)).length ≤ (encList encNat S).length +
      (encList (encPair encNat encNat) E).length := by
  have h1 : (encList encNat (stepR E a S)).length ≤ (encList encNat (E.map Prod.snd)).length :=
    length_encList_sublist _ List.filter_sublist
  have h2 : (encList encNat (E.map Prod.snd)).length ≤
      (encList (encPair encNat encNat) E).length :=
    length_encList_map_le _ _ fun x _ => by simp
  omega

theorem reachC_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => reachC p.1 p.2)
    (encPair (encList (encPair encNat encNat)) encNat) (encList encNat) := by
  unfold reachC
  have hc : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1.length + 1)
      (encPair (encList (encPair encNat encNat)) encNat) encUnary := by polytime
  have hi : ComputableInPolyTime (fun _ : List (ℕ × ℕ) × ℕ => ([] : List ℕ))
      (encPair (encList (encPair encNat encNat)) encNat) (encList encNat) := by polytime
  refine ComputableInPolyTime.iterateWith_of_bounded_growth (par := id)
    (step := fun p S => stepR p.1 p.2 S) ComputableInPolyTime.id' hc hi stepR_pt
    (growth := fun p => (encList (encPair encNat encNat) p.1).length)
    (PolyBounded.of_forall_le 1 1 fun p => by simp; omega)
    fun p S => length_stepR_le _ _ _

theorem mutC_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ × ℕ => mutC p.1 p.2.1 p.2.2)
    (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encBool := by
  have h := reachC_pt
  unfold mutC
  polytime

theorem isMutC_pt : ComputableInPolyTime
    (fun p : (List (ℕ × ℕ) × ℕ) × Atom => isMutC p.1.1 p.1.2 p.2)
    (encPair (encPair (encList (encPair encNat encNat)) encNat) Spec.encAtom) encBool := by
  have h := mutC_pt
  unfold isMutC
  polytime

theorem edgesC_pt : ComputableInPolyTime edgesC Spec.enc (encList (encPair encNat encNat)) := by
  unfold edgesC
  polytime

/-- The test of one rule. -/
def ruleLin (E : List (ℕ × ℕ)) (ρ : Rule) : Bool :=
  (ρ.body.filter fun φ => isMutC E ρ.headRel φ).tail.isEmpty

/-- `isMutC`, uncurried. -/
def isMutC' (EH : List (ℕ × ℕ) × ℕ) (φ : Atom) : Bool := isMutC EH.1 EH.2 φ

theorem ruleLin_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × Rule => ruleLin p.1 p.2)
    (encPair (encList (encPair encNat encNat)) Spec.encRule) encBool := by
  have h1 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × Atom => isMutC' p.1 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) encNat) Spec.encAtom) encBool :=
    isMutC_pt
  have : (fun p : List (ℕ × ℕ) × Rule => ruleLin p.1 p.2) = fun p =>
      (p.2.body.filter fun φ => isMutC' (p.1, p.2.headRel) φ).tail.isEmpty := rfl
  rw [this]
  polytime

theorem linC_pt : ComputableInPolyTime linC Spec.enc encBool := by
  have h1 := ruleLin_pt
  have h2 := edgesC_pt
  have : linC = fun P => P.rules.all fun ρ => ruleLin (edgesC P) ρ := rfl
  rw [this]
  polytime

end Proof
