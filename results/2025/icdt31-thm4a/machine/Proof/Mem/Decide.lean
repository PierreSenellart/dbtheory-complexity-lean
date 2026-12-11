import Proof.Mem.Sound
import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Foundations.Data.BitString.Counter

/-! # The decider -/

namespace Proof.Mem
open Problem Cslib

variable (q : Query)

/-! ### Searching all words of a length -/

def anyStep {β : Type} (P : β × List Bool → Bool) (s : β × List Bool × Bool) :
    β × List Bool × Bool :=
  (s.1, BitString.increment s.2.1, s.2.2 || P (s.1, s.2.1))

/-- Whether some word of length `N` satisfies `P x`. -/
def anyWord {β : Type} (P : β × List Bool → Bool) (x : β) (N : ℕ) : Bool :=
  ((anyStep P)^[2 ^ N] (x, List.replicate N false, false)).2.2

theorem anyStep_iterate {β : Type} (P : β × List Bool → Bool) (x : β) (N j : ℕ) :
    (anyStep P)^[j] (x, List.replicate N false, false) =
      (x, BitString.increment^[j] (List.replicate N false),
        decide (∃ j' < j, P (x, BitString.increment^[j'] (List.replicate N false)) = true)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [anyStep, Function.iterate_succ_apply', Prod.mk.injEq, true_and]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨j', hj', h⟩ | h)
      · exact ⟨j', by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j', hj', h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | rfl
      · exact Or.inl ⟨j', h', h⟩
      · exact Or.inr h

theorem anyWord_iff {β : Type} (P : β × List Bool → Bool) (x : β) (N : ℕ) :
    anyWord P x N = true ↔ ∃ w : List Bool, w.length = N ∧ P (x, w) = true := by
  unfold anyWord
  rw [anyStep_iterate]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, -, h⟩
    exact ⟨_, by simp, h⟩
  · rintro ⟨w, rfl, h⟩
    refine ⟨BitString.lsbValue w, BitString.lsbValue_lt w, ?_⟩
    rwa [BitString.iterate_increment_lsbValue]

/-! ### The lasso check -/

/-- The four nodes of a candidate lasso, read from one word. -/
def part (w : ℕ) (x : List Bool) (k : ℕ) : List Bool := (x.drop (k * w) ++ List.replicate w false).take w

def lassoTest (p : Instance × List Bool) : Bool :=
  let I := p.1
  let w := width q I
  let a := part w p.2 0
  let b := part w p.2 1
  let c := part w p.2 2
  let e := part w p.2 3
  (code q I a == 0 && code q I b == L q I + 1 && edge q I a c && edge q I b e) &&
    (Reachability.savitch (edge q I) w w c a && Reachability.savitch (edge q I) w w a b &&
      Reachability.savitch (edge q I) w w e b)

def lassoCheck (I : Instance) : Bool := anyWord (lassoTest q) I (4 * width q I)

theorem length_part (w : ℕ) (x : List Bool) (k : ℕ) : (part w x k).length = w := by
  unfold part
  simp only [List.length_take, List.length_append, List.length_drop, List.length_replicate]
  omega

theorem part_eq {w : ℕ} {x : List Bool} {k : ℕ} (h : k * w + w ≤ x.length) :
    part w x k = (x.drop (k * w)).take w := by
  unfold part
  rw [List.take_append_of_le_length (by simp; omega)]

theorem rtg_iff_within (I : Instance) {u v : List Bool} (hu : u.length = width q I) :
    Relation.ReflTransGen (Step q I) u v ↔
      Relation.RelatesWithinSteps (Step q I) u v (2 ^ width q I) := by
  apply Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le
  have hsub : {x | Relation.ReflTransGen (Step q I) u x} ⊆
      ((BitString.enumList (width q I)).toFinset : Set (List Bool)) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.mem_coe, List.mem_toFinset, BitString.mem_enumList]
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨y, -, hyx⟩
    · exact hu
    · exact hyx.2.1
  calc _ ≤ ((BitString.enumList (width q I)).toFinset : Set (List Bool)).encard :=
        Set.encard_le_encard hsub
    _ = ((BitString.enumList (width q I)).toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((BitString.enumList (width q I)).length : ℕ∞) := by
        exact_mod_cast List.toFinset_card_le _
    _ ≤ _ := by simp

theorem savitch_iff_rtg (I : Instance) {u v : List Bool} (hu : u.length = width q I)
    (hv : v.length = width q I) :
    Reachability.savitch (edge q I) (width q I) (width q I) u v = true ↔
      Relation.ReflTransGen (Step q I) u v := by
  rw [Reachability.savitch_iff hu hv, rtg_iff_within q I hu]
  rfl

theorem lassoCheck_iff (I : Instance) : lassoCheck q I = true ↔ Lasso q I := by
  unfold lassoCheck
  rw [anyWord_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    have hp : ∀ k < 4, (part (width q I) x k).length = width q I := fun k _ => length_part _ _ _
    simp only [lassoTest, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, h6⟩, h7⟩ := h
    rw [savitch_iff_rtg q I (hp 2 (by omega)) (hp 0 (by omega))] at h5
    rw [savitch_iff_rtg q I (hp 0 (by omega)) (hp 1 (by omega))] at h6
    rw [savitch_iff_rtg q I (hp 3 (by omega)) (hp 1 (by omega))] at h7
    exact ⟨_, _, _, _, h1, h2, ⟨hp 0 (by omega), hp 2 (by omega), h3⟩, h5, h6,
      ⟨hp 1 (by omega), hp 3 (by omega), h4⟩, h7⟩
  · rintro ⟨a, b, c, e, ha, hb, hac, hca, hab, hbe, heb⟩
    refine ⟨a ++ b ++ c ++ e, by simp [hac.1, hac.2.1, hbe.1, hbe.2.1]; ring, ?_⟩
    have hw := hac.1
    have hlen : (a ++ b ++ c ++ e).length = 4 * width q I := by
      simp [hac.1, hac.2.1, hbe.1, hbe.2.1]; ring
    have e0 : part (width q I) (a ++ b ++ c ++ e) 0 = a := by
      rw [part_eq (by omega)]
      simp [List.take_append, hw]
    have e1 : part (width q I) (a ++ b ++ c ++ e) 1 = b := by
      rw [part_eq (by omega)]
      simp [List.drop_append, List.take_append, hw, hbe.1]
    have e2 : part (width q I) (a ++ b ++ c ++ e) 2 = c := by
      rw [part_eq (by omega)]
      simp [List.drop_append, List.take_append, hw, hbe.1, hac.2.1, two_mul]
    have e3 : part (width q I) (a ++ b ++ c ++ e) 3 = e := by
      rw [part_eq (by omega)]
      rw [List.drop_left' (by simp [hw, hbe.1, hac.2.1]; ring)]
      exact List.take_of_length_le (by rw [hbe.2.1])
    simp only [lassoTest, e0, e1, e2, e3, Bool.and_eq_true, beq_iff_eq]
    rw [savitch_iff_rtg q I hac.2.1 hw, savitch_iff_rtg q I hw hbe.1,
      savitch_iff_rtg q I hbe.2.1 hbe.1]
    exact ⟨⟨⟨⟨ha, hb⟩, hac.2.2⟩, hbe.2.2⟩, ⟨hca, hab⟩, heb⟩

/-! ### The simple conditions -/

def isEDBb (R : ℕ) : Bool := (q.atoms.any fun a => decide (a.rel = R)) && !(q.idb.any fun S => decide (S = R))

def hasArityb (R n : ℕ) : Bool := q.atoms.any fun a => decide (a.rel = R) && decide (a.args.length = n)

theorem isEDBb_iff (R : ℕ) : isEDBb q R = true ↔ q.IsEDB R := by
  simp only [isEDBb, Query.IsEDB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 R h rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun S hS hSR => h2 (hSR ▸ hS)⟩

theorem hasArityb_iff (R n : ℕ) : hasArityb q R n = true ↔ q.HasArity R n := by
  simp [hasArityb, Query.HasArity]

def simpleOK (I : Instance) : Bool :=
  decide (2 ≤ I.slices.length) &&
  (I.slices.all fun s => s.all fun a => isEDBb q a.rel && hasArityb q a.rel a.args.length) &&
  decide (I.start ≤ I.time) && decide (I.time ≤ I.start + (I.slices.length : ℤ) - 1) &&
  hasArityb q q.goal I.tuple.length && (I.tuple.all fun d => (dom I).contains d)

/-- The decider. -/
def decider (I : Instance) : Bool := simpleOK q I && !(lassoCheck q I)

theorem decider_iff (hq : q.WellFormed) (I : Instance) : decider q I = true ↔ IsYes ⟨q, hq⟩ I := by
  unfold decider simpleOK IsYes
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, isEDBb_iff, hasArityb_iff,
    Bool.not_eq_true', List.contains_iff_mem, mem_dom, Instance.last]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨by omega, h2, ⟨h3, h4⟩, h5, h6, ?_⟩
    by_contra hc
    have := (lassoCheck_iff q I).2 ((lasso_iff hq h3 h4).2 hc)
    rw [this] at h7; cases h7
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7⟩
    refine ⟨⟨⟨⟨⟨⟨by omega, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩
    rw [Bool.eq_false_iff, Ne, lassoCheck_iff, lasso_iff hq h3 h4]
    exact not_not.2 h7

end Proof.Mem
