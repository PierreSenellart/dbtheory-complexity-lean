import Proof.Run

/-! # Addresses as binary numbers

The digits are read in scan order, least significant first. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Proof

open FirstOrder Language Structure DescriptiveComplexity

variable {B : Type}

/-- The value of the bits `b` on the digits `l`, least significant first. -/
def valL (b : B → Bool) : List B → ℕ
  | [] => 0
  | d :: l => (b d).toNat + 2 * valL b l

theorem valL_lt (b : B → Bool) : ∀ l : List B, valL b l < 2 ^ l.length
  | [] => by simp [valL]
  | d :: l => by
    have := valL_lt b l
    simp only [valL, List.length_cons, pow_succ]
    cases b d <;> simp <;> omega

theorem valL_inj {b b' : B → Bool} : ∀ l : List B, valL b l = valL b' l → ∀ d ∈ l, b d = b' d
  | [], _, d, hd => by simp at hd
  | d :: l, h, d', hd' => by
    simp only [valL] at h
    have h1 : b d = b' d := by
      cases hb : b d <;> cases hb' : b' d <;> simp [hb, hb'] at h ⊢ <;> omega
    have h2 : valL b l = valL b' l := by
      rw [h1] at h; omega
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact h1
    · exact valL_inj l h2 d' hd'

theorem valL_congr {b b' : B → Bool} : ∀ l : List B, (∀ d ∈ l, b d = b' d) → valL b l = valL b' l
  | [], _ => rfl
  | d :: l, h => by
    simp only [valL, h d List.mem_cons_self, valL_congr l (fun d' hd => h d' (List.mem_cons_of_mem _ hd))]

theorem valL_surj [DecidableEq B] : ∀ l : List B, l.Nodup → ∀ m < 2 ^ l.length,
    ∃ b : B → Bool, valL b l = m
  | [], _, m, hm => ⟨fun _ => false, by simp at hm; simp [valL, hm]⟩
  | d :: l, hnd, m, hm => by
    have hd : d ∉ l := (List.nodup_cons.mp hnd).1
    obtain ⟨b, hb⟩ := valL_surj l (List.nodup_cons.mp hnd).2 (m / 2) (by
      simp only [List.length_cons, pow_succ] at hm; omega)
    refine ⟨Function.update b d (decide (m % 2 = 1)), ?_⟩
    simp only [valL, Function.update_self]
    rw [valL_congr (b' := b) l (fun d' hd' => Function.update_of_ne
      (fun (h : d' = d) => hd (h ▸ hd')) _ _), hb]
    by_cases h : m % 2 = 1 <;> simp [h] <;> omega

theorem valL_zero_iff (b : B → Bool) : ∀ l : List B, valL b l = 0 ↔ ∀ d ∈ l, b d = false
  | [] => by simp [valL]
  | d :: l => by
    simp only [valL, List.mem_cons, forall_eq_or_imp]
    rw [← valL_zero_iff b l]
    cases b d <;> simp

theorem valL_max_iff (b : B → Bool) : ∀ l : List B, valL b l = 2 ^ l.length - 1 ↔ ∀ d ∈ l, b d = true
  | [] => by simp [valL]
  | d :: l => by
    have := valL_lt b l
    have hp : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    simp only [valL, List.mem_cons, forall_eq_or_imp, List.length_cons, pow_succ]
    rw [← valL_max_iff b l]
    cases b d <;> simp <;> omega

/-- Incrementing with carry in `cin`. -/
def IncL (b1 b2 : B → Bool) : List B → Bool → Prop
  | [], _ => True
  | d :: l, cin => b2 d = (b1 d ^^ cin) ∧ IncL b1 b2 l (cin && b1 d)

theorem incL_iff (b1 b2 : B → Bool) : ∀ (l : List B) (cin : Bool),
    IncL b1 b2 l cin ↔
      valL b2 l + 2 ^ l.length * (cin && l.all b1).toNat = valL b1 l + cin.toNat
  | [], cin => by cases cin <;> simp [IncL, valL]
  | d :: l, cin => by
    have h1 := valL_lt b1 l
    have h2 := valL_lt b2 l
    simp only [IncL, valL, List.length_cons, pow_succ, List.all_cons]
    rw [incL_iff b1 b2 l]
    have e : (cin && (b1 d && l.all b1)) = ((cin && b1 d) && l.all b1) := by
      cases cin <;> cases b1 d <;> rfl
    rw [e]
    generalize valL b1 l = v1 at h1 ⊢
    generalize valL b2 l = v2 at h2 ⊢
    generalize 2 ^ l.length = P at h1 h2 ⊢
    cases hb1 : b1 d <;> cases hb2 : b2 d <;> cases cin <;> cases l.all b1 <;> simp <;> omega

theorem incL_iff_forall (b1 b2 : B → Bool) : ∀ (l : List B) (cin : Bool),
    IncL b1 b2 l cin ↔ ∀ p r q, l = p ++ r :: q → b2 r = (b1 r ^^ (cin && p.all b1))
  | [], cin => by simp [IncL]
  | d :: l, cin => by
    simp only [IncL]
    rw [incL_iff_forall b1 b2 l]
    constructor
    · rintro ⟨h1, h2⟩ p r q hl
      rcases p with _ | ⟨d', p⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simpa using h1
      · simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        rw [h2 p r q rfl]
        simp [Bool.and_assoc]
    · intro h
      refine ⟨by simpa using h [] d l rfl, fun p r q hl => ?_⟩
      rw [h (d :: p) r q (by simp [hl])]
      simp [Bool.and_assoc]

section Scan

variable [FirstOrder.Language.wtile.Structure B]

/-- A list of the elements satisfying `P`, strictly decreasing in the instance's order. -/
structure IsScanP (P : B → Prop) (l : List B) : Prop where
  nodup : l.Nodup
  mem : ∀ x, x ∈ l ↔ P x
  sorted : l.Pairwise (fun a b => WTLe b a)

variable {P : B → Prop} {l : List B} (hl : IsScanP P l) (hlin : IsLinOrd (WTLe (A := B)))
include hl hlin

theorem IsScanP.prefix_iff {p q : List B} {r : B} (h : l = p ++ r :: q) (z : B) :
    z ∈ p ↔ P z ∧ WTLe r z ∧ z ≠ r := by
  have hp := hl.sorted
  have hn := hl.nodup
  rw [h] at hp hn
  rw [List.pairwise_append] at hp
  rw [List.nodup_append] at hn
  constructor
  · intro hz
    refine ⟨(hl.mem z).mp (by rw [h]; simp [hz]), hp.2.2 z hz r List.mem_cons_self,
      fun h' => hn.2.2 z hz r List.mem_cons_self h'⟩
  · rintro ⟨hP, h1, h2⟩
    have hz := (hl.mem z).mpr hP
    rw [h] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl h2
      · have := (List.pairwise_cons.mp hp.2.1).1 z hz
        exact absurd (hlin.2.2.1 _ _ this h1) h2

theorem IsScanP.suffix_iff {p q : List B} {r : B} (h : l = p ++ r :: q) (z : B) :
    z ∈ q ↔ P z ∧ WTLe z r ∧ z ≠ r := by
  have hp := hl.sorted
  have hn := hl.nodup
  rw [h] at hp hn
  rw [List.pairwise_append] at hp
  rw [List.nodup_append] at hn
  constructor
  · intro hz
    refine ⟨(hl.mem z).mp (by rw [h]; simp [hz]), (List.pairwise_cons.mp hp.2.1).1 z hz,
      fun h' => (List.nodup_cons.mp hn.2.1).1 (h' ▸ hz)⟩
  · rintro ⟨hP, h1, h2⟩
    have hz := (hl.mem z).mpr hP
    rw [h] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact absurd (hlin.2.2.1 _ _ h1 (hp.2.2 z hz r List.mem_cons_self)) h2
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl h2
      · exact hz

/-- The lexicographic comparison of values. -/
theorem valL_lt_iff (bs bt : B → Bool) : valL bs l < valL bt l ↔
    ∃ x ∈ l, bs x = false ∧ bt x = true ∧ ∀ y ∈ l, WTLe y x → y ≠ x → bs y = bt y := by
  induction l generalizing P with
  | nil => simp [valL]
  | cons d l ih =>
    have hl' : IsScanP (fun x => x ∈ l) l :=
      ⟨(List.nodup_cons.mp hl.nodup).2, fun x => Iff.rfl, (List.pairwise_cons.mp hl.sorted).2⟩
    have hd : ∀ y ∈ l, WTLe y d ∧ y ≠ d := fun y hy =>
      ⟨(List.pairwise_cons.mp hl.sorted).1 y hy,
        fun h => (List.nodup_cons.mp hl.nodup).1 (h ▸ hy)⟩
    have h1 := valL_lt bs l
    have h2 := valL_lt bt l
    simp only [valL]
    rw [show (∃ x ∈ d :: l, bs x = false ∧ bt x = true ∧ ∀ y ∈ d :: l, WTLe y x → y ≠ x →
        bs y = bt y) ↔ ((bs d = false ∧ bt d = true ∧ ∀ y ∈ d :: l, WTLe y d → y ≠ d → bs y = bt y) ∨
        ∃ x ∈ l, bs x = false ∧ bt x = true ∧ ∀ y ∈ d :: l, WTLe y x → y ≠ x → bs y = bt y) by
      simp only [List.mem_cons, exists_eq_or_imp] ]
    constructor
    · intro h
      rcases Nat.lt_or_ge (valL bs l) (valL bt l) with h' | h'
      · obtain ⟨x, hx, h3, h4, h5⟩ := (ih hl').mp h'
        refine Or.inr ⟨x, hx, h3, h4, fun y hy hyx hne => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd (hlin.2.2.1 _ _ hyx (hd x hx).1) (hd x hx).2.symm
        · exact h5 y hy hyx hne
      · have key : valL bs l = valL bt l ∧ bs d = false ∧ bt d = true := by
          cases hb1 : bs d <;> cases hb2 : bt d <;> simp [hb1, hb2] at h ⊢ <;> omega
        obtain ⟨he, hbs1, hbs2⟩ := key
        refine Or.inl ⟨hbs1, hbs2, fun y hy hyd hne => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd rfl hne
        · exact valL_inj l he y hy
    · rintro (⟨h3, h4, h5⟩ | ⟨x, hx, h3, h4, h5⟩)
      · have he : valL bs l = valL bt l :=
          valL_congr l fun y hy => h5 y (List.mem_cons_of_mem _ hy) (hd y hy).1 (hd y hy).2
        rw [h3, h4, he]; simp
      · have : valL bs l < valL bt l := (ih hl').mpr
          ⟨x, hx, h3, h4, fun y hy => h5 y (List.mem_cons_of_mem _ hy)⟩
        cases bs d <;> cases bt d <;> simp <;> omega

end Scan

end Proof
