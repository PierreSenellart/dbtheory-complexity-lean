import Proof.Sem
import Proof.Rank
import DescriptiveComplexity.PSpace

/-!
# The states of the walk as relations

A state of the walk (`Walk.St`) is stored in a block of relation variables:
for every relation symbol `s` of the query, the window slots, the atoms after
and before the window, their saved copies and the accumulator, each of the
arity of `s`; a unary relation for the position in the database; nullary
relations for the phase and for the moved flag.
-/

namespace Mem

open Problem Spec FirstOrder Language DescriptiveComplexity

/-- The parameters, as a subtype (reducibly). -/
abbrev PQ : Type := {q : Query // q.WellFormed}

/-- The relation variables of the block. -/
inductive Slot (S : Type) (w : ℕ)
  | win (s : S) (j : Fin (w + 1))
  | fut (s : S)
  | past (s : S)
  | swin (s : S) (j : Fin (w + 1))
  | sfut (s : S)
  | spast (s : S)
  | acc (s : S)
  | cur
  | ph (k : Fin 5)
  | mv

namespace Slot

variable {S : Type} {w : ℕ}

/-- An injection into a sum type, to show finiteness. -/
def toSum : Slot S w →
    (S × Fin (w + 1)) ⊕ S ⊕ S ⊕ (S × Fin (w + 1)) ⊕ S ⊕ S ⊕ S ⊕ Unit ⊕ Fin 5 ⊕ Unit
  | win s j => .inl (s, j)
  | fut s => .inr (.inl s)
  | past s => .inr (.inr (.inl s))
  | swin s j => .inr (.inr (.inr (.inl (s, j))))
  | sfut s => .inr (.inr (.inr (.inr (.inl s))))
  | spast s => .inr (.inr (.inr (.inr (.inr (.inl s)))))
  | acc s => .inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))
  | cur => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
  | ph k => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))))
  | mv => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))

theorem toSum_injective : Function.Injective (toSum (S := S) (w := w)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [toSum]

instance [Finite S] : Finite (Slot S w) := Finite.of_injective _ toSum_injective

end Slot

variable (q : PQ)

/-- The width of the window (minus one). -/
abbrev Wd : ℕ := 2 * K q.1

/-- The arity of a relation variable. -/
@[reducible] def ar : Slot (Sym q.1) (Wd q) → ℕ
  | .win s _ => s.1.2
  | .fut s => s.1.2
  | .past s => s.1.2
  | .swin s _ => s.1.2
  | .sfut s => s.1.2
  | .spast s => s.1.2
  | .acc s => s.1.2
  | .cur => 1
  | .ph _ => 0
  | .mv => 0

/-- The block. -/
def blk : SOBlock := ⟨Slot (Sym q.1) (Wd q), ar q⟩

variable {q} {A : Type} [(L q).Structure A]

/-- An assignment of the block. -/
abbrev Asg (q : PQ) (A : Type) : Type := (blk q).Assignment A

/-- The rank of a phase as an element of `Fin 5`. -/
def phIdx : Walk.Phase → Fin 5
  | .L0 => 0
  | .L1 => 1
  | .D => 2
  | .R0 => 3
  | .R1 => 4

theorem phIdx_inj {a b : Walk.Phase} (h : phIdx a = phIdx b) : a = b := by
  cases a <;> cases b <;> simp_all [phIdx]

/-- The frame stored in an assignment. -/
def frameOf (ρ : Asg q A) : Walk.Frame (At q.1 A) (Wd q) :=
  ⟨fun j a => ρ (.win a.1 j) a.2, fun a => ρ (.fut a.1) a.2, fun a => ρ (.past a.1) a.2⟩

/-- The saved frame stored in an assignment. -/
def savedOf (ρ : Asg q A) : Walk.Frame (At q.1 A) (Wd q) :=
  ⟨fun j a => ρ (.swin a.1 j) a.2, fun a => ρ (.sfut a.1) a.2, fun a => ρ (.spast a.1) a.2⟩

/-- The accumulator stored in an assignment. -/
def accOf (ρ : Asg q A) : At q.1 A → Prop := fun a => ρ (.acc a.1) a.2

/-- An element is marked as the position in the database. -/
def IsCur (ρ : Asg q A) (c : A) : Prop := ρ .cur ![c]

open Classical in
/-- The position stored in an assignment. -/
noncomputable def curOf (ρ : Asg q A) : Option ℕ :=
  if h : ∃ c, IsCur ρ c then some (rank q h.choose) else none

/-- A phase flag holds. -/
def PhF (ρ : Asg q A) (k : Fin 5) : Prop := ρ (.ph k) ![]

open Classical in
/-- The phase stored in an assignment. -/
noncomputable def phOf (ρ : Asg q A) : Walk.Phase :=
  if PhF ρ 0 then .L0 else if PhF ρ 1 then .L1 else if PhF ρ 2 then .D
  else if PhF ρ 3 then .R0 else .R1

/-- The state stored in an assignment. -/
noncomputable def absSt (ρ : Asg q A) : Walk.St (At q.1 A) (Wd q) :=
  ⟨frameOf ρ, savedOf ρ, accOf ρ, curOf ρ, phOf ρ, ρ .mv ![]⟩

/-- The assignments that store a state: exactly one phase flag, and at most one
position, a time point. -/
def Shaped (ρ : Asg q A) : Prop :=
  (∃ k, PhF ρ k ∧ ∀ k', PhF ρ k' → k' = k) ∧
    (∀ c c', IsCur ρ c → IsCur ρ c' → c = c') ∧ (∀ c, IsCur ρ c → IsTime q c)

/-- The assignment storing a state. -/
def conc (s : Walk.St (At q.1 A) (Wd q)) : Asg q A
  | .win s' j => fun x => s.fr.win j ⟨s', x⟩
  | .fut s' => fun x => s.fr.fut ⟨s', x⟩
  | .past s' => fun x => s.fr.past ⟨s', x⟩
  | .swin s' j => fun x => s.sv.win j ⟨s', x⟩
  | .sfut s' => fun x => s.sv.fut ⟨s', x⟩
  | .spast s' => fun x => s.sv.past ⟨s', x⟩
  | .acc s' => fun x => s.acc ⟨s', x⟩
  | .cur => fun x => ∃ i, s.cur = some i ∧ IsTime q (x ⟨0, by simp [blk, ar]⟩) ∧
      rank q (x ⟨0, by simp [blk, ar]⟩) = i
  | .ph k => fun _ => phIdx s.ph = k
  | .mv => fun _ => s.mv

theorem phOf_eq {ρ : Asg q A} (hs : Shaped ρ) {ph : Walk.Phase} :
    phOf ρ = ph ↔ PhF ρ (phIdx ph) := by
  obtain ⟨k, hk, hu⟩ := hs.1
  have key : ∀ k', PhF ρ k' ↔ k' = k := fun k' => ⟨hu k', fun h => h ▸ hk⟩
  simp only [phOf, key]
  cases ph <;> fin_cases k <;> simp [phIdx]

theorem curOf_none {ρ : Asg q A} : curOf ρ = none ↔ ¬ ∃ c, IsCur ρ c := by
  unfold curOf
  split_ifs with h <;> simp [h]

theorem curOf_some [Finite A] (hw : WF q A) {ρ : Asg q A} (hs : Shaped ρ) {i : ℕ} :
    curOf ρ = some i ↔ ∃ c, IsCur ρ c ∧ rank q c = i := by
  unfold curOf
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · intro e; exact ⟨_, h.choose_spec, e⟩
    · rintro ⟨c, hc, rfl⟩
      rw [hs.2.1 _ _ h.choose_spec hc]
  · simp only [false_iff]
    rintro ⟨c, hc, -⟩
    exact h ⟨c, hc⟩

section Conc

variable [Finite A] (hw : WF q A)
include hw

theorem shaped_conc (s : Walk.St (At q.1 A) (Wd q)) : Shaped (conc (q := q) (A := A) s) := by
  refine ⟨⟨phIdx s.ph, rfl, fun k' h => h.symm⟩, fun c c' hc hc' => ?_, fun c hc => ?_⟩
  · obtain ⟨i, hi, ht, hr⟩ := hc
    obtain ⟨i', hi', ht', hr'⟩ := hc'
    rw [hi] at hi'
    cases hi'
    exact rank_inj hw ht ht' (hr.trans hr'.symm)
  · obtain ⟨i, -, ht, -⟩ := hc
    exact ht

theorem absSt_conc (s : Walk.St (At q.1 A) (Wd q)) (hv : ∀ i, s.cur = some i → i < nT q A) :
    absSt (conc (q := q) (A := A) s) = s := by
  obtain ⟨fr, sv, acc, cur, ph, mv⟩ := s
  have hcur : curOf (conc (q := q) (A := A) ⟨fr, sv, acc, cur, ph, mv⟩) = cur := by
    cases cur with
    | none =>
      rw [curOf_none]
      rintro ⟨c, i, hi, -⟩
      cases hi
    | some i =>
      rw [curOf_some hw (shaped_conc hw _)]
      obtain ⟨a, ha, hra⟩ := exists_rank hw (hv i rfl)
      exact ⟨a, ⟨i, rfl, ha, hra⟩, hra⟩
  have hph : phOf (conc (q := q) (A := A) ⟨fr, sv, acc, cur, ph, mv⟩) = ph :=
    (phOf_eq (shaped_conc hw _)).mpr rfl
  simp only [absSt, hcur, hph]
  rfl

end Conc

end Mem
