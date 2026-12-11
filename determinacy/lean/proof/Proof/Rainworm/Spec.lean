import Proof.Rainworm.Problem
import CslibFrontier.Foundations.Computability.ComputablePred

/-!
# Statement of Lemma 20 (Gogacz–Marcinkowski, PODS 2016)

"The problem whether, for given `∆`, the rainworm creeps forever, is undecidable."

Instances (`Rainworm.Instance = Finset Rainworm.Instr`) are coded as natural numbers by an
explicit bijection `Rainworm.Instance ≃ ℕ`, built in two layers:

* `RainwormSpec.instrEquiv` identifies an instruction with its constructor tag and its tuple of
  natural-number indices, i.e. with an element of
  `Option (ℕ ⊕ ℕ ⊕ ℕ⁴ ⊕ ℕ⁴ ⊕ ℕ² ⊕ ℕ² ⊕ ℕ³ ⊕ ℕ³ ⊕ ℕ⁴ ⊕ ℕ⁴ ⊕ ℕ²)`, which Mathlib's
  `Denumerable` instances for `Option`, `⊕`, `×` and `ℕ` (Cantor-style `Nat.pair`) number
  bijectively;
* Mathlib's `Denumerable.finset` numbers the finite sets of instructions: the codes of the
  elements are sorted increasingly, turned into the list of gaps, and that list of naturals is
  numbered with Mathlib's list coding.

`RainwormSpec.primcodable` is the resulting `Primcodable` structure (`Primcodable.ofDenumerable`).

The coding is computably equivalent to the coding of an instance by a list of its
instructions (with Mathlib's list coding over `RainwormSpec.primcodableInstr`):
`RainwormSpec.primrec_instrList` computes, primitive recursively, from the code of `Δ` a duplicate-free
list of exactly the instructions of `Δ` (`RainwormSpec.instrList_spec`), and
`RainwormSpec.computable_toFinset` computes from any list of instructions the code of its set.
-/

namespace RainwormSpec

open Rainworm

/-- The tuple types of the arguments of the instruction forms, in constructor order:
`♦₁` (none), `♦₂ : ℕ`, `♦₃ : ℕ`, `♦₄ : ℕ⁴`, `♦₄' : ℕ⁴`, `♦₅ : ℕ²`, `♦₅' : ℕ²`,
`♦₆ : ℕ³`, `♦₆' : ℕ³`, `♦₇ : ℕ⁴`, `♦₇' : ℕ⁴`, `♦₈ : ℕ²`. The form `♦₁` is `none`. -/
abbrev InstrCode : Type :=
  Option (ℕ ⊕ ℕ ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕
    (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ))

/-- An instruction as its constructor tag together with its arguments. -/
def instrToCode : Instr → InstrCode
  | .d1 => none
  | .d2 b => some (.inl b)
  | .d3 q => some (.inr (.inl q))
  | .d4 q q' b b' => some (.inr (.inr (.inl (q, q', b, b'))))
  | .d4' q q' b b' => some (.inr (.inr (.inr (.inl (q, q', b, b')))))
  | .d5 q q' => some (.inr (.inr (.inr (.inr (.inl (q, q'))))))
  | .d5' q q' => some (.inr (.inr (.inr (.inr (.inr (.inl (q, q')))))))
  | .d6 q q' b => some (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b))))))))
  | .d6' q q' b => some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b)))))))))
  | .d7 q q' b b' =>
      some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b, b'))))))))))
  | .d7' q q' b b' =>
      some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b, b')))))))))))
  | .d8 q b =>
      some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (q, b)))))))))))

/-- The instruction with a given constructor tag and arguments. -/
def codeToInstr : InstrCode → Instr
  | none => .d1
  | some (.inl b) => .d2 b
  | some (.inr (.inl q)) => .d3 q
  | some (.inr (.inr (.inl (q, q', b, b')))) => .d4 q q' b b'
  | some (.inr (.inr (.inr (.inl (q, q', b, b'))))) => .d4' q q' b b'
  | some (.inr (.inr (.inr (.inr (.inl (q, q')))))) => .d5 q q'
  | some (.inr (.inr (.inr (.inr (.inr (.inl (q, q'))))))) => .d5' q q'
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b)))))))) => .d6 q q' b
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b))))))))) => .d6' q q' b
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b, b')))))))))) =>
      .d7 q q' b b'
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (q, q', b, b'))))))))))) =>
      .d7' q q' b b'
  | some (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (q, b))))))))))) =>
      .d8 q b

/-- Instructions are in bijection with their tagged argument tuples. -/
def instrEquiv : Instr ≃ InstrCode where
  toFun := instrToCode
  invFun := codeToInstr
  left_inv i := by cases i <;> rfl
  right_inv c := by
    rcases c with _ | b | q | ⟨q, q', b, b'⟩ | ⟨q, q', b, b'⟩ | ⟨q, q'⟩ | ⟨q, q'⟩ |
      ⟨q, q', b⟩ | ⟨q, q', b⟩ | ⟨q, q', b, b'⟩ | ⟨q, q', b, b'⟩ | ⟨q, b⟩ <;> rfl

/-- The numbering of instructions: an instruction is numbered by the number of its tagged
argument tuple. -/
@[instance_reducible]
def denumerableInstr : Denumerable Instr :=
  Denumerable.ofEquiv InstrCode instrEquiv

/-- The numbering of instances (finite sets of instructions): Mathlib's `Denumerable.finset`
on top of `denumerableInstr`. -/
@[instance_reducible]
def denumerableInstance : Denumerable Rainworm.Instance :=
  @Denumerable.finset Instr denumerableInstr

/-- The coding of instances as natural numbers: the bijection `denumerableInstance`. -/
@[instance_reducible]
def primcodable : Primcodable Rainworm.Instance :=
  @Primcodable.ofDenumerable Rainworm.Instance denumerableInstance

open Denumerable

/-- Mathlib's `Denumerable.raise'` as a left fold. -/
theorem foldl_raise' (l : List ℕ) (acc : List ℕ) (n : ℕ) :
    (l.foldl (fun p m => (p.1 ++ [m + p.2], m + p.2 + 1)) (acc, n)).1 = acc ++ raise' l n := by
  induction l generalizing acc n with
  | nil => simp [raise']
  | cons m l ih => simp [List.foldl, raise', ih]

/-- `Denumerable.raise'` is primitive recursive. -/
theorem primrec_raise' : Primrec₂ raise' := by
  have hs : Primrec₂ fun (_ : List ℕ × ℕ) (q : (List ℕ × ℕ) × ℕ) =>
      (q.1.1 ++ [q.2 + q.1.2], q.2 + q.1.2 + 1) := by
    refine Primrec₂.mk ?_
    have hsum : Primrec fun x : (List ℕ × ℕ) × ((List ℕ × ℕ) × ℕ) => x.2.2 + x.2.1.2 :=
      Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    exact Primrec.pair (Primrec.list_concat.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) hsum)
      (Primrec.succ.comp hsum)
  have h := Primrec.fst.comp (Primrec.list_foldl (f := fun p : List ℕ × ℕ => p.1)
    (g := fun p => (([] : List ℕ), p.2)) Primrec.fst
    (Primrec.pair (Primrec.const []) Primrec.snd) hs)
  refine Primrec₂.of_eq (f := fun l n => (List.foldl (fun p m => (p.1 ++ [m + p.2], m + p.2 + 1))
    (([] : List ℕ), n) l).1) h fun l n => ?_
  rw [foldl_raise']; rfl

/-- The coding of single instructions. -/
@[instance_reducible]
def primcodableInstr : Primcodable Instr :=
  @Primcodable.ofDenumerable Instr denumerableInstr

section Sanity

attribute [local instance] denumerableInstr primcodableInstr primcodable

/-- The instructions of an instance, in increasing order of their codes. -/
def instrList (Δ : Rainworm.Instance) : List Instr :=
  (raise' (ofNat (List ℕ) (@Encodable.encode _ primcodable.toEncodable Δ)) 0).map (ofNat Instr)

/-- `instrList Δ` lists every instruction of `Δ` exactly once. -/
theorem instrList_spec (Δ : Rainworm.Instance) :
    (instrList Δ).Nodup ∧ (instrList Δ).toFinset = Δ := by
  have h : @ofNat Rainworm.Instance denumerableInstance (@Encodable.encode _ primcodable.toEncodable Δ) = Δ := ofNat_encode Δ
  have hv : Δ.val = (instrList Δ : Multiset Instr) := by
    conv_lhs => rw [← h]
    rfl
  refine ⟨?_, ?_⟩
  · have := Δ.nodup
    rwa [hv, Multiset.coe_nodup] at this
  · ext i
    rw [List.mem_toFinset, ← Finset.mem_val, hv, Multiset.mem_coe]

/-- The list of instructions of an instance is computed primitive recursively from its code. -/
theorem primrec_instrList : Primrec instrList :=
  Primrec.list_map (primrec_raise'.comp (Primrec.ofNat _ |>.comp (@Primrec.encode _ primcodable))
    (Primrec.const 0)) ((Primrec.ofNat Instr).comp Primrec.snd).to₂

/-- Membership in a list of instructions is primitive recursive. -/
theorem primrecRel_mem : PrimrecRel fun (l : List Instr) (x : Instr) => x ∈ l :=
  (PrimrecRel.exists_mem_list (Primrec.eq (α := Instr))).of_eq fun l x => by simp

/-- Inclusion of lists of instructions is primitive recursive. -/
theorem primrecRel_subset :
    PrimrecRel fun (l₁ l₂ : List Instr) => ∀ x ∈ l₁, x ∈ l₂ :=
  PrimrecRel.forall_mem_list (primrecRel_mem.comp Primrec.snd Primrec.fst)

/-- The code of the instance with a given list of instructions is computable from the list. -/
theorem computable_toFinset :
    Computable (List.toFinset : List Instr → Rainworm.Instance) := by
  let dec : ℕ → Rainworm.Instance := @ofNat Rainworm.Instance denumerableInstance
  let f : List Instr → ℕ → Option Rainworm.Instance := fun l n =>
    if (∀ x ∈ instrList (dec n), x ∈ l) ∧ (∀ x ∈ l, x ∈ instrList (dec n))
    then some (dec n) else none
  have hdec : Primrec dec := @Primrec.ofNat _ denumerableInstance
  have hf : Computable₂ f := by
    refine Primrec.to_comp (Primrec₂.mk ?_)
    refine Primrec.ite ?_ (Primrec.option_some.comp (hdec.comp Primrec.snd))
      (Primrec.const none)
    exact PrimrecPred.and
      (primrecRel_subset.comp (primrec_instrList.comp (hdec.comp Primrec.snd)) Primrec.fst)
      (primrecRel_subset.comp Primrec.fst (primrec_instrList.comp (hdec.comp Primrec.snd)))
  have hmem : ∀ l n Δ, Δ ∈ f l n → Δ = l.toFinset := by
    intro l n Δ h
    simp only [f, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, rfl⟩ := h
    have hs := (instrList_spec (dec n)).2
    ext x
    rw [List.mem_toFinset, ← hs, List.mem_toFinset]
    exact ⟨h₁ x, h₂ x⟩
  refine (Partrec.rfindOpt hf).of_eq_tot fun l => ?_
  have hdom : (Nat.rfindOpt (f l)).Dom := by
    refine Nat.rfindOpt_dom.2 ⟨@Encodable.encode _ primcodable.toEncodable l.toFinset,
      l.toFinset, ?_⟩
    have he : dec (@Encodable.encode _ primcodable.toEncodable l.toFinset) = l.toFinset :=
      @ofNat_encode _ denumerableInstance _
    have hs := (instrList_spec l.toFinset).2
    simp only [f, he, Option.mem_def, Option.ite_none_right_eq_some, and_true]
    constructor
    · intro x hx
      rw [← List.mem_toFinset, hs, List.mem_toFinset] at hx
      exact hx
    · intro x hx
      rw [← List.mem_toFinset, hs, List.mem_toFinset]
      exact hx
  obtain ⟨Δ, hΔ⟩ := Part.dom_iff_mem.1 hdom
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hΔ
  rwa [hmem l n Δ hn] at hΔ

end Sanity

end RainwormSpec

/-- Lemma 20: whether, for given `∆`, the rainworm creeps forever is undecidable. -/
def RainwormMainStatement : Prop := ¬ @ComputablePred Rainworm.Instance RainwormSpec.primcodable Rainworm.IsYes
