import Proof.Chain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutView

/-!
# The alphabet of encoded runs

Letters of the words encoding runs of a machine with `k` work tapes and states `Q`:
bits of cell counters, a start marker, cell contents (for each work tape: a symbol and whether
the head is there) and headers (control state, input head position, output view and the symbols
read by the work heads). They are coded by natural numbers, and chains whose classes are
predicates on symbols are compiled to chains over codes.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace PartB

open Turing Chains

/-- The content of one cell, on every work tape: the symbol and whether the head is there. -/
abbrev Content (k : ℕ) := Fin k → Option Bool × Bool

/-- The finite part of a header. -/
abbrev HdrCore (k : ℕ) (Q : Type) := Option Q × OutView × (Fin k → Option Bool)

/-- A header: control state, input head position, output view, symbols read by the work
heads. -/
structure Hdr (k : ℕ) (Q : Type) where
  state : Option Q
  ip : ℕ
  out : OutView
  reads : Fin k → Option Bool

/-- The finite part of a header. -/
def Hdr.core {k : ℕ} {Q : Type} (h : Hdr k Q) : HdrCore k Q := (h.state, h.out, h.reads)

/-- Letters of encoded runs. -/
inductive Ltr (k : ℕ) (Q : Type)
  | bit (b : Bool)
  | start
  | content (c : Content k)
  | header (h : Hdr k Q)

variable {k : ℕ} {Q : Type} [Fintype Q]

namespace Ltr

/-- Validity for inputs of length `n`: the input head position of a header is at most `n + 1`. -/
def Valid (n : ℕ) : Ltr k Q → Prop
  | header h => h.ip < n + 2
  | _ => True

/-- Number of contents. -/
noncomputable def CC (k : ℕ) : ℕ := Fintype.card (Content k)

/-- Number of header cores. -/
noncomputable def HC (k : ℕ) (Q : Type) [Fintype Q] : ℕ := Fintype.card (HdrCore k Q)

/-- Index of a content. -/
noncomputable def cIdx (c : Content k) : ℕ := Fintype.equivFin (Content k) c

/-- Index of a header core. -/
noncomputable def hcIdx (h : HdrCore k Q) : ℕ := Fintype.equivFin (HdrCore k Q) h

theorem cIdx_lt (c : Content k) : cIdx c < CC k := (Fintype.equivFin (Content k) c).isLt

theorem hcIdx_lt (h : HdrCore k Q) : hcIdx h < HC k Q := (Fintype.equivFin (HdrCore k Q) h).isLt

theorem cIdx_inj {c c' : Content k} (h : cIdx c = cIdx c') : c = c' :=
  (Fintype.equivFin (Content k)).injective (Fin.ext h)

theorem hcIdx_inj {h h' : HdrCore k Q} (e : hcIdx h = hcIdx h') : h = h' :=
  (Fintype.equivFin (HdrCore k Q)).injective (Fin.ext e)

/-- The code of a letter. -/
noncomputable def code : Ltr k Q → ℕ
  | bit b => if b then 1 else 0
  | start => 2
  | content c => 3 + cIdx c
  | header h => 3 + CC k + h.ip * HC k Q + hcIdx h.core

/-- The alphabet size for inputs of length `n`. -/
noncomputable def n₀ (k : ℕ) (Q : Type) [Fintype Q] (n : ℕ) : ℕ := 3 + CC k + (n + 2) * HC k Q

theorem code_lt {n : ℕ} {s : Ltr k Q} (hs : s.Valid n) : s.code < n₀ k Q n := by
  unfold n₀
  cases s with
  | bit b => cases b <;> simp only [code, Bool.false_eq_true, ite_false, ite_true] <;> omega
  | start => simp only [code]; omega
  | content c => have := cIdx_lt c; simp [code]; omega
  | header h =>
    have := hcIdx_lt h.core
    simp only [Valid] at hs
    simp only [code]
    have : h.ip * HC k Q + hcIdx h.core < (n + 2) * HC k Q := by
      calc h.ip * HC k Q + hcIdx h.core < h.ip * HC k Q + HC k Q := by omega
        _ = (h.ip + 1) * HC k Q := by ring
        _ ≤ (n + 2) * HC k Q := Nat.mul_le_mul_right _ (by omega)
    omega

theorem Hdr.ext_core {h h' : Hdr k Q} (hc : h.core = h'.core) (hip : h.ip = h'.ip) : h = h' := by
  obtain ⟨s, i, o, r⟩ := h
  obtain ⟨s', i', o', r'⟩ := h'
  simp only [Hdr.core, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl, rfl⟩ := hc
  simp only at hip
  subst hip
  rfl

theorem code_inj {s s' : Ltr k Q} (h : s.code = s'.code) : s = s' := by
  have hHC : ∀ (h : Hdr k Q), hcIdx h.core < HC k Q := fun h => hcIdx_lt _
  cases s with
  | bit b =>
    cases s' with
    | bit b' => cases b <;> cases b' <;> simp_all [code]
    | start => cases b <;> simp_all [code]
    | content c => cases b <;> simp [code] at h <;> omega
    | header h' => cases b <;> simp [code] at h <;> omega
  | start =>
    cases s' with
    | bit b' => cases b' <;> simp_all [code]
    | start => rfl
    | content c => simp [code] at h; omega
    | header h' => simp [code] at h; omega
  | content c =>
    cases s' with
    | bit b' => cases b' <;> simp [code] at h <;> omega
    | start => simp [code] at h; omega
    | content c' => simp only [code, Nat.add_left_cancel_iff] at h; rw [cIdx_inj h]
    | header h' => have := cIdx_lt c; simp [code] at h; omega
  | header h₁ =>
    cases s' with
    | bit b' => cases b' <;> simp [code] at h <;> omega
    | start => simp [code] at h; omega
    | content c => have := cIdx_lt c; simp [code] at h; omega
    | header h₂ =>
      simp only [code] at h
      have e : h₁.ip * HC k Q + hcIdx h₁.core = h₂.ip * HC k Q + hcIdx h₂.core := by omega
      have := block_eq (hHC h₁) (hHC h₂) e
      rw [Hdr.ext_core (hcIdx_inj this.2) this.1]

end Ltr

open Ltr

/-- All header cores. -/
noncomputable def allCores (k : ℕ) (Q : Type) [Fintype Q] : List (HdrCore k Q) :=
  (Finset.univ : Finset (HdrCore k Q)).toList

/-- All contents. -/
noncomputable def allContents (k : ℕ) : List (Content k) :=
  (Finset.univ : Finset (Content k)).toList

/-- The header with a given core and input position. -/
def Hdr.ofCore (c : HdrCore k Q) (ip : ℕ) : Hdr k Q := ⟨c.1, ip, c.2.1, c.2.2⟩

@[simp] theorem Hdr.core_ofCore (c : HdrCore k Q) (ip : ℕ) : (Hdr.ofCore c ip).core = c := rfl
@[simp] theorem Hdr.ip_ofCore (c : HdrCore k Q) (ip : ℕ) : (Hdr.ofCore c ip).ip = ip := rfl

/-- All valid letters. -/
noncomputable def allSyms (k : ℕ) (Q : Type) [Fintype Q] (n : ℕ) : List (Ltr k Q) :=
  [Ltr.bit false, Ltr.bit true, Ltr.start] ++ (allContents k).map Ltr.content ++
    (List.range (n + 2)).flatMap fun ip => (allCores k Q).map fun c => Ltr.header (Hdr.ofCore c ip)

theorem mem_allSyms {n : ℕ} {s : Ltr k Q} : s ∈ allSyms k Q n ↔ s.Valid n := by
  constructor
  · intro h
    cases s with
    | header h' =>
      simp only [allSyms, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
        List.mem_range, reduceCtorEq, List.not_mem_nil, or_false, false_or] at h
      rcases h with ⟨_, _, h⟩ | ⟨ip, hip, c, -, he⟩
      · exact h.elim
      · simp only [Ltr.header.injEq] at he
        subst he
        exact hip
    | _ => trivial
  · intro h
    cases s with
    | bit b => cases b <;> simp [allSyms]
    | start => simp [allSyms]
    | content c => simp [allSyms, allContents]
    | header h' =>
      simp only [allSyms, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
      refine Or.inr ⟨h'.ip, h, h'.core, by simp [allCores], ?_⟩
      congr 1

open Classical in
/-- The class of codes of the valid letters satisfying `P`. -/
noncomputable def cls (k : ℕ) (Q : Type) [Fintype Q] (n : ℕ) (P : Ltr k Q → Prop) : List ℕ :=
  ((allSyms k Q n).filter fun s => decide (P s)).map Ltr.code

theorem mem_cls {n : ℕ} {P : Ltr k Q → Prop} {a : ℕ} :
    a ∈ cls k Q n P ↔ ∃ s : Ltr k Q, s.Valid n ∧ P s ∧ s.code = a := by
  simp [cls, mem_allSyms, and_assoc]

theorem code_mem_cls {n : ℕ} {P : Ltr k Q → Prop} {s : Ltr k Q} (hs : s.Valid n) :
    s.code ∈ cls k Q n P ↔ P s := by
  rw [mem_cls]
  constructor
  · rintro ⟨s', -, hP, he⟩
    rwa [← code_inj he]
  · intro hP
    exact ⟨s, hs, hP, rfl⟩

/-! ## Chains over symbols -/

/-- Chains whose classes are predicates on letters. -/
def SLang : (Ltr k Q → Prop) → List ((Ltr k Q → Prop) × (Ltr k Q → Prop)) → List (Ltr k Q) → Prop
  | P₀, [], u => ∀ a ∈ u, P₀ a
  | P₀, (C, S) :: rest, u =>
      ∃ u₁ a u₂, u = u₁ ++ a :: u₂ ∧ (∀ b ∈ u₁, P₀ b) ∧ C a ∧ SLang S rest u₂

/-- A chain over symbols, compiled to codes. -/
noncomputable def schain (n : ℕ) (P₀ : Ltr k Q → Prop)
    (steps : List ((Ltr k Q → Prop) × (Ltr k Q → Prop))) : Chain :=
  ⟨cls k Q n P₀, steps.map fun st => (cls k Q n st.1, cls k Q n st.2)⟩

theorem map_code_inj {u v : List (Ltr k Q)} (h : u.map Ltr.code = v.map Ltr.code) : u = v :=
  List.map_injective_iff.mpr (fun _ _ e => code_inj e) h

theorem all_cls_iff {n : ℕ} (P : Ltr k Q → Prop) (u : List ℕ) :
    (∀ a ∈ u, a ∈ cls k Q n P) ↔
      ∃ u' : List (Ltr k Q), (∀ s ∈ u', s.Valid n) ∧ u = u'.map Ltr.code ∧ ∀ s ∈ u', P s := by
  constructor
  · intro h
    induction u with
    | nil => exact ⟨[], by simp, rfl, by simp⟩
    | cons a u ih =>
      obtain ⟨u', hv, rfl, hP⟩ := ih (fun b hb => h b (by simp [hb]))
      obtain ⟨s, hs, hPs, rfl⟩ := mem_cls.mp (h a (by simp))
      refine ⟨s :: u', ?_, rfl, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hs
        · exact hv t ht
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hPs
        · exact hP t ht
  · rintro ⟨u', hv, rfl, hP⟩ a ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    exact (code_mem_cls (hv s hs)).mpr (hP s hs)

/-- **Transfer.** A word of codes is in a compiled chain iff it is the Ltr.code of a word of valid
letters in the chain over symbols. -/
theorem lang_schain_iff {n : ℕ} (P₀ : Ltr k Q → Prop)
    (steps : List ((Ltr k Q → Prop) × (Ltr k Q → Prop))) (u : List ℕ) :
    Lang (schain n P₀ steps).init (schain n P₀ steps).steps u ↔
      ∃ u' : List (Ltr k Q), (∀ s ∈ u', s.Valid n) ∧ u = u'.map Ltr.code ∧ SLang P₀ steps u' := by
  simp only [schain]
  induction steps generalizing P₀ u with
  | nil =>
    simp only [List.map_nil, Lang, SLang]
    exact all_cls_iff P₀ u
  | cons st rest ih =>
    obtain ⟨C, S⟩ := st
    have ih' := ih S
    simp only [List.map_cons, Lang, SLang] at ih' ⊢
    constructor
    · rintro ⟨u₁, a, u₂, rfl, h1, h2, h3⟩
      obtain ⟨v₂, hv₂, rfl, hS⟩ := (ih' u₂).mp h3
      obtain ⟨v₁, hv₁, rfl, hP⟩ := (all_cls_iff P₀ u₁).mp h1
      obtain ⟨s, hs, hCs, rfl⟩ := mem_cls.mp h2
      refine ⟨v₁ ++ s :: v₂, ?_, by simp, v₁, s, v₂, rfl, hP, hCs, hS⟩
      intro t ht
      simp only [List.mem_append, List.mem_cons] at ht
      rcases ht with ht | rfl | ht
      · exact hv₁ t ht
      · exact hs
      · exact hv₂ t ht
    · rintro ⟨u', hv, rfl, v₁, s, v₂, rfl, hP, hCs, hS⟩
      have hv₁ : ∀ t ∈ v₁, t.Valid n := fun t ht => hv t (by simp [ht])
      have hs : s.Valid n := hv s (by simp)
      have hv₂ : ∀ t ∈ v₂, t.Valid n := fun t ht => hv t (by simp [ht])
      refine ⟨v₁.map Ltr.code, s.code, v₂.map Ltr.code, by simp, ?_, (code_mem_cls hs).mpr hCs,
        (ih' _).mpr ⟨v₂, hv₂, rfl, hS⟩⟩
      exact (all_cls_iff P₀ _).mpr ⟨v₁, hv₁, rfl, hP⟩

/-- For a word of valid letters, membership of its Ltr.code in a compiled chain is membership in the
chain over symbols. -/
theorem lang_schain_map_iff {n : ℕ} (P₀ : Ltr k Q → Prop)
    (steps : List ((Ltr k Q → Prop) × (Ltr k Q → Prop))) {u : List (Ltr k Q)}
    (hu : ∀ s ∈ u, s.Valid n) :
    Lang (schain n P₀ steps).init (schain n P₀ steps).steps (u.map Ltr.code) ↔ SLang P₀ steps u := by
  rw [lang_schain_iff]
  constructor
  · rintro ⟨u', -, he, h⟩
    rwa [map_code_inj he]
  · intro h
    exact ⟨u, hu, rfl, h⟩

end PartB
