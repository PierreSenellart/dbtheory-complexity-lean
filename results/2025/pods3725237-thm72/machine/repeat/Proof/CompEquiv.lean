import Proof.Comp
import Proof.PartBMain

/-!
# The computed chains have the same classes as the specified ones
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PartB

open Turing Chains Ltr

variable {k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A computed class has the same members as the class of a predicate. -/
def CE (n : ℕ) (P : Pred k Q) (l : List ℕ) : Prop := ∀ a, a ∈ cls k Q n P ↔ a ∈ l

/-- Every member of a list is the code of a valid letter. -/
def AllCodes (k : ℕ) (Q : Type) [Fintype Q] (n : ℕ) (l : List ℕ) : Prop :=
  ∀ a ∈ l, ∃ s : Ltr k Q, s.Valid n ∧ s.code = a

theorem CE_of {n : ℕ} {P : Pred k Q} {l : List ℕ} (hl : AllCodes k Q n l)
    (h : ∀ s : Ltr k Q, s.Valid n → (s.code ∈ l ↔ P s)) : CE n P l := by
  intro a
  rw [mem_cls]
  constructor
  · rintro ⟨s, hs, hP, rfl⟩
    exact (h s hs).mpr hP
  · intro ha
    obtain ⟨s, hs, rfl⟩ := hl a ha
    exact ⟨s, hs, (h s hs).mp ha, rfl⟩

theorem AllCodes.append {n : ℕ} {l₁ l₂ : List ℕ} (h₁ : AllCodes k Q n l₁)
    (h₂ : AllCodes k Q n l₂) : AllCodes k Q n (l₁ ++ l₂) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact h₁ a h
  · exact h₂ a h

theorem allCodes_nil {n : ℕ} : AllCodes k Q n [] := by intro a ha; simp at ha

theorem allCodes_cBits {n : ℕ} : AllCodes k Q n cBits := by
  intro a ha
  simp only [cBits, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact ⟨.bit false, trivial, rfl⟩
  · exact ⟨.bit true, trivial, rfl⟩

theorem allCodes_cBit {n : ℕ} (b : Bool) : AllCodes k Q n (cBit b) := by
  intro a ha
  simp only [cBit, List.mem_singleton] at ha
  exact ⟨.bit b, trivial, by rw [ha]; rfl⟩

theorem allCodes_cStart {n : ℕ} : AllCodes k Q n cStart := by
  intro a ha
  simp only [cStart, List.mem_singleton] at ha
  exact ⟨.start, trivial, ha.symm⟩

theorem allCodes_content {n : ℕ} (c : Content k) : AllCodes k Q n [3 + cIdx c] := by
  intro a ha
  simp only [List.mem_singleton] at ha
  exact ⟨.content c, trivial, ha.symm⟩

theorem mem_contsC {P : Content k → Prop} {a : ℕ} :
    a ∈ contsC k P ↔ ∃ c, P c ∧ 3 + cIdx c = a := by
  simp [contsC, allContents]

theorem allCodes_contsC {n : ℕ} (P : Content k → Prop) : AllCodes k Q n (contsC k P) := by
  intro a ha
  obtain ⟨c, -, rfl⟩ := mem_contsC.mp ha
  exact ⟨.content c, trivial, rfl⟩

theorem mem_coresC {P : HdrCore k Q → Prop} {a : ℕ} :
    a ∈ coresC k Q P ↔ ∃ c, P c ∧ hcIdx c = a := by
  simp [coresC, allCores]

theorem code_header (h : Hdr k Q) : (Ltr.header h).code = hcode k Q h.ip (hcIdx h.core) := rfl

theorem hcode_inj {ip ip' : ℕ} {c c' : HdrCore k Q} (h : hcode k Q ip (hcIdx c) = hcode k Q ip' (hcIdx c')) :
    ip = ip' ∧ c = c' := by
  unfold hcode at h
  have := Chains.block_eq (hcIdx_lt c) (hcIdx_lt c') (by omega : ip * HC k Q + hcIdx c = ip' * HC k Q + hcIdx c')
  exact ⟨this.1, hcIdx_inj this.2⟩

theorem mem_hdrsC_coresC {n : ℕ} {P : HdrCore k Q → Prop} {a : ℕ} :
    a ∈ hdrsC k Q n (coresC k Q P) ↔ ∃ ip < n + 2, ∃ c, P c ∧ hcode k Q ip (hcIdx c) = a := by
  simp only [hdrsC, List.mem_flatMap, List.mem_range, List.mem_map, mem_coresC]
  constructor
  · rintro ⟨ip, hip, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨ip, hip, c, hc, rfl⟩
  · rintro ⟨ip, hip, c, hc, rfl⟩
    exact ⟨ip, hip, _, ⟨c, hc, rfl⟩, rfl⟩

theorem allCodes_hdrsC {n : ℕ} (P : HdrCore k Q → Prop) :
    AllCodes k Q n (hdrsC k Q n (coresC k Q P)) := by
  intro a ha
  obtain ⟨ip, hip, c, -, rfl⟩ := mem_hdrsC_coresC.mp ha
  exact ⟨.header (Hdr.ofCore c ip), hip, rfl⟩

theorem mem_badHdrC {n ip₁ so₁ a : ℕ} :
    a ∈ badHdrC k Q n ip₁ so₁ ↔
      ∃ ip < n + 2, ∃ c : HdrCore k Q, ¬ (ip = ip₁ ∧ so₁ = soIdx Q (c.1, c.2.1)) ∧
        hcode k Q ip (hcIdx c) = a := by
  simp only [badHdrC, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨ip, hip, c, ⟨-, hc⟩, rfl⟩
    exact ⟨ip, hip, c, by tauto, rfl⟩
  · rintro ⟨ip, hip, c, hc, rfl⟩
    exact ⟨ip, hip, c, ⟨by simp [allCores], by tauto⟩, rfl⟩

theorem allCodes_badHdrC {n ip₁ so₁ : ℕ} : AllCodes k Q n (badHdrC k Q n ip₁ so₁) := by
  intro a ha
  obtain ⟨ip, hip, c, -, rfl⟩ := mem_badHdrC.mp ha
  exact ⟨.header (Hdr.ofCore c ip), hip, rfl⟩

/-! ## Codes of letters in the basic lists -/

theorem code_mem_cBits (s : Ltr k Q) : s.code ∈ cBits ↔ IsBit s := by
  cases s with
  | bit b => cases b <;> simp [cBits, Ltr.code, IsBit]
  | start => simp [cBits, Ltr.code, IsBit]
  | content c => simp [cBits, Ltr.code, IsBit]; omega
  | header h => simp [cBits, Ltr.code, IsBit]; omega

theorem code_mem_cBit (s : Ltr k Q) (b : Bool) : s.code ∈ cBit b ↔ s = .bit b := by
  cases s with
  | bit b' => cases b <;> cases b' <;> simp [cBit, Ltr.code]
  | start => cases b <;> simp [cBit, Ltr.code]
  | content c => cases b <;> simp [cBit, Ltr.code] <;> omega
  | header h => cases b <;> simp [cBit, Ltr.code] <;> omega

theorem code_mem_cStart (s : Ltr k Q) : s.code ∈ cStart ↔ s = .start := by
  cases s with
  | bit b => cases b <;> simp [cStart, Ltr.code]
  | start => simp [cStart, Ltr.code]
  | content c => simp [cStart, Ltr.code]; omega
  | header h => simp [cStart, Ltr.code]; omega

theorem code_mem_content (s : Ltr k Q) (c : Content k) : s.code ∈ [3 + cIdx c] ↔ s = .content c := by
  rw [List.mem_singleton]
  constructor
  · intro h; exact code_inj (s' := .content c) h
  · rintro rfl; rfl

theorem code_mem_contsC (s : Ltr k Q) (P : Content k → Prop) :
    s.code ∈ contsC k P ↔ ∃ c, s = .content c ∧ P c := by
  rw [mem_contsC]
  constructor
  · rintro ⟨c, hc, he⟩
    exact ⟨c, code_inj (s := s) (s' := .content c) he.symm, hc⟩
  · rintro ⟨c, rfl, hc⟩
    exact ⟨c, hc, rfl⟩

theorem code_mem_hdrsC (n : ℕ) (s : Ltr k Q) (hs : s.Valid n) (P : HdrCore k Q → Prop) :
    s.code ∈ hdrsC k Q n (coresC k Q P) ↔ ∃ h, s = .header h ∧ P h.core := by
  rw [mem_hdrsC_coresC]
  constructor
  · rintro ⟨ip, hip, c, hc, he⟩
    refine ⟨Hdr.ofCore c ip, code_inj (s := s) (s' := .header (Hdr.ofCore c ip)) he.symm, hc⟩
  · rintro ⟨h, rfl, hc⟩
    exact ⟨h.ip, hs, h.core, hc, rfl⟩

theorem code_mem_badHdrC (n ip₁ so₁ : ℕ) (s : Ltr k Q) (hs : s.Valid n) :
    s.code ∈ badHdrC k Q n ip₁ so₁ ↔
      ∃ h : Hdr k Q, s = .header h ∧ ¬ (h.ip = ip₁ ∧ so₁ = soIdx Q (h.state, h.out)) := by
  rw [mem_badHdrC]
  constructor
  · rintro ⟨ip, hip, c, hc, he⟩
    exact ⟨Hdr.ofCore c ip, code_inj (s := s) (s' := .header (Hdr.ofCore c ip)) he.symm, hc⟩
  · rintro ⟨h, rfl, hc⟩
    exact ⟨h.ip, hs, h.core, hc, rfl⟩

theorem code_mem_hcode (s : Ltr k Q) (h : Hdr k Q) :
    s.code ∈ [hcode k Q h.ip (hcIdx h.core)] ↔ s = .header h := by
  rw [List.mem_singleton, ← code_header]
  constructor
  · intro he; exact code_inj he
  · rintro rfl; rfl

end PartB
