import Proof.UpCheck

/-!
# Membership in `Σᵖ₃`
-/

namespace Up

open Problem Turing.MultiTapeTM Spec Cslib.Complexity ComputableInPolyTime

def dflt : DataExample := ⟨[], []⟩

lemma forall_mem_iff_getD {l : List DataExample} {P : DataExample → Prop} :
    (∀ e ∈ l, P e) ↔ ∀ i < l.length, P (l.getD i dflt) := by
  constructor
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := h i hi
    rwa [List.getD_eq_getElem _ _ hi] at this

lemma exists_mem_iff_getD {l : List DataExample} {P : DataExample → Prop} :
    (∃ e ∈ l, P e) ↔ ∃ i < l.length, P (l.getD i dflt) := by
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨i, hi, by rwa [List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, h⟩
    rw [List.getD_eq_getElem _ _ hi] at h
    exact ⟨_, List.getElem_mem hi, h⟩

/-! ### Class helpers -/

section Helpers

variable {γ δ : Type} {encγ : γ ↪ List Bool} {encδ : δ ↪ List Bool} {A : Set γ}

lemma P_S {k : ℕ} (h : A ∈ P encγ) : A ∈ SigmaP k encγ :=
  SigmaP_mono (Nat.zero_le k) (P_subset_SigmaP_zero h)

lemma P_Pi {k : ℕ} (h : A ∈ P encγ) : A ∈ PiP k encγ :=
  PiP_mono (Nat.zero_le k) (show A ∈ PiP 0 encγ by rw [PiP_zero]; exact h)

lemma NP_S {k : ℕ} (hk : 1 ≤ k) (h : A ∈ NP encγ) : A ∈ SigmaP k encγ :=
  SigmaP_mono hk (show A ∈ SigmaP 1 encγ by rw [SigmaP_one]; exact h)

lemma NP_Pi {k : ℕ} (hk : 2 ≤ k) (h : A ∈ NP encγ) : A ∈ PiP k encγ :=
  PiP_mono hk (SigmaP_subset_PiP_succ 1 (show A ∈ SigmaP 1 encγ by rw [SigmaP_one]; exact h))

lemma coNP_Pi {k : ℕ} (hk : 1 ≤ k) (h : Aᶜ ∈ NP encγ) : A ∈ PiP k encγ := by
  refine PiP_mono hk (show A ∈ PiP 1 encγ from ?_)
  have := compl_mem_PiP_of_mem_SigmaP (show Aᶜ ∈ SigmaP 1 encγ by rw [SigmaP_one]; exact h)
  simpa using this

lemma coNP_S {k : ℕ} (hk : 2 ≤ k) (h : Aᶜ ∈ NP encγ) : A ∈ SigmaP k encγ :=
  SigmaP_mono hk (show A ∈ SigmaP 2 encγ from PiP_subset_SigmaP_succ 1 (coNP_Pi le_rfl h))

lemma pre_NP {f : γ → δ} (hf : ComputableInPolyTime f encγ encδ) {B : Set δ}
    (hB : B ∈ NP encδ) : f ⁻¹' B ∈ NP encγ :=
  (show PolyTimeReducible encγ encδ (f ⁻¹' B) B from ⟨f, hf, fun _ => Iff.rfl⟩).mem_NP hB

lemma pre_coNP {f : γ → δ} (hf : ComputableInPolyTime f encγ encδ) {B : Set δ}
    (hB : B ∈ NP encδ) : (f ⁻¹' Bᶜ)ᶜ ∈ NP encγ := by
  simpa using pre_NP hf hB

lemma mem_PiP_exists_lt {k : ℕ} {N : γ → ℕ} (hN : ComputableInPolyTime N encγ encUnary)
    {B : Set (γ × ℕ)} (hB : B ∈ PiP k (encPair encγ encUnary)) :
    {a | ∃ i < N a, (a, i) ∈ B} ∈ PiP k encγ := by
  have := mem_SigmaP_of_forall_lt hN (compl_mem_SigmaP_of_mem_PiP hB)
  convert compl_mem_PiP_of_mem_SigmaP this using 1
  ext a; simp

lemma mem_SigmaP_exists_lt {k : ℕ} {N : γ → ℕ} (hN : ComputableInPolyTime N encγ encUnary)
    {B : Set (γ × ℕ)} (hB : B ∈ SigmaP k (encPair encγ encUnary)) :
    {a | ∃ i < N a, (a, i) ∈ B} ∈ SigmaP k encγ := by
  have := mem_PiP_of_forall_lt hN (compl_mem_PiP_of_mem_SigmaP hB)
  convert compl_mem_SigmaP_of_mem_PiP this using 1
  ext a; simp

end Helpers

/-! ### Reformulations through the base problems -/

def accRed (r : CQ) (e : DataExample) : HI := ((r.body, r.head), (e.facts, e.tuple))

lemma accepts_iff_HOMs (r : CQ) (e : DataExample) : r.Accepts e ↔ accRed r e ∈ HOMs := by
  rw [CQ.accepts_iff]
  exact exists_homCheck_iff.symm

lemma containedIn_iff_HOMs (r q : CQ) :
    r.ContainedIn q ↔ (((q.body, q.head), (r.body, r.head)) : HI) ∈ HOMs := by
  rw [CQ.containedIn_iff]
  exact exists_homCheck_iff.symm

lemma coreOfL_iff' {C I : List Atom} {a : List ℕ} :
    CoreOfL C I a ↔ (∀ f ∈ C, f ∈ I) ∧ (C, a) ∉ NSEs ∧ (((I, a), (C, a)) : HI) ∈ HOMs := by
  unfold CoreOfL
  rw [isCore_iff, ← exists_homCheck_iff]
  rfl

/-! ### Further certificates -/

theorem injOnCheck_pt : ComputableInPolyTime (fun z : List (ℕ × ℕ) × List ℕ => injOnCheck z.1 z.2)
    (encPair (encList (encPair encNat encNat)) (encList encNat)) encBool := by
  unfold injOnCheck; polytime

theorem validRen_pt : ComputableInPolyTime
    (fun z : List (ℕ × ℕ) × List Atom × List ℕ × List ℕ => validRen z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair (encList (encPair encNat encNat)) (encPair (encList encAtom)
      (encPair (encList encNat) (encList encNat)))) encBool := by
  have := injOnCheck_pt
  unfold validRen; polytime

theorem sdCard_pt : ComputableInPolyTime (fun z : List Atom × List Atom => sdCard z.1 z.2)
    (encPair (encList encAtom) (encList encAtom)) encUnary := by
  unfold sdCard; polytime

theorem valL_pt : ComputableInPolyTime (fun z : W1 => valL z.1 z.2.1 z.2.2) encW1 encUnary := by
  have := sdCard_pt
  unfold valL; polytime

end Up
