import Proof.UpChar3
import Proof.UpGeneric
import Proof.Enc

/-!
# Decoders, polynomial-time checks and the base NP problems
-/

namespace Up

open Problem Turing.MultiTapeTM Spec Cslib.Complexity ComputableInPolyTime

/-! ### Decoders -/

def atomD : Decoder encAtom :=
  Decoder.map (Decoder.pair Decoder.nat (Decoder.list Decoder.nat)) (fun p => ⟨p.1, p.2⟩)
    (fun a => (a.rel, a.args)) (fun _ => rfl) (fun _ => rfl)

def atomsD : Decoder (encList encAtom) := Decoder.list atomD

def pairsD : Decoder (encList (encPair encNat encNat)) :=
  Decoder.list (Decoder.pair Decoder.nat Decoder.nat)

def W1D : Decoder encW1 := Decoder.pair atomsD (Decoder.pair atomsD pairsD)

def W2D : Decoder encW2 := Decoder.pair atomsD atomsD

/-! ### Polynomial-time checks -/

@[fun_prop] theorem lk_pt : ComputableInPolyTime (fun x : List (ℕ × ℕ) × ℕ => lk x.1 x.2)
    (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lk; polytime

@[fun_prop] theorem mapL_pt : ComputableInPolyTime (fun x : List (ℕ × ℕ) × Atom => mapL x.1 x.2)
    (encPair (encList (encPair encNat encNat)) encAtom) encAtom := by
  unfold mapL; polytime

@[fun_prop] theorem varsL_pt : ComputableInPolyTime varsL (encList encAtom) (encList encNat) := by
  unfold varsL; polytime

abbrev HI := (List Atom × List ℕ) × (List Atom × List ℕ)
abbrev encHI : HI ↪ List Bool :=
  encPair (encPair (encList encAtom) (encList encNat)) (encPair (encList encAtom) (encList encNat))

theorem homCheck_pt : ComputableInPolyTime
    (fun z : HI × List (ℕ × ℕ) => homCheck z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2)
    (encPair encHI (encList (encPair encNat encNat))) encBool := by
  unfold homCheck; polytime

theorem nseCheck_pt : ComputableInPolyTime
    (fun z : (List Atom × List ℕ) × List (ℕ × ℕ) => nseCheck z.1.1 z.1.2 z.2)
    (encPair (encPair (encList encAtom) (encList encNat)) (encList (encPair encNat encNat)))
    encBool := by
  have := homCheck_pt
  unfold nseCheck; polytime

/-! ### The base NP problems -/

lemma graph_bound (V : List ℕ) (h : ℕ → ℕ) (M : ℕ) (hV : V.length ≤ M)
    (hv : ∀ v ∈ V, (encNat v).length ≤ M ∧ (encNat (h v)).length ≤ M) :
    (encList (encPair encNat encNat) (graph h V)).length ≤ M * (2 * (3 * M + 1) + 1) := by
  apply encList_le
  · simpa [graph] using hV
  · intro p hp
    simp only [graph, List.mem_map] at hp
    obtain ⟨v, hv', rfl⟩ := hp
    rw [length_encPair]
    have := hv v hv'
    dsimp only
    omega

/-- Values of a homomorphism checked by `homCheck` lie in the target. -/
lemma lk_mem_of_homCheck {A B : List Atom} {a b : List ℕ} {π : List (ℕ × ℕ)}
    (h : homCheck A a B b π = true) {v : ℕ} (hv : v ∈ varsL A ++ a) : lk π v ∈ varsL B ++ b := by
  have hh := homCheck_iff.1 h
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨f, hf, hvf⟩ := mem_varsL.1 hv
    have := hh.1 f (by simpa using hf)
    simp only [List.mem_toFinset] at this
    refine List.mem_append_left _ (mem_varsL.2 ⟨_, this, ?_⟩)
    simp only [Atom.map_args]; exact List.mem_map_of_mem hvf
  · refine List.mem_append_right _ ?_
    rw [← hh.2]; exact List.mem_map_of_mem hv

lemma vars_bound {A : List Atom} {a : List ℕ} {M : ℕ}
    (hM : (encList encAtom A).length + (encList encNat a).length ≤ M) :
    (varsL A ++ a).length ≤ M ∧ ∀ v ∈ varsL A ++ a, (encNat v).length ≤ M := by
  refine ⟨?_, fun v hv => ?_⟩
  · have := length_varsL_le A
    have := length_le_encList' encNat a
    simp only [List.length_append]; omega
  · rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨f, hf, hvf⟩ := mem_varsL.1 hv
      have := (atom_parts_le (f := f)).2.2 v hvf
      have := length_le_encList_of_mem' encAtom hf
      omega
    · have := length_le_encList_of_mem' encNat hv; omega

def HOMs : Set HI := {y | ∃ π, homCheck y.1.1 y.1.2 y.2.1 y.2.2 π = true}

theorem HOMs_NP : HOMs ∈ NP encHI := by
  refine mem_NP_of_witness (p := 6 * Polynomial.X ^ 2 + 3 * Polynomial.X) pairsD homCheck_pt
    (R := fun y π => homCheck y.1.1 y.1.2 y.2.1 y.2.2 π = true) (fun _ _ => Iff.rfl) ?_
  rintro ⟨⟨A, a⟩, ⟨B, b⟩⟩ π hπ
  refine ⟨graph (lk π) (varsL A ++ a), homCheck_graph (homCheck_iff.1 hπ), ?_⟩
  set M := (encHI ((A, a), (B, b))).length
  have hlen : M = 2 * (2 * (encList encAtom A).length + 1 + (encList encNat a).length) + 1 +
      (2 * (encList encAtom B).length + 1 + (encList encNat b).length) := by
    simp only [M, encHI, length_encPair]
  obtain ⟨h1, h2⟩ := vars_bound (A := A) (a := a) (M := M) (by omega)
  obtain ⟨-, h3⟩ := vars_bound (A := B) (a := b) (M := M) (by omega)
  have := graph_bound (varsL A ++ a) (lk π) M h1
    (fun v hv => ⟨h2 v hv, h3 _ (lk_mem_of_homCheck hπ hv)⟩)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  nlinarith

def NSEs : Set (List Atom × List ℕ) := {y | ∃ π, nseCheck y.1 y.2 π = true}

theorem NSEs_NP : NSEs ∈ NP (encPair (encList encAtom) (encList encNat)) := by
  refine mem_NP_of_witness (p := 6 * Polynomial.X ^ 2 + 3 * Polynomial.X) pairsD nseCheck_pt
    (R := fun y π => nseCheck y.1 y.2 π = true) (fun _ _ => Iff.rfl) ?_
  rintro ⟨C, a⟩ π hπ
  have hπ' := hπ
  simp only [nseCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, bne_iff_ne,
    ne_eq] at hπ'
  obtain ⟨hhom, v, hv, hnot⟩ := hπ'
  set V := varsL C ++ a
  have hlk : ∀ u ∈ V, lk (graph (lk π) V) u = lk π u := fun u hu => lk_graph _ hu
  refine ⟨graph (lk π) V, ?_, ?_⟩
  · simp only [nseCheck, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, bne_iff_ne,
      ne_eq]
    refine ⟨homCheck_graph (homCheck_iff.1 hhom), v, hv, fun u hu => ?_⟩
    rw [hlk u (List.mem_append_left _ hu)]; exact hnot u hu
  · set M := (encPair (encList encAtom) (encList encNat) (C, a)).length
    have hlen : M = 2 * (encList encAtom C).length + 1 + (encList encNat a).length := by
      simp only [M, length_encPair]
    obtain ⟨h1, h2⟩ := vars_bound (A := C) (a := a) (M := M) (by omega)
    have := graph_bound V (lk π) M h1 (fun u hu => ⟨h2 u hu, h2 _ (lk_mem_of_homCheck hhom hu)⟩)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    nlinarith

end Up
