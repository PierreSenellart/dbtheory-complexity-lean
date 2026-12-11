import Proof.Complete

/-! Size bounds for the certificates. -/

namespace PT

open Problem Turing.MultiTapeTM

variable {δ : Type}

theorem encList_le_of_forall (e : δ ↪ List Bool) (l : List δ) (K : ℕ)
    (h : ∀ x ∈ l, (e x).length ≤ K) : (encList e l).length ≤ l.length * (2 * K + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    nlinarith

theorem le_encList_of_mem (e : δ ↪ List Bool) {l : List δ} {x : δ} (hx : x ∈ l) :
    (e x).length ≤ (encList e l).length := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  rw [encList_append, encList_cons]
  simp only [List.length_append, length_frame]
  omega

theorem encList_infix (e : δ ↪ List Bool) {l₁ l₂ : List δ} (h : l₁ <:+: l₂) :
    (encList e l₁).length ≤ (encList e l₂).length := by
  obtain ⟨s, t, rfl⟩ := h
  simp only [encList_append, List.length_append]
  omega

theorem length_le_encList (e : δ ↪ List Bool) (l : List δ) : l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons x l ih => rw [encList_cons]; simp only [List.length_append, length_frame,
      List.length_cons]; omega

theorem length_encTok (q : Tok) : (encTok q).length = 2 * Nat.size q.1 + 1 + Nat.size q.2 := by
  simp [length_encPair, encNat_apply, Nat.size_eq_bits_len]

theorem size_le_of_mem {L : List Tok} {q : Tok} (hq : q ∈ L) :
    Nat.size q.1 ≤ (encList encTok L).length ∧ Nat.size q.2 ≤ (encList encTok L).length := by
  have := le_encList_of_mem encTok hq
  rw [length_encTok] at this
  omega

theorem infix_flatMap_of_mem {ε : Type} {l : List δ} {x : δ} (f : δ → List ε) (hx : x ∈ l) :
    f x <:+: l.flatMap f := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  exact ⟨s.flatMap f, t.flatMap f, by simp⟩

/-- Where the tokens of an instantiated pattern come from. -/
theorem provenance {σ : Pattern} (hσ : IsTreePattern σ) (β : Valuation) {l : PLabel} {k : ℕ}
    (h : (l, k) ∈ gtoks σ) :
    match l with
    | .sym a => (a, k) ∈ gtoks (σ.inst β)
    | .nvar x => (β.node x, k) ∈ gtoks (σ.inst β)
    | .tvar X => k = 0 ∧ gtoks (β.tree X) <:+: gtoks (σ.inst β) := by
  have hi := infix_flatMap_of_mem (instTokP β) h
  rw [← inst_toks β hσ] at hi
  cases l with
  | sym a => exact hi.subset (by simp [instTokP])
  | nvar x => exact hi.subset (by simp [instTokP])
  | tvar X => exact ⟨(isTreePattern_iff σ).1 hσ _ h rfl, hi⟩

theorem length_gtoks_le_inst {σ : Pattern} (hσ : IsTreePattern σ) (β : Valuation) :
    (gtoks σ).length ≤ (gtoks (σ.inst β)).length := by
  rw [inst_toks β hσ, List.length_flatMap]
  have : ∀ q : PLabel × ℕ, 1 ≤ (instTokP β q).length := by
    rintro ⟨l, k⟩
    cases l with
    | sym a => simp [instTokP]
    | nvar x => simp [instTokP]
    | tvar X =>
      simp only [instTokP]
      exact List.length_pos_iff.2 (gtoks_ne_nil _)
  induction gtoks σ with
  | nil => simp
  | cons q l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := this q; omega

theorem size_le_self' (n : ℕ) : Nat.size n ≤ n := Spec.size_le_self n

/-- Bound on the tokens of an encoded renamed pattern. -/
theorem ptoks_bound {σ : Pattern} (hσ : IsTreePattern σ) (β : Valuation) (L : List PLabel)
    (E : ℕ) (hL : L.length ≤ E) (hvars : ∀ l ∈ σ.labels, l.IsVar → l ∈ L)
    (hS : (encList encTok (gtoks (σ.inst β))).length ≤ E) :
    (encList encPTok (ptoks (omap (ren L) σ))).length ≤ E * (2 * (3 * E + 11) + 1) := by
  have hlen : (ptoks (omap (ren L) σ)).length ≤ E := by
    rw [ptoks, List.length_map, gtoks_omap, List.length_map]
    have := length_gtoks_le_inst hσ β
    have := length_le_encList encTok (gtoks (σ.inst β))
    omega
  refine (encList_le_of_forall _ _ (3 * E + 11) ?_).trans (Nat.mul_le_mul_right _ hlen)
  intro q hq
  simp only [ptoks, gtoks_omap, List.map_map, List.mem_map, Function.comp_apply] at hq
  obtain ⟨⟨l, k⟩, hlk, rfl⟩ := hq
  have hp := provenance hσ β hlk
  have hlab : l ∈ σ.labels := by rw [labels_eq]; exact List.mem_map.2 ⟨_, hlk, rfl⟩
  simp only [length_encPair, encNat_apply, Nat.size_eq_bits_len]
  have s2 := size_le_self' 2
  have s1 := size_le_self' 1
  cases l with
  | sym a =>
    have h1 := size_le_of_mem hp
    simp only at h1
    simp only [ren, encL]
    simp
    omega
  | nvar x =>
    have h1 := size_le_of_mem hp
    simp only at h1
    have hlt := List.idxOf_lt_length_iff.2 (hvars _ hlab trivial)
    have := size_le_self' (List.idxOf (PLabel.nvar x) L)
    simp only [ren, encL]
    simp
    omega
  | tvar X =>
    obtain ⟨rfl, -⟩ := hp
    have hlt := List.idxOf_lt_length_iff.2 (hvars _ hlab trivial)
    have := size_le_self' (List.idxOf (PLabel.tvar X) L)
    simp only [ren, encL]
    simp
    omega


theorem valOf_bound {σ : Pattern} (hσ : IsTreePattern σ) (β : Valuation) (E : ℕ)
    (hL : σ.labels.length ≤ E) (hS : (encList encTok (gtoks (σ.inst β))).length ≤ E) :
    (encVal (valOf σ.labels β)).length ≤
      2 * (E * (2 * (3 * E + 1) + 1)) + 1 + E * (2 * (3 * E + 4) + 1) := by
  rw [length_encPair]
  simp only [valOf]
  have h1 : (encList (encPair encNat encNat)
      ((List.range σ.labels.length).map (fun y => (y, (γv σ.labels β).node y)))).length ≤
      E * (2 * (3 * E + 1) + 1) := by
    refine (encList_le_of_forall _ _ (3 * E + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hL))
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    simp only [length_encPair, encNat_apply, Nat.size_eq_bits_len]
    have := size_le_self' y
    have hv : Nat.size ((γv σ.labels β).node y) ≤ E := by
      simp only [γv]
      split
      · rename_i x hx
        have hmem : PLabel.nvar x ∈ σ.labels := List.mem_of_getElem? hx
        rw [labels_eq] at hmem
        obtain ⟨⟨l, k⟩, hlk, rfl⟩ := List.mem_map.1 hmem
        have hp := provenance hσ β hlk
        have := (size_le_of_mem hp).1
        simp only at this
        omega
      · simp
    omega
  have h2 : (encList (encPair encNat (encList encTok))
      ((List.range σ.labels.length).map (fun y => (y, gtoks ((γv σ.labels β).tree y))))).length ≤
      E * (2 * (3 * E + 4) + 1) := by
    refine (encList_le_of_forall _ _ (3 * E + 4) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hL))
    intro q hq
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    simp only [length_encPair, encNat_apply, Nat.size_eq_bits_len]
    have := size_le_self' y
    have hv : (encList encTok (gtoks ((γv σ.labels β).tree y))).length ≤ E + 3 := by
      simp only [γv]
      split
      · rename_i X hX
        have hmem : PLabel.tvar X ∈ σ.labels := List.mem_of_getElem? hX
        rw [labels_eq] at hmem
        obtain ⟨⟨l, k⟩, hlk, rfl⟩ := List.mem_map.1 hmem
        have hp := provenance hσ β hlk
        have := encList_infix encTok hp.2
        omega
      · simp [gtoks_node, encList_cons, length_encTok]
    omega
  omega

/-- The size of the certificate of a pair. -/
theorem mkCert_bound {ρ : Transformation} (hρ : ρ.IsValid) {t t' : OTree ℕ} {β : Valuation}
    {A B : List Tok} (hA : gtoks t = A ++ gtoks (ρ.body.inst β) ++ B)
    (h2 : gtoks t' = A ++ gtoks (ρ.head.inst β) ++ B) :
    (encCert (mkCert ρ A B β)).length ≤
      200 * ((encList encTok (gtoks t)).length + (encList encTok (gtoks t')).length + 1) ^ 2 := by
  set E₁ := (encList encTok (gtoks t)).length
  set E₂ := (encList encTok (gtoks t')).length
  set E := E₁ + E₂
  have hS : (encList encTok (gtoks (ρ.body.inst β))).length ≤ E₁ :=
    encList_infix encTok ⟨A, B, hA.symm⟩
  have hS' : (encList encTok (gtoks (ρ.head.inst β))).length ≤ E₂ :=
    encList_infix encTok ⟨A, B, h2.symm⟩
  have hAB : (encList encTok A).length + (encList encTok B).length ≤ E₁ := by
    simp only [E₁, hA, encList_append, List.length_append]
    omega
  have hL : ρ.body.labels.length ≤ E₁ := by
    rw [labels_eq, List.length_map]
    have := length_gtoks_le_inst hρ.1 β
    have := length_le_encList encTok (gtoks (ρ.body.inst β))
    omega
  have hPb := ptoks_bound hρ.1 β ρ.body.labels E (by omega) (fun l hl _ => hl) (by omega)
  have hPh := ptoks_bound hρ.2.1 β ρ.body.labels E (by omega) (fun l hl hv => hρ.2.2 l hl hv)
    (by omega)
  have hV := valOf_bound hρ.1 β E (by omega) (by omega)
  rw [length_encPair] at hV
  simp only [mkCert, encRhoN, renRho, length_encPair]
  have hE1 : E₁ ≤ E := by omega
  have hsq : (E + 1) ^ 2 = E * E + 2 * E + 1 := by ring
  rw [hsq]
  nlinarith

end PT
