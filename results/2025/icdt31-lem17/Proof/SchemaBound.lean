import Proof.SchemaSem

/-! # Boundedness of the schema versus lengths of valid label sequences -/

namespace Proof

open Problem

namespace Sch

variable {Λ : Type} {S : Sch Λ} {P : List Rule} {D : Database}

theorem F_chain (hS : S.Good P) (hD : IsDatabaseOver P D) : ∀ j d,
    (⟨S.nF, [d]⟩ : Atom) ∈ stage P D j → ∃ m < j, ∃ c : ℕ → ℕ, c 0 = d ∧
      (∀ i < m, (∃ ℓ, Lb S D (c i) ℓ) ∧ ∃ e, e 0 = c i ∧ e 1 = c (i + 1) ∧ IsPath S D e) ∧
      WinErr S D (c m)
  | 0, d, h => by simp [stage] at h
  | j + 1, d, h => by
    obtain ⟨e, he0, hpath, ⟨ℓ, hl, hF⟩ | hw⟩ := (F_stage_iff hS hD j d).mp h
    · obtain ⟨m, hm, c, hc0, hch, hwin⟩ := F_chain hS hD j (e 1) hF
      refine ⟨m + 1, by omega, fun i => if i = 0 then d else c (i - 1), by simp, ?_, ?_⟩
      · intro i hi
        rcases i with _ | i
        · exact ⟨⟨ℓ, by simpa using hl⟩, e, by simp [he0], by simp [hc0], hpath⟩
        · have := hch i (by omega)
          simpa using this
      · simpa using hwin
    · exact ⟨0, by omega, fun _ => d, rfl, by simp, ⟨e, he0, hpath, hw⟩⟩

theorem chain_F (hS : S.Good P) (hD : IsDatabaseOver P D) : ∀ m (c : ℕ → ℕ),
    (∀ i < m, (∃ ℓ, Lb S D (c i) ℓ) ∧ ∃ e, e 0 = c i ∧ e 1 = c (i + 1) ∧ IsPath S D e) →
    WinErr S D (c m) → (⟨S.nF, [c 0]⟩ : Atom) ∈ stage P D (m + 1)
  | 0, c, _, ⟨e, he, hp, h⟩ => (F_stage_iff hS hD 0 _).mpr ⟨e, he, hp, Or.inr h⟩
  | m + 1, c, hch, hw => by
    have ih := chain_F hS hD m (fun i => c (i + 1))
      (fun i hi => hch (i + 1) (by omega)) (by simpa using hw)
    obtain ⟨⟨ℓ, hl⟩, e, he0, he1, hp⟩ := hch 0 (by omega)
    refine (F_stage_iff hS hD (m + 1) _).mpr ⟨e, he0, hp, Or.inl ⟨ℓ, hl, ?_⟩⟩
    rw [he1]; exact ih

/-- **Bounded valid sequences give a bounded query.** -/
theorem bounded_of (hS : S.Good P) (N : ℕ) (hN : ∀ s n, S.Valid s n → n ≤ N) :
    Bounded P S.nG := by
  have hW := hS.hW
  have hne := hS.hne
  refine ⟨N + S.W + 2, fun D hD d hent => ?_⟩
  obtain ⟨k, hk⟩ := (entails_iff (safeMonadic hS) hD ((hS.isIDB _).mpr (Or.inl rfl)) d).mp hent
  rcases k with _ | k
  · simp [stage] at hk
  obtain ⟨e, he0, hpath, hcase⟩ := (G_stage_iff hS hD k d).mp hk
  by_cases hI : InitE S D d
  · obtain ⟨e', he', hp', hi⟩ := hI
    have : (⟨S.nG, [d]⟩ : Atom) ∈ stage P D 1 :=
      (G_stage_iff hS hD 0 d).mpr ⟨e', he', hp', Or.inr hi⟩
    exact stage_mono P D (by omega) this
  have hF : (⟨S.nF, [d]⟩ : Atom) ∈ stage P D k := by
    rcases hcase with h | h
    · exact h
    · exact absurd ⟨e, he0, hpath, h⟩ hI
  obtain ⟨m, -, c, hc0, hch, hwin⟩ := F_chain hS hD k d hF
  classical
  have hex : ∃ i, i ≤ m ∧ WinErr S D (c i) := ⟨m, le_refl _, hwin⟩
  set i0 := Nat.find hex with hi0
  have hi0m : i0 ≤ m := (Nat.find_spec hex).1
  have hlt : i0 ≤ N + S.W := by
    by_contra hcon
    push_neg at hcon
    let s : ℕ → Λ := fun i =>
      if h : ∃ ℓ, Lb S D (c i) ℓ then Classical.choose h else Classical.arbitrary Λ
    have hs : ∀ i < m, Lb S D (c i) (s i) := by
      intro i hi
      have h := (hch i hi).1
      simp only [s, dif_pos h]
      exact Classical.choose_spec h
    have hnx : ∀ i < m, Nx S D (c i) (c (i + 1)) := by
      intro i hi
      obtain ⟨-, e, he0, he1, hp⟩ := hch i hi
      have := hp 0 (by omega)
      rwa [he0, he1] at this
    have hval : S.Valid s i0 := by
      refine ⟨fun k hk hkW hie => hI ⟨c, hc0, fun i hi => hnx i (by omega),
        k, hkW, s k, hie, hs k (by omega)⟩, fun j hj herr => ?_⟩
      have hwj : WinErr S D (c j) := ⟨fun t => c (j + t), by simp,
        fun t ht => by simpa [Nat.add_assoc] using hnx (j + t) (by omega),
        _, _, _, _, herr, by simpa using hs j (by omega), hs (j + 1) (by omega),
        hs (j + 2) (by omega), hs (j + S.W) (by omega)⟩
      exact Nat.find_min hex (show j < i0 by omega) ⟨by omega, hwj⟩
    have := hN s i0 hval
    omega
  have hF' : (⟨S.nF, [d]⟩ : Atom) ∈ stage P D (i0 + 1) := by
    rw [← hc0]
    exact chain_F hS hD i0 c (fun i hi => hch i (by omega)) (Nat.find_spec hex).2
  have hF'' := stage_mono P D (show i0 + 1 ≤ N + S.W + 1 by omega) hF'
  exact (G_stage_iff hS hD (N + S.W + 1) d).mpr ⟨e, he0, hpath, Or.inl hF''⟩

section Unbounded

variable (S) in
/-- The path database labelled by `lab` on `0, …, n`. -/
def pathDB (n : ℕ) (lab : ℕ → Λ) : Database :=
  (Finset.range n).image (fun i => (⟨S.nN, [i, i + 1]⟩ : Atom)) ∪
    (Finset.range (n + 1)).image (fun i => (⟨S.q (lab i), [i]⟩ : Atom))

theorem nx_pathDB (hS : S.Good P) {n : ℕ} {lab : ℕ → Λ} (e e' : ℕ) :
    Nx S (S.pathDB n lab) e e' ↔ e < n ∧ e' = e + 1 := by
  simp only [Nx, pathDB, Finset.mem_union, Finset.mem_image, Finset.mem_range, Atom.mk.injEq,
    List.cons.injEq, and_true]
  constructor
  · rintro (⟨i, hi, -, rfl, rfl⟩ | ⟨i, -, h, -⟩)
    · exact ⟨hi, rfl⟩
    · exact absurd h (hS.hqN _)
  · rintro ⟨h, rfl⟩
    exact Or.inl ⟨e, h, by simp⟩

theorem lb_pathDB (hS : S.Good P) {n : ℕ} {lab : ℕ → Λ} (e : ℕ) (ℓ : Λ) :
    Lb S (S.pathDB n lab) e ℓ ↔ e ≤ n ∧ ℓ = lab e := by
  simp only [Lb, pathDB, Finset.mem_union, Finset.mem_image, Finset.mem_range, Atom.mk.injEq,
    List.cons.injEq, and_true]
  constructor
  · rintro (⟨i, -, h, -⟩ | ⟨i, hi, h, rfl⟩)
    · exact absurd h.symm (hS.hqN _)
    · exact ⟨by omega, hS.hq h.symm⟩
  · rintro ⟨h, rfl⟩
    exact Or.inr ⟨e, by omega, rfl, rfl⟩

theorem isPath_pathDB (hS : S.Good P) {n : ℕ} {lab : ℕ → Λ} {e : ℕ → ℕ}
    (h : IsPath S (S.pathDB n lab) e) : e 0 + S.W ≤ n ∧ ∀ t ≤ S.W, e t = e 0 + t := by
  have key : ∀ t ≤ S.W, e t = e 0 + t ∧ (t < S.W → e t < n) := by
    intro t ht
    induction t with
    | zero => exact ⟨rfl, fun h0 => ((nx_pathDB hS _ _).mp (h 0 h0)).1⟩
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have := (nx_pathDB hS _ _).mp (h t (by omega))
      refine ⟨by omega, fun ht' => ((nx_pathDB hS _ _).mp (h (t + 1) ht')).1⟩
  have hW := hS.hW
  have h1 := (key (S.W - 1) (by omega))
  have h2 := h1.2 (by omega)
  refine ⟨by omega, fun t ht => (key t ht).1⟩

theorem isPath_pathDB_of (hS : S.Good P) {n : ℕ} {lab : ℕ → Λ} (i : ℕ) (hi : i + S.W ≤ n) :
    IsPath S (S.pathDB n lab) (fun t => i + t) := fun t ht =>
  (nx_pathDB hS _ _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem isDatabaseOver_pathDB (hS : S.Good P) (n : ℕ) (lab : ℕ → Λ) :
    IsDatabaseOver P (S.pathDB n lab) := by
  have hW := hS.hW
  intro a ha
  simp only [pathDB, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · have hp : (⟨S.nN, [S.x 0, S.x 1]⟩ : Atom) ∈ S.gfR.body := by
      simp only [gfR]
      exact List.mem_append_left _ ((hS.hpath _).mpr ⟨0, by omega, rfl⟩)
    have hgf : S.gfR ∈ P := (hS.hP _).mpr (Or.inl rfl)
    refine ⟨⟨⟨_, hgf, _, hp, rfl⟩, fun h => ?_⟩, ⟨S.nN, [S.x 0, S.x 1]⟩, ?_, rfl, rfl⟩
    · rcases (hS.isIDB _).mp h with h | h
      · exact hS.hNG h
      · exact hS.hNF h
    · simp only [programAtoms, List.mem_flatMap]
      exact ⟨_, hgf, List.mem_cons_of_mem _ hp⟩
  · have hp : (⟨S.q (lab i), [S.x 0]⟩ : Atom) ∈ (S.chR (lab i)).body := by simp [chR]
    have hch : S.chR (lab i) ∈ P := (hS.hP _).mpr (Or.inr (Or.inl ⟨_, rfl⟩))
    refine ⟨⟨⟨_, hch, _, hp, rfl⟩, fun h => ?_⟩, ⟨S.q (lab i), [S.x 0]⟩, ?_, rfl, rfl⟩
    · rcases (hS.isIDB _).mp h with h | h
      · exact hS.hqG _ h
      · exact hS.hqF _ h
    · simp only [programAtoms, List.mem_flatMap]
      exact ⟨_, hch, List.mem_cons_of_mem _ hp⟩

/-- **Arbitrarily long valid sequences, each closed by a wrong window, give an unbounded
query.** -/
theorem not_bounded_of (hS : S.Good P)
    (h : ∀ N, ∃ s n d', S.Valid s n ∧ N < n ∧ S.W ≤ n ∧
      S.Err (s (n - S.W)) (s (n - S.W + 1)) (s (n - S.W + 2)) d') :
    ¬ Bounded P S.nG := by
  have hW := hS.hW
  rintro ⟨N₀, hB⟩
  obtain ⟨s, n, d', hval, hn, hWn, herr⟩ := h (N₀ + S.W + 2)
  let lab : ℕ → Λ := fun i => if i < n then s i else d'
  let D := S.pathDB n lab
  have hD : IsDatabaseOver P D := isDatabaseOver_pathDB hS n lab
  -- window errors only at `n - W`
  have hwin : ∀ i, WinErr S D i → i = n - S.W := by
    rintro i ⟨e, rfl, hp, a, b, c, d, hE, ha, hb, hc, hd⟩
    obtain ⟨hlen, he⟩ := isPath_pathDB hS hp
    rw [lb_pathDB hS] at ha hb hc hd
    by_contra hne
    have hlt : e 0 + S.W < n := by omega
    rw [he 1 (by omega)] at hb
    rw [he 2 (by omega)] at hc
    rw [he S.W le_rfl] at hd
    have := hval.2 (e 0) hlt
    simp only [lab, if_pos (show e 0 < n by omega), if_pos (show e 0 + 1 < n by omega),
      if_pos (show e 0 + 2 < n by omega), if_pos hlt] at ha hb hc hd
    rw [← ha.2, ← hb.2, ← hc.2, ← hd.2] at this
    exact this hE
  have hinit : ¬ InitE S D 0 := by
    rintro ⟨e, he0, hp, k, hk, ℓ, hie, hl⟩
    obtain ⟨-, he⟩ := isPath_pathDB hS hp
    rw [lb_pathDB hS, he k (by omega), he0, zero_add] at hl
    simp only [lab, if_pos (show k < n by omega)] at hl
    exact hval.1 k (by omega) hk (hl.2 ▸ hie)
  -- lower bound on the stage of `F(i)`
  have hlow : ∀ k i, (⟨S.nF, [i]⟩ : Atom) ∈ stage P D k → i + S.W ≤ n ∧ n - S.W - i < k := by
    intro k
    induction k with
    | zero => intro i h; simp [stage] at h
    | succ k ih =>
      intro i h
      obtain ⟨e, rfl, hp, ⟨ℓ, -, hF⟩ | hw⟩ := (F_stage_iff hS hD k _).mp h
      · obtain ⟨hlen, he⟩ := isPath_pathDB hS hp
        have := ih _ hF
        rw [he 1 (by omega)] at this
        exact ⟨hlen, by omega⟩
      · obtain ⟨hlen, -⟩ := isPath_pathDB hS hp
        have := hwin _ ⟨e, rfl, hp, hw⟩
        exact ⟨hlen, by omega⟩
  -- the goal is entailed at `0`
  have hF0 : (⟨S.nF, [0]⟩ : Atom) ∈ stage P D (n - S.W + 1) := by
    have := chain_F hS hD (n - S.W) (fun t => t) (fun i hi =>
      ⟨⟨lab i, (lb_pathDB hS _ _).mpr ⟨by omega, rfl⟩⟩, fun t => i + t, by simp, by simp,
        isPath_pathDB_of hS i (by omega)⟩)
      ⟨fun t => n - S.W + t, by simp, isPath_pathDB_of hS _ (by omega), _, _, _, _, herr,
        (lb_pathDB hS _ _).mpr ⟨by dsimp only; omega, by simp [lab]; omega⟩,
        (lb_pathDB hS _ _).mpr ⟨by dsimp only; omega, by simp [lab]; omega⟩,
        (lb_pathDB hS _ _).mpr ⟨by dsimp only; omega, by simp [lab]; omega⟩,
        (lb_pathDB hS _ _).mpr ⟨by dsimp only; omega, by simp [lab]; omega⟩⟩
    simpa using this
  have hG : (⟨S.nG, [0]⟩ : Atom) ∈ stage P D (n - S.W + 2) :=
    (G_stage_iff hS hD _ 0).mpr ⟨fun t => t, rfl,
      by simpa using isPath_pathDB_of (lab := lab) hS 0 (by omega), Or.inl hF0⟩
  have hent : Entails P D S.nG 0 :=
    (entails_iff (safeMonadic hS) hD ((hS.isIDB _).mpr (Or.inl rfl)) 0).mpr ⟨_, hG⟩
  have hst := hB D hD 0 hent
  rcases N₀ with _ | N₀
  · simp [stage] at hst
  obtain ⟨e, he0, hp, hF | hi⟩ := (G_stage_iff hS hD N₀ 0).mp hst
  · have := (hlow _ _ hF).2
    omega
  · exact hinit ⟨e, he0, hp, hi⟩

end Unbounded

end Sch

end Proof
