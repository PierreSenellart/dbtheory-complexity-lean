import Proof.Hard.Names

/-!
# Paths: walks, cores, compression
-/

set_option linter.unusedSimpArgs false

namespace Hard

open Problem

theorem mem_pathF {m : ℕ} {α : Atom} : α ∈ pathF m ↔ ∃ i < m, α = (sR, [pi i, pi (i + 1)]) := by
  simp [pathF, eq_comm]

theorem renameAtom_pair (h : ℕ → ℕ) (s u v : ℕ) :
    renameAtom h (s, [u, v]) = (s, [h u, h v]) := by
  simp [renameAtom]

/-- A homomorphic image of a path with `n ≥ 1` edges into a structure whose `R`-facts form a
path with `m` edges is a shifted copy. -/
theorem path_walk {h : ℕ → ℕ} {J : Finset Atom} {n m : ℕ}
    (hJ : ∀ β ∈ J, β.1 = sR → ∃ e < m, β = (sR, [pi e, pi (e + 1)]))
    (hh : ∀ α ∈ pathF n, renameAtom h α ∈ J) (hn : 1 ≤ n) :
    ∃ j0, j0 + n ≤ m ∧ ∀ i ≤ n, h (pi i) = pi (j0 + i) := by
  have edge : ∀ i < n, ∃ e < m, h (pi i) = pi e ∧ h (pi (i + 1)) = pi (e + 1) := by
    intro i hi
    have := hh _ (mem_pathF.mpr ⟨i, hi, rfl⟩)
    rw [renameAtom_pair] at this
    obtain ⟨e, he, heq⟩ := hJ _ this rfl
    simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at heq
    exact ⟨e, he, heq.1, heq.2⟩
  obtain ⟨j0, hj0, h0, -⟩ := edge 0 hn
  have key : ∀ i ≤ n, h (pi i) = pi (j0 + i) := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      obtain ⟨e, -, he1, he2⟩ := edge i (by omega)
      have := ih (by omega)
      rw [he1] at this
      have := pi_inj this
      rw [he2, this]; ring_nf
  refine ⟨j0, ?_, key⟩
  obtain ⟨e, he, he1, -⟩ := edge (n - 1) (by omega)
  rw [key (n - 1) (by omega)] at he1
  have := pi_inj he1
  omega

/-- No homomorphism from a path with `n` edges into one with fewer edges. -/
theorem path_noHom {h : ℕ → ℕ} {J : Finset Atom} {n m : ℕ}
    (hJ : ∀ β ∈ J, β.1 = sR → ∃ e < m, β = (sR, [pi e, pi (e + 1)]))
    (hh : ∀ α ∈ pathF n, renameAtom h α ∈ J) (hn : 1 ≤ n) : n ≤ m := by
  obtain ⟨j0, hj, -⟩ := path_walk hJ hh hn
  omega

theorem pathF_sym {m : ℕ} {α : Atom} (h : α ∈ pathF m) : α.1 = sR := by
  obtain ⟨i, -, rfl⟩ := mem_pathF.mp h; rfl

theorem adom_pathF {n : ℕ} (hn : 1 ≤ n) {v : ℕ} :
    v ∈ adom (pathF n).toFinset ↔ ∃ i ≤ n, v = pi i := by
  constructor
  · rintro ⟨α, hα, hv⟩
    rw [List.mem_toFinset, mem_pathF] at hα
    obtain ⟨i, hi, rfl⟩ := hα
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i + 1, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_or_ge i n with h | h
    · exact ⟨_, List.mem_toFinset.mpr (mem_pathF.mpr ⟨i, h, rfl⟩), by simp⟩
    · have : i = n := by omega
      subst this
      exact ⟨_, List.mem_toFinset.mpr (mem_pathF.mpr ⟨i - 1, by omega, rfl⟩), by
        simp; right; congr 1; omega⟩

/-- A path is a core. -/
theorem pathF_core (n : ℕ) : IsCoreExample (pathF n).toFinset [] := by
  intro h hh v hv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; obtain ⟨α, hα, -⟩ := hv; simp [pathF] at hα
  have hJ : ∀ β ∈ (pathF n).toFinset, β.1 = sR → ∃ e < n, β = (sR, [pi e, pi (e + 1)]) := by
    intro β hβ _; exact mem_pathF.mp (List.mem_toFinset.mp hβ)
  have hh' : ∀ α ∈ pathF n, renameAtom h α ∈ (pathF n).toFinset := fun α hα =>
    hh.1 α (List.mem_toFinset.mpr hα)
  obtain ⟨j0, hj0, hk⟩ := path_walk hJ hh' hn
  have : j0 = 0 := by omega
  subst this
  obtain ⟨i, hi, rfl⟩ := (adom_pathF hn).mp hv
  exact ⟨pi i, (adom_pathF hn).mpr ⟨i, hi, rfl⟩, by simpa using hk i hi⟩

theorem pathF_nodup (m : ℕ) : (pathF m).Nodup := by
  unfold pathF
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro i _ j _ h
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at h
  exact pi_inj h.1

theorem card_pathF (m : ℕ) : (pathF m).toFinset.card = m := by
  rw [List.toFinset_card_of_nodup (pathF_nodup m)]; simp [pathF]

/-- Inverse of `pi`. -/
noncomputable def piInv (w : ℕ) : ℕ := (Spec.binDigits w).length

theorem piInv_pi (i : ℕ) : piInv (pi i) = i := by
  simp [piInv, pi, binDigits_nm]

/-- Compression: `R`-atoms sent onto path edges by `h` can be sent into a path with as many
edges as there are atoms. -/
theorem path_compress {h : ℕ → ℕ} (S : Finset Atom) {m : ℕ}
    (hS : ∀ α ∈ S, ∃ u v e, α = (sR, [u, v]) ∧ h u = pi e ∧ h v = pi (e + 1))
    (hcard : S.card ≤ m) :
    ∃ g : ℕ → ℕ, (∀ u, g u = pi ((((S.image fun α => piInv (h (α.2.headD 0))).filter
        (· < piInv (h u))).card))) ∧ ∀ α ∈ S, renameAtom g α ∈ pathF m := by
  classical
  let E : Finset ℕ := S.image fun α => piInv (h (α.2.headD 0))
  let c : ℕ → ℕ := fun i => (E.filter (· < i)).card
  refine ⟨fun u => pi (c (piInv (h u))), fun u => rfl, ?_⟩
  intro α hα
  obtain ⟨u, v, e, rfl, hu, hv⟩ := hS α hα
  rw [renameAtom_pair, mem_pathF]
  have heE : e ∈ E := by
    simp only [E, Finset.mem_image]
    exact ⟨_, hα, by simp [hu, piInv_pi]⟩
  have hcu : c (piInv (h u)) = c e := by rw [hu, piInv_pi]
  have hcv : c (piInv (h v)) = c e + 1 := by
    rw [hv, piInv_pi]
    simp only [c]
    have : E.filter (· < e + 1) = insert e (E.filter (· < e)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hj, hj'⟩
        rcases Nat.lt_or_ge j e with h1 | h1
        · exact Or.inr ⟨hj, h1⟩
        · exact Or.inl (by omega)
      · rintro (rfl | ⟨hj, hj'⟩)
        · exact ⟨heE, by omega⟩
        · exact ⟨hj, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  have hlt : c e < E.card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have := hsub heE
    simp at this
  have hEcard : E.card ≤ S.card := Finset.card_image_le
  refine ⟨c e, by omega, ?_⟩
  rw [hcu, hcv]

end Hard
