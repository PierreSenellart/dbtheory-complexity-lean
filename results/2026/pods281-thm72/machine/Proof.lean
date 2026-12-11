import Spec
import Proof.Correct

/-!
# Proof of Theorem 7.2

Following the paper (Appendix E.2), we reduce from (directed) Hamiltonian path, in the library's
version `Cslib.Complexity.DirHamPathAny` (no endpoints given). For a graph `G` with `n` distinct
declared vertices and `k = n - 1`:

* `D = {E(u, v) | (u, v) ∈ E(G)} ∪ {V(v) | v ∈ V(G)}`;
* `Q(x₀, …, x_k) ← E(x₀, x₁), …, E(x_{k-1}, x_k), V(x₀), …, V(x_k)`, an ACQ (path decomposition);
* `S = ∅`;
* threshold `n` (`k + 1`) for `V_elem` and `V^w_elem` (all weights `1`), and `2n - 1` (`2k + 1`)
  for `V_{Q,D}`.

The paper uses the `V` atoms only for `V_{Q,D}`; we use the same database and query in all three
cases. The `V` atoms make every bag of the path decomposition coverable by one atom also when
`n = 1`, and they make the instance a no-instance when `n = 0` (there are no `V`-facts).
-/

open Problem Cslib.Complexity Turing.MultiTapeTM Proof

namespace Proof

theorem isYes_red_iff (p : Param) (hp : p.schema = sigma) (th : ℕ → ℕ) (G : Graph) :
    IsYes p (red th G) ↔
      ∃ t ∈ answers (mkQuery (G.distinctVertices.length - 1)) (mkDb G),
        ((th (G.distinctVertices.length - 1) : ℕ) : ℝ) ≤
          delta p.vol (mkQuery (G.distinctVertices.length - 1)) (mkDb G) {t} := by
  unfold IsYes red
  simp only [hp, List.toFinset_nil, Finset.empty_union, List.not_mem_nil, false_imp_iff,
    implies_true, true_and, databaseOver_mkDb, cqOver_mkQuery, isACQ_mkQuery]
  push_cast
  rfl

theorem reduces_elem (p : Param) (hp : p.schema = sigma)
    (hd : ∀ q D t, delta p.vol q D {t} = (t.toFinset.card : ℝ)) :
    PolyTimeReducible encGraph Spec.enc DirHamPathAny {i | IsYes p i} := by
  refine ⟨red (fun k => k + 1), red_polyTime _ (by fun_prop), fun G => ?_⟩
  simp only [Set.mem_ofPred_eq, isYes_red_iff p hp, hd, Nat.cast_le, mem_answers_iff,
    mem_DirHamPathAny_iff']
  constructor
  · rintro ⟨t, hl, hc, hv, hn⟩
    exact ⟨t, ⟨hl, hc, hv⟩, by rw [List.toFinset_card_of_nodup hn, hl]⟩
  · rintro ⟨t, ⟨hl, hc, hv⟩, hcard⟩
    exact ⟨t, hl, hc, hv, length_le_card_toFinset_iff.mp (hl ▸ hcard)⟩

theorem reduces_qd :
    PolyTimeReducible encGraph Spec.enc DirHamPathAny {i | IsYes ⟨sigma, .qd⟩ i} := by
  refine ⟨red (fun k => 2 * k + 1), red_polyTime _ (by fun_prop), fun G => ?_⟩
  simp only [Set.mem_ofPred_eq, isYes_red_iff ⟨sigma, .qd⟩ rfl, delta, Finset.mem_singleton,
    Set.iUnion_iUnion_eq_left, Nat.cast_le, mem_DirHamPathAny_iff']
  constructor
  · rintro ⟨t, hl, hc, hv, hn⟩
    have ht : t ∈ answers _ (mkDb G) := (mem_answers_iff G _ t).mpr ⟨hl, hc, hv⟩
    exact ⟨t, ht, (ncard_betaQD_iff G ht).mpr hn⟩
  · rintro ⟨t, ht, hcard⟩
    obtain ⟨hl, hc, hv⟩ := (mem_answers_iff G _ t).mp ht
    exact ⟨t, hl, hc, hv, (ncard_betaQD_iff G ht).mp hcard⟩

end Proof

theorem main : MainStatement := by
  intro c
  cases c with
  | elem =>
    exact ⟨⟨sigma, .elem⟩, rfl, DirHamPathAny_npHard.trans
      (reduces_elem _ rfl fun q D t => by simp [delta, betaElem])⟩
  | elemW =>
    exact ⟨⟨sigma, .elemW fun _ => 1⟩, rfl, DirHamPathAny_npHard.trans
      (reduces_elem _ rfl fun q D t => by simp [delta, betaElem])⟩
  | qd =>
    exact ⟨⟨sigma, .qd⟩, rfl, DirHamPathAny_npHard.trans reduces_qd⟩
