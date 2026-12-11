import Proof.Gadget

/-!
# The concrete database

Nodes of the gadget database are encoded injectively as natural numbers with `Nat.pair`, and
letters by their index. The concrete database is the image of the abstract one; walks and
resilience transfer along this injective encoding.
-/

namespace Proof

open Problem

set_option linter.unusedSectionVars false

/-- Injective encoding of the nodes as natural numbers. -/
def code : GNode → ℕ
  | .inN (.inl a) k => Nat.pair 0 (Nat.pair a k)
  | .inN (.inr (j, ℓ)) k => Nat.pair 1 (Nat.pair j (Nat.pair ℓ.val k))
  | .tail (.inl a) => Nat.pair 2 a
  | .tail (.inr (j, t)) => Nat.pair 3 (Nat.pair j t.val)
  | .head (j, h) => Nat.pair 4 (Nat.pair j h.val)
  | .outN (j, o) k => Nat.pair 5 (Nat.pair j (Nat.pair o.val k))

theorem code_injective : Function.Injective code := by
  intro n n' h
  rcases n with ⟨a | ⟨j, ℓ⟩, k⟩ | (a | ⟨j, t⟩) | ⟨j, h⟩ | ⟨⟨j, o⟩, k⟩ <;>
  rcases n' with ⟨a' | ⟨j', ℓ'⟩, k'⟩ | (a' | ⟨j', t'⟩) | ⟨j', h'⟩ | ⟨⟨j', o'⟩, k'⟩ <;>
  simp_all [code, Nat.pair_eq_pair, Fin.ext_iff]

/-- Encoding of a fact. -/
def codeF {n : ℕ} (f : GNode × Fin n × GNode) : Fact := (code f.1, f.2.1.val, code f.2.2)

theorem codeF_injective {n : ℕ} : Function.Injective (codeF (n := n)) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [codeF, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [code_injective h1, Fin.ext h2, code_injective h3]

/-! ### Transfer of walks -/

theorem walkFrom_mono {D D' : Finset Fact} (h : D ⊆ D') :
    ∀ {u : ℕ} {w : List ℕ}, WalkFrom D u w → WalkFrom D' u w
  | _, [], _ => trivial
  | _, _ :: _, ⟨v, hv, hw⟩ => ⟨v, h hv, walkFrom_mono h hw⟩

theorem walk_transfer_fwd {n : ℕ} (G : Finset (GNode × Fin n × GNode)) :
    ∀ {u : GNode} {w : List (Fin n)}, WalkA (↑G : Set _) u w →
      WalkFrom (G.image codeF) (code u) (w.map Fin.val)
  | _, [], _ => trivial
  | _, _ :: _, ⟨v, hv, hw⟩ =>
    ⟨code v, Finset.mem_image.mpr ⟨_, hv, rfl⟩, walk_transfer_fwd G hw⟩

theorem walk_transfer_bwd {n : ℕ} (G : Finset (GNode × Fin n × GNode)) :
    ∀ (w : List (Fin n)) (u : ℕ), WalkFrom (G.image codeF) u (w.map Fin.val) → w ≠ [] →
      ∃ v, code v = u ∧ WalkA (↑G : Set _) v w
  | [], _, _, hne => absurd rfl hne
  | a :: w, u, ⟨v, hv, hw⟩, _ => by
    obtain ⟨⟨n₁, b, n₂⟩, hf, he⟩ := Finset.mem_image.mp hv
    simp only [codeF, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    have hb : b = a := Fin.ext h2
    subst hb
    refine ⟨n₁, h1, n₂, hf, ?_⟩
    by_cases hwe : w = []
    · subst hwe; trivial
    obtain ⟨v', hv', hw'⟩ := walk_transfer_bwd G w v hw hwe
    rw [← h3] at hv'
    rwa [← code_injective hv']

/-! ### Transfer of resilience -/

/-- Resilience of the image of an abstract database. -/
theorem resilienceAtMost_image_iff {n : ℕ} {L : Set (List (Fin n))} (hnil : [] ∉ L)
    (FA : Finset (GNode × Fin n × GNode)) (k : ℕ) :
    ResilienceAtMost L (FA.image codeF) k ↔
      ∃ D : Finset (GNode × Fin n × GNode), D ⊆ FA ∧ D.card ≤ k ∧
        ∀ u w, w ∈ L → ¬ WalkA ((FA \ D : Finset _) : Set (GNode × Fin n × GNode)) u w := by
  classical
  constructor
  · rintro ⟨D', hD'sub, hD'card, hsat⟩
    refine ⟨FA.filter (fun f => codeF f ∈ D'), Finset.filter_subset _ _, ?_, ?_⟩
    · refine le_trans ?_ hD'card
      refine Finset.card_le_card_of_injOn codeF (fun f hf => (Finset.mem_filter.mp hf).2) ?_
      exact codeF_injective.injOn
    · intro u w hw hwalk
      apply hsat
      refine ⟨w, hw, code u, walkFrom_mono ?_ (walk_transfer_fwd _ hwalk)⟩
      intro c hc
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hc
      simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hf
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hf.1, hf.2 hf.1⟩
  · rintro ⟨D, hDsub, hDcard, hno⟩
    refine ⟨D.image codeF, Finset.image_subset_image hDsub, Finset.card_image_le.trans hDcard, ?_⟩
    rintro ⟨w, hw, u, hwalk⟩
    rw [← Finset.image_sdiff_of_injOn codeF_injective.injOn hDsub] at hwalk
    have hne : w ≠ [] := by rintro rfl; exact hnil hw
    obtain ⟨v, _, hv⟩ := walk_transfer_bwd _ w u hwalk hne
    exact hno v w hw hv

end Proof
