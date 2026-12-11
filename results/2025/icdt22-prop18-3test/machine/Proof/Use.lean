import Problem

/-!
# The use principle for oracle codes

A converging computation of an oracle code only consults finitely many oracle values: if
`v ∈ c.eval Ω n`, there is a finite set `S` of oracle queries `(l, I, O, m)` such that every
oracle family agreeing with `Ω` on `S` yields the same output.
-/

namespace Proof

open Problem

/-- Oracle queries: the oracle name `(l, I, O)` and the argument `m`. -/
abbrev Query : Type := ℕ × Finset ℕ × Finset ℕ × ℕ

/-- Oracle families. -/
abbrev Oracles : Type := ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ

/-- `Ω'` agrees with `Ω` on the queries of `S`. -/
def Agree (S : Set Query) (Ω Ω' : Oracles) : Prop :=
  ∀ q ∈ S, Ω' q.1 q.2.1 q.2.2.1 q.2.2.2 = Ω q.1 q.2.1 q.2.2.1 q.2.2.2

theorem Agree.mono {S T : Set Query} {Ω Ω' : Oracles} (h : Agree T Ω Ω') (hST : S ⊆ T) :
    Agree S Ω Ω' := fun q hq => h q (hST hq)

/-- The property of a converging computation `v ∈ P Ω` that it only depends on finitely many
oracle values. -/
def FinUse (Ω : Oracles) (P : Oracles → Part ℕ) (v : ℕ) : Prop :=
  ∃ S : Set Query, S.Finite ∧ ∀ Ω', Agree S Ω Ω' → v ∈ P Ω'

theorem finUse_const {Ω : Oracles} {p : Part ℕ} {v : ℕ} (h : v ∈ p) :
    FinUse Ω (fun _ => p) v :=
  ⟨∅, Set.finite_empty, fun _ _ => h⟩

theorem finUse_bind {Ω : Oracles} {P : Oracles → Part ℕ} {F : Oracles → ℕ → Part ℕ} {v : ℕ}
    (h : v ∈ (P Ω).bind (F Ω))
    (hP : ∀ a, a ∈ P Ω → FinUse Ω P a) (hF : ∀ a w, w ∈ F Ω a → FinUse Ω (fun Ω => F Ω a) w) :
    FinUse Ω (fun Ω => (P Ω).bind (F Ω)) v := by
  obtain ⟨a, ha, hv⟩ := Part.mem_bind_iff.1 h
  obtain ⟨S₁, hS₁, h₁⟩ := hP a ha
  obtain ⟨S₂, hS₂, h₂⟩ := hF a v hv
  refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun Ω' hΩ' => ?_⟩
  exact Part.mem_bind_iff.2 ⟨a, h₁ Ω' (hΩ'.mono Set.subset_union_left),
    h₂ Ω' (hΩ'.mono Set.subset_union_right)⟩

theorem mem_pair_iff (f g : Part ℕ) (v : ℕ) :
    v ∈ (Nat.pair <$> f <*> g) ↔ ∃ a ∈ f, ∃ b ∈ g, Nat.pair a b = v := by
  simp [Seq.seq]

theorem mem_map_dec (f : Part ℕ) (b : Bool) :
    b ∈ (fun m => decide (m = 0)) <$> f ↔ ∃ x ∈ f, decide (x = 0) = b :=
  Part.mem_map_iff _

/-- **Use principle.** -/
theorem finUse_eval (Ω : Oracles) :
    ∀ (c : OCode) (n v : ℕ), v ∈ c.eval Ω n → FinUse Ω (fun Ω => c.eval Ω n) v
  | .zero, n, v, h => finUse_const (p := OCode.eval Ω .zero n) h
  | .succ, n, v, h => finUse_const (p := OCode.eval Ω .succ n) h
  | .left, n, v, h => finUse_const (p := OCode.eval Ω .left n) h
  | .right, n, v, h => finUse_const (p := OCode.eval Ω .right n) h
  | .oracle l I O, n, v, h => by
    refine ⟨{(l, I, O, n)}, Set.finite_singleton _, fun Ω' hΩ' => ?_⟩
    have := hΩ' _ rfl
    simp only [OCode.eval] at h ⊢
    rw [this]; exact h
  | .pair cf cg, n, v, h => by
    simp only [OCode.eval, mem_pair_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨S₁, hS₁, h₁⟩ := finUse_eval Ω cf n a ha
    obtain ⟨S₂, hS₂, h₂⟩ := finUse_eval Ω cg n b hb
    refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun Ω' hΩ' => ?_⟩
    simp only [OCode.eval, mem_pair_iff]
    exact ⟨a, h₁ Ω' (hΩ'.mono Set.subset_union_left), b,
      h₂ Ω' (hΩ'.mono Set.subset_union_right), rfl⟩
  | .comp cf cg, n, v, h => by
    simp only [OCode.eval] at h ⊢
    exact finUse_bind (P := fun Ω => cg.eval Ω n) (F := fun Ω => cf.eval Ω) h
      (fun a ha => finUse_eval Ω cg n a ha) (fun a w hw => finUse_eval Ω cf a w hw)
  | .prec cf cg, n, v, h => by
    simp only [OCode.eval, Nat.unpaired] at h ⊢
    generalize n.unpair.1 = a at h ⊢
    generalize n.unpair.2 = m at h ⊢
    induction m generalizing v with
    | zero => exact finUse_eval Ω cf a v h
    | succ y ih =>
      exact finUse_bind
        (P := fun Ω => Nat.rec (motive := fun _ => Part ℕ) (cf.eval Ω a)
          (fun y IH => IH.bind fun i => cg.eval Ω (Nat.pair a (Nat.pair y i))) y)
        (F := fun Ω i => cg.eval Ω (Nat.pair a (Nat.pair y i))) h
        (fun b hb => ih b hb) (fun b w hw => finUse_eval Ω cg _ w hw)
  | .rfind' cf, n, v, h => by
    simp only [OCode.eval, Nat.unpaired] at h ⊢
    generalize n.unpair.1 = a at h ⊢
    generalize n.unpair.2 = m at h ⊢
    obtain ⟨k, hk, rfl⟩ := (Part.mem_map_iff _).1 h
    obtain ⟨hk1, hk2⟩ := Nat.mem_rfind.1 hk
    obtain ⟨z, hz, hz0⟩ := (mem_map_dec _ _).1 hk1
    have hj : ∀ j, j < k → ∃ S : Set Query, S.Finite ∧ ∀ Ω', Agree S Ω Ω' →
        false ∈ (fun m => decide (m = 0)) <$> cf.eval Ω' (Nat.pair a (j + m)) := by
      intro j hjk
      obtain ⟨x, hx, hx0⟩ := (mem_map_dec _ _).1 (hk2 hjk)
      obtain ⟨S, hS, hS'⟩ := finUse_eval Ω cf _ x hx
      exact ⟨S, hS, fun Ω' hΩ' => (mem_map_dec _ _).2 ⟨x, hS' Ω' hΩ', hx0⟩⟩
    choose! T hT hT' using hj
    obtain ⟨S, hS, hS'⟩ := finUse_eval Ω cf _ z hz
    refine ⟨S ∪ ⋃ j ∈ Set.Iio k, T j, hS.union ((Set.finite_Iio k).biUnion fun j hj => hT j hj),
      fun Ω' hΩ' => (Part.mem_map_iff _).2 ⟨k, Nat.mem_rfind.2 ⟨?_, fun {j} hjk => ?_⟩, rfl⟩⟩
    · exact (mem_map_dec _ _).2 ⟨z, hS' Ω' (hΩ'.mono Set.subset_union_left), hz0⟩
    · exact hT' j hjk Ω' (hΩ'.mono (Set.subset_union_of_subset_right
        (Set.subset_biUnion_of_mem (u := T) (show j ∈ Set.Iio k from hjk)) _))

end Proof
