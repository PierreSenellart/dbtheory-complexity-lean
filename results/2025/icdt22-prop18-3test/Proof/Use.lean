import Problem

/-!
# The use principle for oracle codes

A converging computation of an oracle code queries its oracles on finitely many arguments
only: any other family of oracles agreeing with the original one on these arguments yields
the same result.
-/

namespace Proof

open Problem

/-- Two oracle families agree on the finite set `S` of query arguments. -/
def Agree (S : Finset ℕ) (Ω Ω' : ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ) : Prop :=
  ∀ l I O, ∀ m ∈ S, Ω' l I O m = Ω l I O m

theorem Agree.mono {S T : Finset ℕ} {Ω Ω'} (h : Agree T Ω Ω') (hST : S ⊆ T) : Agree S Ω Ω' :=
  fun l I O m hm => h l I O m (hST hm)

/-- The use principle for a `Nat.rec`-style iteration of partial functions. -/
theorem use_rec (Ω : ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ)
    (F : (ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ) → Part ℕ)
    (G : (ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ) → ℕ → ℕ →. ℕ)
    (hF : ∀ r, r ∈ F Ω → ∃ S : Finset ℕ, ∀ Ω', Agree S Ω Ω' → r ∈ F Ω')
    (hG : ∀ y i r, r ∈ G Ω y i → ∃ S : Finset ℕ, ∀ Ω', Agree S Ω Ω' → r ∈ G Ω' y i) :
    ∀ (n r : ℕ), r ∈ (n.rec (F Ω) fun y IH => IH.bind (G Ω y) : Part ℕ) →
      ∃ S : Finset ℕ, ∀ Ω', Agree S Ω Ω' →
        r ∈ (n.rec (F Ω') fun y IH => IH.bind (G Ω' y) : Part ℕ) := by
  intro n
  induction n with
  | zero => intro r hr; exact hF r hr
  | succ n ih =>
    intro r hr
    obtain ⟨i, hi, hr⟩ := Part.mem_bind_iff.mp hr
    obtain ⟨S₁, hS₁⟩ := ih i hi
    obtain ⟨S₂, hS₂⟩ := hG n i r hr
    refine ⟨S₁ ∪ S₂, fun Ω' hΩ' => ?_⟩
    exact Part.mem_bind_iff.mpr ⟨i, hS₁ Ω' (hΩ'.mono Finset.subset_union_left),
      hS₂ Ω' (hΩ'.mono Finset.subset_union_right)⟩

/-- Collecting finitely many uses. -/
theorem use_finite (P : ℕ → (ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ) → Prop)
    (Ω : ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ)
    (h : ∀ k, P k Ω → ∃ S : Finset ℕ, ∀ Ω', Agree S Ω Ω' → P k Ω') :
    ∀ N, (∀ k < N, P k Ω) → ∃ S : Finset ℕ, ∀ Ω', Agree S Ω Ω' → ∀ k < N, P k Ω' := by
  intro N
  induction N with
  | zero => intro _; exact ⟨∅, fun _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ N ih =>
    intro hN
    obtain ⟨S₁, hS₁⟩ := ih fun k hk => hN k (Nat.lt_succ_of_lt hk)
    obtain ⟨S₂, hS₂⟩ := h N (hN N (Nat.lt_succ_self N))
    refine ⟨S₁ ∪ S₂, fun Ω' hΩ' k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact hS₁ Ω' (hΩ'.mono Finset.subset_union_left) k hk
    · exact hS₂ Ω' (hΩ'.mono Finset.subset_union_right)

/-- **The use principle.** -/
theorem use_principle (c : OCode) :
    ∀ (Ω : ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ) (n r : ℕ), r ∈ c.eval Ω n →
      ∃ S : Finset ℕ, ∀ Ω', Agree S Ω Ω' → r ∈ c.eval Ω' n := by
  induction c with
  | zero => intro Ω n r hr; exact ⟨∅, fun Ω' _ => hr⟩
  | succ => intro Ω n r hr; exact ⟨∅, fun Ω' _ => hr⟩
  | left => intro Ω n r hr; exact ⟨∅, fun Ω' _ => hr⟩
  | right => intro Ω n r hr; exact ⟨∅, fun Ω' _ => hr⟩
  | oracle l I O =>
    intro Ω n r hr
    refine ⟨{n}, fun Ω' hΩ' => ?_⟩
    simp only [OCode.eval] at hr ⊢
    rw [hΩ' l I O n (Finset.mem_singleton_self n)]
    exact hr
  | pair cf cg ihf ihg =>
    intro Ω n r hr
    have key : ∀ Ω', r ∈ (cf.pair cg).eval Ω' n ↔
        ∃ a ∈ cf.eval Ω' n, ∃ b ∈ cg.eval Ω' n, Nat.pair a b = r := by
      intro Ω'
      change r ∈ (Part.map Nat.pair (cf.eval Ω' n)).bind (fun g => (cg.eval Ω' n).map g) ↔ _
      simp only [Part.mem_bind_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨g, ⟨a, ha, rfl⟩, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := (key Ω).mp hr
    obtain ⟨S₁, hS₁⟩ := ihf Ω n a ha
    obtain ⟨S₂, hS₂⟩ := ihg Ω n b hb
    refine ⟨S₁ ∪ S₂, fun Ω' hΩ' => (key Ω').mpr ⟨a, hS₁ Ω' (hΩ'.mono Finset.subset_union_left),
      b, hS₂ Ω' (hΩ'.mono Finset.subset_union_right), rfl⟩⟩
  | comp cf cg ihf ihg =>
    intro Ω n r hr
    have key : ∀ Ω', r ∈ (cf.comp cg).eval Ω' n ↔ ∃ y ∈ cg.eval Ω' n, r ∈ cf.eval Ω' y := by
      intro Ω'
      change r ∈ (cg.eval Ω' n).bind (cf.eval Ω') ↔ _
      exact Part.mem_bind_iff
    obtain ⟨y, hy, hr⟩ := (key Ω).mp hr
    obtain ⟨S₁, hS₁⟩ := ihg Ω n y hy
    obtain ⟨S₂, hS₂⟩ := ihf Ω y r hr
    refine ⟨S₁ ∪ S₂, fun Ω' hΩ' => (key Ω').mpr ⟨y, hS₁ Ω' (hΩ'.mono Finset.subset_union_left),
      hS₂ Ω' (hΩ'.mono Finset.subset_union_right)⟩⟩
  | prec cf cg ihf ihg =>
    intro Ω n r hr
    have key : ∀ Ω', (cf.prec cg).eval Ω' n =
        (n.unpair.2.rec (cf.eval Ω' n.unpair.1) fun y IH =>
          IH.bind (fun i => cg.eval Ω' (Nat.pair n.unpair.1 (Nat.pair y i))) : Part ℕ) := by
      intro Ω'; rfl
    rw [key] at hr
    obtain ⟨S, hS⟩ := use_rec Ω (fun Ω' => cf.eval Ω' n.unpair.1)
      (fun Ω' y i => cg.eval Ω' (Nat.pair n.unpair.1 (Nat.pair y i)))
      (fun r hr => ihf Ω _ r hr) (fun y i r hr => ihg Ω _ r hr) n.unpair.2 r hr
    exact ⟨S, fun Ω' hΩ' => by rw [key]; exact hS Ω' hΩ'⟩
  | rfind' cf ihf =>
    intro Ω n r hr
    have key : ∀ Ω', r ∈ cf.rfind'.eval Ω' n ↔ ∃ k, k + n.unpair.2 = r ∧
        k ∈ Nat.rfind (fun j => (fun m => decide (m = 0)) <$>
          cf.eval Ω' (Nat.pair n.unpair.1 (j + n.unpair.2))) := by
      intro Ω'
      change r ∈ Part.map (· + n.unpair.2) (Nat.rfind _) ↔ _
      rw [Part.mem_map_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, rfl, hk⟩
      · rintro ⟨k, rfl, hk⟩; exact ⟨k, hk, rfl⟩
    obtain ⟨k, rfl, hk⟩ := (key Ω).mp hr
    obtain ⟨hk1, hk2⟩ := Nat.mem_rfind.mp hk
    -- the values at the indices `j ≤ k`
    let P : ℕ → (ℕ → Finset ℕ → Finset ℕ → ℕ →. ℕ) → Prop := fun j Ω' =>
      (decide (j = k)) ∈ ((fun m => decide (m = 0)) <$>
          cf.eval Ω' (Nat.pair n.unpair.1 (j + n.unpair.2)))
    have hP : ∀ j < k + 1, P j Ω := by
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have := hk2 hj
        simp only [P, show decide (j = k) = false from decide_eq_false (Nat.ne_of_lt hj)]
        exact this
      · simp only [P, decide_true]; exact hk1
    have hPuse : ∀ j, P j Ω → ∃ S : Finset ℕ, ∀ Ω', Agree S Ω Ω' → P j Ω' := by
      intro j hj
      simp only [P, Part.map_eq_map, Part.mem_map_iff] at hj
      obtain ⟨y, hy, hyb⟩ := hj
      obtain ⟨S, hS⟩ := ihf Ω _ y hy
      refine ⟨S, fun Ω' hΩ' => ?_⟩
      simp only [P, Part.map_eq_map, Part.mem_map_iff]
      exact ⟨y, hS Ω' hΩ', hyb⟩
    obtain ⟨S, hS⟩ := use_finite P Ω hPuse (k + 1) hP
    refine ⟨S, fun Ω' hΩ' => (key Ω').mpr ⟨k, rfl, ?_⟩⟩
    have h' := hS Ω' hΩ'
    refine Nat.mem_rfind.mpr ⟨?_, fun {j} hj => ?_⟩
    · have := h' k (Nat.lt_succ_self k)
      simp only [P, decide_true] at this
      exact this
    · have := h' j (Nat.lt_succ_of_lt hj)
      simp only [P, show decide (j = k) = false from decide_eq_false (Nat.ne_of_lt hj)] at this
      exact this

end Proof
