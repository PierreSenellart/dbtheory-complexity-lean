import Proof.HardWriter
import Proof.GQLSem
import Proof.Translate
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-!
# NL-hardness of the evaluation problem of a reachability query
-/

namespace Proof

open Problem Cslib.Complexity

/-- The reachability query `(x) (-->)^{0..∞} (y)`, returning `x, y`. -/
def reachQ : Query :=
  .pat (.concat (.node (some 0)) (.concat (.rep (.fwd none) 0 none) (.node (some 1))))
    [.var 0, .var 1]

theorem reachQ_wf : reachQ.WellFormed := by
  simp [reachQ, Query.WellFormed, PathPattern.WellFormed]

/-- The fixed query. -/
def reachParam : Param := ⟨reachQ, reachQ_wf⟩

theorem nid_injective : Function.Injective nid := by
  intro a b h
  unfold nid at h
  have h1 := Nat.one_le_two_pow (n := a + 1)
  have h2 := Nat.one_le_two_pow (n := b + 1)
  have : 2 ^ (a + 1) = 2 ^ (b + 1) := by omega
  have := Nat.pow_right_injective (le_refl 2) this
  omega

theorem eid_inj {n a b a' b' : ℕ} (hb : b < n) (hb' : b' < n) (h : eid n a b = eid n a' b') :
    a = a' ∧ b = b' := by
  unfold eid at h
  have h1 := Nat.one_le_two_pow (n := a * n + b + 1)
  have h2 := Nat.one_le_two_pow (n := a' * n + b' + 1)
  have h3 : 2 ^ (a * n + b + 1) = 2 ^ (a' * n + b' + 1) := by omega
  have h4 := Nat.pow_right_injective (le_refl 2) h3
  have h5 : a * n + b = a' * n + b' := by omega
  have ha : a = a' := by
    have e1 : (a * n + b) / n = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
    have e2 : (a' * n + b') / n = a' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb', Nat.zero_add]
    rw [← e1, ← e2, h5]
  subst ha
  exact ⟨rfl, by omega⟩

theorem mem_edgesOf (I : STCONInstance) (e x y : ℕ) :
    (e, x, y) ∈ edgesOf I ↔ ∃ a b, a < I.n ∧ b < I.n ∧ adjN I a b = true ∧
      e = eid I.n a b ∧ x = nid a ∧ y = nid b := by
  simp only [edgesOf, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hm⟩
    split at hm
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      exact ⟨a, b, ha, hb, by assumption, rfl, rfl, rfl⟩
    · simp at hm
  · rintro ⟨a, b, ha, hb, hadj, rfl, rfl, rfl⟩
    exact ⟨a, ha, b, hb, by simp [hadj]⟩

theorem redInst_wf (I : STCONInstance) : (redInst I).graph.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e x y h
    obtain ⟨a, b, ha, hb, -, -, rfl, rfl⟩ := (mem_edgesOf I e x y).mp h
    simp only [redInst, nodesOf, List.mem_map, List.mem_range]
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  · intro e x y x' y' h h'
    obtain ⟨a, b, ha, hb, -, rfl, rfl, rfl⟩ := (mem_edgesOf I e x y).mp h
    obtain ⟨a', b', ha', hb', -, he, rfl, rfl⟩ := (mem_edgesOf I _ x' y').mp h'
    obtain ⟨rfl, rfl⟩ := eid_inj hb hb' he
    exact ⟨rfl, rfl⟩
  · intro o k v h; simp [redInst] at h
  · intro o k v v' h; simp [redInst] at h
  · intro o l h; simp [redInst] at h

theorem R1_fwd_iff (I : STCONInstance) (x y : ℕ) :
    R1 (redInst I).graph (.fwd none) x y ↔ ∃ a b, a < I.n ∧ b < I.n ∧ adjN I a b = true ∧
      x = nid a ∧ y = nid b := by
  simp only [R1, mem_PS_fwd]
  constructor
  · rintro ⟨μ, e, he, -⟩
    obtain ⟨a, b, ha, hb, hadj, -, rfl, rfl⟩ := (mem_edgesOf I e x y).mp he
    exact ⟨a, b, ha, hb, hadj, rfl, rfl⟩
  · rintro ⟨a, b, ha, hb, hadj, rfl, rfl⟩
    exact ⟨_, eid I.n a b, (mem_edgesOf I _ _ _).mpr ⟨a, b, ha, hb, hadj, rfl, rfl, rfl⟩, rfl⟩

theorem rtg_iff (I : STCONInstance) (a b : Fin I.n) :
    Relation.ReflTransGen (R1 (redInst I).graph (.fwd none)) (nid a) (nid b) ↔
      Relation.ReflTransGen I.Adj a b := by
  constructor
  · intro h
    have key : ∀ y, Relation.ReflTransGen (R1 (redInst I).graph (.fwd none)) (nid a) y →
        ∃ c : Fin I.n, y = nid c ∧ Relation.ReflTransGen I.Adj a c := by
      intro y hy
      induction hy with
      | refl => exact ⟨a, rfl, .refl⟩
      | tail _ hst ih =>
        obtain ⟨c, rfl, hc⟩ := ih
        obtain ⟨a', b', ha', hb', hadj, hx, rfl⟩ := (R1_fwd_iff I _ _).mp hst
        have := nid_injective hx; subst this
        refine ⟨⟨b', hb'⟩, rfl, hc.tail ?_⟩
        simpa [STCONInstance.Adj, adjN, ha', hb'] using hadj
    obtain ⟨c, hc, hr⟩ := key _ h
    have := nid_injective hc
    rwa [show b = c from Fin.ext this]
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hst ih =>
      refine ih.tail ((R1_fwd_iff I _ _).mpr ⟨_, _, Fin.isLt _, Fin.isLt _, ?_, rfl, rfl⟩)
      simpa [adjN, STCONInstance.Adj] using hst

theorem reachQ_sch : reachQ.sch = [.var 0, .var 1] := rfl

/-- The path pattern of the reachability query. -/
def reachPat : PathPattern :=
  .concat (.node (some 0)) (.concat (.rep (.fwd none) 0 none) (.node (some 1)))

/-- The mapping of a match from `x` to `y`. -/
def reachMu (x y : ℕ) : Mapping :=
  Mapping.join (Mapping.bind (some 0) (.node x))
    (Mapping.join Mapping.empty (Mapping.bind (some 1) (.node y)))

theorem tupleOf2 (x y : Value) (a : Attr) : tupleOf [.var 0, .var 1] [x, y] a =
    if a = .var 0 then some x else if a = .var 1 then some y else none := by
  simp only [tupleOf, List.zip_cons_cons, List.zip_nil_right, List.lookup_cons, List.lookup_nil]
  by_cases h0 : a = .var 0
  · subst h0; simp
  · have e0 : (a == .var 0) = false := by simpa using h0
    rw [e0]
    by_cases h1 : a = .var 1
    · subst h1; simp
    · have e1 : (a == .var 1) = false := by simpa using h1
      rw [e1]; simp [h0, h1]

theorem tuple_eq_iff (x y x' y' : ℕ) :
    tupleOf [.var 0, .var 1] [.node x, .node y] = projectOmega G (reachMu x' y') [.var 0, .var 1]
      ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h0 := congrFun h (.var 0)
    have h1 := congrFun h (.var 1)
    simp [tupleOf2, projectOmega, reachMu, Mapping.join_apply, Mapping.bind_apply,
      Obj.toValue] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    funext a
    cases a with
    | var z =>
      by_cases h0 : z = 0
      · subst h0; simp [tupleOf2, projectOmega, reachMu, Mapping.join_apply, Mapping.bind_apply,
          Obj.toValue]
      · by_cases h1 : z = 1
        · subst h1; simp [tupleOf2, projectOmega, reachMu, Mapping.join_apply,
            Mapping.bind_apply, Obj.toValue, ]
        · simp [tupleOf2, projectOmega, h0, h1, ]
    | prop z k => simp [tupleOf2, projectOmega, ]

theorem reach_mem_iff {G : Graph} (hG : G.WellFormed) (x y : ℕ) :
    tupleOf [.var 0, .var 1] [.node x, .node y] ∈ reachQ.eval G ↔
      x ∈ G.nodes ∧ ∃ i, RelPow G (R1 G (.fwd none)) i x y := by
  simp only [reachQ, Query.eval, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, μ, hp, -, heq⟩
    have hPS : (p.src, p.tgt, μ) ∈ PS G reachPat := ⟨p, hp, rfl, rfl⟩
    obtain ⟨m, μ₁, μ₂, h1, h2, -, hμ⟩ := (mem_PS_concat _ _ _ _ _).mp hPS
    obtain ⟨hs, hm, hμ₁⟩ := (mem_PS_node _ _ _ _).mp h1
    obtain ⟨m', μa, μb, ha, hb, -, hμ₂⟩ := (mem_PS_concat _ _ _ _ _).mp h2
    obtain ⟨hμa, i, -, -, hi⟩ := (mem_PS_rep _ _ _ _ _ _).mp ha
    obtain ⟨-, ht, hμb⟩ := (mem_PS_node _ _ _ _).mp hb
    have hμ' : μ = reachMu p.src p.tgt := by rw [hμ, hμ₁, hμ₂, hμa, hμb, ← ht]; rfl
    rw [hμ'] at heq
    obtain ⟨hx, hy⟩ := (tuple_eq_iff (G := G) x y _ _).mp heq
    subst hx hy
    refine ⟨hs, i, ?_⟩
    rw [← hm, ht]; exact hi
  · rintro ⟨hx, i, hi⟩
    have hy : y ∈ G.nodes := (relPow_nodes (R1_nodes hG _) i x y hi).2
    have hPS : (x, y, reachMu x y) ∈ PS G reachPat := by
      refine (mem_PS_concat _ _ _ _ _).mpr ⟨x, _, _, (mem_PS_node _ _ _ _).mpr ⟨hx, rfl, rfl⟩,
        (mem_PS_concat _ _ _ _ _).mpr ⟨y, _, _, (mem_PS_rep _ _ _ _ _ _).mpr
          ⟨rfl, i, Nat.zero_le _, (fun m h => by cases h), hi⟩,
          (mem_PS_node _ _ _ _).mpr ⟨hy, rfl, rfl⟩, ?_, rfl⟩, ?_, rfl⟩
      · intro z o₁ o₂ h₁ h₂; simp [Mapping.empty] at h₁
      · intro z o₁ o₂ h₁ h₂
        have hz0 : z = 0 := by
          by_contra hc; rw [Mapping.bind_apply] at h₁; simp [Ne.symm hc] at h₁
        have hz1 : z = 1 := by
          by_contra hc
          simp [Mapping.join_apply, Mapping.bind_apply, Ne.symm hc] at h₂
        exact absurd (hz0.symm.trans hz1) (by decide)
    obtain ⟨p, hp, -, -⟩ := hPS
    refine ⟨p, _, hp, ?_, (tuple_eq_iff (G := G) x y x y).mpr ⟨rfl, rfl⟩⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨.node x, by simp [reachMu, Mapping.join_apply, Mapping.bind_apply]⟩
    · exact ⟨.node y, by simp [reachMu, Mapping.join_apply, Mapping.bind_apply]⟩

theorem relPow_iff_rtg {G : Graph} (R : ℕ → ℕ → Prop) {x y : ℕ} (hx : x ∈ G.nodes) :
    (∃ i, RelPow G R i x y) ↔ Relation.ReflTransGen R x y := by
  rw [Relation.reflTransGen_iff_eq_or_transGen, relPos_iff_transGen]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact Or.inl hi.2
    | succ i => exact Or.inr ⟨i, hi⟩
  · rintro (h | ⟨i, hi⟩)
    · exact ⟨0, hx, h⟩
    · exact ⟨i + 1, hi⟩

theorem stcon_iff (I : STCONInstance) : I ∈ STCON ↔ IsYes reachParam (redInst I) := by
  rw [mem_STCON]
  have hG := redInst_wf I
  have hs : nid I.s ∈ (redInst I).graph.nodes := by
    simp only [redInst, nodesOf, List.mem_map, List.mem_range]; exact ⟨I.s, I.s.isLt, rfl⟩
  unfold IsYes
  simp only [reachParam, reachQ_sch]
  have : tupleOf [Attr.var 0, Attr.var 1] (redInst I).tuple ∈ reachQ.eval (redInst I).graph ↔
      Relation.ReflTransGen I.Adj I.s I.t := by
    change tupleOf [Attr.var 0, Attr.var 1] [.node (nid I.s), .node (nid I.t)] ∈ _ ↔ _
    rw [reach_mem_iff hG, ← rtg_iff I I.s I.t, ← relPow_iff_rtg _ hs]
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  rw [this]
  exact ⟨fun h => ⟨hG, rfl, h⟩, fun h => h.2.2⟩

/-- **Hardness**: the evaluation problem of the reachability query is `NL`-hard. -/
theorem reach_logSpaceHard : LogSpaceHard NL Spec.enc {i | IsYes reachParam i} :=
  STCON.logSpaceHard.trans ⟨redInst, computableInLogSpace_redInst, fun I => stcon_iff I⟩

end Proof
