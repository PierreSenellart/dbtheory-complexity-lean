import Proof.Pattern

/-!
# Repetition patterns are definable over the interface
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Problem

namespace Problem

/-- One step of a pattern, forgetting the assignment. -/
def StepRel (S : Set (List ℕ × List ℕ × Assignment)) (s t : List ℕ) : Prop := ∃ μ, (s, t, μ) ∈ S

theorem chain_snoc {S : Set (List ℕ × List ℕ × Assignment)} :
    ∀ {j : ℕ} {s u t : List ℕ}, Chain S j s u → StepRel S u t → Chain S (j + 1) s t
  | 0, s, u, t, ⟨μ, h⟩, h' => ⟨u, μ, h, h'⟩
  | j + 1, s, u, t, ⟨u', μ, h, hc⟩, h' => ⟨u', μ, h, chain_snoc hc h'⟩

theorem chain_unsnoc {S : Set (List ℕ × List ℕ × Assignment)} :
    ∀ {j : ℕ} {s t : List ℕ}, Chain S (j + 1) s t → ∃ u, Chain S j s u ∧ StepRel S u t
  | 0, s, t, ⟨u, μ, h, hc⟩ => ⟨u, ⟨μ, h⟩, hc⟩
  | j + 1, s, t, ⟨u, μ, h, hc⟩ => by
    obtain ⟨u', hc', hs⟩ := chain_unsnoc hc
    exact ⟨u', ⟨u, μ, h, hc'⟩, hs⟩

theorem chain_ge {S : Set (List ℕ × List ℕ × Assignment)} (j₀ : ℕ) (s t : List ℕ) :
    (∃ j, j₀ ≤ j ∧ Chain S j s t) ↔ ∃ u, Chain S j₀ s u ∧ Relation.ReflTransGen (StepRel S) u t := by
  constructor
  · rintro ⟨j, hj, hc⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing t with
    | zero => exact ⟨t, hc, .refl⟩
    | succ d ih =>
      obtain ⟨u', hc', hs⟩ := chain_unsnoc (j := j₀ + d) hc
      obtain ⟨u, hu, hr⟩ := ih u' (by omega) hc'
      exact ⟨u, hu, hr.tail hs⟩
  · rintro ⟨u, hu, hr⟩
    induction hr with
    | refl => exact ⟨j₀, le_rfl, hu⟩
    | tail _ hs ih =>
      obtain ⟨j, hj, hc⟩ := ih
      exact ⟨j + 1, by omega, chain_snoc hc hs⟩

end Problem

namespace PGQ

variable {L : FirstOrder.Language.{0, 0}} {ι : Type} {M : ι → Ordered.Structure L}
  {C : ι → Prop} {S : List ℕ} (I : Iface M C S) {k B : ℕ} {G : ι → View}

section Rep

variable (G) (B) in
/-- One step of a pattern between two identifiers given by elements. -/
def Iface.StepP (ψ : Pattern) (i : ι) (ab : Fin k ⊕ Fin k → Fin (M i).size) : Prop :=
  ∃ y : Fin B × Fin k → Fin (M i).size, I.PatRel G ψ i (Sum.elim ab y)

variable {I}

theorem Iface.defStepP {ψ : Pattern} (h : Def M C (I.PatRel (k := k) (B := B) G ψ)) :
    Def M C (I.StepP (k := k) B G ψ) :=
  h.exFintype

theorem Iface.stepP_iff (VD : ViewDef I G k) {ψ : Pattern} (hwf : ψ.WF)
    (hB : ∀ x ∈ ψ.fv, x < B) {i : ι} (hi : C i) (a b : Fin k → Fin (M i).size) :
    I.StepP (k := k) B G ψ i (Sum.elim a b) ↔ (∀ j, I.num i (a j)) ∧ (∀ j, I.num i (b j)) ∧
      StepRel (ψ.sem (G i)) (I.tv i a) (I.tv i b) := by
  constructor
  · rintro ⟨y, ⟨hs, ht, -⟩, hm⟩
    exact ⟨hs, ht, _, hm⟩
  · rintro ⟨ha, hb, μ, hm⟩
    obtain ⟨-, -, hdom, hval⟩ := Pattern.mem_sem hwf hm
    obtain ⟨y, hy, hmu⟩ := I.exists_vars hi hB hdom (fun x l hl => by
      rcases hval x l hl with h | h
      · exact VD.arN i hi l h
      · exact VD.arE i hi l h) a b
    refine ⟨y, ⟨ha, hb, hy⟩, ?_⟩
    change (I.tv i a, I.tv i b, I.mu i ψ.fv (Sum.elim (Sum.elim a b) y)) ∈ _
    rw [hmu]; exact hm

variable (G) (B) in
/-- Chains of `j + 1` steps between two identifiers given by elements. -/
def Iface.ChainP (ψ : Pattern) : ℕ → ∀ i, (Fin k ⊕ Fin k → Fin (M i).size) → Prop
  | 0 => I.StepP (k := k) B G ψ
  | j + 1 => fun i ab => ∃ u : Fin k → Fin (M i).size,
      I.StepP (k := k) B G ψ i (Sum.elim (fun j => ab (.inl j)) u) ∧
        Iface.ChainP ψ j i (Sum.elim u (fun j => ab (.inr j)))

theorem Iface.defChainP {ψ : Pattern} (h : Def M C (I.StepP (k := k) B G ψ)) :
    ∀ j, Def M C (I.ChainP (k := k) B G ψ j)
  | 0 => h
  | j + 1 => by
    have h1 := h.relabel (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr :
      Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k)
    have h2 := (Iface.defChainP h j).relabel (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inr j)) :
      Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k)
    refine (h1.and h2).exFin.congr fun i _ v => ?_
    simp only [Iface.ChainP]
    have e1 : ∀ w : Fin k → Fin (M i).size,
        Sum.elim v w ∘ (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr) =
          Sum.elim (fun j => v (.inl j)) w := by
      intro w; funext x; rcases x with x | x <;> rfl
    have e2 : ∀ w : Fin k → Fin (M i).size,
        Sum.elim v w ∘ (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inr j))) =
          Sum.elim w (fun j => v (.inr j)) := by
      intro w; funext x; rcases x with x | x <;> rfl
    simp only [e1, e2]

theorem Iface.chainP_iff (VD : ViewDef I G k) {ψ : Pattern} (hwf : ψ.WF)
    (hB : ∀ x ∈ ψ.fv, x < B) {i : ι} (hi : C i) :
    ∀ (j : ℕ) (a b : Fin k → Fin (M i).size),
      I.ChainP (k := k) B G ψ j i (Sum.elim a b) ↔ (∀ j, I.num i (a j)) ∧ (∀ j, I.num i (b j)) ∧
        Chain (ψ.sem (G i)) j (I.tv i a) (I.tv i b)
  | 0, a, b => by
    rw [Iface.ChainP, Iface.stepP_iff VD hwf hB hi]; rfl
  | j + 1, a, b => by
    simp only [Iface.ChainP, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨u, h1, h2⟩
      rw [Iface.stepP_iff VD hwf hB hi] at h1
      rw [Iface.chainP_iff VD hwf hB hi j] at h2
      obtain ⟨ha, hu, μ, hm⟩ := h1
      exact ⟨ha, h2.2.1, _, μ, hm, h2.2.2⟩
    · rintro ⟨ha, hb, u, μ, hm, hc⟩
      obtain ⟨-, huN, -, -⟩ := Pattern.mem_sem hwf hm
      obtain ⟨hlen, had⟩ := VD.arN i hi u huN
      obtain ⟨w, hw, rfl⟩ := I.exists_rep' hi hlen had
      refine ⟨w, (Iface.stepP_iff VD hwf hB hi a w).mpr ⟨ha, hw, μ, hm⟩, ?_⟩
      exact (Iface.chainP_iff VD hwf hB hi j w b).mpr ⟨hw, hb, hc⟩

variable (G) (B) in
/-- Reflexive-transitive closure of the step relation, up to equal values at the target. -/
def Iface.TCP (ψ : Pattern) (i : ι) (ab : Fin k ⊕ Fin k → Fin (M i).size) : Prop :=
  ∃ w : Fin k → Fin (M i).size,
    Relation.ReflTransGen (fun xs ys => I.StepP (k := k) B G ψ i (Sum.elim xs ys)) (fun j => ab (.inl j)) w ∧
      (∀ j, I.num i (w j)) ∧ (∀ j, I.num i (ab (.inr j))) ∧
      I.tv i w = I.tv i (fun j => ab (.inr j))

theorem Iface.defTCP {ψ : Pattern} (h : Def M C (I.StepP (k := k) B G ψ)) : Def M C (I.TCP (k := k) B G ψ) := by
  let g : Fin k ⊕ Fin k → ((Fin k ⊕ Fin k) ⊕ Fin k) ⊕ Fin (2 * k) :=
    Sum.elim (fun j => .inr (Fin.cast (Nat.two_mul k).symm (Fin.castAdd k j)))
      (fun j => .inr (Fin.cast (Nat.two_mul k).symm (Fin.natAdd k j)))
  have hb := h.relabel g
  have htc := hb.tc (fun j => Sum.inl (Sum.inl j)) (fun j => Sum.inr j)
  have heq := I.defTvEq (α := (Fin k ⊕ Fin k) ⊕ Fin k) (fun j => Sum.inr j)
    (fun j => Sum.inl (Sum.inr j))
  refine (htc.and heq).exFin.congr fun i _ v => ?_
  have e : ∀ (u : (Fin k ⊕ Fin k) ⊕ Fin k → Fin (M i).size) (xs ys : Fin k → Fin (M i).size),
      Sum.elim u (TC.pair xs ys) ∘ g = Sum.elim xs ys := by
    intro u xs ys; funext x
    rcases x with x | x
    · exact congrFun (TC.left_pair xs ys) x
    · exact congrFun (TC.right_pair xs ys) x
  simp only [e, Iface.TCP]
  constructor
  · rintro ⟨w, hr, hw, hb', heq'⟩; exact ⟨w, hr, hw, hb', heq'⟩
  · rintro ⟨w, hr, hw, hb', heq'⟩; exact ⟨w, hr, hw, hb', heq'⟩

theorem Iface.tcP_iff (VD : ViewDef I G k) {ψ : Pattern} (hwf : ψ.WF)
    (hB : ∀ x ∈ ψ.fv, x < B) {i : ι} (hi : C i) (a b : Fin k → Fin (M i).size)
    (ha : ∀ j, I.num i (a j)) (hb : ∀ j, I.num i (b j)) :
    I.TCP (k := k) B G ψ i (Sum.elim a b) ↔
      Relation.ReflTransGen (StepRel (ψ.sem (G i))) (I.tv i a) (I.tv i b) := by
  simp only [Iface.TCP, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, hr, hw, -, heq⟩
    rw [← heq]
    have : ∀ w, Relation.ReflTransGen (fun xs ys => I.StepP (k := k) B G ψ i (Sum.elim xs ys)) a w →
        Relation.ReflTransGen (StepRel (ψ.sem (G i))) (I.tv i a) (I.tv i w) := by
      intro w hr
      induction hr with
      | refl => exact .refl
      | tail _ hs ih =>
        exact ih.tail ((Iface.stepP_iff VD hwf hB hi _ _).mp hs).2.2
    exact this w hr
  · intro hr
    have : ∀ c, Relation.ReflTransGen (StepRel (ψ.sem (G i))) (I.tv i a) c →
        ∃ w, (∀ j, I.num i (w j)) ∧ I.tv i w = c ∧
          Relation.ReflTransGen (fun xs ys => I.StepP (k := k) B G ψ i (Sum.elim xs ys)) a w := by
      intro c hr
      induction hr with
      | refl => exact ⟨a, ha, rfl, .refl⟩
      | @tail c' c _ hs ih =>
        obtain ⟨w', hw', rfl, hr'⟩ := ih
        obtain ⟨μ, hm⟩ := hs
        obtain ⟨-, hcN, -, -⟩ := Pattern.mem_sem hwf hm
        obtain ⟨hlen, had⟩ := VD.arN i hi c hcN
        obtain ⟨w, hw, rfl⟩ := I.exists_rep' hi hlen had
        exact ⟨w, hw, rfl, hr'.tail ((Iface.stepP_iff VD hwf hB hi _ _).mpr ⟨hw', hw, μ, hm⟩)⟩
    obtain ⟨w, hw, heq, hr'⟩ := this _ hr
    exact ⟨w, hr', hw, hb, heq⟩

variable (G) (B) in
/-- Exactly `i'` repetitions of a pattern. -/
def Iface.PowerP (ψ : Pattern) : ℕ → ∀ i, (Fin k ⊕ Fin k → Fin (M i).size) → Prop
  | 0 => fun i ab => ((∀ j, I.num i (ab (.inl j))) ∧ I.tv i (fun j => ab (.inl j)) ∈ (G i).N) ∧
      (∀ j, I.num i (ab (.inl j))) ∧ (∀ j, I.num i (ab (.inr j))) ∧
      I.tv i (fun j => ab (.inl j)) = I.tv i (fun j => ab (.inr j))
  | j + 1 => I.ChainP (k := k) B G ψ j

theorem Iface.defPowerP (VD : ViewDef I G k) {ψ : Pattern} (h : Def M C (I.StepP (k := k) B G ψ)) :
    ∀ i', Def M C (I.PowerP (k := k) B G ψ i')
  | 0 => (VD.dN.relabel Sum.inl).and (I.defTvEq Sum.inl Sum.inr)
  | j + 1 => Iface.defChainP h j

theorem Iface.powerP_iff (VD : ViewDef I G k) {ψ : Pattern} (hwf : ψ.WF)
    (hB : ∀ x ∈ ψ.fv, x < B) {i : ι} (hi : C i) (a b : Fin k → Fin (M i).size)
    (ha : ∀ j, I.num i (a j)) (hb : ∀ j, I.num i (b j)) :
    ∀ i', I.PowerP (k := k) B G ψ i' i (Sum.elim a b) ↔
      (I.tv i a, I.tv i b, Assignment.empty) ∈ power (G i).N (ψ.sem (G i)) i'
  | 0 => by
    simp only [Iface.PowerP, Sum.elim_inl, Sum.elim_inr, power, Set.mem_setOf_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hN⟩, -, -, he⟩; exact ⟨_, hN, rfl, he.symm, trivial⟩
    · rintro ⟨n, hN, rfl, he, -⟩; exact ⟨⟨ha, hN⟩, ha, hb, he.symm⟩
  | j + 1 => by
    simp only [Iface.PowerP, Iface.chainP_iff VD hwf hB hi, power, Set.mem_setOf_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨-, -, hc⟩; exact ⟨_, _, hc, rfl, rfl, trivial⟩
    · rintro ⟨s, t, hc, rfl, rfl, -⟩; exact ⟨ha, hb, hc⟩

variable (G) (B) in
/-- Between `n` and `m` repetitions of a pattern. -/
def Iface.RepP (ψ : Pattern) (n : ℕ) : Option ℕ → ∀ i, (Fin k ⊕ Fin k → Fin (M i).size) → Prop
  | some m' => fun i ab => ∃ i' ∈ List.range (m' + 1), n ≤ i' ∧ I.PowerP (k := k) B G ψ i' i ab
  | none => fun i ab => (n = 0 ∧ I.PowerP (k := k) B G ψ 0 i ab) ∨
      ∃ u : Fin k → Fin (M i).size, I.ChainP (k := k) B G ψ (n - 1) i (Sum.elim (fun j => ab (.inl j)) u) ∧
        I.TCP (k := k) B G ψ i (Sum.elim u (fun j => ab (.inr j)))

theorem Iface.defRepP (VD : ViewDef I G k) {ψ : Pattern} (h : Def M C (I.StepP (k := k) B G ψ))
    (n : ℕ) : ∀ m, Def M C (I.RepP (k := k) B G ψ n m)
  | some m' => Def.listEx _ fun i' _ => (Def.ofProp (n ≤ i')).and (Iface.defPowerP VD h i')
  | none => by
    have h1 := (Iface.defChainP h (n - 1)).relabel (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr :
      Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k)
    have h2 := (Iface.defTCP h).relabel (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inr j)) :
      Fin k ⊕ Fin k → (Fin k ⊕ Fin k) ⊕ Fin k)
    refine ((Def.ofProp (n = 0)).and (Iface.defPowerP VD h 0) |>.or (h1.and h2).exFin).congr
      fun i _ v => ?_
    simp only [Iface.RepP]
    have e1 : ∀ w : Fin k → Fin (M i).size,
        Sum.elim v w ∘ (Sum.elim (fun j => Sum.inl (Sum.inl j)) Sum.inr) =
          Sum.elim (fun j => v (.inl j)) w := by
      intro w; funext x; rcases x with x | x <;> rfl
    have e2 : ∀ w : Fin k → Fin (M i).size,
        Sum.elim v w ∘ (Sum.elim Sum.inr (fun j => Sum.inl (Sum.inr j))) =
          Sum.elim w (fun j => v (.inr j)) := by
      intro w; funext x; rcases x with x | x <;> rfl
    simp only [e1, e2]

theorem Iface.repP_iff (VD : ViewDef I G k) {ψ : Pattern} (hwf : ψ.WF)
    (hB : ∀ x ∈ ψ.fv, x < B) {i : ι} (hi : C i) (a b : Fin k → Fin (M i).size)
    (ha : ∀ j, I.num i (a j)) (hb : ∀ j, I.num i (b j)) (n : ℕ) (m : Option ℕ) :
    I.RepP (k := k) B G ψ n m i (Sum.elim a b) ↔ ∃ i', n ≤ i' ∧ (∀ m', m = some m' → i' ≤ m') ∧
      (I.tv i a, I.tv i b, Assignment.empty) ∈ power (G i).N (ψ.sem (G i)) i' := by
  cases m with
  | some m' =>
    simp only [Iface.RepP, List.mem_range, Iface.powerP_iff VD hwf hB hi a b ha hb,
      Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨i', hi', hn, hp⟩; exact ⟨i', hn, by omega, hp⟩
    · rintro ⟨i', hn, hi', hp⟩; exact ⟨i', by omega, hn, hp⟩
  | none =>
    simp only [Iface.RepP, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, false_implies,
      implies_true, true_and]
    have hS : ∀ s t μ, (s, t, μ) ∈ ψ.sem (G i) → s ∈ (G i).N ∧ t ∈ (G i).N :=
      fun s t μ h => ⟨(Pattern.mem_sem hwf h).1, (Pattern.mem_sem hwf h).2.1⟩
    constructor
    · rintro (⟨rfl, hp⟩ | ⟨u, hc, ht⟩)
      · exact ⟨0, le_rfl, (Iface.powerP_iff VD hwf hB hi a b ha hb 0).mp hp⟩
      · rw [Iface.chainP_iff VD hwf hB hi] at hc
        rw [Iface.tcP_iff VD hwf hB hi u b hc.2.1 hb] at ht
        obtain ⟨j, hj, hcj⟩ := (chain_ge (n - 1) _ _).mpr ⟨_, hc.2.2, ht⟩
        refine ⟨j + 1, by omega, ?_⟩
        rw [← Iface.powerP_iff VD hwf hB hi a b ha hb]
        exact (Iface.chainP_iff VD hwf hB hi j a b).mpr ⟨ha, hb, hcj⟩
    · rintro ⟨i', hn, hp⟩
      rcases i' with _ | j
      · left; exact ⟨by omega, (Iface.powerP_iff VD hwf hB hi a b ha hb 0).mpr hp⟩
      · right
        rw [← Iface.powerP_iff VD hwf hB hi a b ha hb, Iface.PowerP,
          Iface.chainP_iff VD hwf hB hi] at hp
        obtain ⟨u, hu, hr⟩ := (chain_ge (n - 1) _ _).mp ⟨j, by omega, hp.2.2⟩
        obtain ⟨-, huN⟩ := chain_endpoints hS hu
        obtain ⟨hlen, had⟩ := VD.arN i hi u huN
        obtain ⟨w, hw, rfl⟩ := I.exists_rep' hi hlen had
        exact ⟨w, (Iface.chainP_iff VD hwf hB hi _ a w).mpr ⟨ha, hw, hu⟩,
          (Iface.tcP_iff VD hwf hB hi w b hw hb).mpr hr⟩

theorem Iface.defRep (VD : ViewDef I G k) {ψ : Pattern} (hwf : ψ.WF) (hB : ∀ x ∈ ψ.fv, x < B)
    (h : Def M C (I.PatRel (k := k) (B := B) G ψ)) (n : ℕ) (m : Option ℕ) :
    Def M C (I.PatRel (k := k) (B := B) G (.rep ψ n m)) := by
  have hr := (Iface.defRepP VD (Iface.defStepP h) n m).relabel
    (Sum.inl : Fin k ⊕ Fin k → PV k B)
  refine ((I.defAllNum (fun j : Fin k => (.inl (.inl j) : PV k B))).and
    ((I.defAllNum (fun j : Fin k => (.inl (.inr j) : PV k B))).and hr)).congr fun i hi v => ?_
  have e : v ∘ (Sum.inl : Fin k ⊕ Fin k → PV k B) = Sum.elim (srcOf v) (tgtOf v) := by
    funext x; rcases x with x | x <;> rfl
  rw [e]
  simp only [Iface.PatRel, Pattern.fv, Iface.guard_empty, Iface.mu_empty, Pattern.sem,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨hs, ht, h⟩
    exact ⟨⟨hs, ht⟩, (Iface.repP_iff VD hwf hB hi _ _ hs ht n m).mp h⟩
  · rintro ⟨⟨hs, ht⟩, h⟩
    exact ⟨hs, ht, (Iface.repP_iff VD hwf hB hi _ _ hs ht n m).mpr h⟩

end Rep

/-- **Every well-formed pattern is definable.** -/
theorem Iface.defPat (VD : ViewDef I G k) :
    ∀ ψ : Pattern, ψ.WF → (∀ x ∈ ψ.vars, x < B) → Def M C (I.PatRel (k := k) (B := B) G ψ)
  | .node x, _, hB => I.defNode VD x fun y e => hB y (by subst e; simp [Pattern.vars])
  | .fwd x, _, hB => I.defFwd VD x fun y e => hB y (by subst e; simp [Pattern.vars])
  | .bwd x, _, hB => I.defBwd VD x fun y e => hB y (by subst e; simp [Pattern.vars])
  | .concat a b, hwf, hB =>
    I.defConcat VD hwf.1 hwf.2 (fun x hx => hB x (by
        simp only [Pattern.vars, Finset.mem_union]; exact Or.inl (Pattern.fv_subset_vars a hx)))
      (fun x hx => hB x (by
        simp only [Pattern.vars, Finset.mem_union]; exact Or.inr (Pattern.fv_subset_vars b hx)))
      (Iface.defPat VD a hwf.1 fun x hx => hB x (by simp [Pattern.vars, hx]))
      (Iface.defPat VD b hwf.2 fun x hx => hB x (by simp [Pattern.vars, hx]))
  | .rep ψ n m, hwf, hB =>
    Iface.defRep VD hwf.1 (fun x hx => hB x (by
        simpa [Pattern.vars] using Pattern.fv_subset_vars ψ hx))
      (Iface.defPat VD ψ hwf.1 fun x hx => hB x (by simpa [Pattern.vars] using hx)) n m
  | .filter ψ θ, hwf, hB =>
    I.defFilter VD θ (fun x hx => hB x (by simpa [Pattern.vars] using Pattern.fv_subset_vars ψ hx))
      (Iface.defPat VD ψ hwf fun x hx => hB x (by simpa [Pattern.vars] using hx))
  | .alt a b, hwf, hB =>
    I.defAlt hwf.2.2 (Iface.defPat VD a hwf.1 fun x hx => hB x (by simp [Pattern.vars, hx]))
      (Iface.defPat VD b hwf.2.1 fun x hx => hB x (by simp [Pattern.vars, hx]))

end PGQ
