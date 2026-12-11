import Proof.HardEnc
import Proof.PatternRep
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness

/-!
# The hardness query: reachability in the view of arcs and loops
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open Problem Cslib.Complexity

namespace PGQ.Hard

/-- Node identifiers `(x, x)`. -/
def qN : Query := .proj [1, 1] (.rel 0)
/-- Edge identifiers `(x, y)`, `x ≠ y`. -/
def qE : Query := .sel (.not (.eq 1 2)) (.rel 0)
/-- Sources. -/
def qS : Query := .proj [1, 2, 1, 1] qE
/-- Targets. -/
def qT : Query := .proj [1, 2, 2, 2] qE
/-- No labels. -/
def qL : Query := .sel (.not (.eq 1 1)) (.proj [1, 1, 1] (.rel 0))
/-- No properties. -/
def qP : Query := .sel (.not (.eq 1 1)) (.proj [1, 1, 1, 1] (.rel 0))
/-- `(x) ->* (y)`. -/
def psiH : Pattern := .concat (.node (some 0)) (.concat (.rep (.fwd none) 0 none) (.node (some 1)))
/-- The output `(x, y)`. -/
def omegaH : List OutItem := [.var 0, .var 1]
/-- The hardness query. -/
def qH : Query := .pm .ext psiH omegaH qN qE qS qT qL qP

theorem wf_qH : RawParam.WellFormed ⟨[2], qH⟩ := by
  refine ⟨by simp, 4, 2, by norm_num, by simp, ?_⟩
  simp [qN, qE, qS, qT, qL, qP, psiH, omegaH, Query.HasArity, Pattern.WF, OutItem.width]

/-- The fixed query of the hardness result. -/
def paramH : Param := ⟨⟨[2], qH⟩, wf_qH⟩

variable (I : STCONInstance)

theorem ev_inj {a b : ℕ} : ev a = ev b ↔ a = b := ev_strictMono.injective.eq_iff

theorem mem_edgeList {t : List ℕ} : t ∈ edgeList I ↔
    ∃ r c, r < I.n ∧ c < I.n ∧ edgeB I r c = true ∧ t = [ev r, ev c] := by
  simp only [edgeList, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, c, hc, h⟩
    split_ifs at h with he
    cases h; exact ⟨r, c, hr, hc, he, rfl⟩
  · rintro ⟨r, c, hr, hc, he, rfl⟩
    exact ⟨r, hr, c, hc, by rw [if_pos he]⟩

theorem edgeB_self (r : ℕ) : edgeB I r r = true := by simp [edgeB]

theorem edgeB_ne {r c : ℕ} (h : r ≠ c) (hr : r < I.n) (hc : c < I.n) :
    edgeB I r c = true ↔ I.Adj ⟨r, hr⟩ ⟨c, hc⟩ := by
  simp [edgeB, hr, hc, h, STCONInstance.Adj]

/-- The database of the reduction. -/
abbrev DB : Database := [(edgeList I).toFinset]

theorem denotes_rel : (Query.rel 0).Denotes (DB I) {t | t ∈ edgeList I} := by
  simp [Query.Denotes]

/-- The nodes. -/
def RN : Set (List ℕ) := {u | ∃ r < I.n, u = [ev r, ev r]}
/-- The edges. -/
def RE : Set (List ℕ) := {u | ∃ r c, r < I.n ∧ c < I.n ∧ edgeB I r c = true ∧ r ≠ c ∧ u = [ev r, ev c]}
/-- The sources. -/
def RS : Set (List ℕ) :=
  {u | ∃ r c, r < I.n ∧ c < I.n ∧ edgeB I r c = true ∧ r ≠ c ∧ u = [ev r, ev c, ev r, ev r]}
/-- The targets. -/
def RT : Set (List ℕ) :=
  {u | ∃ r c, r < I.n ∧ c < I.n ∧ edgeB I r c = true ∧ r ≠ c ∧ u = [ev r, ev c, ev c, ev c]}

theorem forall₂_iff {P : ℕ → ℕ → Prop} : ∀ (is : List ℕ) (u : List ℕ),
    List.Forall₂ P is u ↔ u.length = is.length ∧ ∀ j (h₁ : j < is.length) (h₂ : j < u.length),
      P is[j] u[j] := by
  intro is u
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun j h₁ h₂ => h2 j h₁ h₂⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, fun j h₁ h₂ => h2 j h₁ h₂⟩

/-- Projections of explicit tuples. -/
theorem proj_iff (is t u : List ℕ) (h : ∀ i ∈ is, 1 ≤ i ∧ i - 1 < t.length) :
    List.Forall₂ (fun i v => 1 ≤ i ∧ t[i - 1]? = some v) is u ↔
      u = is.map fun i => t.getD (i - 1) 0 := by
  rw [forall₂_iff]
  constructor
  · rintro ⟨hl, h2⟩
    apply List.ext_getElem (by simp [hl])
    intro j h₁ h₂
    have := (h2 j (by omega) h₁).2
    have hi := h _ (List.getElem_mem (by omega : j < is.length))
    rw [List.getElem?_eq_getElem hi.2, Option.some.injEq] at this
    rw [← this]
    simp [List.getElem?_eq_getElem hi.2]
  · rintro rfl
    refine ⟨by simp, fun j h₁ h₂ => ⟨(h _ (List.getElem_mem h₁)).1, ?_⟩⟩
    have hi := h _ (List.getElem_mem h₁)
    simp [List.getElem?_eq_getElem hi.2, List.getD_eq_getElem _ _ hi.2]

theorem denotes_qN : qN.Denotes (DB I) (RN I) := by
  refine ⟨_, denotes_rel I, ?_⟩
  ext u
  simp only [RN, Set.mem_setOf_eq, mem_edgeList]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨_, ⟨r, r, hr, hr, edgeB_self I r, rfl⟩, ?_⟩
    rw [proj_iff _ _ _ (by simp)]; rfl
  · rintro ⟨t, ⟨r, c, hr, hc, -, rfl⟩, hf⟩
    rw [proj_iff _ _ _ (by simp)] at hf
    exact ⟨r, hr, hf⟩

theorem denotes_qE : qE.Denotes (DB I) (RE I) := by
  refine ⟨_, denotes_rel I, ?_⟩
  ext u
  simp only [RE, Set.mem_setOf_eq, mem_edgeList, SelCond.Sat]
  constructor
  · rintro ⟨r, c, hr, hc, he, hrc, rfl⟩
    refine ⟨⟨r, c, hr, hc, he, rfl⟩, ?_⟩
    simp [ev_inj, hrc, Ne.symm hrc]
  · rintro ⟨⟨r, c, hr, hc, he, rfl⟩, hs⟩
    refine ⟨r, c, hr, hc, he, fun h => hs ?_, rfl⟩
    subst h; simp

theorem denotes_qS : qS.Denotes (DB I) (RS I) := by
  refine ⟨_, denotes_qE I, ?_⟩
  ext u
  simp only [RS, RE, Set.mem_setOf_eq]
  constructor
  · rintro ⟨r, c, hr, hc, he, hrc, rfl⟩
    refine ⟨_, ⟨r, c, hr, hc, he, hrc, rfl⟩, ?_⟩
    rw [proj_iff _ _ _ (by simp)]; rfl
  · rintro ⟨t, ⟨r, c, hr, hc, he, hrc, rfl⟩, hf⟩
    rw [proj_iff _ _ _ (by simp)] at hf
    exact ⟨r, c, hr, hc, he, hrc, hf⟩

theorem denotes_qT : qT.Denotes (DB I) (RT I) := by
  refine ⟨_, denotes_qE I, ?_⟩
  ext u
  simp only [RT, RE, Set.mem_setOf_eq]
  constructor
  · rintro ⟨r, c, hr, hc, he, hrc, rfl⟩
    refine ⟨_, ⟨r, c, hr, hc, he, hrc, rfl⟩, ?_⟩
    rw [proj_iff _ _ _ (by simp)]; rfl
  · rintro ⟨t, ⟨r, c, hr, hc, he, hrc, rfl⟩, hf⟩
    rw [proj_iff _ _ _ (by simp)] at hf
    exact ⟨r, c, hr, hc, he, hrc, hf⟩

theorem denotes_qL : qL.Denotes (DB I) ∅ := by
  refine ⟨_, ⟨_, denotes_rel I, rfl⟩, ?_⟩
  ext u
  simp only [Set.mem_empty_iff_false, Set.mem_setOf_eq, false_iff, not_and, SelCond.Sat]
  rintro ⟨t, ht, hf⟩
  simp only [Set.mem_setOf_eq, mem_edgeList] at ht
  obtain ⟨r, c, -, -, -, rfl⟩ := ht
  rw [proj_iff _ _ _ (by simp)] at hf
  subst hf
  simp

theorem denotes_qP : qP.Denotes (DB I) ∅ := by
  refine ⟨_, ⟨_, denotes_rel I, rfl⟩, ?_⟩
  ext u
  simp only [Set.mem_empty_iff_false, Set.mem_setOf_eq, false_iff, not_and, SelCond.Sat]
  rintro ⟨t, ht, hf⟩
  simp only [Set.mem_setOf_eq, mem_edgeList] at ht
  obtain ⟨r, c, -, -, -, rfl⟩ := ht
  rw [proj_iff _ _ _ (by simp)] at hf
  subst hf
  simp

/-- The view of the hardness query. -/
def GH : View := ⟨RN I, RE I, RS I, RT I, ∅, ∅⟩

theorem valid_GH : (GH I).Valid 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro t ⟨r, -, rfl⟩; rfl
  · rintro t ⟨r, c, -, -, -, -, rfl⟩; rfl
  · rintro t ⟨r, c, -, -, -, -, rfl⟩; rfl
  · rintro t ⟨r, c, -, -, -, -, rfl⟩; rfl
  · rintro t ht; exact absurd ht (Set.notMem_empty t)
  · rintro t ht; exact absurd ht (Set.notMem_empty t)
  · rw [Set.disjoint_left]
    rintro t ⟨r, -, rfl⟩ ⟨r', c', -, -, -, hrc, he⟩
    simp only [List.cons.injEq, ev_inj, and_true] at he
    exact hrc (he.1.symm.trans he.2)
  · rintro t ⟨r, c, hr, hc, he, hrc, rfl⟩
    exact ⟨[ev r, ev c], ⟨r, c, hr, hc, he, hrc, rfl⟩, [ev r, ev r], ⟨r, hr, rfl⟩, rfl⟩
  · rintro x ⟨r, c, hr, hc, he, hrc, rfl⟩
    refine ⟨[ev r, ev r], ⟨⟨r, hr, rfl⟩, ⟨r, c, hr, hc, he, hrc, rfl⟩⟩, ?_⟩
    rintro y ⟨⟨p, hp, rfl⟩, ⟨r', c', -, -, -, -, h⟩⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, ev_inj, and_true] at h
    rw [h.2.2.1, ← h.1]
  · rintro t ⟨r, c, hr, hc, he, hrc, rfl⟩
    exact ⟨[ev r, ev c], ⟨r, c, hr, hc, he, hrc, rfl⟩, [ev c, ev c], ⟨c, hc, rfl⟩, rfl⟩
  · rintro x ⟨r, c, hr, hc, he, hrc, rfl⟩
    refine ⟨[ev c, ev c], ⟨⟨c, hc, rfl⟩, ⟨r, c, hr, hc, he, hrc, rfl⟩⟩, ?_⟩
    rintro y ⟨⟨p, hp, rfl⟩, ⟨r', c', -, -, -, -, h⟩⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, ev_inj, and_true] at h
    rw [h.2.2.1, ← h.2.1]
  · rintro t ht; exact absurd ht (Set.notMem_empty t)
  · rintro t ht; exact absurd ht (Set.notMem_empty t)
  · rintro x c v v' h; exact absurd h (Set.notMem_empty _)

theorem fwd_sem {x y : List ℕ} {μ : Assignment} :
    (x, y, μ) ∈ (Pattern.fwd none).sem (GH I) ↔
      ∃ a b, a < I.n ∧ b < I.n ∧ edgeB I a b = true ∧ a ≠ b ∧
        x = [ev a, ev a] ∧ y = [ev b, ev b] ∧ μ = Assignment.empty := by
  simp only [Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq, View.Src, View.Tgt, GH,
    Assignment.bindOpt]
  constructor
  · rintro ⟨e, n₁, n₂, ⟨a, b, ha, hb, he, hab, rfl⟩, ⟨-, ⟨p, hp, rfl⟩, ⟨r, c, -, -, -, -, h1⟩⟩,
      ⟨-, ⟨q, hq, rfl⟩, ⟨r', c', -, -, -, -, h2⟩⟩, rfl, rfl, rfl⟩
    simp only [List.cons_append, List.nil_append, List.cons.injEq, ev_inj, and_true] at h1 h2
    refine ⟨a, b, ha, hb, he, hab, ?_, ?_, rfl⟩
    · rw [h1.2.2.1, ← h1.1]
    · rw [h2.2.2.1, ← h2.2.1]
  · rintro ⟨a, b, ha, hb, he, hab, rfl, rfl, rfl⟩
    exact ⟨[ev a, ev b], _, _, ⟨a, b, ha, hb, he, hab, rfl⟩,
      ⟨⟨a, b, ha, hb, he, hab, rfl⟩, ⟨a, ha, rfl⟩, ⟨a, b, ha, hb, he, hab, rfl⟩⟩,
      ⟨⟨a, b, ha, hb, he, hab, rfl⟩, ⟨b, hb, rfl⟩, ⟨a, b, ha, hb, he, hab, rfl⟩⟩, rfl, rfl, rfl⟩

theorem chain_reach : ∀ (j a : ℕ) (ha : a < I.n) (y : List ℕ),
    Chain ((Pattern.fwd none).sem (GH I)) j [ev a, ev a] y →
      ∃ b, ∃ hb : b < I.n, y = [ev b, ev b] ∧ Relation.ReflTransGen I.Adj ⟨a, ha⟩ ⟨b, hb⟩
  | 0, a, ha, y, ⟨μ, h⟩ => by
    obtain ⟨a', b, ha', hb, he, hab, h1, rfl, -⟩ := (fwd_sem I).mp h
    simp only [List.cons.injEq, ev_inj, and_true] at h1
    obtain ⟨rfl, -⟩ := h1
    exact ⟨b, hb, rfl, .single ((edgeB_ne I hab ha hb).mp he)⟩
  | j + 1, a, ha, y, ⟨u, μ, h, hc⟩ => by
    obtain ⟨a', c, ha', hc', he, hac, h1, rfl, -⟩ := (fwd_sem I).mp h
    simp only [List.cons.injEq, ev_inj, and_true] at h1
    obtain ⟨rfl, -⟩ := h1
    obtain ⟨b, hb, rfl, hr⟩ := chain_reach j c hc' y hc
    exact ⟨b, hb, rfl, Relation.ReflTransGen.head ((edgeB_ne I hac ha hc').mp he) hr⟩

theorem reach_iff (a b : Fin I.n) :
    Relation.ReflTransGen I.Adj a b ↔ ∃ i, ([ev a, ev a], [ev b, ev b], Assignment.empty) ∈
      power (RN I) ((Pattern.fwd none).sem (GH I)) i := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, [ev a, ev a], ⟨a, a.2, rfl⟩, rfl⟩
    | @tail u v _ huv ih =>
      obtain ⟨i, hi⟩ := ih
      by_cases h : u = v
      · subst h; exact ⟨i, hi⟩
      · have hne : u.1 ≠ v.1 := fun e => h (Fin.ext e)
        have hstep : StepRel ((Pattern.fwd none).sem (GH I)) [ev u, ev u] [ev v, ev v] :=
          ⟨_, (fwd_sem I).mpr ⟨u, v, u.2, v.2, (edgeB_ne I hne u.2 v.2).mpr huv, hne, rfl, rfl, rfl⟩⟩
        cases i with
        | zero =>
          obtain ⟨x, -, hx⟩ := hi
          simp only [Prod.mk.injEq] at hx
          obtain ⟨rfl, h2, -⟩ := hx
          refine ⟨1, _, _, ?_, rfl⟩
          rw [← h2]; exact hstep
        | succ j =>
          obtain ⟨s', t', hc, hx⟩ := hi
          simp only [Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl, -⟩ := hx
          exact ⟨j + 2, _, _, chain_snoc hc hstep, rfl⟩
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      obtain ⟨x, -, hx⟩ := hi
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, h2, -⟩ := hx
      simp only [List.cons.injEq, ev_inj, and_true] at h2
      have : a = b := Fin.ext h2.1.symm
      subst this; exact .refl
    | succ j =>
      obtain ⟨s', t', hc, hx⟩ := hi
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, -⟩ := hx
      obtain ⟨b', hb', he, hr⟩ := chain_reach I j a a.2 _ hc
      simp only [List.cons.injEq, ev_inj, and_true] at he
      have : b = ⟨b', hb'⟩ := Fin.ext he.1
      rw [this]; exact hr

theorem power_empty {N : Set (List ℕ)} {S : Set (List ℕ × List ℕ × Assignment)} :
    ∀ {i : ℕ} {x y : List ℕ} {μ : Assignment}, (x, y, μ) ∈ power N S i → μ = Assignment.empty
  | 0, x, y, μ, ⟨n, _, h⟩ => by simp only [Prod.mk.injEq] at h; exact h.2.2
  | i + 1, x, y, μ, ⟨s, t, _, h⟩ => by simp only [Prod.mk.injEq] at h; exact h.2.2

theorem mem_out_iff (a b : Fin I.n) :
    [ev a, ev a, ev b, ev b] ∈ outSem (GH I) psiH omegaH ↔ Relation.ReflTransGen I.Adj a b := by
  rw [reach_iff]
  simp only [outSem, psiH, omegaH, Pattern.sem, Set.mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨s, t, μ, ⟨s₁, n₁, t₂, μ₁, μ₂, ⟨x, hx, rfl, rfl, rfl⟩,
      ⟨s', n', t', μa, μb, ⟨i, -, -, hp⟩, ⟨y, hy, rfl, rfl, rfl⟩, -, rfl, rfl, rfl⟩, -,
      rfl, rfl, rfl⟩, vs, hvs, hflat⟩
    have hμa := power_empty hp
    subst hμa
    rcases hvs with _ | ⟨h0, hvs⟩
    rcases hvs with _ | ⟨h1, hvs⟩
    rcases hvs with _ | _
    simp only [OutItem.Val, Assignment.join, Assignment.bindOpt, Assignment.empty] at h0 h1
    simp at h0 h1
    subst h0 h1
    obtain ⟨p, hp', rfl⟩ := hx
    obtain ⟨q, hq', rfl⟩ := hy
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
      List.nil_append, List.cons.injEq, ev_inj, and_true] at hflat
    obtain ⟨h1, -, h2, -⟩ := hflat
    subst h1 h2
    exact ⟨i, hp⟩
  · rintro ⟨i, hi⟩
    let s : List ℕ := [ev a, ev a]
    let t : List ℕ := [ev b, ev b]
    refine ⟨s, t, Assignment.join (Assignment.bindOpt (some 0) s)
      (Assignment.join Assignment.empty (Assignment.bindOpt (some 1) t)),
      ⟨s, s, t, _, _, ⟨s, ⟨a, a.2, rfl⟩, rfl, rfl, rfl⟩,
        ⟨s, t, t, _, _, ⟨i, Nat.zero_le _, by simp, hi⟩, ⟨t, ⟨b, b.2, rfl⟩, rfl, rfl, rfl⟩,
          ?_, rfl, rfl, rfl⟩, ?_, rfl, rfl, rfl⟩, [s, t], ?_, rfl⟩
    · intro x p q hp hq; simp [Assignment.empty] at hp
    · intro x p q hp hq
      simp only [Assignment.bindOpt] at hp
      split_ifs at hp with hx
      subst hx
      simp [Assignment.join, Assignment.empty, Assignment.bindOpt] at hq
    · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · simp [OutItem.Val, Assignment.join, Assignment.bindOpt]
      · simp [OutItem.Val, Assignment.join, Assignment.bindOpt, Assignment.empty]

theorem denotes_qH : qH.Denotes (DB I) (outSem (GH I) psiH omegaH) :=
  ⟨_, _, _, _, _, _, denotes_qN I, denotes_qE I, denotes_qS I, denotes_qT I, denotes_qL I,
    denotes_qP I, ⟨2, by norm_num, valid_GH I⟩, rfl⟩

theorem isYes_iff : Problem.IsYes paramH (red I) ↔ I ∈ STCON := by
  rw [mem_STCON, ← mem_out_iff]
  change Conforms [2] (DB I) ∧ (∃ R, qH.Denotes (DB I) R ∧ _ ∈ R) ↔ _
  have hc : Conforms [2] (DB I) := by
    refine List.Forall₂.cons (fun t ht => ?_) List.Forall₂.nil
    rw [List.mem_toFinset, mem_edgeList] at ht
    obtain ⟨r, c, -, -, -, rfl⟩ := ht
    rfl
  constructor
  · rintro ⟨-, R, hR, ht⟩
    rw [Query.Denotes.unique hR (denotes_qH I)] at ht
    exact ht
  · intro h
    exact ⟨hc, _, denotes_qH I, h⟩

/-- **Evaluation of the hardness query is `NL`-hard.** -/
theorem logSpaceHard : LogSpaceHard NL Spec.enc {i | Problem.IsYes paramH i} :=
  Cslib.Complexity.STCON.logSpaceComplete.2.trans ⟨red, logspace_red, fun I => (isYes_iff I).symm⟩

end PGQ.Hard
