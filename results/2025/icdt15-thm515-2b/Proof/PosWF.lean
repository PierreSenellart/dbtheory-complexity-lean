import Proof.PosLists
import Proof.Fitting

/-!
# Well-formedness and the number of examples, position by position
-/

namespace Spec

open Problem

variable (w : List Sym)

/-- `m` is the leftmost query marker. -/
def Q0 (m : ℕ) : Prop := w[m]? = some .query ∧ ∀ m' < m, w[m']? ≠ some .query

/-- `h` is an answer-variable token of the query. -/
def HeadTok (h : ℕ) : Prop := ∃ m0, Q0 w m0 ∧ NumAfter w m0 h

/-- `m` is the marker of an example. -/
def ExMark (m : ℕ) : Prop := w[m]? = some .pos ∨ w[m]? = some .neg

/-- `r` is a relation token whose atom belongs to the instance. -/
def Relevant (r : ℕ) : Prop := ∃ m, (ExMark w m ∨ Q0 w m) ∧ RelIn w m r

/-- Equal values. -/
def VEq (u u' : ℕ) : Prop := runVal w u = runVal w u'

/-- Equal indices in their lists. -/
def IEq (u u' : ℕ) : Prop := ixRun w u = ixRun w u'

/-- The lists after `p` and `p'` have the same length (with run indices). -/
def LenEqR (p p' : ℕ) : Prop :=
  (∀ u, NumAfter w p u → ∃ u', NumAfter w p' u' ∧ IEq w u u') ∧
  (∀ u', NumAfter w p' u' → ∃ u, NumAfter w p u ∧ IEq w u u')

/-- The lists after `p` and `p'` are equal (with run indices). -/
def ListEqR (p p' : ℕ) : Prop :=
  LenEqR w p p' ∧ ∀ u u', NumAfter w p u → NumAfter w p' u' → IEq w u u' → VEq w u u'

/-- The atoms at `r` and `r'` are equal. -/
def AtomEqR (r r' : ℕ) : Prop := VEq w r r' ∧ ListEqR w r r'

/-- The examples at `m` and `m'` are equal. -/
def ExEqR (m m' : ℕ) : Prop :=
  ListEqR w m m' ∧ (∀ r, RelIn w m r → ∃ r', RelIn w m' r' ∧ AtomEqR w r r') ∧
    (∀ r', RelIn w m' r' → ∃ r, RelIn w m r ∧ AtomEqR w r r')

/-- The list after `p` has the length of the answer-variable list. -/
def HeadLen (p : ℕ) : Prop :=
  (∀ u, NumAfter w p u → ∃ h, HeadTok w h ∧ IEq w u h) ∧
  (∀ h, HeadTok w h → ∃ u, NumAfter w p u ∧ IEq w u h)

/-- Well-formedness, position by position. -/
def WFPos : Prop :=
  (∀ h, HeadTok w h → ∃ m0 r u, Q0 w m0 ∧ RelIn w m0 r ∧ NumAfter w r u ∧ VEq w u h) ∧
  (∀ h h', HeadTok w h → HeadTok w h' → VEq w h h' → h = h') ∧
  (∀ m, ExMark w m → HeadLen w m) ∧
  (∀ r r', Relevant w r → Relevant w r' → VEq w r r' → LenEqR w r r')

theorem isHead_of_relIn {m r : ℕ} (h : RelIn w m r) : IsHead w r := Or.inl h.2.1

theorem isHead_of_q0 {m : ℕ} (h : Q0 w m) : IsHead w m := Or.inr (Or.inl h.1)

theorem isHead_of_exMark {m : ℕ} (h : ExMark w m) : IsHead w m := by
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem q0_unique {m m' : ℕ} (h : Q0 w m) (h' : Q0 w m') : m = m' := by
  rcases lt_trichotomy m m' with hl | rfl | hl
  · exact absurd h.1 (h'.2 m hl)
  · rfl
  · exact absurd h'.1 (h.2 m' hl)

theorem q0_exists (h : ∃ m : ℕ, w[m]? = some .query) : ∃ m0, Q0 w m0 := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

theorem query_eq_of_q0 {m0 : ℕ} (h : Q0 w m0) : (parse w).query = qAt w m0 :=
  parse_query_min w h.1 h.2

theorem query_eq_of_not (h : ¬ ∃ m0, Q0 w m0) : (parse w).query = (⟨[], []⟩ : CQ) := by
  apply parse_query_none
  intro m hm
  exact h (q0_exists w ⟨m, hm⟩)

theorem lenEq_iff_R {p p' : ℕ} (hp : IsHead w p) (hp' : IsHead w p') :
    LenEq w p p' ↔ LenEqR w p p' := by
  unfold LenEq LenEqR IEq
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu => ?_, fun u' hu' => ?_⟩
    · obtain ⟨u', hu', e⟩ := h1 u hu
      exact ⟨u', hu', by rw [← ixAfter_eq_ixRun w hp hu, ← ixAfter_eq_ixRun w hp' hu', e]⟩
    · obtain ⟨u, hu, e⟩ := h2 u' hu'
      exact ⟨u, hu, by rw [← ixAfter_eq_ixRun w hp hu, ← ixAfter_eq_ixRun w hp' hu', e]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu => ?_, fun u' hu' => ?_⟩
    · obtain ⟨u', hu', e⟩ := h1 u hu
      exact ⟨u', hu', by rw [ixAfter_eq_ixRun w hp hu, ixAfter_eq_ixRun w hp' hu', e]⟩
    · obtain ⟨u, hu, e⟩ := h2 u' hu'
      exact ⟨u, hu, by rw [ixAfter_eq_ixRun w hp hu, ixAfter_eq_ixRun w hp' hu', e]⟩

theorem listEq_iff_R {p p' : ℕ} (hp : IsHead w p) (hp' : IsHead w p') :
    ListEq w p p' ↔ ListEqR w p p' := by
  unfold ListEq ListEqR LenEqR IEq VEq
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun u hu => ?_, fun u' hu' => ?_⟩, fun u u' hu hu' e => ?_⟩
    · obtain ⟨u', hu', e, _⟩ := h1 u hu
      exact ⟨u', hu', by rw [← ixAfter_eq_ixRun w hp hu, ← ixAfter_eq_ixRun w hp' hu', e]⟩
    · obtain ⟨u, hu, e⟩ := h2 u' hu'
      exact ⟨u, hu, by rw [← ixAfter_eq_ixRun w hp hu, ← ixAfter_eq_ixRun w hp' hu', e]⟩
    · obtain ⟨u'', hu'', e', hv⟩ := h1 u hu
      have : u'' = u' := numAfter_inj w hu'' hu' (by
        rw [e', ixAfter_eq_ixRun w hp hu, ixAfter_eq_ixRun w hp' hu', e])
      subst this
      exact hv.symm
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun u hu => ?_, fun u' hu' => ?_⟩
    · obtain ⟨u', hu', e⟩ := h1 u hu
      exact ⟨u', hu', by rw [ixAfter_eq_ixRun w hp hu, ixAfter_eq_ixRun w hp' hu', e],
        (h3 u u' hu hu' e).symm⟩
    · obtain ⟨u, hu, e⟩ := h2 u' hu'
      exact ⟨u, hu, by rw [ixAfter_eq_ixRun w hp hu, ixAfter_eq_ixRun w hp' hu', e]⟩

/-- The atom at a relation token. -/
def atomAt (r : ℕ) : Atom := ⟨runVal w r, numsAfter w r⟩

theorem mem_atomsAfter' (m : ℕ) (α : Atom) :
    α ∈ atomsAfter w m ↔ ∃ r, RelIn w m r ∧ α = atomAt w r := by
  rw [mem_atomsAfter]
  constructor
  · rintro ⟨r, h1, h2, h3⟩
    exact ⟨r, h1, by cases α; simp_all [atomAt]⟩
  · rintro ⟨r, h1, rfl⟩
    exact ⟨r, h1, rfl, rfl⟩

theorem atomAt_eq_iff {r r' : ℕ} (hr : IsHead w r) (hr' : IsHead w r') :
    atomAt w r = atomAt w r' ↔ AtomEqR w r r' := by
  unfold atomAt AtomEqR VEq
  rw [Atom.mk.injEq, numsAfter_eq_iff, listEq_iff_R w hr hr']

theorem exAt_eq_iff {m m' : ℕ} (hm : IsHead w m) (hm' : IsHead w m') :
    exAt w m = exAt w m' ↔ ExEqR w m m' := by
  unfold exAt ExEqR
  rw [DataExample.mk.injEq, numsAfter_eq_iff, listEq_iff_R w hm hm', and_comm, Finset.ext_iff]
  simp only [List.mem_toFinset, mem_atomsAfter']
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨fun r hr => ?_, fun r' hr' => ?_⟩
    · obtain ⟨r', h1, h2⟩ := (h (atomAt w r)).mp ⟨r, hr, rfl⟩
      exact ⟨r', h1, (atomAt_eq_iff w (isHead_of_relIn w hr) (isHead_of_relIn w h1)).mp h2⟩
    · obtain ⟨r, h1, h2⟩ := (h (atomAt w r')).mpr ⟨r', hr', rfl⟩
      exact ⟨r, h1, (atomAt_eq_iff w (isHead_of_relIn w h1) (isHead_of_relIn w hr')).mp h2.symm⟩
  · rintro ⟨h1, h2⟩ α
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨r', hr', he⟩ := h1 r hr
      exact ⟨r', hr', (atomAt_eq_iff w (isHead_of_relIn w hr) (isHead_of_relIn w hr')).mpr he⟩
    · rintro ⟨r', hr', rfl⟩
      obtain ⟨r, hr, he⟩ := h2 r' hr'
      exact ⟨r, hr, ((atomAt_eq_iff w (isHead_of_relIn w hr) (isHead_of_relIn w hr')).mpr he).symm⟩

theorem mem_atoms_parse (α : Atom) :
    α ∈ (parse w).Atoms ↔ ∃ r, Relevant w r ∧ α = atomAt w r := by
  unfold Instance.Atoms Relevant
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨e, he, h⟩ | ⟨e, he, h⟩)
    · by_cases hq : ∃ m0, Q0 w m0
      · obtain ⟨m0, hm0⟩ := hq
        rw [query_eq_of_q0 w hm0] at h
        obtain ⟨r, hr, rfl⟩ := (mem_atomsAfter' w m0 α).mp h
        exact ⟨r, ⟨m0, Or.inr hm0, hr⟩, rfl⟩
      · rw [query_eq_of_not w hq] at h
        simp at h
    · obtain ⟨m, hm, rfl⟩ := (mem_parse_pos w e).mp he
      obtain ⟨r, hr, rfl⟩ := (mem_atomsAfter' w m α).mp (List.mem_toFinset.mp h)
      exact ⟨r, ⟨m, Or.inl (Or.inl hm), hr⟩, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := (mem_parse_neg w e).mp he
      obtain ⟨r, hr, rfl⟩ := (mem_atomsAfter' w m α).mp (List.mem_toFinset.mp h)
      exact ⟨r, ⟨m, Or.inl (Or.inr hm), hr⟩, rfl⟩
  · rintro ⟨r, ⟨m, (hm | hm) | hm, hr⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨exAt w m, (mem_parse_pos w _).mpr ⟨m, hm, rfl⟩,
        List.mem_toFinset.mpr ((mem_atomsAfter' w m _).mpr ⟨r, hr, rfl⟩)⟩)
    · exact Or.inr (Or.inr ⟨exAt w m, (mem_parse_neg w _).mpr ⟨m, hm, rfl⟩,
        List.mem_toFinset.mpr ((mem_atomsAfter' w m _).mpr ⟨r, hr, rfl⟩)⟩)
    · left
      rw [query_eq_of_q0 w hm]
      exact (mem_atomsAfter' w m _).mpr ⟨r, hr, rfl⟩

theorem headTok_iff {m0 : ℕ} (hm0 : Q0 w m0) (h : ℕ) : HeadTok w h ↔ NumAfter w m0 h :=
  ⟨fun ⟨m, hm, hh⟩ => q0_unique w hm hm0 ▸ hh, fun hh => ⟨m0, hm0, hh⟩⟩

theorem headLen_iff {m : ℕ} (hm : IsHead w m) :
    HeadLen w m ↔ (numsAfter w m).length = (parse w).query.head.length := by
  by_cases hq : ∃ m0, Q0 w m0
  · obtain ⟨m0, hm0⟩ := hq
    rw [query_eq_of_q0 w hm0]
    change _ ↔ (numsAfter w m).length = (numsAfter w m0).length
    rw [length_eq_iff, lenEq_iff_R w hm (isHead_of_q0 w hm0)]
    unfold HeadLen LenEqR
    simp only [headTok_iff w hm0]
  · rw [query_eq_of_not w hq]
    have hno : ∀ h, ¬ HeadTok w h := fun h ⟨m0, hm0, _⟩ => hq ⟨m0, hm0⟩
    simp only [List.length_nil, List.length_eq_zero_iff]
    unfold HeadLen
    constructor
    · rintro ⟨h1, _⟩
      apply List.eq_nil_of_length_eq_zero
      by_contra hne
      obtain ⟨u, hu, _⟩ := (lt_length_numsAfter w m 0).mp (Nat.pos_of_ne_zero hne)
      obtain ⟨h, hh, _⟩ := h1 u hu
      exact hno h hh
    · intro h
      refine ⟨fun u hu => ?_, fun h hh => absurd hh (hno h)⟩
      have := (lt_length_numsAfter w m _).mpr ⟨u, hu, rfl⟩
      simp [h] at this

theorem wf_iff : (parse w).WellFormed ↔ WFPos w := by
  unfold Instance.WellFormed WFPos
  rw [← and_assoc (a := ∀ e ∈ (parse w).pos, _)]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · -- safety
    unfold CQ.Safe
    by_cases hq : ∃ m0, Q0 w m0
    · obtain ⟨m0, hm0⟩ := hq
      rw [query_eq_of_q0 w hm0]
      simp only [qAt, mem_numsAfter, mem_atomsAfter']
      constructor
      · intro h hh hhead
        rw [headTok_iff w hm0] at hhead
        obtain ⟨α, ⟨r, hr, rfl⟩, hv⟩ := h _ ⟨hh, hhead, rfl⟩
        obtain ⟨u, hu, hv'⟩ := (mem_numsAfter w r _).mp hv
        exact ⟨m0, r, u, hm0, hr, hu, hv'⟩
      · rintro h v ⟨hh, hhead, rfl⟩
        obtain ⟨m0', r, u, hm0', hr, hu, hv⟩ := h hh ((headTok_iff w hm0 hh).mpr hhead)
        rw [q0_unique w hm0' hm0] at hr
        exact ⟨atomAt w r, ⟨r, hr, rfl⟩, (mem_numsAfter w r _).mpr ⟨u, hu, hv⟩⟩
    · rw [query_eq_of_not w hq]
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_iff]
      exact fun h ⟨m0, hm0, _⟩ => absurd ⟨m0, hm0⟩ hq
  · -- distinct answer variables
    by_cases hq : ∃ m0, Q0 w m0
    · obtain ⟨m0, hm0⟩ := hq
      rw [query_eq_of_q0 w hm0]
      simp only [qAt, nodup_numsAfter_iff, headTok_iff w hm0]
      rfl
    · rw [query_eq_of_not w hq]
      simp only [List.nodup_nil, true_iff]
      exact fun h _ ⟨m0, hm0, _⟩ => absurd ⟨m0, hm0⟩ hq
  · -- lengths of the example tuples
    show _ ↔ (∀ m, (w[m]? = some .pos ∨ w[m]? = some .neg) → HeadLen w m)
    constructor
    · rintro ⟨hp, hn⟩ m (hm | hm)
      · have hhm : IsHead w m := isHead_of_exMark w (Or.inl hm)
        exact (headLen_iff w hhm).mpr (hp _ ((mem_parse_pos w _).mpr ⟨m, hm, rfl⟩))
      · have hhm : IsHead w m := isHead_of_exMark w (Or.inr hm)
        exact (headLen_iff w hhm).mpr (hn _ ((mem_parse_neg w _).mpr ⟨m, hm, rfl⟩))
    · intro h
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · obtain ⟨m, hm, rfl⟩ := (mem_parse_pos w e).mp he
        exact (headLen_iff w (isHead_of_exMark w (Or.inl hm))).mp (h m (Or.inl hm))
      · obtain ⟨m, hm, rfl⟩ := (mem_parse_neg w e).mp he
        exact (headLen_iff w (isHead_of_exMark w (Or.inr hm))).mp (h m (Or.inr hm))
  · -- arities
    simp only [mem_atoms_parse]
    constructor
    · intro h r r' hr hr' hv
      have := h _ ⟨r, hr, rfl⟩ _ ⟨r', hr', rfl⟩ hv
      have hhr : IsHead w r := let ⟨_, _, h⟩ := hr; isHead_of_relIn w h
      have hhr' : IsHead w r' := let ⟨_, _, h⟩ := hr'; isHead_of_relIn w h
      exact (lenEq_iff_R w hhr hhr').mp ((length_eq_iff w r r').mp this)
    · rintro h α ⟨r, hr, rfl⟩ β ⟨r', hr', rfl⟩ hv
      have hhr : IsHead w r := let ⟨_, _, h⟩ := hr; isHead_of_relIn w h
      have hhr' : IsHead w r' := let ⟨_, _, h⟩ := hr'; isHead_of_relIn w h
      exact (length_eq_iff w r r').mpr ((lenEq_iff_R w hhr hhr').mpr (h r r' hr hr' hv))

/-- At least `i` pairwise different examples at markers `mk`. -/
def ManyEx (mk : Sym) (i : ℕ) : Prop :=
  ∃ ps : Fin i → ℕ, (∀ a, w[ps a]? = some mk) ∧ ∀ a a', a ≠ a' → ¬ ExEqR w (ps a) (ps a')

/-- More than `b` examples, position by position. -/
def NumExPos (b : ℕ) : Prop := ∃ i j, i + j = b + 1 ∧ ManyEx w .pos i ∧ ManyEx w .neg j

theorem le_card_iff_inj {α : Type} [DecidableEq α] (S : Finset α) (i : ℕ) :
    i ≤ S.card ↔ ∃ f : Fin i → α, (∀ a, f a ∈ S) ∧ Function.Injective f := by
  constructor
  · intro h
    obtain ⟨t, ht, hc⟩ := Finset.le_card_iff_exists_subset_card.mp h
    let e := t.equivFin
    refine ⟨fun a => (e.symm (Fin.cast hc.symm a)).1, fun a => ht (e.symm _).2, ?_⟩
    intro a a' haa
    have := e.symm.injective (Subtype.ext haa)
    exact Fin.cast_injective _ this
  · rintro ⟨f, hf, hinj⟩
    have := Finset.card_le_card_of_injOn f (s := Finset.univ) (fun a _ => hf a)
      (fun a _ a' _ h => hinj h)
    simpa using this

theorem manyEx_iff (mk : Sym) (hmk : mk = .pos ∨ mk = .neg) (S : Finset DataExample)
    (hS : ∀ e, e ∈ S ↔ ∃ m, w[m]? = some mk ∧ e = exAt w m) (i : ℕ) :
    i ≤ S.card ↔ ManyEx w mk i := by
  classical
  have hhead : ∀ m, w[m]? = some mk → IsHead w m := fun m hm =>
    isHead_of_exMark w (by rcases hmk with rfl | rfl; exact Or.inl hm; exact Or.inr hm)
  rw [le_card_iff_inj]
  constructor
  · rintro ⟨f, hf, hinj⟩
    choose ps hps hpe using fun a => (hS (f a)).mp (hf a)
    refine ⟨ps, hps, fun a a' hne he => hne (hinj ?_)⟩
    rw [hpe a, hpe a', (exAt_eq_iff w (hhead _ (hps a)) (hhead _ (hps a'))).mpr he]
  · rintro ⟨ps, hps, hne⟩
    refine ⟨fun a => exAt w (ps a), fun a => (hS _).mpr ⟨ps a, hps a, rfl⟩, fun a a' he => ?_⟩
    by_contra hne'
    exact hne a a' hne' ((exAt_eq_iff w (hhead _ (hps a)) (hhead _ (hps a'))).mp he)

theorem lt_numEx_iff (b : ℕ) : b < (parse w).numExamples ↔ NumExPos w b := by
  unfold Instance.numExamples NumExPos
  have hp := manyEx_iff w .pos (Or.inl rfl) _ (mem_parse_pos w)
  have hn := manyEx_iff w .neg (Or.inr rfl) _ (mem_parse_neg w)
  constructor
  · intro h
    refine ⟨min (parse w).pos.card (b + 1), b + 1 - min (parse w).pos.card (b + 1), by omega,
      (hp _).mp (min_le_left _ _), (hn _).mp (by omega)⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    have := (hp i).mpr hi
    have := (hn j).mpr hj
    omega

end Spec
