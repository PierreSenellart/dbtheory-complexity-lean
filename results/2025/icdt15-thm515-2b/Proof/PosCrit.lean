import Proof.PosWF

/-!
# The criterion, position by position
-/

namespace Spec

open Problem

/-- Closure of a set of tuples under changing one coordinate at a time. -/
theorem prod_closure {n : ℕ} (S : Fin n → Set ℕ) (F : (Fin n → ℕ) → Prop) (c0 : Fin n → ℕ)
    (hc0 : ∀ t, c0 t ∈ S t) (h0 : F c0)
    (hstep : ∀ c, F c → (∀ t, c t ∈ S t) → ∀ t0, ∀ s ∈ S t0, F (Function.update c t0 s)) :
    ∀ c, (∀ t, c t ∈ S t) → F c := by
  intro c hc
  let ck : ℕ → Fin n → ℕ := fun k t => if (t : ℕ) < k then c t else c0 t
  have hck : ∀ k t, ck k t ∈ S t := by
    intro k t
    simp only [ck]
    split_ifs
    · exact hc t
    · exact hc0 t
  have key : ∀ k, F (ck k) := by
    intro k
    induction k with
    | zero => simpa [ck] using h0
    | succ k ih =>
      by_cases hk : k < n
      · have : ck (k + 1) = Function.update (ck k) ⟨k, hk⟩ (c ⟨k, hk⟩) := by
          funext t
          simp only [ck, Function.update]
          by_cases ht : t = ⟨k, hk⟩
          · subst ht
            simp
          · rw [dif_neg ht]
            have : (t : ℕ) ≠ k := fun h => ht (Fin.ext h)
            by_cases htk : (t : ℕ) < k
            · simp [htk, show (t : ℕ) < k + 1 by omega]
            · simp [htk, show ¬ (t : ℕ) < k + 1 by omega]
        rw [this]
        exact hstep _ ih (hck k) _ _ (hc _)
      · have : ck (k + 1) = ck k := by
          funext t
          simp only [ck]
          have := t.isLt
          simp [show (t : ℕ) < k + 1 by omega, show (t : ℕ) < k by omega]
        rw [this]
        exact ih
  have : ck n = c := by
    funext t
    simp [ck, t.isLt]
  rw [← this]
  exact key n

variable (w : List Sym)

/-- The label of a label position: `none` for the negative marker `n`, the index otherwise. -/
noncomputable def labOf (n l : ℕ) : Option ℕ := if l = n then none else some (ixRun w l)

section Defs

variable {m : ℕ} (ps : Fin m → ℕ) (n : ℕ)

/-- The relation tokens `rs` in the positive examples and `r0` in the instance make a fact
of the product. -/
def PF (r0 : ℕ) (rs : Fin m → ℕ) : Prop :=
  Relevant w r0 ∧ ∀ i, RelIn w (ps i) (rs i) ∧ VEq w (rs i) r0

/-- A column of the product fact: arguments with the same index. -/
def Col (r0 : ℕ) (rs : Fin m → ℕ) (u0 : ℕ) (us : Fin m → ℕ) : Prop :=
  NumAfter w r0 u0 ∧ ∀ i, NumAfter w (rs i) (us i) ∧ IEq w (us i) u0

/-- The label at `l` is allowed for the tuple of values at `us`. -/
def ValidL (us : Fin m → ℕ) (l : ℕ) : Prop :=
  l = n ∨ (HeadTok w l ∧ ∀ i, ∃ e, NumAfter w (ps i) e ∧ IEq w e l ∧ VEq w e (us i))

/-- The labelled product is not safe, position by position. -/
def UnsafePos : Prop :=
  ∃ h, HeadTok w h ∧ ∀ r0 rs, PF w ps r0 rs → ∀ u0 us, Col w r0 rs u0 us →
    ¬ ∀ i, ∃ e, NumAfter w (ps i) e ∧ IEq w e h ∧ VEq w e (us i)

/-- The conditions on a homomorphism `H` from the labelled product to the example at `n`. -/
def HomPos (H : (Fin m → ℕ) → ℕ → ℕ → Prop) : Prop :=
  (∀ us l y, H us l y → (∀ i, us i < w.length) ∧ l < w.length ∧ y < w.length) ∧
  (∀ us l y us', H us l y → (∀ i, us' i < w.length) → (∀ i, VEq w (us i) (us' i)) → H us' l y) ∧
  (∀ us l y us' y', H us l y → H us' l y' → (∀ i, VEq w (us i) (us' i)) → VEq w y y') ∧
  (∀ h, HeadTok w h → ∀ es : Fin m → ℕ, (∀ i, NumAfter w (ps i) (es i) ∧ IEq w (es i) h) →
    ∀ c, NumAfter w n c → IEq w c h → H es h c) ∧
  (∀ r0 rs, PF w ps r0 rs → ∃ G, RelIn w n G ∧ VEq w G r0 ∧ ∀ z, NumAfter w G z →
    ∀ u0 us, Col w r0 rs u0 us → IEq w u0 z → ∃ y, H us n y ∧ VEq w y z) ∧
  (∀ r0 rs, PF w ps r0 rs → ∀ G, RelIn w n G → VEq w G r0 →
    (∀ z, NumAfter w G z → ∀ u0 us, Col w r0 rs u0 us → IEq w u0 z →
      ∃ l y, ValidL w ps n us l ∧ H us l y ∧ VEq w y z) →
    ∀ z0, NumAfter w G z0 → ∀ u0 us, Col w r0 rs u0 us → IEq w u0 z0 →
    ∀ l y, ValidL w ps n us l → H us l y →
      ∃ G', RelIn w n G' ∧ VEq w G' r0 ∧ ∀ z', NumAfter w G' z' →
        (IEq w z' z0 → VEq w z' y) ∧
        (¬ IEq w z' z0 → ∃ z, NumAfter w G z ∧ IEq w z z' ∧ VEq w z z'))

/-- The labelled product maps to the example at `n`, position by position. -/
def CritPos : Prop := ∃ H, HomPos w ps n H

end Defs

section Bridge

variable {w}

theorem isHead_of_numAfter_head {p u : ℕ} (hp : IsHead w p) (hu : NumAfter w p u) :
    ixAfter w p u = ixRun w u := ixAfter_eq_ixRun w hp hu

theorem lt_length_iff_run {p : ℕ} (hp : IsHead w p) (t : ℕ) :
    t < (numsAfter w p).length ↔ ∃ u, NumAfter w p u ∧ ixRun w u = t := by
  rw [lt_length_numsAfter]
  exact exists_congr fun u => and_congr_right fun hu => by rw [ixAfter_eq_ixRun w hp hu]

theorem getD_run {p u : ℕ} (hp : IsHead w p) (hu : NumAfter w p u) :
    (numsAfter w p).getD (ixRun w u) 0 = runVal w u := by
  rw [← ixAfter_eq_ixRun w hp hu, getD_numsAfter w hu]

theorem numAfter_inj_run {p u u' : ℕ} (hp : IsHead w p) (hu : NumAfter w p u)
    (hu' : NumAfter w p u') (h : IEq w u u') : u = u' :=
  numAfter_inj w hu hu' (by rw [ixAfter_eq_ixRun w hp hu, ixAfter_eq_ixRun w hp hu']; exact h)

theorem k_iff (j : ℕ) :
    j < (parse w).query.head.length ↔ ∃ h, HeadTok w h ∧ ixRun w h = j := by
  by_cases hq : ∃ m0, Q0 w m0
  · obtain ⟨m0, hm0⟩ := hq
    rw [query_eq_of_q0 w hm0]
    change j < (numsAfter w m0).length ↔ _
    rw [lt_length_iff_run (isHead_of_q0 w hm0)]
    simp only [headTok_iff w hm0]
  · rw [query_eq_of_not w hq]
    simp only [List.length_nil, Nat.not_lt_zero, false_iff, not_exists, not_and]
    exact fun h ⟨m0, hm0, _⟩ => absurd ⟨m0, hm0⟩ hq

theorem relevant_of_relIn {p r : ℕ} (hp : ExMark w p) (hr : RelIn w p r) : Relevant w r :=
  ⟨p, Or.inl hp, hr⟩

theorem isHead_of_relevant {r : ℕ} (hr : Relevant w r) : IsHead w r :=
  let ⟨_, _, h⟩ := hr
  isHead_of_relIn w h

theorem length_eq_of_relevant (hwf : WFPos w) {r r' : ℕ} (hr : Relevant w r)
    (hr' : Relevant w r') (hv : VEq w r r') :
    (numsAfter w r).length = (numsAfter w r').length :=
  (length_eq_iff w r r').mpr ((lenEq_iff_R w (isHead_of_relevant hr)
    (isHead_of_relevant hr')).mpr (hwf.2.2.2 r r' hr hr' hv))

theorem mem_facts_exAt (p : ℕ) (α : Atom) :
    α ∈ (exAt w p).facts ↔ ∃ G, RelIn w p G ∧ α = atomAt w G := by
  simp only [exAt, List.mem_toFinset, mem_atomsAfter']

theorem numsAfter_eq_ofFn {G nn : ℕ} (hG : IsHead w G) (c : Fin nn → ℕ)
    (hlen : (numsAfter w G).length = nn)
    (hc : ∀ z (hz : NumAfter w G z) (ht : ixRun w z < nn), runVal w z = c ⟨ixRun w z, ht⟩) :
    numsAfter w G = List.ofFn c := by
  apply List.ext_getElem (by simp [hlen])
  intro t h1 h2
  obtain ⟨z, hz, rfl⟩ := (lt_length_iff_run hG t).mp h1
  have := getD_run hG hz
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  rw [this, List.getElem_ofFn, hc z hz]

theorem runVal_of_ofFn {G nn : ℕ} (hG : IsHead w G) (c : Fin nn → ℕ)
    (h : numsAfter w G = List.ofFn c) {z : ℕ} (hz : NumAfter w G z) :
    ∃ ht : ixRun w z < nn, runVal w z = c ⟨ixRun w z, ht⟩ := by
  have hlt : ixRun w z < (numsAfter w G).length :=
    (lt_length_iff_run hG _).mpr ⟨z, hz, rfl⟩
  have hlen : (numsAfter w G).length = nn := by rw [h]; simp
  refine ⟨hlen ▸ hlt, ?_⟩
  have := getD_run hG hz
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at this
  rw [← this]
  simp only [h, List.getElem_ofFn]

theorem numAfter_lt {p u : ℕ} (h : NumAfter w p u) : u < w.length :=
  (List.getElem?_eq_some_iff.mp h.2.1).1

theorem relIn_lt {p u : ℕ} (h : RelIn w p u) : u < w.length :=
  (List.getElem?_eq_some_iff.mp h.2.1).1

theorem headTok_lt {h : ℕ} (hh : HeadTok w h) : h < w.length :=
  let ⟨_, _, hn⟩ := hh
  numAfter_lt hn

theorem ofFn_getD (l : List ℕ) {nn : ℕ} (h : l.length = nn) :
    List.ofFn (fun t : Fin nn => l.getD t 0) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem labOf_head {n h : ℕ} (hn : w[n]? = some .neg) (hh : HeadTok w h) :
    labOf w n h = some (ixRun w h) := by
  have : h ≠ n := by
    rintro rfl
    obtain ⟨_, _, hh⟩ := hh
    rw [hh.2.1] at hn
    exact Sym.noConfusion (Option.some.inj hn)
  simp [labOf, this]

theorem labOf_self (n : ℕ) : labOf w n n = none := by simp [labOf]

theorem exMark_neg {n : ℕ} (hn : w[n]? = some .neg) : ExMark w n := Or.inr hn

theorem head_eq_of_ix {h h' : ℕ} (hh : HeadTok w h) (hh' : HeadTok w h') (he : IEq w h h') :
    h = h' := by
  obtain ⟨m0, hm0, hu⟩ := hh
  obtain ⟨m0', hm0', hu'⟩ := hh'
  rw [q0_unique w hm0' hm0] at hu'
  exact numAfter_inj_run (isHead_of_q0 w hm0) hu hu' he

set_option linter.unusedSectionVars false

section Prod

variable (hwf : WFPos w) {m : ℕ} {ps : Fin m → ℕ} (hps : ∀ i, w[ps i]? = some .pos)
include hwf hps

theorem exMark_ps (i : Fin m) : ExMark w (ps i) := Or.inl (hps i)

theorem pf_len {r0 : ℕ} {rs : Fin m → ℕ} (h : PF w ps r0 rs) (i : Fin m) :
    (numsAfter w (rs i)).length = (numsAfter w r0).length :=
  length_eq_of_relevant hwf (relevant_of_relIn (exMark_ps hwf hps i) (h.2 i).1) h.1 (h.2 i).2

theorem pf_prodFact {r0 : ℕ} {rs : Fin m → ℕ} (h : PF w ps r0 rs) :
    ProdFact (parse w) (fun i => exAt w (ps i)) (runVal w r0) (numsAfter w r0).length
      (fun t i => (numsAfter w (rs i)).getD t 0) := by
  refine ⟨⟨atomAt w r0, (mem_atoms_parse w _).mpr ⟨r0, h.1, rfl⟩, rfl, rfl⟩, fun i => ?_⟩
  rw [mem_facts_exAt]
  refine ⟨rs i, (h.2 i).1, ?_⟩
  simp only [atomAt, Atom.mk.injEq]
  exact ⟨(h.2 i).2.symm, ofFn_getD _ (pf_len hwf hps h i)⟩

theorem prodFact_pf {R nn : ℕ} {V : Fin nn → Fin m → ℕ}
    (h : ProdFact (parse w) (fun i => exAt w (ps i)) R nn V) :
    ∃ r0 rs, PF w ps r0 rs ∧ runVal w r0 = R ∧ (numsAfter w r0).length = nn ∧
      ∀ i, numsAfter w (rs i) = List.ofFn (fun t => V t i) := by
  obtain ⟨⟨β, hβ, h1, h2⟩, hf⟩ := h
  obtain ⟨r0, hr0, rfl⟩ := (mem_atoms_parse w β).mp hβ
  choose rs hrs hre using fun i => (mem_facts_exAt (ps i) _).mp (hf i)
  refine ⟨r0, rs, ⟨hr0, fun i => ⟨hrs i, ?_⟩⟩, h1, h2, fun i => ?_⟩
  · have := congrArg Atom.rel (hre i)
    simp only [atomAt] at this
    unfold VEq
    rw [← this, ← h1]
    rfl
  · have := congrArg Atom.args (hre i)
    simp only [atomAt] at this
    exact this.symm

theorem col_exists {r0 : ℕ} {rs : Fin m → ℕ} (h : PF w ps r0 rs) {t : ℕ}
    (ht : t < (numsAfter w r0).length) :
    ∃ u0 us, Col w r0 rs u0 us ∧ ixRun w u0 = t ∧ ∀ i, ixRun w (us i) = t := by
  obtain ⟨u0, hu0, rfl⟩ := (lt_length_iff_run (isHead_of_relevant h.1) _).mp ht
  have hus : ∀ i, ∃ u, NumAfter w (rs i) u ∧ ixRun w u = ixRun w u0 := fun i =>
    (lt_length_iff_run (isHead_of_relIn w (h.2 i).1) _).mp (by rw [pf_len hwf hps h i]; exact ht)
  choose us hus1 hus2 using hus
  exact ⟨u0, us, ⟨hu0, fun i => ⟨hus1 i, hus2 i⟩⟩, rfl, hus2⟩

theorem col_val {r0 : ℕ} {rs : Fin m → ℕ} (h : PF w ps r0 rs) {u0 : ℕ} {us : Fin m → ℕ}
    (hc : Col w r0 rs u0 us) (i : Fin m) :
    (numsAfter w (rs i)).getD (ixRun w u0) 0 = runVal w (us i) := by
  rw [← (hc.2 i).2]
  exact getD_run (isHead_of_relIn w (h.2 i).1) (hc.2 i).1

theorem entry_exists {h p : ℕ} (hh : HeadTok w h) (hp : ExMark w p) :
    ∃ e, NumAfter w p e ∧ IEq w e h :=
  (hwf.2.2.1 p hp).2 h hh

theorem aT_head {h : ℕ} {es : Fin m → ℕ} (he : ∀ i, NumAfter w (ps i) (es i) ∧ IEq w (es i) h) :
    aT (fun i => exAt w (ps i)) (ixRun w h) = fun i => runVal w (es i) := by
  funext i
  rw [aT, ← (he i).2]
  exact getD_run (isHead_of_exMark w (exMark_ps hwf hps i)) (he i).1

theorem unsafe_iff : Unsafe (parse w) (fun i => exAt w (ps i)) ↔ UnsafePos w ps := by
  unfold Unsafe UnsafePos
  constructor
  · rintro ⟨j, hj, hno⟩
    obtain ⟨h, hh, rfl⟩ := (k_iff _).mp hj
    refine ⟨h, hh, fun r0 rs hpf u0 us hc hall => hno ?_⟩
    choose es hes1 hes2 hes3 using hall
    have ht : ixRun w u0 < (numsAfter w r0).length :=
      (lt_length_iff_run (isHead_of_relevant hpf.1) _).mpr ⟨u0, hc.1, rfl⟩
    refine ⟨_, _, _, ⟨ixRun w u0, ht⟩, pf_prodFact hwf hps hpf, ?_⟩
    rw [aT_head hwf hps (fun i => ⟨hes1 i, hes2 i⟩)]
    funext i
    simp only
    rw [col_val hwf hps hpf hc i]
    exact (hes3 i).symm
  · rintro ⟨h, hh, hno⟩
    refine ⟨ixRun w h, (k_iff _).mpr ⟨h, hh, rfl⟩, ?_⟩
    rintro ⟨R, nn, V, t, hpf, hVt⟩
    obtain ⟨r0, rs, hpf', hR, hlen, hrs⟩ := prodFact_pf hwf hps hpf
    obtain ⟨u0, us, hc, hu0, hus⟩ := col_exists hwf hps hpf' (t := t) (by rw [hlen]; exact t.isLt)
    apply hno r0 rs hpf' u0 us hc
    intro i
    obtain ⟨e, he1, he2⟩ := entry_exists hwf hps hh (exMark_ps hwf hps i)
    refine ⟨e, he1, he2, ?_⟩
    have a1 : runVal w e = aT (fun i => exAt w (ps i)) (ixRun w h) i := by
      rw [aT, ← he2]
      exact (getD_run (isHead_of_exMark w (exMark_ps hwf hps i)) he1).symm
    have a2 : V t i = runVal w (us i) := by
      have := col_val hwf hps hpf' hc i
      rw [hrs i, hu0, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at this
      simpa using this
    unfold VEq
    rw [a1, ← hVt, a2]

theorem critPos_of_crit {n : ℕ} (hn : w[n]? = some .neg)
    (h : Crit (parse w) (fun i => exAt w (ps i)) (exAt w n)) : CritPos w ps n := by
  classical
  obtain ⟨g, hg1, hg2⟩ := h
  have hnlt : n < w.length := (List.getElem?_eq_some_iff.mp hn).1
  refine ⟨fun us l y => ((∀ i, us i < w.length) ∧ l < w.length ∧ y < w.length) ∧
    (l = n ∨ HeadTok w l) ∧ runVal w y = g (fun i => runVal w (us i)) (labOf w n l),
    fun us l y h => h.1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro us l y us' ⟨⟨_, hl1, hy1⟩, hl, hy⟩ hb hv
    refine ⟨⟨hb, hl1, hy1⟩, hl, ?_⟩
    rw [hy]
    congr 1
    funext i
    exact hv i
  · rintro us l y us' y' ⟨_, _, hy⟩ ⟨_, _, hy'⟩ hv
    unfold VEq
    rw [hy, hy']
    congr 1
    funext i
    exact hv i
  · intro h hh es hes c hc hch
    refine ⟨⟨fun i => numAfter_lt (hes i).1, headTok_lt hh, numAfter_lt hc⟩, Or.inr hh, ?_⟩
    rw [labOf_head hn hh, ← aT_head hwf hps hes, hg1 _ ((k_iff _).mpr ⟨h, hh, rfl⟩), ← hch]
    exact (getD_run (isHead_of_exMark w (exMark_neg hn)) hc).symm
  · intro r0 rs hpf
    have hp := pf_prodFact hwf hps hpf
    have hmem := hg2 _ _ _ (fun _ => none) hp (fun t j h => by simp at h)
    obtain ⟨G, hG, hGe⟩ := (mem_facts_exAt n _).mp hmem
    simp only [atomAt, Atom.mk.injEq] at hGe
    refine ⟨G, hG, hGe.1.symm, fun z hz u0 us hc hcz =>
      ⟨z, ⟨⟨fun i => numAfter_lt (hc.2 i).1, hnlt, numAfter_lt hz⟩, Or.inl rfl, ?_⟩, rfl⟩⟩
    obtain ⟨ht, hv⟩ := runVal_of_ofFn (isHead_of_relIn w hG) _ hGe.2.symm hz
    rw [hv, labOf_self]
    congr 1
    funext i
    show (numsAfter w (rs i)).getD (ixRun w z) 0 = _
    rw [← hcz]
    exact col_val hwf hps hpf hc i
  · intro r0 rs hpf G hG hGv hyp z0 hz0 u0 us hc hcz l y hl hy
    have hp := pf_prodFact hwf hps hpf
    set nn := (numsAfter w r0).length with hnn
    have hGrel : Relevant w G := relevant_of_relIn (exMark_neg hn) hG
    have hGlen : (numsAfter w G).length = nn := length_eq_of_relevant hwf hGrel hpf.1 hGv
    have hcol : ∀ t : Fin nn, ∃ u0' us', Col w r0 rs u0' us' ∧ ixRun w u0' = t ∧
        ∃ z, NumAfter w G z ∧ ixRun w z = t ∧ ∃ l' y', ValidL w ps n us' l' ∧
          (((∀ i, us' i < w.length) ∧ l' < w.length ∧ y' < w.length) ∧ (l' = n ∨ HeadTok w l') ∧
            runVal w y' = g (fun i => runVal w (us' i)) (labOf w n l')) ∧
          VEq w y' z := by
      intro t
      obtain ⟨u0', us', hc', hu0', _⟩ := col_exists hwf hps hpf t.isLt
      obtain ⟨z, hz, hzt⟩ := (lt_length_iff_run (isHead_of_relIn w hG) t).mp (by omega)
      obtain ⟨l', y', h1, h2, h3⟩ := hyp z hz u0' us' hc' (by unfold IEq; rw [hu0', hzt])
      exact ⟨u0', us', hc', hu0', z, hz, hzt, l', y', h1, h2, h3⟩
    choose u0s uss hcs hu0s zs hzs hzts ls ys hls hHs hys using hcol
    have hV : ∀ (t : Fin nn) {u0' : ℕ} {us' : Fin m → ℕ}, Col w r0 rs u0' us' →
        ixRun w u0' = t → (fun i => (numsAfter w (rs i)).getD t 0) = fun i => runVal w (us' i) := by
      intro t u0' us' hc' ht
      funext i
      rw [← ht]
      exact col_val hwf hps hpf hc' i
    have hz0lt : ixRun w z0 < nn := by
      rw [← hGlen]
      exact (lt_length_iff_run (isHead_of_relIn w hG) _).mpr ⟨z0, hz0, rfl⟩
    let lab : Fin nn → Option ℕ := fun t =>
      if (t : ℕ) = ixRun w z0 then labOf w n l else labOf w n (ls t)
    have hvalid : ∀ (t : Fin nn) {u0' : ℕ} {us' : Fin m → ℕ} {l' : ℕ}, Col w r0 rs u0' us' →
        ixRun w u0' = t → ValidL w ps n us' l' → ∀ j, labOf w n l' = some j →
        j < (parse w).query.head.length ∧
          (fun i => (numsAfter w (rs i)).getD t 0) = aT (fun i => exAt w (ps i)) j := by
      intro t u0' us' l' hc' ht hl' j hj
      rcases hl' with rfl | ⟨hh, hes⟩
      · simp [labOf_self] at hj
      · rw [labOf_head hn hh, Option.some.injEq] at hj
        subst hj
        refine ⟨(k_iff _).mpr ⟨l', hh, rfl⟩, ?_⟩
        choose es hes1 hes2 hes3 using hes
        rw [hV t hc' ht, aT_head hwf hps (fun i => ⟨hes1 i, hes2 i⟩)]
        funext i
        exact (hes3 i).symm
    have hmem := hg2 _ _ _ lab hp (by
      intro t j hj
      simp only [lab] at hj
      split_ifs at hj with ht
      · exact hvalid t hc (by unfold IEq at hcz; rw [hcz, ht]) hl j hj
      · exact hvalid t (hcs t) (hu0s t) (hls t) j hj)
    obtain ⟨G', hG', hG'e⟩ := (mem_facts_exAt n _).mp hmem
    simp only [atomAt, Atom.mk.injEq] at hG'e
    refine ⟨G', hG', hG'e.1.symm, fun z' hz' => ?_⟩
    obtain ⟨ht', hv'⟩ := runVal_of_ofFn (isHead_of_relIn w hG') _ hG'e.2.symm hz'
    constructor
    · intro hzz
      unfold IEq at hzz
      unfold VEq
      rw [hv', hy.2.2]
      simp only [lab, hzz, if_true]
      congr 1
      exact hV ⟨ixRun w z0, hz0lt⟩ hc hcz
    · intro hzz
      unfold IEq at hzz
      refine ⟨zs ⟨ixRun w z', ht'⟩, hzs _, by unfold IEq; rw [hzts], ?_⟩
      unfold VEq
      rw [hv', ← hys, (hHs _).2.2]
      simp only [lab, hzz, if_false]
      congr 1
      exact (hV ⟨ixRun w z', ht'⟩ (hcs _) (hu0s _)).symm

theorem crit_of_critPos {n : ℕ} (hn : w[n]? = some .neg) (hc : CritPos w ps n) :
    Crit (parse w) (fun i => exAt w (ps i)) (exAt w n) := by
  classical
  obtain ⟨H, Cb, C0, C1, C4, C3a, C3b⟩ := hc
  let P : (Fin m → ℕ) → Option ℕ → (Fin m → ℕ) × ℕ × ℕ → Prop := fun v lb q =>
    H q.1 q.2.1 q.2.2 ∧ (q.2.1 = n ∨ HeadTok w q.2.1) ∧ (fun i => runVal w (q.1 i)) = v ∧
      labOf w n q.2.1 = lb
  let g : (Fin m → ℕ) → Option ℕ → ℕ := fun v lb =>
    if hex : ∃ q, P v lb q then runVal w (Classical.choose hex).2.2 else 0
  have gH : ∀ us l y, H us l y → (l = n ∨ HeadTok w l) →
      g (fun i => runVal w (us i)) (labOf w n l) = runVal w y := by
    intro us l y hH hl
    have hex : ∃ q, P (fun i => runVal w (us i)) (labOf w n l) q := ⟨(us, l, y), hH, hl, rfl, rfl⟩
    have hg : g (fun i => runVal w (us i)) (labOf w n l) = runVal w (Classical.choose hex).2.2 :=
      dif_pos hex
    rw [hg]
    have hspec := Classical.choose_spec hex
    generalize Classical.choose hex = q at hspec ⊢
    obtain ⟨⟨us', l', y'⟩, rfl⟩ : ∃ q', q' = q := ⟨q, rfl⟩
    obtain ⟨hH', hl', hv', hlab'⟩ := hspec
    simp only at hH' hl' hv' hlab' ⊢
    have hll : l' = l := by
      rcases hl with rfl | hh
      · rw [labOf_self] at hlab'
        by_contra hne
        simp [labOf, hne] at hlab'
      · rw [labOf_head hn hh] at hlab'
        rcases hl' with hl' | hl'
        · rw [hl', labOf_self] at hlab'
          exact absurd hlab' (by simp)
        · rw [labOf_head hn hl', Option.some.injEq] at hlab'
          exact head_eq_of_ix hl' hh hlab'
    rw [hll] at hH'
    exact C1 us' l y' us y hH' hH (fun i => congrFun hv' i)
  have gHead : ∀ h, HeadTok w h → ∀ es : Fin m → ℕ,
      (∀ i, NumAfter w (ps i) (es i) ∧ IEq w (es i) h) → ∀ c, NumAfter w n c → IEq w c h →
      g (aT (fun i => exAt w (ps i)) (ixRun w h)) (some (ixRun w h)) = runVal w c := by
    intro h hh es hes c hc hch
    rw [aT_head hwf hps hes, ← labOf_head hn hh]
    exact gH es h c (C4 h hh es hes c hc hch) (Or.inr hh)
  refine ⟨g, fun j hj => ?_, fun R nn V lab hpf hval => ?_⟩
  · obtain ⟨h, hh, rfl⟩ := (k_iff _).mp hj
    have hes : ∀ i, ∃ e, NumAfter w (ps i) e ∧ IEq w e h := fun i =>
      entry_exists hwf hps hh (exMark_ps hwf hps i)
    choose es hes1 hes2 using hes
    obtain ⟨c, hc, hch⟩ := entry_exists hwf hps hh (exMark_neg hn)
    rw [gHead h hh es (fun i => ⟨hes1 i, hes2 i⟩) c hc hch, ← hch]
    exact (getD_run (isHead_of_exMark w (exMark_neg hn)) hc).symm
  · obtain ⟨r0, rs, hpf', hR, hlen, hrs⟩ := prodFact_pf hwf hps hpf
    have hcol : ∀ t : Fin nn, ∃ u0 us, Col w r0 rs u0 us ∧ ixRun w u0 = t ∧
        ∀ i, ixRun w (us i) = t :=
      fun t => col_exists hwf hps hpf' (by rw [hlen]; exact t.isLt)
    choose u0s uss hcs hu0s hus using hcol
    have hVt : ∀ t, V t = fun i => runVal w (uss t i) := by
      intro t
      funext i
      have := col_val hwf hps hpf' (hcs t) i
      rw [hrs i, hu0s t, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at this
      simpa using this
    have huniq : ∀ (t : Fin nn) {u0 : ℕ} {us : Fin m → ℕ}, Col w r0 rs u0 us → ixRun w u0 = t →
        us = uss t := by
      intro t u0 us hc ht
      funext i
      exact numAfter_inj_run (isHead_of_relIn w (hpf'.2 i).1) (hc.2 i).1 ((hcs t).2 i).1
        (by unfold IEq; rw [(hc.2 i).2, ht, hus t i])
    let S : Fin nn → Set ℕ := fun t => {v | ∃ l y, ValidL w ps n (uss t) l ∧ H (uss t) l y ∧
      runVal w y = v}
    let F : (Fin nn → ℕ) → Prop := fun c => (⟨R, List.ofFn c⟩ : Atom) ∈ (exAt w n).facts
    have hlenG : ∀ G, RelIn w n G → VEq w G r0 → (numsAfter w G).length = nn := fun G hG hGv =>
      (length_eq_of_relevant hwf (relevant_of_relIn (exMark_neg hn) hG) hpf'.1 hGv).trans hlen
    obtain ⟨G0, hG0, hG0v, hG0y⟩ := C3a r0 rs hpf'
    have hz : ∀ G, RelIn w n G → VEq w G r0 → ∀ t : Fin nn,
        ∃ z, NumAfter w G z ∧ ixRun w z = t := fun G hG hGv t =>
      (lt_length_iff_run (isHead_of_relIn w hG) t).mp (by rw [hlenG G hG hGv]; exact t.isLt)
    choose zs0 hzs0 hzts0 using hz G0 hG0 hG0v
    have hstar : ∀ t : Fin nn, ∃ y, H (uss t) n y ∧ VEq w y (zs0 t) :=
      fun t => hG0y _ (hzs0 t) (u0s t) (uss t) (hcs t) (by unfold IEq; rw [hu0s t, hzts0 t])
    have key := prod_closure S F (fun t => (numsAfter w G0).getD t 0) ?_ ?_ ?_
    · have hmem := key (fun t => g (V t) (lab t)) ?_
      · exact hmem
      intro t
      cases hlt : lab t with
      | none =>
        obtain ⟨y, hy1, _⟩ := hstar t
        refine ⟨n, y, Or.inl rfl, hy1, ?_⟩
        rw [hVt t, ← labOf_self (w := w) n, gH _ _ _ hy1 (Or.inl rfl)]
      | some j =>
        obtain ⟨hj, hVj⟩ := hval t j hlt
        obtain ⟨h, hh, rfl⟩ := (k_iff _).mp hj
        have hes : ∀ i, ∃ e, NumAfter w (ps i) e ∧ IEq w e h := fun i =>
          entry_exists hwf hps hh (exMark_ps hwf hps i)
        choose es hes1 hes2 using hes
        obtain ⟨c, hc, hch⟩ := entry_exists hwf hps hh (exMark_neg hn)
        have hev : ∀ i, VEq w (es i) (uss t i) := by
          intro i
          have := congrFun (aT_head hwf hps (fun i => ⟨hes1 i, hes2 i⟩)) i
          have h2 := congrFun (hVt t) i
          rw [hVj] at h2
          unfold VEq
          rw [← this, h2]
        have hH := C0 es h c (uss t) (C4 h hh es (fun i => ⟨hes1 i, hes2 i⟩) c hc hch)
          (fun i => numAfter_lt ((hcs t).2 i).1) hev
        refine ⟨h, c, Or.inr ⟨hh, fun i => ⟨es i, hes1 i, hes2 i, hev i⟩⟩, hH, ?_⟩
        rw [hVt t, ← labOf_head hn hh, gH _ _ _ hH (Or.inr hh)]
    · intro t
      obtain ⟨y, hy1, hy2⟩ := hstar t
      refine ⟨n, y, Or.inl rfl, hy1, ?_⟩
      rw [hy2, ← hzts0 t]
      exact (getD_run (isHead_of_relIn w hG0) (hzs0 t)).symm
    · show (⟨R, _⟩ : Atom) ∈ _
      rw [mem_facts_exAt]
      refine ⟨G0, hG0, ?_⟩
      simp only [atomAt, Atom.mk.injEq]
      refine ⟨by rw [← hR]; exact hG0v.symm, ofFn_getD _ (hlenG G0 hG0 hG0v)⟩
    · intro c hcF hcS t0 s hs
      obtain ⟨G, hG, hGe⟩ := (mem_facts_exAt n _).mp hcF
      simp only [atomAt, Atom.mk.injEq] at hGe
      have hGv : VEq w G r0 := by unfold VEq; rw [← hGe.1, hR]
      obtain ⟨z0, hz0, hz0t⟩ := hz G hG hGv t0
      obtain ⟨l, y, hl, hH, hy⟩ := hs
      obtain ⟨G', hG', hG'v, hG'z⟩ := C3b r0 rs hpf' G hG hGv (by
        intro z hz u0 us hc hcz
        obtain ⟨ht, hv⟩ := runVal_of_ofFn (isHead_of_relIn w hG) c hGe.2.symm hz
        rw [huniq ⟨ixRun w z, ht⟩ hc (by unfold IEq at hcz; rw [hcz])]
        obtain ⟨l', y', hl', hH', hy'⟩ := hcS ⟨ixRun w z, ht⟩
        exact ⟨l', y', hl', hH', by unfold VEq; rw [hy', hv]⟩)
        z0 hz0 (u0s t0) (uss t0) (hcs t0) (by unfold IEq; rw [hu0s, hz0t]) l y hl hH
      show (⟨R, _⟩ : Atom) ∈ _
      rw [mem_facts_exAt]
      refine ⟨G', hG', ?_⟩
      simp only [atomAt, Atom.mk.injEq]
      refine ⟨by rw [← hR]; exact hG'v.symm, (numsAfter_eq_ofFn (isHead_of_relIn w hG') _
        (hlenG G' hG' hG'v) fun z' hz' ht' => ?_).symm⟩
      obtain ⟨h1, h2⟩ := hG'z z' hz'
      by_cases he : IEq w z' z0
      · have : (⟨ixRun w z', ht'⟩ : Fin nn) = t0 := by
          apply Fin.ext
          show ixRun w z' = t0
          unfold IEq at he
          rw [he, hz0t]
        rw [this, Function.update_self, ← hy]
        exact h1 he
      · have hne : (⟨ixRun w z', ht'⟩ : Fin nn) ≠ t0 := by
          intro h
          apply he
          unfold IEq
          rw [hz0t, ← h]
        rw [Function.update_of_ne hne]
        obtain ⟨z, hz, hzz, hv⟩ := h2 he
        obtain ⟨ht, hv'⟩ := runVal_of_ofFn (isHead_of_relIn w hG) c hGe.2.symm hz
        rw [← hv, hv']
        congr 1
        apply Fin.ext
        exact hzz

end Prod

end Bridge

end Spec
