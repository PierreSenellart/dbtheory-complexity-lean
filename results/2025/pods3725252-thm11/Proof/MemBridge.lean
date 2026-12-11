import Proof.WFDecode
import Proof.ListMCS

/-!
# From first-order certificates to embeddings of words

On a well-formed structure, with a digit alignment `N` deciding symbol equality
(`EqS`), the first-order conditions `EmbL` / `EmbR` on a relation between a chain of
positions (a candidate string) and the positions of a string element say exactly
that the relation is the graph of the leftmost / rightmost embedding of the
corresponding words; and the first-order maximality condition `MaxC` is the window
characterization of maximality.
-/

namespace AMProof

open FirstOrder Language Structure Spec Problem

variable {M : Type} [Spec.L.Structure M]

/-- `p` is a position. -/
def IsPos (p : M) : Prop := ∃ s, PosOf s p

section Defs

variable (N : M → M → Prop)

/-- The relation `E` is the graph of the leftmost embedding of the candidate `C` into
the string element `t`. -/
def EmbL (E : M → M → Prop) (C : M → Prop) (t : M) : Prop :=
  (∀ p, C p → ∃ q, PosOf t q ∧ E p q) ∧
  (∀ p q q', C p → PosOf t q → PosOf t q' → E p q → E p q' → q = q') ∧
  (∀ p q, C p → PosOf t q → E p q → EqS N p q) ∧
  (∀ p p' q q', C p → C p' → PosOf t q → PosOf t q' → E p q → E p' q' → PosLt p p' → PosLt q q') ∧
  (∀ p q r, C p → PosOf t q → PosOf t r → E p q → PosLt r q → EqS N r p →
    ∃ p', C p' ∧ PosLt p' p ∧ ∃ q', PosOf t q' ∧ E p' q' ∧ ¬ PosLt q' r)

/-- The relation `E` is the graph of the rightmost embedding. -/
def EmbR (E : M → M → Prop) (C : M → Prop) (t : M) : Prop :=
  (∀ p, C p → ∃ q, PosOf t q ∧ E p q) ∧
  (∀ p q q', C p → PosOf t q → PosOf t q' → E p q → E p q' → q = q') ∧
  (∀ p q, C p → PosOf t q → E p q → EqS N p q) ∧
  (∀ p p' q q', C p → C p' → PosOf t q → PosOf t q' → E p q → E p' q' → PosLt p p' → PosLt q q') ∧
  (∀ p q r, C p → PosOf t q → PosOf t r → E p q → PosLt q r → EqS N r p →
    ∃ p', C p' ∧ PosLt p p' ∧ ∃ q', PosOf t q' ∧ E p' q' ∧ ¬ PosLt r q')

/-- The first-order maximality condition of the candidate `C`, the symbols being
those of the string element `s0`. -/
def MaxC (Lf Rt : M → M → Prop) (C : M → Prop) (s0 : M) : Prop :=
  (∀ p r0, C p → PosOf s0 r0 → ∃ t, IsSStr t ∧ ∀ r, PosOf t r →
    (∀ p' q', C p' → PosLt p' p → PosOf t q' → Lf p' q' → PosLt q' r) →
    (∀ q', PosOf t q' → Rt p q' → PosLt r q') → ¬ EqS N r r0) ∧
  (∀ r0, PosOf s0 r0 → ∃ t, IsSStr t ∧ ∀ r, PosOf t r →
    (∀ p' q', C p' → PosOf t q' → Lf p' q' → PosLt q' r) → ¬ EqS N r r0)

end Defs

theorem mem_chain {C : M → Prop} {cs : List M} (hcs : IsChain PosLt C cs) {p : M} (hp : C p) :
    ∃ i, ∃ hi : i < cs.length, cs[i] = p :=
  List.mem_iff_getElem.mp ((hcs.2 p).mpr hp)

theorem chain_mem {C : M → Prop} {cs : List M} (hcs : IsChain PosLt C cs) (i : ℕ)
    (hi : i < cs.length) : C cs[i] := (hcs.2 _).mp (List.getElem_mem _)

theorem pos_mem (hw : WFProps M) [Finite M] {t q : M} (hq : PosOf t q) :
    ∃ j, ∃ hj : j < (posList t).length, (posList t)[j] = q :=
  List.mem_iff_getElem.mp (((posList_chain hw t).2 q).mpr hq)

theorem pos_isPos (hw : WFProps M) [Finite M] {t : M} (j : ℕ) (hj : j < (posList t).length) :
    PosOf t (posList t)[j] :=
  ((posList_chain hw t).2 _).mp (List.getElem_mem _)

/-- The relation between a candidate and a string element is the graph of an index
function. -/
def Graph [Finite M] (E : M → M → Prop) (cs : List M) (t : M) (f : ℕ → ℕ) : Prop :=
  ∀ i j (hi : i < cs.length) (hj : j < (posList t).length), E cs[i] (posList t)[j] ↔ f i = j

theorem getElem?_wordOf {t : M} {j : ℕ} (hj : j < (posList t).length) :
    (wordOf t)[j]? = some (symAt' (posList t)[j]) := by
  simp [wordOf, hj]

theorem getElem?_cand {cs : List M} {i : ℕ} (hi : i < cs.length) :
    (cs.map symAt')[i]? = some (symAt' cs[i]) := by
  simp [hi]

variable (hw : WFProps M) [Finite M] {N : M → M → Prop}
  (hN : ∀ p q, IsPos p → IsPos q → RA N (DigitOf p) (DigitOf q) DigitLt DigitLt)
include hw hN

theorem eqS_pos {p q : M} (hp : IsPos p) (hq : IsPos q) : EqS N p q ↔ symAt' p = symAt' q :=
  eqS_iff hw (hN p q hp hq)

section Bridge

variable {C : M → Prop} {cs : List M} (hcs : IsChain PosLt C cs) (hC : ∀ p, C p → IsPos p)
  {t : M} {E : M → M → Prop}
include hcs hC

/-- The leftmost certificate is a graph. -/
theorem embL_iff : EmbL N E C t ↔
    ∃ lf, Leftmost (cs.map symAt') (wordOf t) lf ∧ Graph E cs t lf := by
  have hps := posList_chain hw t
  have has := posLt_asymm hw
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    classical
    let lf : ℕ → ℕ := fun i => if hi : i < cs.length then
      (posList t).idxOf (Classical.choose (h1 _ (chain_mem hcs i hi))) else 0
    have hlf : ∀ i (hi : i < cs.length), ∃ hj : lf i < (posList t).length,
        E cs[i] (posList t)[lf i] := by
      intro i hi
      have hc := Classical.choose_spec (h1 _ (chain_mem hcs i hi))
      have hmem : Classical.choose (h1 _ (chain_mem hcs i hi)) ∈ posList t := (hps.2 _).mpr hc.1
      simp only [lf, dif_pos hi]
      refine ⟨List.idxOf_lt_length_of_mem hmem, ?_⟩
      rw [List.getElem_idxOf]
      exact hc.2
    have hgraph : Graph E cs t lf := by
      intro i j hi hj
      obtain ⟨hlt, hE⟩ := hlf i hi
      constructor
      · intro hE'
        have := h2 _ _ _ (chain_mem hcs i hi) (pos_isPos hw _ hlt) (pos_isPos hw _ hj) hE hE'
        exact ((chain_getElem_inj has hps.1 hlt hj).mp this)
      · rintro rfl; exact hE
    refine ⟨lf, ⟨⟨fun i hi => ?_, fun i i' hii' hi' => ?_⟩, fun i hi j hj hW => ?_⟩, hgraph⟩
    · rw [List.length_map] at hi
      obtain ⟨hlt, hE⟩ := hlf i hi
      rw [getElem?_wordOf hlt, getElem?_cand hi]
      have := h3 _ _ (chain_mem hcs i hi) (pos_isPos hw _ hlt) hE
      rw [eqS_pos hw hN (hC _ (chain_mem hcs i hi)) ⟨t, pos_isPos hw _ hlt⟩] at this
      rw [this]
    · rw [List.length_map] at hi'
      obtain ⟨hlt, hE⟩ := hlf i (by omega)
      obtain ⟨hlt', hE'⟩ := hlf i' hi'
      have := h4 _ _ _ _ (chain_mem hcs i (by omega)) (chain_mem hcs i' hi') (pos_isPos hw _ hlt)
        (pos_isPos hw _ hlt') hE hE' ((chain_rel_iff has hcs.1 _ _).mpr hii')
      exact (chain_rel_iff has hps.1 hlt hlt').mp this
    · rw [List.length_map] at hi
      obtain ⟨hlt, hE⟩ := hlf i hi
      have hjt : j < (posList t).length := by omega
      rw [getElem?_wordOf hjt, getElem?_cand hi, Option.some.injEq] at hW
      obtain ⟨p', hp', hlt', q', hq', hE', hn⟩ := h5 _ _ _ (chain_mem hcs i hi) (pos_isPos hw _ hlt)
        (pos_isPos hw _ hjt) hE ((chain_rel_iff has hps.1 hjt hlt).mpr hj)
        ((eqS_pos hw hN ⟨t, pos_isPos hw _ hjt⟩ (hC _ (chain_mem hcs i hi))).mpr hW)
      obtain ⟨i', hi', rfl⟩ := mem_chain hcs hp'
      obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
      refine ⟨i', (chain_rel_iff has hcs.1 hi' hi).mp hlt', ?_⟩
      rw [(hgraph i' j' hi' hj').mp hE']
      by_contra hc
      push Not at hc
      exact hn ((chain_rel_iff has hps.1 hj' hjt).mpr hc)
  · rintro ⟨lf, ⟨⟨he1, he2⟩, hlm⟩, hgraph⟩
    have hlt : ∀ i (hi : i < cs.length), lf i < (posList t).length := by
      intro i hi
      have := emb_lt ⟨he1, he2⟩ (by simpa using hi)
      simpa [wordOf] using this
    have hsym : ∀ i (hi : i < cs.length) (hj : lf i < (posList t).length),
        symAt' cs[i] = symAt' (posList t)[lf i] := by
      intro i hi hj
      have := he1 i (by simpa using hi)
      rw [getElem?_wordOf (hlt i hi), getElem?_cand hi, Option.some.injEq] at this
      exact this.symm
    refine ⟨fun p hp => ?_, fun p q q' hp hq hq' hE hE' => ?_, fun p q hp hq hE => ?_,
      fun p p' q q' hp hp' hq hq' hE hE' hlt' => ?_, fun p q r hp hq hr hE hrq heq => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      exact ⟨_, pos_isPos hw _ (hlt i hi), (hgraph i _ hi (hlt i hi)).mpr rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
      have e1 := (hgraph i j hi hj).mp hE
      have e2 := (hgraph i j' hi hj').mp hE'
      subst e1; subst e2; rfl
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      have e1 := (hgraph i j hi hj).mp hE
      subst e1
      rw [eqS_pos hw hN (hC _ hp) ⟨t, hq⟩]
      exact hsym i hi _
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨i', hi', rfl⟩ := mem_chain hcs hp'
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
      have e1 := (hgraph i j hi hj).mp hE
      have e2 := (hgraph i' j' hi' hj').mp hE'
      subst e1; subst e2
      rw [chain_rel_iff has hcs.1] at hlt'
      rw [chain_rel_iff has hps.1]
      exact he2 i i' hlt' (by simpa using hi')
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      obtain ⟨k, hk, rfl⟩ := pos_mem hw hr
      have e1 := (hgraph i j hi hj).mp hE
      subst e1
      rw [chain_rel_iff has hps.1] at hrq
      rw [eqS_pos hw hN ⟨t, hr⟩ (hC _ hp)] at heq
      obtain ⟨i', hi', hle⟩ := hlm i (by simpa using hi) k hrq (by
        rw [getElem?_wordOf hk, getElem?_cand hi, heq])
      refine ⟨cs[i'], chain_mem hcs i' (by omega), (chain_rel_iff has hcs.1 _ hi).mpr hi', _,
        pos_isPos hw _ (hlt i' (by omega)), (hgraph i' _ (by omega) (hlt i' (by omega))).mpr rfl,
        fun h => ?_⟩
      rw [chain_rel_iff has hps.1] at h
      omega

/-- The rightmost certificate is a graph. -/
theorem embR_iff : EmbR N E C t ↔
    ∃ rt, Rightmost (cs.map symAt') (wordOf t) rt ∧ Graph E cs t rt := by
  have hps := posList_chain hw t
  have has := posLt_asymm hw
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    classical
    let rt : ℕ → ℕ := fun i => if hi : i < cs.length then
      (posList t).idxOf (Classical.choose (h1 _ (chain_mem hcs i hi))) else 0
    have hrt : ∀ i (hi : i < cs.length), ∃ hj : rt i < (posList t).length,
        E cs[i] (posList t)[rt i] := by
      intro i hi
      have hc := Classical.choose_spec (h1 _ (chain_mem hcs i hi))
      have hmem : Classical.choose (h1 _ (chain_mem hcs i hi)) ∈ posList t := (hps.2 _).mpr hc.1
      simp only [rt, dif_pos hi]
      refine ⟨List.idxOf_lt_length_of_mem hmem, ?_⟩
      rw [List.getElem_idxOf]
      exact hc.2
    have hgraph : Graph E cs t rt := by
      intro i j hi hj
      obtain ⟨hlt, hE⟩ := hrt i hi
      constructor
      · intro hE'
        have := h2 _ _ _ (chain_mem hcs i hi) (pos_isPos hw _ hlt) (pos_isPos hw _ hj) hE hE'
        exact ((chain_getElem_inj has hps.1 hlt hj).mp this)
      · rintro rfl; exact hE
    refine ⟨rt, ⟨⟨fun i hi => ?_, fun i i' hii' hi' => ?_⟩, fun i hi j hj hW => ?_⟩, hgraph⟩
    · rw [List.length_map] at hi
      obtain ⟨hlt, hE⟩ := hrt i hi
      rw [getElem?_wordOf hlt, getElem?_cand hi]
      have := h3 _ _ (chain_mem hcs i hi) (pos_isPos hw _ hlt) hE
      rw [eqS_pos hw hN (hC _ (chain_mem hcs i hi)) ⟨t, pos_isPos hw _ hlt⟩] at this
      rw [this]
    · rw [List.length_map] at hi'
      obtain ⟨hlt, hE⟩ := hrt i (by omega)
      obtain ⟨hlt', hE'⟩ := hrt i' hi'
      have := h4 _ _ _ _ (chain_mem hcs i (by omega)) (chain_mem hcs i' hi') (pos_isPos hw _ hlt)
        (pos_isPos hw _ hlt') hE hE' ((chain_rel_iff has hcs.1 _ _).mpr hii')
      exact (chain_rel_iff has hps.1 hlt hlt').mp this
    · rw [List.length_map] at hi
      obtain ⟨hlt, hE⟩ := hrt i hi
      have hjt : j < (posList t).length := by
        have := (List.getElem?_eq_some_iff.mp (show (wordOf t)[j]? = some (symAt' cs[i]) by
          rw [hW, getElem?_cand hi])).1
        simpa [wordOf] using this
      rw [getElem?_wordOf hjt, getElem?_cand hi, Option.some.injEq] at hW
      obtain ⟨p', hp', hlt', q', hq', hE', hn⟩ := h5 _ _ _ (chain_mem hcs i hi) (pos_isPos hw _ hlt)
        (pos_isPos hw _ hjt) hE ((chain_rel_iff has hps.1 hlt hjt).mpr hj)
        ((eqS_pos hw hN ⟨t, pos_isPos hw _ hjt⟩ (hC _ (chain_mem hcs i hi))).mpr hW)
      obtain ⟨i', hi', rfl⟩ := mem_chain hcs hp'
      obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
      refine ⟨i', (chain_rel_iff has hcs.1 hi hi').mp hlt', by simpa using hi', ?_⟩
      rw [(hgraph i' j' hi' hj').mp hE']
      by_contra hc
      push Not at hc
      exact hn ((chain_rel_iff has hps.1 hjt hj').mpr hc)
  · rintro ⟨rt, ⟨⟨he1, he2⟩, hrm⟩, hgraph⟩
    have hlt : ∀ i (hi : i < cs.length), rt i < (posList t).length := by
      intro i hi
      have := emb_lt ⟨he1, he2⟩ (by simpa using hi)
      simpa [wordOf] using this
    have hsym : ∀ i (hi : i < cs.length) (hj : rt i < (posList t).length),
        symAt' cs[i] = symAt' (posList t)[rt i] := by
      intro i hi hj
      have := he1 i (by simpa using hi)
      rw [getElem?_wordOf (hlt i hi), getElem?_cand hi, Option.some.injEq] at this
      exact this.symm
    refine ⟨fun p hp => ?_, fun p q q' hp hq hq' hE hE' => ?_, fun p q hp hq hE => ?_,
      fun p p' q q' hp hp' hq hq' hE hE' hlt' => ?_, fun p q r hp hq hr hE hrq heq => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      exact ⟨_, pos_isPos hw _ (hlt i hi), (hgraph i _ hi (hlt i hi)).mpr rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
      have e1 := (hgraph i j hi hj).mp hE
      have e2 := (hgraph i j' hi hj').mp hE'
      subst e1; subst e2; rfl
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      have e1 := (hgraph i j hi hj).mp hE
      subst e1
      rw [eqS_pos hw hN (hC _ hp) ⟨t, hq⟩]
      exact hsym i hi _
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨i', hi', rfl⟩ := mem_chain hcs hp'
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
      have e1 := (hgraph i j hi hj).mp hE
      have e2 := (hgraph i' j' hi' hj').mp hE'
      subst e1; subst e2
      rw [chain_rel_iff has hcs.1] at hlt'
      rw [chain_rel_iff has hps.1]
      exact he2 i i' hlt' (by simpa using hi')
    · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp
      obtain ⟨j, hj, rfl⟩ := pos_mem hw hq
      obtain ⟨k, hk, rfl⟩ := pos_mem hw hr
      have e1 := (hgraph i j hi hj).mp hE
      subst e1
      rw [chain_rel_iff has hps.1] at hrq
      rw [eqS_pos hw hN ⟨t, hr⟩ (hC _ hp)] at heq
      obtain ⟨i', hii', hi', hle⟩ := hrm i (by simpa using hi) k hrq (by
        rw [getElem?_wordOf hk, getElem?_cand hi, heq])
      rw [List.length_map] at hi'
      refine ⟨cs[i'], chain_mem hcs i' hi', (chain_rel_iff has hcs.1 hi _).mpr hii', _,
        pos_isPos hw _ (hlt i' hi'), (hgraph i' _ hi' (hlt i' hi')).mpr rfl, fun h => ?_⟩
      rw [chain_rel_iff has hps.1] at h
      omega

end Bridge

omit hw hN in
theorem leftmost_eq_lmost {X W : List ℕ} {f : ℕ → ℕ} (h : Leftmost X W f) :
    ∀ i < X.length, f i = lmost X W i := by
  have hsub : List.Sublist X W := sublist_iff_emb.mpr ⟨f, h.1⟩
  intro i hi
  have h1 := lmost_le h.1 i
  have h2 := leftmost_le_prefix h le_rfl (lmost_leftmost hsub).1.1
    (fun i j hij hj => (lmost_leftmost hsub).1.2 i j hij hj) i hi
  omega

omit hw hN in
theorem rightmost_eq_rmost {X W : List ℕ} {f : ℕ → ℕ} (h : Rightmost X W f) :
    ∀ i < X.length, f i = rmost X W i := by
  have hsub : List.Sublist X W := sublist_iff_emb.mpr ⟨f, h.1⟩
  intro i hi
  have h1 := le_rmost h.1 i hi
  have h2 := rightmost_ge_suffix h (k := 0) (g := rmost X W)
    (fun i _ hi => (rmost_rightmost hsub).1.1 i hi)
    (fun i j _ hij hj => (rmost_rightmost hsub).1.2 i j hij hj) i (Nat.zero_le _) hi
  omega

section Max

variable {C : M → Prop} {cs : List M} (hcs : IsChain PosLt C cs) (hC : ∀ p, C p → IsPos p)
include hcs hC

/-- The window conditions of `MaxC`, at a string element `t`. -/
theorem window_iff {t : M} {Lf Rt : M → M → Prop} {lf rt : ℕ → ℕ} (hgl : Graph Lf cs t lf)
    (hgr : Graph Rt cs t rt) (hlf : ∀ i < cs.length, lf i < (posList t).length)
    (hrt : ∀ i < cs.length, rt i < (posList t).length) {j : ℕ} (hj : j < (posList t).length) :
    ((∀ g (hg : g < cs.length), (∀ p' q', C p' → PosLt p' cs[g] → PosOf t q' → Lf p' q' →
        PosLt q' (posList t)[j]) ↔ ∀ i < g, lf i < j) ∧
      (∀ g (hg : g < cs.length), (∀ q', PosOf t q' → Rt cs[g] q' → PosLt (posList t)[j] q') ↔
        j < rt g) ∧
      ((∀ p' q', C p' → PosOf t q' → Lf p' q' → PosLt q' (posList t)[j]) ↔
        ∀ i < cs.length, lf i < j)) := by
  have hps := posList_chain hw t
  have has := posLt_asymm hw
  refine ⟨fun g hg => ⟨fun h i hi => ?_, fun h p' q' hp' hlt hq' hE => ?_⟩,
    fun g hg => ⟨fun h => ?_, fun h q' hq' hE => ?_⟩, ⟨fun h i hi => ?_, fun h p' q' hp' hq' hE => ?_⟩⟩
  · have := h _ _ (chain_mem hcs i (by omega)) ((chain_rel_iff has hcs.1 _ hg).mpr hi)
      (pos_isPos hw _ (hlf i (by omega))) ((hgl i _ (by omega) (hlf i (by omega))).mpr rfl)
    exact (chain_rel_iff has hps.1 _ hj).mp this
  · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp'
    obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
    rw [chain_rel_iff has hcs.1] at hlt
    have e := (hgl i j' hi hj').mp hE
    exact (chain_rel_iff has hps.1 hj' hj).mpr (by rw [← e]; exact h i hlt)
  · have := h _ (pos_isPos hw _ (hrt g hg)) ((hgr g _ hg (hrt g hg)).mpr rfl)
    exact (chain_rel_iff has hps.1 hj _).mp this
  · obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
    have e := (hgr g j' hg hj').mp hE
    exact (chain_rel_iff has hps.1 hj hj').mpr (by rw [← e]; exact h)
  · have := h _ _ (chain_mem hcs i hi) (pos_isPos hw _ (hlf i hi)) ((hgl i _ hi (hlf i hi)).mpr rfl)
    exact (chain_rel_iff has hps.1 _ hj).mp this
  · obtain ⟨i, hi, rfl⟩ := mem_chain hcs hp'
    obtain ⟨j', hj', rfl⟩ := pos_mem hw hq'
    have := h i hi
    exact (chain_rel_iff has hps.1 hj' hj).mpr (by rw [← (hgl i j' hi hj').mp hE]; exact this)

/-- **The first-order maximality condition is maximality.** -/
theorem maxC_iff {s0 : M} (hs0 : IsSStr s0) {Lf Rt : M → M → Prop}
    (hemb : ∀ t, IsSStr t → EmbL N Lf C t ∧ EmbR N Rt C t) :
    MaxC N Lf Rt C s0 ↔ IsMCS (instM M).S (cs.map symAt') := by
  set X := cs.map symAt' with hX
  have has := posLt_asymm hw
  -- the index functions at every string of `S`
  have hfun : ∀ t, IsSStr t → (∃ lf, Leftmost X (wordOf t) lf ∧ Graph Lf cs t lf) ∧
      ∃ rt, Rightmost X (wordOf t) rt ∧ Graph Rt cs t rt := fun t ht =>
    ⟨(embL_iff hw hN hcs hC).mp (hemb t ht).1, (embR_iff hw hN hcs hC).mp (hemb t ht).2⟩
  have hsub : ∀ t, IsSStr t → List.Sublist X (wordOf t) := fun t ht => by
    obtain ⟨⟨lf, hlf, -⟩, -⟩ := hfun t ht
    exact sublist_iff_emb.mpr ⟨lf, hlf.1⟩
  have hS : ∀ T ∈ (instM M).S, List.Sublist X T := by
    intro T hT
    obtain ⟨t, ht, rfl⟩ := mem_instM_S.mp hT
    exact hsub t ht
  have hW0 : wordOf s0 ∈ (instM M).S := mem_instM_S.mpr ⟨s0, hs0, rfl⟩
  rw [isMCS_iff_windows hW0 (lmost X) (rmost X) (fun T hT => lmost_leftmost (hS T hT))
    (fun T hT => rmost_rightmost (hS T hT))]
  -- the windows at a string element `t`, in index form
  have hwin : ∀ t, IsSStr t → ∀ g ≤ X.length, ∀ r0, PosOf s0 r0 →
      ((∀ r, PosOf t r → (∀ p' q', C p' → (∀ hg : g < cs.length, PosLt p' cs[g]) → PosOf t q' →
          Lf p' q' → PosLt q' r) → (∀ hg : g < cs.length, ∀ q', PosOf t q' → Rt cs[g] q' →
          PosLt r q') → ¬ EqS N r r0) ↔
        ∀ j, ¬ ((wordOf t)[j]? = some (symAt' r0) ∧ (∀ i < g, lmost X (wordOf t) i < j) ∧
          (g < X.length → j < rmost X (wordOf t) g))) := by
    intro t ht g hg r0 hr0
    obtain ⟨⟨lf, hlf, hgl⟩, ⟨rt, hrt, hgr⟩⟩ := hfun t ht
    have hXl : X.length = cs.length := by simp [hX]
    have hlfl : ∀ i < cs.length, lf i < (posList t).length := fun i hi => by
      have := emb_lt hlf.1 (i := i) (by omega); simpa [wordOf] using this
    have hrtl : ∀ i < cs.length, rt i < (posList t).length := fun i hi => by
      have := emb_lt hrt.1 (i := i) (by omega); simpa [wordOf] using this
    have el : ∀ i < cs.length, lf i = lmost X (wordOf t) i := fun i hi =>
      leftmost_eq_lmost hlf i (by omega)
    have er : ∀ i < cs.length, rt i = rmost X (wordOf t) i := fun i hi =>
      rightmost_eq_rmost hrt i (by omega)
    constructor
    · intro h j ⟨hj1, hj2, hj3⟩
      have hjt : j < (posList t).length := by
        have := (List.getElem?_eq_some_iff.mp hj1).1; simpa [wordOf] using this
      obtain ⟨w1, w2, w3⟩ := window_iff hw hN hcs hC hgl hgr hlfl hrtl hjt
      refine h _ (pos_isPos hw _ hjt) (fun p' q' hp' hlt hq' hE => ?_) (fun hg' q' hq' hE => ?_) ?_
      · rcases Nat.lt_or_ge g cs.length with hgc | hgc
        · exact (w1 g hgc).mpr (fun i hi => by rw [el i (by omega)]; exact hj2 i hi) p' q' hp'
            (hlt hgc) hq' hE
        · exact w3.mpr (fun i hi => by rw [el i hi]; exact hj2 i (by omega)) p' q' hp' hq' hE
      · exact (w2 g hg').mpr (by rw [er g hg']; exact hj3 (by omega)) q' hq' hE
      · rw [eqS_pos hw hN ⟨t, pos_isPos hw _ hjt⟩ ⟨s0, hr0⟩]
        rw [getElem?_wordOf hjt, Option.some.injEq] at hj1
        exact hj1
    · intro h r hr hc1 hc2 heq
      obtain ⟨j, hjt, rfl⟩ := pos_mem hw hr
      obtain ⟨w1, w2, w3⟩ := window_iff hw hN hcs hC hgl hgr hlfl hrtl hjt
      refine h j ⟨?_, fun i hi => ?_, fun hg' => ?_⟩
      · rw [getElem?_wordOf hjt, (eqS_pos hw hN ⟨t, hr⟩ ⟨s0, hr0⟩).mp heq]
      · rcases Nat.lt_or_ge g cs.length with hgc | hgc
        · rw [← el i (by omega)]
          exact (w1 g hgc).mp (fun p' q' hp' hlt hq' hE => hc1 p' q' hp' (fun _ => hlt) hq' hE) i hi
        · rw [← el i (by omega)]
          refine w3.mp (fun p' q' hp' hq' hE => hc1 p' q' hp' (fun hg'' => ?_) hq' hE) i (by omega)
          omega
      · rw [← er g (by omega)]
        exact (w2 g (by omega)).mp (hc2 (by omega))
  constructor
  · rintro ⟨ha, hb⟩ g hg j0 hj0
    have hj0' : j0 < (posList s0).length := by simpa [wordOf] using hj0
    have hr0 := pos_isPos hw _ hj0'
    rcases Nat.lt_or_ge g X.length with hgX | hgX
    · have hgc : g < cs.length := by simpa [hX] using hgX
      obtain ⟨t, ht, hno⟩ := ha cs[g] _ (chain_mem hcs g hgc) hr0
      refine ⟨wordOf t, mem_instM_S.mpr ⟨t, ht, rfl⟩, ?_⟩
      have := (hwin t ht g hg _ hr0).mp (fun r hr c1 c2 => hno r hr
        (fun p' q' hp' hlt hq' hE => c1 p' q' hp' (fun _ => hlt) hq' hE) (c2 hgc))
      intro j hj
      apply this j
      rwa [getElem?_wordOf hj0'] at hj
    · obtain ⟨t, ht, hno⟩ := hb _ hr0
      refine ⟨wordOf t, mem_instM_S.mpr ⟨t, ht, rfl⟩, ?_⟩
      have := (hwin t ht g hg _ hr0).mp (fun r hr c1 _ => hno r hr
        (fun p' q' hp' hq' hE => c1 p' q' hp' (fun hgc => by simp [hX] at hgX; omega) hq' hE))
      intro j hj
      apply this j
      rwa [getElem?_wordOf hj0'] at hj
  · intro h
    have hX' : X.length = cs.length := by simp [hX]
    refine ⟨fun p r0 hp hr0 => ?_, fun r0 hr0 => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := mem_chain hcs hp
      obtain ⟨j0, hj0, rfl⟩ := pos_mem hw hr0
      obtain ⟨T, hT, hno⟩ := h g (by omega) j0 (by simpa [wordOf] using hj0)
      obtain ⟨t, ht, rfl⟩ := mem_instM_S.mp hT
      refine ⟨t, ht, fun r hr c1 c2 => ?_⟩
      refine (hwin t ht g (by omega) _ hr0).mpr (fun j hj => hno j ?_) r hr
        (fun p' q' hp' hlt hq' hE => c1 p' q' hp' (hlt hg) hq' hE) (fun _ => c2)
      rwa [getElem?_wordOf hj0]
    · obtain ⟨j0, hj0, rfl⟩ := pos_mem hw hr0
      obtain ⟨T, hT, hno⟩ := h X.length le_rfl j0 (by simpa [wordOf] using hj0)
      obtain ⟨t, ht, rfl⟩ := mem_instM_S.mp hT
      refine ⟨t, ht, fun r hr c1 => ?_⟩
      refine (hwin t ht X.length le_rfl _ hr0).mpr (fun j hj => hno j ?_) r hr
        (fun p' q' hp' _ hq' hE => c1 p' q' hp' hq' hE) (fun hg => by omega)
      rwa [getElem?_wordOf hj0]

end Max

end AMProof
