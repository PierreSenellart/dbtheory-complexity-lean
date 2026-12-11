import Proof.Flow
import DescriptiveComplexity.Numbers.Wide
import DescriptiveComplexity.Problems.Knapsack.Chain

/-!
# The NP certificate of MinNodeMaxFlow, semantically

A certificate is an integral flow written in binary on the wide positions, ripple-carry
chains adding up the inflow and the outflow of every vertex, a cut certifying maximality
by complementary slackness, and an injection of the active vertices into the marked set.
This file proves that a certificate exists exactly for yes-instances (on well-formed
structures).
-/

namespace MFProof

open Spec DescriptiveComplexity Classical FirstOrder Language

set_option linter.unusedSectionVars false

/-! ### Generic helpers on binary numbers -/

section Helpers

variable {A : Type}

theorem isLinOrd_wideLe' {Le : A → A → Prop} (hlin : IsLinOrd Le) : IsLinOrd (wideLe Le) := by
  refine ⟨fun u => Or.inr ⟨rfl, hlin.1 _⟩, fun u v w h₁ h₂ => ?_, fun u v h₁ h₂ => ?_,
    fun u v => ?_⟩
  · rcases h₁ with ⟨h, hne⟩ | ⟨he, h⟩ <;> rcases h₂ with ⟨h', hne'⟩ | ⟨he', h'⟩
    · exact Or.inl ⟨hlin.2.1 _ _ _ h h', fun hcon => hne (hlin.2.2.1 _ _ h (hcon ▸ h'))⟩
    · exact Or.inl ⟨he' ▸ h, he' ▸ hne⟩
    · exact Or.inl ⟨he ▸ h', fun hcon => hne' (he ▸ hcon)⟩
    · exact Or.inr ⟨he.trans he', hlin.2.1 _ _ _ h h'⟩
  · rcases h₁ with ⟨h, hne⟩ | ⟨he, h⟩ <;> rcases h₂ with ⟨h', hne'⟩ | ⟨he', h'⟩
    · exact absurd (hlin.2.2.1 _ _ h h') hne
    · exact absurd he'.symm hne
    · exact absurd he.symm hne'
    · exact Prod.ext_iff.mpr ⟨he, hlin.2.2.1 _ _ h h'⟩
  · rcases eq_or_ne u.1 v.1 with he | hne
    · rcases hlin.2.2.2 u.2 v.2 with h | h
      · exact Or.inl (Or.inr ⟨he, h⟩)
      · exact Or.inr (Or.inr ⟨he.symm, h⟩)
    · rcases hlin.2.2.2 u.1 v.1 with h | h
      · exact Or.inl (Or.inl ⟨h, hne⟩)
      · exact Or.inr (Or.inl ⟨h, hne.symm⟩)

variable [Finite A]

theorem exists_maxPos' {Le : A → A → Prop} (hlin : IsLinOrd Le) {P : A → Prop}
    (h : ∃ x, P x) : ∃ m, MaxPos Le P m := by
  letI := hlin.toLinearOrder
  haveI := Fintype.ofFinite A
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, hm, hmax⟩ := (Finset.univ.filter P).exists_max_image id ⟨x, by simp [hx]⟩
  exact ⟨m, by simpa using hm, fun q hq => hmax q (by simpa using hq)⟩

theorem exists_minPos' {Le : A → A → Prop} (hlin : IsLinOrd Le) {P : A → Prop}
    (h : ∃ x, P x) : ∃ m, MinPos Le P m := by
  letI := hlin.toLinearOrder
  haveI := Fintype.ofFinite A
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter P).exists_min_image id ⟨x, by simp [hx]⟩
  exact ⟨m, by simpa using hm, fun q hq => hmin q (by simpa using hq)⟩

/-- Every number that fits can be written. -/
theorem exists_binNum' {Le : A → A → Prop} (hlin : IsLinOrd Le) :
    ∀ (n : ℕ) (Posn : A → Prop), ({p : A | Posn p} : Set A).ncard = n →
      ∀ k < 2 ^ n, ∃ b : A → Prop, binNum Le Posn b = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro Posn hn k hk
    by_cases hne : ∃ p, Posn p
    · obtain ⟨p₀, hp₀, hminp⟩ := exists_minPos' hlin hne
      have hset' : {p : A | Posn p ∧ p ≠ p₀} = {p : A | Posn p} \ {p₀} := by
        ext p
        simp
      have hpos : 0 < ({p : A | Posn p} : Set A).ncard := by
        rw [Set.ncard_pos (Set.toFinite _)]
        exact hne
      have hcard : ({p : A | Posn p ∧ p ≠ p₀} : Set A).ncard + 1 = n := by
        rw [hset', Set.ncard_sdiff_singleton_of_mem (show p₀ ∈ {p : A | Posn p} from hp₀),
          ← hn]
        omega
      have hhalf : k / 2 < 2 ^ ({p : A | Posn p ∧ p ≠ p₀} : Set A).ncard := by
        rw [← hcard, pow_succ] at hk
        omega
      obtain ⟨b', hb'⟩ := IH ({p : A | Posn p ∧ p ≠ p₀} : Set A).ncard (by omega)
        (fun q => Posn q ∧ q ≠ p₀) rfl (k / 2) hhalf
      refine ⟨fun p => (p = p₀ ∧ k % 2 = 1) ∨ (p ≠ p₀ ∧ b' p), ?_⟩
      have hpeel := binNum_peel_min hlin hp₀ hminp
        (b := fun p => (p = p₀ ∧ k % 2 = 1) ∨ (p ≠ p₀ ∧ b' p))
      have hrest : binNum Le (fun q => Posn q ∧ q ≠ p₀)
          (fun p => (p = p₀ ∧ k % 2 = 1) ∨ (p ≠ p₀ ∧ b' p)) =
          binNum Le (fun q => Posn q ∧ q ≠ p₀) b' :=
        binNum_congr_on fun p hp => by simp [hp.2]
      rw [hrest, hb'] at hpeel
      rw [hpeel]
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hpar | hpar
      · rw [ite_eq_right (by omega)]
        omega
      · rw [ite_eq_left hpar]
        omega
    · have hempty : ∀ p, ¬Posn p := fun p hp => hne ⟨p, hp⟩
      have hn0 : n = 0 := by
        rw [← hn, Set.ncard_eq_zero (Set.toFinite _)]
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact hempty p
      subst hn0
      have hk0 : k = 0 := by simpa using hk
      refine ⟨fun _ => False, ?_⟩
      rw [binNum_bot, hk0]

theorem binNum_pos_iff {Le : A → A → Prop} {Posn b : A → Prop} :
    0 < binNum Le Posn b ↔ ∃ p, Posn p ∧ b p := by
  constructor
  · intro h
    by_contra hcon
    have : {p | Posn p ∧ b p} = (∅ : Set A) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hp => hcon ⟨p, hp⟩
    rw [binNum, this, finsum_mem_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨p, hp, hb⟩
    have hfin : ({p | Posn p ∧ b p} : Set A).Finite := Set.toFinite _
    rw [binNum, finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_pos (fun i _ => Nat.two_pow_pos _) ⟨p, by simp [hp, hb]⟩

theorem binNum_eq_zero_of {Le : A → A → Prop} {Posn b : A → Prop} (h : ∀ p, Posn p → ¬ b p) :
    binNum Le Posn b = 0 := by
  have := (binNum_pos_iff (Le := Le) (Posn := Posn) (b := b)).not.mpr
    (fun ⟨p, hp, hb⟩ => h p hp hb)
  omega

end Helpers

/-! ### The network of a well-formed structure -/

section Network

variable {A : Type} [Spec.L.Structure A]

theorem good_of_WF (hW : WF A) : ∃ s t, Good (netOf A) s t := by
  obtain ⟨-, hU, hB, hT, hTe, hHe, ⟨s, hs⟩, ⟨t, ht⟩⟩ := hW
  refine ⟨s, t, ⟨hTe, hHe, fun e u u' h h' => (hT e u u').1 h h',
    fun e u u' h h' => (hT e u u').2 h h', fun e u h => (hB e u).1 h, fun e u h => (hB e u).2.1 h,
    fun x => ⟨fun h => (hB x s).2.2.2.1 h hs, fun h => h ▸ hs⟩,
    fun x => ⟨fun h => (hB x t).2.2.2.2 h ht, fun h => h ▸ ht⟩,
    (hU s).2.2.2.2.1 hs, (hU t).2.2.2.2.2.1 ht, fun h => (hU s).2.2.2.2.2.2.1 ⟨hs, h ▸ ht⟩⟩⟩

end Network

/-! ### The certificate -/

section Certificate

variable {A : Type} [Spec.L.Structure A]

/-- The edges entering (`true`) or leaving (`false`) a vertex. -/
def side (b : Bool) (e v : A) : Prop :=
  match b with
  | true => MFHead e v
  | false => MFTail e v

/-- The capacity of an edge, read on the wide positions (the lowest block). -/
def capW (e : A) (q : A × A) : Prop := (∀ y, MFLe q.1 y) ∧ MFBit e q.2

/-- A vertex with an incoming and an outgoing edge carrying a nonzero bit. -/
def Act (Fl : A → A → A → Prop) (v : A) : Prop :=
  (∃ e x p, MFHead e v ∧ MFPos p ∧ Fl e x p) ∧ (∃ e x p, MFTail e v ∧ MFPos p ∧ Fl e x p)

/-- The flow written by the bits `Fl`. -/
noncomputable def flowNat (Fl : A → A → A → Prop) (e : A) : ℕ :=
  binNum (wideLe MFLe) (WidePosn MFPos) (fun q => Fl e q.1 q.2)

/-- **The certificate.** -/
structure Cert (Fl : A → A → A → Prop) (PS CY : Bool → A → A → A → A → Prop) (Cut : A → Prop)
    (Inj : A → A → Prop) : Prop where
  chain : ∀ b v, IsChain MFLe MFEdge (wideLe MFLe) (WidePosn MFPos) (fun e => side b e v)
    (fun e q => Fl e q.1 q.2) (fun e q => PS b v e q.1 q.2) (fun e q => CY b v e q.1 q.2)
  cons : ∀ v e x p, MFNode v → ¬ MFSrc v → ¬ MFSnk v → MaxPos MFLe MFEdge e → MFPos p →
    (PS true v e x p ↔ PS false v e x p)
  cap : ∀ e, MFEdge e → ¬ MFInf e →
    ¬ binNum (wideLe MFLe) (WidePosn MFPos) (capW e) < flowNat Fl e
  cut_src : ∀ x, MFSrc x → Cut x
  cut_snk : ∀ x, MFSnk x → ¬ Cut x
  cut_out : ∀ e u w, MFTail e u → MFHead e w → Cut u → ¬ Cut w →
    ¬ MFInf e ∧ ∀ x p, MFPos p → (Fl e x p ↔ (∀ y, MFLe x y) ∧ MFBit e p)
  cut_in : ∀ e u w, MFTail e u → MFHead e w → ¬ Cut u → Cut w → ∀ x p, MFPos p → ¬ Fl e x p
  inj_ex : ∀ v, MFNode v → Act Fl v → ∃ w, MFKappa w ∧ Inj v w
  inj_inj : ∀ v v' w, Act Fl v → Act Fl v' → Inj v w → Inj v' w → v = v'

variable [Finite A]

theorem binNum_capW (hlin : IsLinOrd (MFLe (A := A))) [Nonempty A] (e : A) :
    binNum (wideLe MFLe) (WidePosn MFPos) (capW e) = (netOf A).cap e := by
  obtain ⟨a₀, ha₀⟩ := exists_minPos' hlin (P := fun _ : A => True) ⟨Classical.arbitrary A, trivial⟩
  exact binNum_wide_bot hlin (fun x => ha₀.2 x trivial) (MFBit e)

theorem side_edge (hW : WF A) {b : Bool} {e v : A} (h : side b e v) : MFEdge e := by
  cases b
  · exact ((hW.2.2.1 e v).1 h).1
  · exact ((hW.2.2.1 e v).2.1 h).1

/-- The flows into and out of `v`, as natural-number sums. -/
theorem flow_side (b : Bool) (w : A → ℕ) (v : A) :
    (match b with
      | true => (netOf A).inflow (fun e => (w e : ℝ)) v
      | false => (netOf A).outflow (fun e => (w e : ℝ)) v) =
      ((∑ᶠ e ∈ {e | MFEdge e ∧ side b e v}, w e : ℕ) : ℝ) := by
  cases b <;> exact (Nat.cast_finsum_mem (Set.toFinite _) _).symm

/-- What a chain computes at the last edge. -/
theorem chain_total (hW : WF A) {b : Bool} {v : A} {Fl : A → A → A → Prop}
    {PSv CYv : A → A × A → Prop}
    (hch : IsChain MFLe MFEdge (wideLe MFLe) (WidePosn MFPos) (fun e => side b e v)
      (fun e q => Fl e q.1 q.2) PSv CYv) {emax : A} (hmax : MaxPos MFLe MFEdge emax) :
    binNum (wideLe MFLe) (WidePosn MFPos) (PSv emax) =
      ∑ᶠ e ∈ {e | MFEdge e ∧ side b e v}, flowNat Fl e := by
  rw [chain_sound hW.1 (isLinOrd_wideLe' hW.1) (fun i hi => side_edge hW hi) hch emax hmax.1,
    PartSum]
  refine finsum_mem_congr ?_ (fun _ _ => rfl)
  ext e
  simp only [Set.mem_setOf_eq]
  exact ⟨fun h => ⟨side_edge hW h.1, h.1⟩, fun h => ⟨h.2, hmax.2 e h.1⟩⟩

/-- **Soundness of the certificate.** -/
theorem yes_of_cert [Nonempty A] (hW : WF A) {Fl : A → A → A → Prop}
    {PS CY : Bool → A → A → A → A → Prop} {Cut : A → Prop} {Inj : A → A → Prop}
    (hC : Cert Fl PS CY Cut Inj) : (netOf A).Yes := by
  haveI := Fintype.ofFinite A
  obtain ⟨s, t, hG⟩ := good_of_WF hW
  set N := netOf A
  set G : A → ℝ := fun e => (flowNat Fl e : ℝ) with hGdef
  have hlin := hW.1
  -- feasibility
  have hflow : N.IsFlow G := by
    refine ⟨fun e _ => Nat.cast_nonneg _, fun e he hinf => ?_, fun v hv hs ht => ?_⟩
    · have := hC.cap e he hinf
      rw [binNum_capW hlin] at this
      show (flowNat Fl e : ℝ) ≤ ((netOf A).cap e : ℝ)
      exact_mod_cast not_lt.mp this
    · have h1 := flow_side (A := A) true (flowNat Fl) v
      have h2 := flow_side (A := A) false (flowNat Fl) v
      simp only at h1 h2
      change N.inflow G v = N.outflow G v
      rw [h1, h2]
      by_cases hex : ∃ e : A, MFEdge e
      · obtain ⟨emax, hmax⟩ := exists_maxPos' hlin hex
        rw [← chain_total hW (hC.chain true v) hmax, ← chain_total hW (hC.chain false v) hmax]
        rw [binNum_congr_on (Posn := WidePosn MFPos)
          fun (q : A × A) hq => hC.cons v emax q.1 q.2 hv hs ht hmax hq]
      · have hempty : ∀ b : Bool, {e : A | MFEdge e ∧ side b e v} = ∅ := fun b => by
          ext e
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => hex ⟨e, h.1⟩
        rw [hempty true, hempty false]
  -- maximality
  have hmax : N.IsMaxFlow G := by
    refine hG.isMaxFlow_of_cut Cut (hC.cut_src s ((hG.src_iff s).mpr rfl))
      (hC.cut_snk t ((hG.snk_iff t).mpr rfl)) hflow ?_ ?_ ?_
    · rintro e he ⟨u, hu, htu⟩ hH
      obtain ⟨w, hw⟩ := hG.head_ex e he
      exact (hC.cut_out e u w htu hw hu fun h => hH ⟨w, h, hw⟩).1
    · rintro e he ⟨u, hu, htu⟩ hH
      obtain ⟨w, hw⟩ := hG.head_ex e he
      have h := (hC.cut_out e u w htu hw hu fun h => hH ⟨w, h, hw⟩).2
      change (flowNat Fl e : ℝ) = (N.cap e : ℝ)
      rw [← binNum_capW hlin]
      exact_mod_cast binNum_congr_on fun (q : A × A) hq => h q.1 q.2 hq
    · rintro e he hT ⟨w, hw, hhw⟩
      obtain ⟨u, hu⟩ := hG.tail_ex e he
      have h := hC.cut_in e u w hu hhw (fun h => hT ⟨u, h, hu⟩) hw
      change (flowNat Fl e : ℝ) = 0
      have hz : flowNat Fl e = 0 :=
        binNum_eq_zero_of (Posn := WidePosn MFPos) fun (q : A × A) hq => h q.1 q.2 hq
      simp [hz]
  -- active vertices
  have hact : ∀ v, N.IsActive G v → Act Fl v := by
    intro v hv
    obtain ⟨e1, -, hh1, hG1⟩ := Net.exists_of_inflow_pos N hv.1
    obtain ⟨e2, -, ht2, hG2⟩ := Net.exists_of_outflow_pos N hv.2
    have hp1 : 0 < flowNat Fl e1 := by
      rcases Nat.eq_zero_or_pos (flowNat Fl e1) with h | h
      · exact absurd (by simp [hGdef, h]) hG1
      · exact h
    have hp2 : 0 < flowNat Fl e2 := by
      rcases Nat.eq_zero_or_pos (flowNat Fl e2) with h | h
      · exact absurd (by simp [hGdef, h]) hG2
      · exact h
    obtain ⟨q1, hq1, hb1⟩ := binNum_pos_iff.mp hp1
    obtain ⟨q2, hq2, hb2⟩ := binNum_pos_iff.mp hp2
    exact ⟨⟨e1, q1.1, q1.2, hh1, hq1, hb1⟩, ⟨e2, q2.1, q2.2, ht2, hq2, hb2⟩⟩
  refine ⟨G, hmax, ?_⟩
  -- the injection
  have hex : ∀ x : {v // N.node v ∧ N.IsActive G v}, ∃ w : {w : A // N.kap w}, Inj x.1 w.1 :=
    fun x => by
      obtain ⟨w, hw, hi⟩ := hC.inj_ex x.1 x.2.1 (hact x.1 x.2.2)
      exact ⟨⟨w, hw⟩, hi⟩
  choose f hf using hex
  refine (nonempty_embedding_iff_ncard_le _ _).mp ⟨⟨f, fun x y hxy => ?_⟩⟩
  have h1 := hf x
  have h2 := hf y
  rw [hxy] at h1
  exact Subtype.ext (hC.inj_inj x.1 y.1 _ (hact x.1 x.2.2) (hact y.1 y.2.2) h1 h2)

/-- **Completeness of the certificate.** -/
theorem cert_of_yes [Nonempty A] (hW : WF A) (hY : (netOf A).Yes) :
    ∃ (Fl : A → A → A → Prop) (PS CY : Bool → A → A → A → A → Prop) (Cut : A → Prop)
      (Inj : A → A → Prop), Cert Fl PS CY Cut Inj := by
  haveI := Fintype.ofFinite A
  obtain ⟨s, t, hG⟩ := good_of_WF hW
  set N := netOf A with hN
  have hlin := hW.1
  have hPlin := isLinOrd_wideLe' hlin
  obtain ⟨F, hF, hcount⟩ := hY
  obtain ⟨G, C, hGmax, hGi, hact, hin, hout, hvalK, hCs, hCt, hsat, hzero⟩ :=
    exists_integral_maxFlow hG hF
  -- the room on the wide positions
  set W := ({u : A × A | WidePosn MFPos u} : Set (A × A)).ncard with hWdef
  set K : ℕ := ∑ᶠ e ∈ {e : A | MFEdge e ∧ ¬ MFInf e}, binNum MFLe MFPos (MFBit e) with hKdef
  have hK : K < 2 ^ W := finsum_binNum_lt_wide hlin MFBit _
  have hKreal : (∑ e, if N.edge e ∧ ¬ N.inf e then (N.cap e : ℝ) else 0) = K := by
    rw [hKdef, Nat.cast_finsum_mem (Set.toFinite _)]
    exact (finsum_setOf_eq_sum (fun e => MFEdge e ∧ ¬ MFInf e)
      (fun e => ((binNum MFLe MFPos (MFBit e) : ℕ) : ℝ))).symm
  have hvK : N.value G ≤ K := hKreal ▸ hvalK
  -- the integral values
  choose g hg using hGi
  set g' : A → ℕ := fun e => if MFEdge e then g e else 0 with hg'
  have hg'G : ∀ e, MFEdge e → (g' e : ℝ) = G e := fun e he => by simp [hg', he, hg e]
  have hGnn : ∀ e, N.edge e → 0 ≤ G e := hGmax.1.1
  have hg'K : ∀ e, g' e ≤ K := by
    intro e
    by_cases he : MFEdge e
    · obtain ⟨u, hu⟩ := hG.tail_ex e he
      have h1 := Net.le_outflow N hGnn he hu
      have : (g' e : ℝ) ≤ K := by
        rw [hg'G e he]; linarith [hout u]
      exact_mod_cast this
    · simp [hg', he]
  have hbits : ∀ e, ∃ b : A × A → Prop, binNum (wideLe MFLe) (WidePosn MFPos) b = g' e :=
    fun e => exists_binNum' hPlin W (WidePosn MFPos) rfl (g' e) (lt_of_le_of_lt (hg'K e) hK)
  choose bits hbitsv using hbits
  set Fl : A → A → A → Prop := fun e x p => bits e (x, p) with hFl
  have hflowNat : ∀ e, flowNat Fl e = g' e := fun e => hbitsv e
  -- sums over the sides of a vertex
  have hside : ∀ b v, ((∑ᶠ e ∈ {e | MFEdge e ∧ side b e v}, g' e : ℕ) : ℝ) =
      (match b with
        | true => N.inflow G v
        | false => N.outflow G v) := by
    intro b v
    rw [← flow_side b g' v]
    cases b
    · exact finsum_mem_congr rfl fun e he => hg'G e he.1
    · exact finsum_mem_congr rfl fun e he => hg'G e he.1
  have hsideK : ∀ b v, (∑ᶠ e ∈ {e | MFEdge e ∧ side b e v}, g' e : ℕ) ≤ K := by
    intro b v
    have := hside b v
    have h : ((∑ᶠ e ∈ {e | MFEdge e ∧ side b e v}, g' e : ℕ) : ℝ) ≤ K := by
      rw [this]
      cases b
      · exact (hout v).trans hvK
      · exact (hin v).trans hvK
    exact_mod_cast h
  -- the chains
  have hch : ∀ (b : Bool) (v : A), ∃ PSv CYv : A → A × A → Prop,
      IsChain MFLe MFEdge (wideLe MFLe) (WidePosn MFPos) (fun e => side b e v)
        (fun e q => Fl e q.1 q.2) PSv CYv := by
    intro b v
    refine exists_chain hlin hPlin (fun i hi => side_edge hW hi) ?_
    have hset : {j : A | side b j v} = {e | MFEdge e ∧ side b e v} := by
      ext e
      exact ⟨fun h => ⟨side_edge hW h, h⟩, fun h => h.2⟩
    rw [hset]
    exact lt_of_le_of_lt (le_of_eq_of_le (finsum_mem_congr rfl fun e _ => hflowNat e)
      (hsideK b v)) hK
  choose PSf CYf hPSf using hch
  -- the injection
  have hactF : ∀ v, Act Fl v → N.IsActive F v := by
    intro v ⟨⟨e1, x1, p1, hh1, hp1, hb1⟩, ⟨e2, x2, p2, ht2, hp2, hb2⟩⟩
    have he1 : MFEdge e1 := ((hW.2.2.1 e1 v).2.1 hh1).1
    have he2 : MFEdge e2 := ((hW.2.2.1 e2 v).1 ht2).1
    have hpos1 : 0 < g' e1 := hflowNat e1 ▸ binNum_pos_iff.mpr ⟨(x1, p1), hp1, hb1⟩
    have hpos2 : 0 < g' e2 := hflowNat e2 ▸ binNum_pos_iff.mpr ⟨(x2, p2), hp2, hb2⟩
    have hG1 : 0 < G e1 := by rw [← hg'G e1 he1]; exact_mod_cast hpos1
    have hG2 : 0 < G e2 := by rw [← hg'G e2 he2]; exact_mod_cast hpos2
    exact hact v ⟨lt_of_lt_of_le hG1 (Net.le_inflow N hGnn he1 hh1),
      lt_of_lt_of_le hG2 (Net.le_outflow N hGnn he2 ht2)⟩
  have hcard : {v | MFNode v ∧ Act Fl v}.ncard ≤ {x | MFKappa x}.ncard :=
    le_trans (Set.ncard_le_ncard (s := {v | MFNode v ∧ Act Fl v})
      (t := {v | N.node v ∧ N.IsActive F v})
      (fun v hv => ⟨hv.1, hactF v hv.2⟩) (Set.toFinite _)) hcount
  obtain ⟨emb⟩ := (nonempty_embedding_iff_ncard_le _ _).mpr hcard
  refine ⟨Fl, fun b v e x p => PSf b v e (x, p), fun b v e x p => CYf b v e (x, p), C,
    fun v w => ∃ h : MFNode v ∧ Act Fl v, (emb ⟨v, h⟩).1 = w, ⟨fun b v => hPSf b v, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- conservation
    intro v emax x p hv hs ht hmax hp
    have h1 := chain_total hW (hPSf true v) hmax
    have h2 := chain_total hW (hPSf false v) hmax
    have hcons := hGmax.1.2.2 v hv hs ht
    have heq : binNum (wideLe MFLe) (WidePosn MFPos) (PSf true v emax) =
        binNum (wideLe MFLe) (WidePosn MFPos) (PSf false v emax) := by
      rw [h1, h2]
      have e1 := hside true v
      have e2 := hside false v
      simp only at e1 e2
      have : ((∑ᶠ e ∈ {e | MFEdge e ∧ side true e v}, flowNat Fl e : ℕ) : ℝ) =
          ((∑ᶠ e ∈ {e | MFEdge e ∧ side false e v}, flowNat Fl e : ℕ) : ℝ) := by
        simp only [hflowNat]
        rw [e1, e2, hcons]
      exact_mod_cast this
    exact binNum_inj_on hPlin W (WidePosn MFPos) rfl _ _ heq (x, p) hp
  · -- capacities
    intro e he hinf
    rw [binNum_capW hlin, hflowNat e, not_lt]
    have h1 := hGmax.1.2.1 e he hinf
    rw [← hg'G e he] at h1
    exact_mod_cast h1
  · intro x hx
    rw [(hG.src_iff x).mp hx]
    exact hCs
  · intro x hx
    rw [(hG.snk_iff x).mp hx]
    exact hCt
  · -- saturated edges
    intro e u w htu hhw hu hw
    have he : MFEdge e := ((hW.2.2.1 e u).1 htu).1
    have hnH : ¬ Good.HeadIn N C e := by
      rintro ⟨w', hw', hh'⟩
      exact hw (hG.head_uniq e w' w hh' hhw ▸ hw')
    obtain ⟨hinf, hGe⟩ := hsat e he ⟨u, hu, htu⟩ hnH
    refine ⟨hinf, fun x p hp => ?_⟩
    have heq : binNum (wideLe MFLe) (WidePosn MFPos) (bits e) =
        binNum (wideLe MFLe) (WidePosn MFPos) (capW e) := by
      rw [hbitsv e, binNum_capW hlin]
      have : (g' e : ℝ) = N.cap e := by rw [hg'G e he, hGe]
      exact_mod_cast this
    exact binNum_inj_on hPlin W (WidePosn MFPos) rfl _ _ heq (x, p) hp
  · -- empty edges
    intro e u w htu hhw hu hw x p hp
    have he : MFEdge e := ((hW.2.2.1 e u).1 htu).1
    have hnT : ¬ Good.TailIn N C e := by
      rintro ⟨u', hu', ht'⟩
      exact hu (hG.tail_uniq e u' u ht' htu ▸ hu')
    have hGe := hzero e he hnT ⟨w, hw, hhw⟩
    have heq : binNum (wideLe MFLe) (WidePosn MFPos) (bits e) =
        binNum (wideLe MFLe) (WidePosn MFPos) (fun _ : A × A => False) := by
      rw [hbitsv e, binNum_bot]
      have : (g' e : ℝ) = 0 := by rw [hg'G e he, hGe]
      exact_mod_cast this
    exact (binNum_inj_on hPlin W (WidePosn MFPos) rfl _ _ heq (x, p) hp).mp
  · intro v hv ha
    exact ⟨(emb ⟨v, hv, ha⟩).1, (emb ⟨v, hv, ha⟩).2, ⟨hv, ha⟩, rfl⟩
  · rintro v v' w - - ⟨h1, e1⟩ ⟨h2, e2⟩
    have := emb.injective (Subtype.ext (e1.trans e2.symm))
    exact congrArg Subtype.val this

end Certificate

end MFProof
