import Proof.Main
import Spec
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# The reduction is computable in polynomial time
-/

namespace Proof

open Turing Turing.MultiTapeTM

/-! ## Building the structures of `Problem` -/

section Mk

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem polyTime_nfa_mk {i f : γ → List ℕ} {t : γ → List (ℕ × ℕ × ℕ)}
    (hi : ComputableInPolyTime i encIn (encList encNat))
    (hf : ComputableInPolyTime f encIn (encList encNat))
    (ht : ComputableInPolyTime t encIn (encList Spec.encTrans)) :
    ComputableInPolyTime (fun x => (⟨i x, f x, t x⟩ : Problem.NFAData)) encIn Spec.encNFA :=
  (ComputableInPolyTime.of_eq (encIn := encPair (encList encNat) (encPair (encList encNat)
    (encList Spec.encTrans))) (f := fun p : List ℕ × List ℕ × List (ℕ × ℕ × ℕ) =>
      (⟨p.1, p.2.1, p.2.2⟩ : Problem.NFAData)) fun _ => rfl).comp (hi.prod (hf.prod ht))

@[fun_prop]
theorem polyTime_atom_mk {s t : γ → ℕ} {l : γ → Problem.NFAData}
    (hs : ComputableInPolyTime s encIn encNat) (hl : ComputableInPolyTime l encIn Spec.encNFA)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => (⟨s x, l x, t x⟩ : Problem.AtomData)) encIn Spec.encAtom :=
  (ComputableInPolyTime.of_eq (encIn := encPair encNat (encPair Spec.encNFA encNat))
    (f := fun p : ℕ × Problem.NFAData × ℕ => (⟨p.1, p.2.1, p.2.2⟩ : Problem.AtomData))
    fun _ => rfl).comp (hs.prod (hl.prod ht))

@[fun_prop]
theorem polyTime_crpq_mk {o : γ → List ℕ} {a : γ → List Problem.AtomData}
    (ho : ComputableInPolyTime o encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn (encList Spec.encAtom)) :
    ComputableInPolyTime (fun x => (⟨o x, a x⟩ : Problem.CRPQData)) encIn Spec.encCRPQ :=
  (ComputableInPolyTime.of_eq (encIn := encPair (encList encNat) (encList Spec.encAtom))
    (f := fun p : List ℕ × List Problem.AtomData => (⟨p.1, p.2⟩ : Problem.CRPQData))
    fun _ => rfl).comp (ho.prod ha)

@[fun_prop]
theorem polyTime_ucrpq_mk {d : γ → List Problem.CRPQData}
    (hd : ComputableInPolyTime d encIn (encList Spec.encCRPQ)) :
    ComputableInPolyTime (fun x => (⟨d x⟩ : Problem.UCRPQData)) encIn Spec.enc :=
  (ComputableInPolyTime.of_eq (encIn := encList Spec.encCRPQ)
    (f := fun p : List Problem.CRPQData => (⟨p⟩ : Problem.UCRPQData)) fun _ => rfl).comp hd

end Mk

/-! ## Compiling patterns -/

/-- Encoding of items. -/
def encItem : Item ↪ List Bool := encPair (encList encNat) (encList encNat)

/-- Encoding of lists of patterns. -/
def encPats : List (List Item) ↪ List Bool := encList (encList encItem)

lemma zipIdx_eq_range {α : Type*} (l : List α) (d : α) :
    l.zipIdx = (List.range l.length).map (fun i => (l.getD i d, i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.length_zipIdx] at hi
  simp [List.getElem_zipIdx, List.getElem?_eq_getElem hi]

/-- The transitions, without lookups. -/
def linTrans (W : ℕ) (pats : List (List Item)) : List (ℕ × ℕ × ℕ) :=
  pats.zipIdx.flatMap (fun pr => pr.1.zipIdx.flatMap (fun iti =>
    iti.1.1.map (fun a => (pr.2 * W + iti.2, a, pr.2 * W + iti.2)) ++
    iti.1.2.map (fun a => (pr.2 * W + iti.2, a, pr.2 * W + (iti.2 + 1)))))

lemma linNFA_eq (W : ℕ) (pats : List (List Item)) :
    linNFA W pats = ⟨pats.zipIdx.map (fun pr => pr.2 * W),
      pats.zipIdx.map (fun pr => pr.2 * W + pr.1.length), linTrans W pats⟩ := by
  simp only [linNFA, linTrans, zipIdx_eq_range pats [], List.map_map, List.flatMap_map]
  congr 1
  congr 1
  funext r
  simp only [patTrans, zipIdx_eq_range (pats.getD r []) ([], []), List.flatMap_map]

theorem polyTime_linNFA :
    ComputableInPolyTime (fun p : ℕ × List (List Item) => linNFA p.1 p.2)
      (encPair encNat encPats) Spec.encNFA := by
  simp only [linNFA_eq]
  unfold linTrans encPats encItem
  apply polyTime_nfa_mk
  · fun_prop
  · fun_prop
  · unfold Spec.encTrans; fun_prop


/-! ## Primitive pieces of patterns -/

section Prim

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]
variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem polyTime_bitC {r : γ → ℕ} {b : γ → Bool} (hr : ComputableInPolyTime r encIn encUnary)
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun z => bitC k St (r z) (b z)) encIn encNat := by
  unfold bitC; fun_prop

@[fun_prop]
theorem polyTime_bitAt {r : γ → ℕ} (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun z => bitAt (k := k) (St := St) (r z)) encIn (encList encNat) := by
  unfold bitAt; fun_prop

@[fun_prop]
theorem polyTime_allBits {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => allBits (k := k) (St := St) (m z)) encIn (encList encNat) := by
  unfold allBits; fun_prop

@[fun_prop]
theorem polyTime_fpat {L : γ → ℕ} {f : γ → ℕ → List ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary)
      (encList encNat)) :
    ComputableInPolyTime (fun z => fpat (L z) (f z)) encIn (encList encItem) := by
  unfold fpat one encItem
  exact ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)

@[fun_prop]
theorem polyTime_one {S : γ → List ℕ} (hS : ComputableInPolyTime S encIn (encList encNat)) :
    ComputableInPolyTime (fun z => one (S z)) encIn encItem := by
  unfold one encItem; fun_prop

end Prim

/-! ## The patterns -/

section Pats

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]
variable {γ : Type} {encIn : γ ↪ List Bool}

lemma orig_testBit (m i : ℕ) : (orig m).testBit i = decide (m - 1 = i) := by
  simp [orig, Nat.testBit_two_pow]

theorem pt_f1carry : ComputableInPolyTime (fun p : ℕ × ℕ × Bool => f1carry k St p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encBool)) (encList encItem) := by
  unfold f1carry; fun_prop

theorem pt_f1nocarry : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × Bool => f1nocarry k St p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encBool))) (encList encItem) := by
  unfold f1nocarry; fun_prop

@[fun_prop]
theorem pt_f1carry' {m j : γ → ℕ} {x : γ → Bool} (hm : ComputableInPolyTime m encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) (hx : ComputableInPolyTime x encIn encBool) :
    ComputableInPolyTime (fun z => f1carry k St (m z) (j z) (x z)) encIn (encList encItem) :=
  pt_f1carry.comp (hm.prod (hj.prod hx))

@[fun_prop]
theorem pt_f1nocarry' {m i j : γ → ℕ} {x : γ → Bool} (hm : ComputableInPolyTime m encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBool) :
    ComputableInPolyTime (fun z => f1nocarry k St (m z) (i z) (j z) (x z)) encIn (encList encItem) :=
  pt_f1nocarry.comp (hm.prod (hi.prod (hj.prod hx)))

theorem pt_f1pats : ComputableInPolyTime (fun m => f1pats k St m) encUnary encPats := by
  unfold f1pats encPats; fun_prop

theorem pt_f2zero (l : Letter k St) :
    ComputableInPolyTime (fun m => f2zero k St m l) encUnary (encList encItem) := by
  unfold f2zero; fun_prop

theorem pt_f2nz (l : Letter k St) :
    ComputableInPolyTime (fun p : ℕ × ℕ => f2nz k St p.1 p.2 l) (encPair encUnary encUnary)
      (encList encItem) := by
  unfold f2nz; fun_prop

@[fun_prop]
theorem pt_f2zero' (l : Letter k St) {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => f2zero k St (m z) l) encIn (encList encItem) :=
  (pt_f2zero l).comp hm

@[fun_prop]
theorem pt_f2nz' (l : Letter k St) {m i : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun z => f2nz k St (m z) (i z) l) encIn (encList encItem) :=
  (pt_f2nz l).comp (hm.prod hi)

theorem pt_f2pats : ComputableInPolyTime (fun m => f2pats k St m) encUnary encPats := by
  unfold f2pats encPats; fun_prop

theorem pt_f5eq : ComputableInPolyTime (fun m => f5eq k St m) encUnary (encList encItem) := by
  unfold f5eq; simp only [orig_testBit]; fun_prop

theorem pt_f5neq : ComputableInPolyTime (fun p : ℕ × ℕ => f5neq k St p.1 p.2)
    (encPair encUnary encUnary) (encList encItem) := by
  unfold f5neq; simp only [orig_testBit]; fun_prop

@[fun_prop]
theorem pt_f5eq' {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => f5eq k St (m z)) encIn (encList encItem) := pt_f5eq.comp hm

@[fun_prop]
theorem pt_f5neq' {m i : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun z => f5neq k St (m z) (i z)) encIn (encList encItem) :=
  pt_f5neq.comp (hm.prod hi)

theorem pt_f5pats : ComputableInPolyTime (fun m => f5pats k St m) encUnary encPats := by
  unfold f5pats encPats; fun_prop

theorem pt_f6a : ComputableInPolyTime (fun m => f6a k St m) encUnary (encList encItem) := by
  unfold f6a; fun_prop

theorem pt_f6b : ComputableInPolyTime (fun p : ℕ × ℕ => f6b k St p.1 p.2)
    (encPair encUnary encUnary) (encList encItem) := by
  unfold f6b; fun_prop

theorem pt_f6c : ComputableInPolyTime (fun m => f6c k St m) encUnary (encList encItem) := by
  unfold f6c; fun_prop

@[fun_prop]
theorem pt_f6a' {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => f6a k St (m z)) encIn (encList encItem) := pt_f6a.comp hm

@[fun_prop]
theorem pt_f6b' {m r : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun z => f6b k St (m z) (r z)) encIn (encList encItem) := by
  have := pt_f6b (k := k) (St := St) |>.comp (hm.prod hr)
  exact this

@[fun_prop]
theorem pt_f6c' {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => f6c k St (m z)) encIn (encList encItem) := pt_f6c.comp hm

theorem pt_f6pats : ComputableInPolyTime (fun m => f6pats k St m) encUnary encPats := by
  unfold f6pats encPats; fun_prop

theorem pt_fpats : ComputableInPolyTime (fun m => fpats k St m) encUnary encPats := by
  unfold fpats encPats
  have h1 := pt_f1pats (k := k) (St := St)
  have h2 := pt_f2pats (k := k) (St := St)
  have h5 := pt_f5pats (k := k) (St := St)
  have h6 := pt_f6pats (k := k) (St := St)
  unfold encPats at h1 h2 h5 h6
  fun_prop

@[fun_prop]
theorem pt_fpats' {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => fpats k St (m z)) encIn encPats := pt_fpats.comp hm

theorem pt_g0first (l : Letter k St) :
    ComputableInPolyTime (fun m => g0first k St m l) encUnary (encList encItem) := by
  unfold g0first; fun_prop

@[fun_prop]
theorem pt_g0first' (l : Letter k St) {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => g0first k St (m z) l) encIn (encList encItem) :=
  (pt_g0first l).comp hm

theorem pt_g0last (S : List ℕ) :
    ComputableInPolyTime (fun m => g0last k St m S) encUnary (encList encItem) := by
  unfold g0last; fun_prop

@[fun_prop]
theorem pt_g0last' (S : List ℕ) {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => g0last k St (m z) S) encIn (encList encItem) :=
  (pt_g0last S).comp hm

@[fun_prop]
theorem pt_sigNF {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => sigNF k St (m z)) encIn (encList encNat) := by
  unfold sigNF; fun_prop

@[fun_prop]
theorem pt_sig {m : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => sig k St (m z)) encIn (encList encNat) := by
  unfold sig; fun_prop

theorem pt_g0pats (tm : MultiTapeTM k Bool St) :
    ComputableInPolyTime (fun m => g0pats k St tm m) encUnary encPats := by
  unfold g0pats g0a g0b encPats encItem
  fun_prop

@[fun_prop]
theorem pt_g0pats' (tm : MultiTapeTM k Bool St) {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => g0pats k St tm (m z)) encIn encPats := (pt_g0pats tm).comp hm

theorem pt_gjpats : ComputableInPolyTime (fun p : ℕ × ℕ => gjpats k St p.1 p.2)
    (encPair encUnary encUnary) encPats := by
  unfold gjpats gj encPats encItem
  fun_prop

@[fun_prop]
theorem pt_gjpats' {m j : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => gjpats k St (m z) (j z)) encIn encPats := by
  have := pt_gjpats (k := k) (St := St) |>.comp (hm.prod hj)
  exact this

end Pats

/-! ## The pattern of `K` -/

section K

open Classical

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St] (q0 : St)
variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The table of prefix letter sets. -/
noncomputable def preTab (τ : Trk) (one zero : Bool) : List ℕ :=
  lset fun l : Letter k St => Sane q0 l ∧ l.init = true ∧ l.mid.trk = τ ∧ l.mid.inHead = one ∧
    (zero = true → l.left = none)

@[fun_prop]
theorem pt_preTab (τ : Trk) {b z : γ → Bool} (hb : ComputableInPolyTime b encIn encBool)
    (hz : ComputableInPolyTime z encIn encBool) :
    ComputableInPolyTime (fun x => preTab (k := k) q0 τ (b x) (z x)) encIn (encList encNat) :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (fun p : Bool × Bool => preTab (k := k) q0 τ p.1 p.2)).comp (hb.prod hz)

lemma preSet_eq (x : List Bool) (q : ℕ) : preSet k St q0 x q =
    if q = 0 then preTab (k := k) q0 .lend (decide (q = 1)) true
    else if q ≤ x.length then
      (if x.getD (q - 1) false then preTab (k := k) q0 (.sym true) (decide (q = 1)) false
       else preTab (k := k) q0 (.sym false) (decide (q = 1)) false)
    else if q = x.length + 1 then preTab (k := k) q0 .rend (decide (q = 1)) false
    else preTab (k := k) q0 .out (decide (q = 1)) false := by
  unfold preSet preTab trkOf
  by_cases h0 : q = 0
  · simp [h0]
  by_cases h1 : q ≤ x.length
  · simp only [h0, h1, if_false, if_true, decide_false]
    cases hx : x.getD (q - 1) false <;> simp [hx, h0]
  by_cases h2 : q = x.length + 1
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]

lemma testBit_eq_div (q r : ℕ) : q.testBit r = decide (q / 2 ^ r % 2 = 1) :=
  Nat.testBit_eq_decide_div_mod_eq

theorem pt_testBit : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
    (encPair encUnary encUnary) encBool := by
  simp only [testBit_eq_div]
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ p.2) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) (by fun_prop)
  have hq : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hd := ComputableInPolyTime.binary_div' hq h2
  have hm := ComputableInPolyTime.binary_mod' hd (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 1)

@[fun_prop]
theorem pt_testBit' {q r : γ → ℕ} (hq : ComputableInPolyTime q encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun z => (q z).testBit (r z)) encIn encBool :=
  pt_testBit.comp (hq.prod hr)

theorem pt_preSet : ComputableInPolyTime (fun p : List Bool × ℕ => preSet k St q0 p.1 p.2)
    (encPair encBits encUnary) (encList encNat) := by
  simp only [preSet_eq]
  fun_prop

@[fun_prop]
theorem pt_preSet' {x : γ → List Bool} {q : γ → ℕ} (hx : ComputableInPolyTime x encIn encBits)
    (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun z => preSet k St q0 (x z) (q z)) encIn (encList encNat) := by
  have := (pt_preSet (k := k) (St := St) q0).comp (hx.prod hq)
  exact this

/-- The prefix of `K`, without divisions. -/
noncomputable def kprefix (m : ℕ) (x : List Bool) : List Item :=
  (List.range (x.length + 2)).flatMap fun q =>
    (List.range m).map (fun r => one [bitC k St r (q.testBit r)]) ++ [one (preSet k St q0 x q)]

theorem pt_kprefix : ComputableInPolyTime (fun p : ℕ × List Bool => kprefix (k := k) q0 p.1 p.2)
    (encPair encUnary encBits) (encList encItem) := by
  unfold kprefix
  fun_prop

lemma flatMap_uniform_length' {α : Type*} (B L : ℕ) (g : ℕ → List α) (hg : ∀ b, (g b).length = L) :
    ((List.range B).flatMap g).length = B * L := by
  induction B with
  | zero => simp
  | succ B ih => rw [List.range_succ, List.flatMap_append]; simp [ih, hg]; ring

lemma flatMap_uniform_getD' {α : Type*} (d : α) (B L : ℕ) (g : ℕ → List α)
    (hg : ∀ b, (g b).length = L) {b r : ℕ} (hb : b < B) (hr : r < L) :
    ((List.range B).flatMap g).getD (b * L + r) d = (g b).getD r d := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen := flatMap_uniform_length' B L g hg
    rcases Nat.lt_or_ge b B with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith), ih h]
    · have hb' : b = B := by omega
      subst hb'
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      simp

lemma kpat_eq (m : ℕ) (x : List Bool) : kpat k St q0 m x =
    [one [hashC]] ++ kprefix (k := k) q0 m x ++
      [(allBits (k := k) (St := St) m ++ lamS k St q0, [bitC k St 0 true])] ++
      fpat (m + 1) (kpost k St q0 m) := by
  unfold kpat
  congr 2
  have hl : ∀ q, ((List.range m).map (fun r => one [bitC k St r (q.testBit r)]) ++
      [one (preSet k St q0 x q)]).length = m + 1 := fun q => by simp
  have hlen := flatMap_uniform_length' (x.length + 2) (m + 1) _ hl
  apply List.ext_getElem
  · simp [kprefix, hlen]; ring
  intro i h1 h2
  rw [← List.getD_eq_getElem _ ([], []) h1, ← List.getD_eq_getElem _ ([], []) h2]
  rw [fpat_getD, if_pos (by simpa using h1)]
  rcases i with _ | i
  · simp [kpre, one]
  · rw [List.singleton_append, List.getD_cons_succ]
    simp only [fpat_length] at h1
    have hq : i / (m + 1) < x.length + 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
    have hr : i % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
    have hi : i = i / (m + 1) * (m + 1) + i % (m + 1) := (Nat.div_add_mod' i (m + 1)).symm
    have := flatMap_uniform_getD' (([], []) : Item) (x.length + 2) (m + 1) _ hl hq hr
    rw [← hi] at this
    simp only [kprefix]
    rw [this]
    simp only [kpre, show i + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by simpa using h)]
      simp [one, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp [one, show i % (m + 1) - m = 0 by omega]

theorem pt_kpat : ComputableInPolyTime (fun p : ℕ × List Bool => kpat k St q0 p.1 p.2)
    (encPair encUnary encBits) (encList encItem) := by
  simp only [kpat_eq]
  have h1 := pt_kprefix (k := k) (St := St) q0
  have h2 : ComputableInPolyTime (fun p : ℕ × ℕ => kpost k St q0 p.1 p.2) (encPair encUnary encUnary)
      (encList encNat) := by unfold kpost; fun_prop
  unfold lamS encItem at *
  fun_prop

@[fun_prop]
theorem pt_kpat' {m : γ → ℕ} {x : γ → List Bool} (hm : ComputableInPolyTime m encIn encUnary)
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime (fun z => kpat k St q0 (m z) (x z)) encIn (encList encItem) := by
  have := (pt_kpat (k := k) (St := St) q0).comp (hm.prod hx)
  exact this

end K

/-! ## The reduction -/

section Red

variable {k : ℕ} {St : Type} [Fintype St] [DecidableEq St]
variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
theorem pt_linNFA' {W : γ → ℕ} {P : γ → List (List Item)} (hW : ComputableInPolyTime W encIn encNat)
    (hP : ComputableInPolyTime P encIn encPats) :
    ComputableInPolyTime (fun z => linNFA (W z) (P z)) encIn Spec.encNFA := by
  have := polyTime_linNFA.comp (hW.prod hP)
  exact this

theorem pt_mOf (d c : ℕ) : ComputableInPolyTime (fun x : List Bool => mOf d c x) encBits encUnary := by
  unfold mOf; fun_prop

theorem pt_wB : ComputableInPolyTime (fun p : List Bool × ℕ => wB p.1 p.2) (encPair encBits encUnary)
    encNat := by
  unfold wB; fun_prop

@[fun_prop]
theorem pt_wB' {x : γ → List Bool} {m : γ → ℕ} (hx : ComputableInPolyTime x encIn encBits)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => wB (x z) (m z)) encIn encNat := by
  have := pt_wB.comp (hx.prod hm)
  exact this

theorem pt_atC : ComputableInPolyTime (fun p : ℕ × ℕ => atC k St p.1 p.2) (encPair encUnary encUnary)
    encNat := by
  unfold atC; fun_prop

@[fun_prop]
theorem pt_atC' {m j : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => atC k St (m z) (j z)) encIn encNat := by
  have := (pt_atC (k := k) (St := St)).comp (hm.prod hj)
  exact this

theorem pt_l0pats (tm : MultiTapeTM k Bool St) :
    ComputableInPolyTime (fun m => l0pats tm m) encUnary encPats := by
  unfold l0pats
  have h1 := pt_g0pats (k := k) (St := St) tm
  have h2 := pt_fpats (k := k) (St := St)
  unfold encPats at *
  fun_prop

@[fun_prop]
theorem pt_l0pats' (tm : MultiTapeTM k Bool St) {m : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => l0pats tm (m z)) encIn encPats := by
  have := (pt_l0pats tm).comp hm
  exact this

theorem pt_ljpats : ComputableInPolyTime (fun p : ℕ × ℕ => ljpats (k := k) (St := St) p.1 p.2)
    (encPair encUnary encUnary) encPats := by
  unfold ljpats
  have h1 := pt_gjpats (k := k) (St := St)
  have h2 := pt_fpats (k := k) (St := St)
  unfold encPats at *
  fun_prop

@[fun_prop]
theorem pt_ljpats' {m j : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => ljpats (k := k) (St := St) (m z) (j z)) encIn encPats := by
  have := (pt_ljpats (k := k) (St := St)).comp (hm.prod hj)
  exact this

theorem pt_kN (tm : MultiTapeTM k Bool St) :
    ComputableInPolyTime (fun p : List Bool × ℕ => kN tm p.1 p.2) (encPair encBits encUnary)
      Spec.encNFA := by
  unfold kN
  have hk : ComputableInPolyTime (fun p : List Bool × ℕ => kpat k St tm.q₀ p.2 p.1)
      (encPair encBits encUnary) (encList encItem) := pt_kpat' tm.q₀ (by fun_prop) (by fun_prop)
  have hw : ComputableInPolyTime (fun p : List Bool × ℕ => wB p.1 p.2) (encPair encBits encUnary)
      encNat := pt_wB
  have hP : ComputableInPolyTime (fun p : List Bool × ℕ => [kpat k St tm.q₀ p.2 p.1])
      (encPair encBits encUnary) encPats := by
    unfold encPats
    exact ComputableInPolyTime.cons' hk (ComputableInPolyTime.const [])
  exact pt_linNFA' hw hP

theorem pt_lsN (tm : MultiTapeTM k Bool St) :
    ComputableInPolyTime (fun p : List Bool × ℕ => lsN tm p.1 p.2) (encPair encBits encUnary)
      (encList Spec.encNFA) := by
  unfold lsN
  have hw : ComputableInPolyTime (fun p : List Bool × ℕ => wB p.1 p.2) (encPair encBits encUnary)
      encNat := pt_wB
  have h0 : ComputableInPolyTime (fun p : List Bool × ℕ => linNFA (wB p.1 p.2) (l0pats tm p.2))
      (encPair encBits encUnary) Spec.encNFA := pt_linNFA' hw (pt_l0pats' tm (by fun_prop))
  have hf : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => linNFA (wB q.1.1 q.1.2) (ljpats (k := k) (St := St) q.1.2 q.2))
      (encPair (encPair encBits encUnary) encUnary) Spec.encNFA :=
    pt_linNFA' (pt_wB' (by fun_prop) (by fun_prop)) (pt_ljpats' (by fun_prop) (by fun_prop))
  have hr : ComputableInPolyTime (fun p : List Bool × ℕ => List.range p.2) (encPair encBits encUnary)
      (encList encUnary) := by fun_prop
  have h1 := ComputableInPolyTime.mapWithInput
    (f := fun (p : List Bool × ℕ) (j : ℕ) => linNFA (wB p.1 p.2) (ljpats (k := k) (St := St) p.2 j))
    hr hf
  exact ComputableInPolyTime.cons' (head := fun p : List Bool × ℕ => linNFA (wB p.1 p.2) (l0pats tm p.2))
    (tail := fun p : List Bool × ℕ => (List.range p.2).map
      (fun j => linNFA (wB p.1 p.2) (ljpats (k := k) (St := St) p.2 j))) h0 h1

theorem pt_redQ (tm : MultiTapeTM k Bool St) (d c : ℕ) :
    ComputableInPolyTime (redQ tm d c) encBits Spec.enc := by
  have hm := pt_mOf d c
  have hk : ComputableInPolyTime (fun x => kN tm x (mOf d c x)) encBits Spec.encNFA := by
    have := (pt_kN tm).comp (ComputableInPolyTime.id'.prod hm)
    exact this
  have hl : ComputableInPolyTime (fun x => lsN tm x (mOf d c x)) encBits (encList Spec.encNFA) := by
    have := (pt_lsN tm).comp (ComputableInPolyTime.id'.prod hm)
    exact this
  have ha0 : ComputableInPolyTime (fun x => (⟨0, kN tm x (mOf d c x), 1⟩ : Problem.AtomData)) encBits
      Spec.encAtom := polyTime_atom_mk (ComputableInPolyTime.const 0) hk (ComputableInPolyTime.const 1)
  have hf : ComputableInPolyTime (fun p : List Bool × Problem.NFAData => (⟨2, p.2, 3⟩ : Problem.AtomData))
      (encPair encBits Spec.encNFA) Spec.encAtom :=
    polyTime_atom_mk (ComputableInPolyTime.const 2) (by fun_prop) (ComputableInPolyTime.const 3)
  have has := ComputableInPolyTime.mapWithInput
    (f := fun (_ : List Bool) (L : Problem.NFAData) => (⟨2, L, 3⟩ : Problem.AtomData)) hl hf
  have hlist := ComputableInPolyTime.cons'
    (head := fun x => (⟨0, kN tm x (mOf d c x), 1⟩ : Problem.AtomData))
    (tail := fun x => (lsN tm x (mOf d c x)).map (fun L => (⟨2, L, 3⟩ : Problem.AtomData))) ha0 has
  have hc := polyTime_crpq_mk (o := fun _ : List Bool => ([] : List ℕ)) (ComputableInPolyTime.const _) hlist
  have hd := ComputableInPolyTime.cons' (tail := fun _ : List Bool => ([] : List Problem.CRPQData)) hc
    (ComputableInPolyTime.const _)
  exact polyTime_ucrpq_mk hd

end Red

end Proof
