import Proof.Reg
import DescriptiveComplexity.Problems.SuccinctReach

/-!
# From SUCCINCT-REACH to containment of regular expressions

Witness words are sequences of chunks `s β`, where `s ∈ {10, 11, 12}` is a separator
(source, step, goal block) and `β` a valuation written as `8`/`9` along the list `els` of
all elements. `F` describes the shape `10 β₀ (11 β)* 12 β_G`; `R` the errors (a block
violating a clause of its group, or two consecutive blocks inconsistent on a state
variable). Then `L(F) ⊆ L(R)` iff the instance is a no-instance.
-/

namespace Sem

open Reg FirstOrder Language Structure DescriptiveComplexity

/-! ## Chunks and the alignment lemma -/

theorem align {blocks : List (List ℕ)} (sep : ℕ → Prop)
    (hb : ∀ b ∈ blocks, ∃ s t, b = s :: t ∧ sep s ∧ ∀ x ∈ t, ¬ sep x)
    {p z : List ℕ} {s : ℕ} (hs : sep s) (h : p ++ s :: z = blocks.flatten) :
    ∃ k, s :: z = (blocks.drop k).flatten := by
  induction blocks generalizing p with
  | nil => simp at h
  | cons b bs ih =>
    rw [List.flatten_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hb1, hb2⟩ | ⟨c', hp, hbs⟩
    · -- `b = p ++ a'`, `s :: z = a' ++ bs.flatten`
      rcases a' with _ | ⟨a0, a'⟩
      · exact ⟨1, by simpa using hb2⟩
      · obtain ⟨s0, t, rfl, -, ht⟩ := hb b (by simp)
        simp only [List.cons_append, List.cons.injEq] at hb2
        obtain ⟨rfl, -⟩ := hb2
        rcases p with _ | ⟨p0, p⟩
        · exact ⟨0, by simpa using h⟩
        · simp only [List.cons_append, List.cons.injEq] at hb1
          exact absurd hs (ht s (by rw [hb1.2]; simp))
    · obtain ⟨k, hk⟩ := ih (fun b hb' => hb b (by simp [hb'])) hbs.symm
      exact ⟨k + 1, by simpa using hk⟩

section Chunks

variable {A : Type} (els : List A)

/-- The bits of a valuation, as letters `8`/`9`. -/
def vw (β : A → Bool) : List ℕ := els.map (fun p => if β p then 9 else 8)

def chunkW (c : ℕ × (A → Bool)) : List ℕ := c.1 :: vw els c.2

def wordOf (ch : List (ℕ × (A → Bool))) : List ℕ := (ch.map (chunkW els)).flatten

def IsSep (n : ℕ) : Prop := n = 10 ∨ n = 11 ∨ n = 12

theorem vw_length (β : A → Bool) : (vw els β).length = els.length := by simp [vw]

theorem vw_noSep (β : A → Bool) : ∀ x ∈ vw els β, ¬ IsSep x := by
  intro x hx
  simp only [vw, List.mem_map] at hx
  obtain ⟨p, -, rfl⟩ := hx
  unfold IsSep; split <;> omega

theorem blocks_ok (ch : List (ℕ × (A → Bool))) (hch : ∀ c ∈ ch, IsSep c.1) :
    ∀ b ∈ ch.map (chunkW els), ∃ s t, b = s :: t ∧ IsSep s ∧ ∀ x ∈ t, ¬ IsSep x := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  exact ⟨c.1, vw els c.2, rfl, hch c hc, vw_noSep els c.2⟩

theorem infix1 {ch : List (ℕ × (A → Bool))} (hch : ∀ c ∈ ch, IsSep c.1) {s : ℕ} {l : List ℕ}
    (hs : IsSep s) (hl : l.length = els.length) (h : (s :: l) <:+: wordOf els ch) :
    ∃ β, (s, β) ∈ ch ∧ l = vw els β := by
  obtain ⟨p, q, hpq⟩ := h
  have h' : p ++ s :: (l ++ q) = (ch.map (chunkW els)).flatten := by
    rw [show (ch.map (chunkW els)).flatten = wordOf els ch from rfl, ← hpq]; simp
  obtain ⟨k, hk⟩ := align IsSep (blocks_ok els ch hch) hs h'
  rw [← List.map_drop] at hk
  rcases hd : ch.drop k with _ | ⟨c, rest⟩
  · rw [hd] at hk; simp at hk
  · rw [hd] at hk
    simp only [List.map_cons, List.flatten_cons, chunkW, List.cons_append, List.cons.injEq] at hk
    obtain ⟨rfl, hk2⟩ := hk
    have := (List.append_inj hk2 (by rw [hl, vw_length])).1
    refine ⟨c.2, ?_, this⟩
    have : c ∈ ch.drop k := by rw [hd]; simp
    exact List.mem_of_mem_drop this

theorem infix2 {ch : List (ℕ × (A → Bool))} (hch : ∀ c ∈ ch, IsSep c.1) {s s' : ℕ}
    {l l' : List ℕ} (hs : IsSep s) (hs' : IsSep s') (hl : l.length = els.length)
    (hl' : l'.length = els.length) (h : (s :: l ++ s' :: l') <:+: wordOf els ch) :
    ∃ pre post β β', ch = pre ++ (s, β) :: (s', β') :: post ∧ l = vw els β ∧ l' = vw els β' := by
  obtain ⟨p, q, hpq⟩ := h
  have h' : p ++ s :: (l ++ s' :: (l' ++ q)) = (ch.map (chunkW els)).flatten := by
    rw [show (ch.map (chunkW els)).flatten = wordOf els ch from rfl, ← hpq]; simp
  obtain ⟨k, hk⟩ := align IsSep (blocks_ok els ch hch) hs h'
  rw [← List.map_drop] at hk
  rcases hd : ch.drop k with _ | ⟨c, rest⟩
  · rw [hd] at hk; simp at hk
  · rw [hd] at hk
    simp only [List.map_cons, List.flatten_cons, chunkW, List.cons_append, List.cons.injEq] at hk
    obtain ⟨rfl, hk2⟩ := hk
    obtain ⟨e1, e2⟩ := List.append_inj hk2 (by rw [hl, vw_length])
    rcases rest with _ | ⟨c', rest'⟩
    · simp at e2
    · simp only [List.map_cons, List.flatten_cons, chunkW, List.cons_append,
        List.cons.injEq] at e2
      obtain ⟨rfl, e3⟩ := e2
      have e4 := (List.append_inj e3 (by rw [hl', vw_length])).1
      refine ⟨ch.take k, rest', c.2, c'.2, ?_, e1, e4⟩
      have := List.take_append_drop k ch
      rw [hd] at this
      simpa using this.symm

theorem infix1_of_mem {ch : List (ℕ × (A → Bool))} {c : ℕ × (A → Bool)} (h : c ∈ ch) :
    (c.1 :: vw els c.2) <:+: wordOf els ch := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
  exact ⟨(pre.map (chunkW els)).flatten, (post.map (chunkW els)).flatten, by simp [wordOf, chunkW]⟩

theorem infix2_of_eq {pre post : List (ℕ × (A → Bool))} {c c' : ℕ × (A → Bool)} :
    (c.1 :: vw els c.2 ++ c'.1 :: vw els c'.2) <:+: wordOf els (pre ++ c :: c' :: post) :=
  ⟨(pre.map (chunkW els)).flatten, (post.map (chunkW els)).flatten, by simp [wordOf, chunkW]⟩

theorem wordOf_letters (ch : List (ℕ × (A → Bool))) (hch : ∀ c ∈ ch, IsSep c.1) :
    ∀ x ∈ wordOf els ch, 8 ≤ x ∧ x ≤ 12 := by
  intro x hx
  simp only [wordOf, List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨c, hc, rfl⟩, hx⟩ := hx
  simp only [chunkW, List.mem_cons] at hx
  rcases hx with rfl | hx
  · rcases hch c hc with h | h | h <;> omega
  · simp only [vw, List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    split <;> omega

/-- Membership in a term `Σ* · s · (items) · rest`. -/
theorem infix_of_sig {w : List ℕ} (hw : ∀ x ∈ w, 8 ≤ x ∧ x ≤ 12) {X : RE} :
    w ∈ (RegularExpression.comp sigStar X).matches' ↔
      ∃ u ∈ X.matches', u <:+ w ∧ True := by
  rw [mem_comp]
  constructor
  · rintro ⟨x, -, y, hy, rfl⟩
    exact ⟨y, hy, List.suffix_append _ _, trivial⟩
  · rintro ⟨u, hu, ⟨p, rfl⟩, -⟩
    exact ⟨p, mem_sigStar.mpr fun x hx => hw x (by simp [hx]), u, hu, rfl⟩

end Chunks

section SR

open Classical

variable {A : Type} [Language.transSys.Structure A] (els : List A)

set_option linter.unusedSectionVars false

def posI (c p : A) : Prop := RelMap tsPosIn ![c, p]
def negI (c p : A) : Prop := RelMap tsNegIn ![c, p]

def grpOf (s : ℕ) : Language.transSys.Relations 1 :=
  if s = 10 then tsSrcCl else if s = 11 then tsStepCl else tsTgtCl

noncomputable def clA (c p : A) : ℕ := if negI c p then 9 else 8
noncomputable def clB (c p : A) : ℕ := if posI c p then 8 else 9
noncomputable def qA (b : Bool) (z p : A) : ℕ := if p = z ∧ b = true then 9 else 8
noncomputable def qB (b : Bool) (z p : A) : ℕ := if p = z ∧ b = false then 8 else 9

def regF : RE := .comp (item 10 10) (pfold .comp els (fun _ => item 8 9)
  (.comp (.star (.comp (item 11 11) (pfold .comp els (fun _ => item 8 9) .epsilon)))
    (.comp (item 12 12) (pfold .comp els (fun _ => item 8 9) .epsilon))))

noncomputable def term1 (s : ℕ) (c : A) : RE :=
  .comp sigStar (.comp (item s s) (pfold .comp els (fun p => item (clA c p) (clB c p)) sigStar))

def nopn (c : A) : Prop := ¬ ∃ x, posI c x ∧ negI c x

noncomputable def K1 (s : ℕ) : RE :=
  pfold .plus (els.filter (fun c => decide (RelMap (grpOf s) ![c] ∧ nopn c))) (term1 els s) .zero

def cond2 (s : ℕ) (x z : A) : Prop := (s = 10 ∧ z = x) ∨ (s = 11 ∧ RelMap tsNext ![x, z])

noncomputable def term2 (s : ℕ) (b : Bool) (x z : A) : RE :=
  .comp sigStar (.comp (item s s) (pfold .comp els (fun p => item (qA b z p) (qB b z p))
    (.comp (item 11 12) (pfold .comp els (fun p => item (qA (!b) x p) (qB (!b) x p)) sigStar))))

noncomputable def K2 (s : ℕ) (b : Bool) : RE :=
  pfold .plus (els.filter (fun x => decide (RelMap tsStateVar ![x])))
    (fun x => pfold .plus (els.filter (fun z => decide (cond2 s x z))) (term2 els s b x) .zero) .zero

noncomputable def regR : RE :=
  .plus (K1 els 10) (.plus (K1 els 11) (.plus (K1 els 12) (.plus (K2 els 10 false)
    (.plus (K2 els 10 true) (.plus (K2 els 11 false) (K2 els 11 true))))))

/-! ### Shapes of words -/

def fCh (β0 : A → Bool) (βs : List (A → Bool)) (βG : A → Bool) : List (ℕ × (A → Bool)) :=
  (10, β0) :: (βs.map (fun β => ((11 : ℕ), β)) ++ [(12, βG)])

theorem fCh_sep (β0 : A → Bool) (βs : List (A → Bool)) (βG : A → Bool) :
    ∀ c ∈ fCh β0 βs βG, IsSep c.1 := by
  intro c hc
  simp only [fCh, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with rfl | ⟨β, -, rfl⟩ | rfl | h <;> simp_all [IsSep]

theorem forall2_bits (hnd : els.Nodup) {l : List ℕ} :
    List.Forall₂ (fun _ c => c = 8 ∨ c = 9) els l ↔ ∃ β : A → Bool, l = vw els β := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨fun _ => false, rfl⟩
    | @cons p c ps l' hc _ ih =>
      obtain ⟨β', rfl⟩ := ih (List.nodup_cons.mp hnd).2
      refine ⟨fun x => if x = p then decide (c = 9) else β' x, ?_⟩
      simp only [vw, List.map_cons, ite_true, List.cons.injEq]
      refine ⟨by rcases hc with rfl | rfl <;> simp, List.map_congr_left fun x hx => ?_⟩
      have : x ≠ p := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hx)
      simp [this]
  · rintro ⟨β, rfl⟩
    simp only [vw, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun p _ => by split <;> simp

theorem mem_bits (hnd : els.Nodup) {last : RE} {u : List ℕ} :
    u ∈ (pfold .comp els (fun _ => item 8 9) last).matches' ↔
      ∃ β : A → Bool, ∃ u' ∈ last.matches', u = vw els β ++ u' := by
  rw [mem_pfold_items (a := fun _ => 8) (b := fun _ => 9)]
  constructor
  · rintro ⟨l, hl, u', hu', rfl⟩
    obtain ⟨β, rfl⟩ := (forall2_bits els hnd).mp hl
    exact ⟨β, u', hu', rfl⟩
  · rintro ⟨β, u', hu', rfl⟩
    exact ⟨_, (forall2_bits els hnd).mpr ⟨β, rfl⟩, u', hu', rfl⟩

theorem wordOf_fCh (β0 : A → Bool) (βs : List (A → Bool)) (βG : A → Bool) :
    wordOf els (fCh β0 βs βG) =
      10 :: vw els β0 ++ ((βs.map (fun β => 11 :: vw els β)).flatten ++ 12 :: vw els βG) := by
  simp [wordOf, fCh, chunkW, Function.comp_def]

theorem mem_regF (hnd : els.Nodup) {w : List ℕ} :
    w ∈ (regF els).matches' ↔ ∃ β0 βs βG, w = wordOf els (fCh β0 βs βG) := by
  simp only [regF, mem_comp, mem_item, or_self, mem_bits els hnd, mem_eps, mem_star]
  constructor
  · rintro ⟨_, rfl, _, ⟨β0, _, ⟨y, ⟨S, rfl, hS⟩, _, ⟨_, rfl, _, ⟨βG, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have : ∃ βs : List (A → Bool), S = βs.map (fun β => 11 :: vw els β) := by
      induction S with
      | nil => exact ⟨[], rfl⟩
      | cons y S ih =>
        obtain ⟨_, rfl, _, ⟨β, _, rfl, rfl⟩, rfl⟩ := hS y (by simp)
        obtain ⟨βs, rfl⟩ := ih (fun y hy => hS y (by simp [hy]))
        exact ⟨β :: βs, by simp⟩
    obtain ⟨βs, rfl⟩ := this
    exact ⟨β0, βs, βG, by rw [wordOf_fCh]; simp⟩
  · rintro ⟨β0, βs, βG, rfl⟩
    rw [wordOf_fCh]
    refine ⟨[10], rfl, _, ⟨β0, _, ⟨_, ⟨βs.map (fun β => 11 :: vw els β), rfl, ?_⟩, _,
      ⟨[12], rfl, vw els βG, ⟨βG, [], rfl, (List.append_nil _).symm⟩, rfl⟩, rfl⟩, rfl⟩, by simp⟩
    intro y hy
    obtain ⟨β, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨[11], rfl, vw els β, ⟨β, [], rfl, (List.append_nil _).symm⟩, rfl⟩

/-! ### Errors -/

def Viol (β : A → Bool) (c : A) : Prop :=
  ∀ p, (posI c p → β p = false) ∧ (negI c p → β p = true)

def Bad1 (ch : List (ℕ × (A → Bool))) : Prop :=
  ∃ s β, (s, β) ∈ ch ∧ ∃ c, RelMap (grpOf s) ![c] ∧ Viol β c

def Bad2 (ch : List (ℕ × (A → Bool))) : Prop :=
  ∃ pre post s β s' β', ch = pre ++ (s, β) :: (s', β') :: post ∧ (s' = 11 ∨ s' = 12) ∧
    ∃ x z, RelMap tsStateVar ![x] ∧ cond2 s x z ∧ β z ≠ β' x

theorem viol_nopn {β : A → Bool} {c : A} (h : Viol β c) : nopn c := by
  rintro ⟨x, hp, hn⟩
  have h1 := (h x).1 hp
  have h2 := (h x).2 hn
  rw [h1] at h2; cases h2

theorem pattern_cl (hall : ∀ a, a ∈ els) {c : A} (hc : nopn c) (β : A → Bool) :
    List.Forall₂ (fun p l => l = clA c p ∨ l = clB c p) els (vw els β) ↔ Viol β c := by
  simp only [vw, List.forall₂_map_right_iff, List.forall₂_same]
  constructor
  · intro h p
    have := h p (hall p)
    simp only [clA, clB] at this
    constructor
    · intro hp
      have hn : ¬ negI c p := fun hn => hc ⟨p, hp, hn⟩
      simp only [hp, hn, ite_true, ite_false, or_self] at this
      revert this; cases β p <;> simp
    · intro hn
      have hp : ¬ posI c p := fun hp => hc ⟨p, hp, hn⟩
      simp only [hp, hn, ite_true, ite_false, or_self] at this
      revert this; cases β p <;> simp
  · intro h p _
    obtain ⟨h1, h2⟩ := h p
    simp only [clA, clB]
    by_cases hp : posI c p <;> by_cases hn : negI c p
    · exact absurd ⟨p, hp, hn⟩ hc
    · simp [hp, hn, h1 hp]
    · simp [hp, hn, h2 hn]
    · simp only [hp, hn, ite_false]; cases β p <;> simp

theorem pattern_q (b : Bool) (z : A) (hz : z ∈ els) (β : A → Bool) :
    List.Forall₂ (fun p l => l = qA b z p ∨ l = qB b z p) els (vw els β) ↔ β z = b := by
  simp only [vw, List.forall₂_map_right_iff, List.forall₂_same]
  constructor
  · intro h
    have := h z hz
    simp only [qA, qB, true_and] at this
    revert this; cases b <;> cases β z <;> simp
  · intro h p _
    simp only [qA, qB]
    by_cases hp : p = z
    · subst hp; rw [h]; cases b <;> simp
    · simp only [hp, false_and, ite_false]; cases β p <;> simp

/-- Membership in a term with one block. -/
theorem mem_term1 {w : List ℕ} (hw : ∀ x ∈ w, 8 ≤ x ∧ x ≤ 12) (s : ℕ) (c : A) :
    w ∈ (term1 els s c).matches' ↔
      ∃ l, List.Forall₂ (fun p l => l = clA c p ∨ l = clB c p) els l ∧ (s :: l) <:+: w := by
  rw [term1, infix_of_sig hw]
  simp only [mem_comp, mem_item, or_self, mem_pfold_items, and_true]
  constructor
  · rintro ⟨_, ⟨_, rfl, _, ⟨l, hl, v, -, rfl⟩, rfl⟩, ⟨P, hP⟩⟩
    exact ⟨l, hl, P, v, by rw [← hP]; simp⟩
  · rintro ⟨l, hl, P, Q, hPQ⟩
    refine ⟨s :: l ++ Q, ⟨[s], rfl, l ++ Q, ⟨l, hl, Q, ?_, rfl⟩, rfl⟩, ⟨P, by rw [← hPQ]; simp⟩⟩
    exact mem_sigStar.mpr fun x hx => hw x (by rw [← hPQ]; simp [hx])

theorem mem_term2 {w : List ℕ} (hw : ∀ x ∈ w, 8 ≤ x ∧ x ≤ 12) (s : ℕ) (b : Bool) (x z : A) :
    w ∈ (term2 els s b x z).matches' ↔
      ∃ l t l', List.Forall₂ (fun p l => l = qA b z p ∨ l = qB b z p) els l ∧
        (t = 11 ∨ t = 12) ∧
        List.Forall₂ (fun p l => l = qA (!b) x p ∨ l = qB (!b) x p) els l' ∧
        (s :: l ++ t :: l') <:+: w := by
  rw [term2, infix_of_sig hw]
  simp only [mem_comp, mem_item, or_self, mem_pfold_items, and_true]
  constructor
  · rintro ⟨_, ⟨_, rfl, _, ⟨l, hl, _, ⟨_, ht, _, ⟨l', hl', v, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ⟨P, hP⟩⟩
    rcases ht with rfl | rfl
    · exact ⟨l, 11, l', hl, Or.inl rfl, hl', P, v, by rw [← hP]; simp⟩
    · exact ⟨l, 12, l', hl, Or.inr rfl, hl', P, v, by rw [← hP]; simp⟩
  · rintro ⟨l, t, l', hl, ht, hl', P, Q, hPQ⟩
    refine ⟨s :: l ++ t :: l' ++ Q, ⟨[s], rfl, l ++ t :: l' ++ Q,
      ⟨l, hl, t :: l' ++ Q, ⟨[t], by rcases ht with rfl | rfl <;> simp, l' ++ Q, ⟨l', hl', Q, ?_, rfl⟩, rfl⟩, by simp⟩, rfl⟩,
      ⟨P, by rw [← hPQ]; simp⟩⟩
    exact mem_sigStar.mpr fun x hx => hw x (by rw [← hPQ]; simp [hx])

theorem mem_K1 (hall : ∀ a, a ∈ els) {ch : List (ℕ × (A → Bool))} (hch : ∀ c ∈ ch, IsSep c.1)
    {s : ℕ} (hs : IsSep s) :
    wordOf els ch ∈ (K1 els s).matches' ↔
      ∃ β, (s, β) ∈ ch ∧ ∃ c, RelMap (grpOf s) ![c] ∧ Viol β c := by
  rw [K1, mem_pfold_plus_zero]
  simp only [List.mem_filter, decide_eq_true_eq, mem_term1 els (wordOf_letters els ch hch)]
  constructor
  · rintro ⟨c, ⟨-, hg, hnp⟩, l, hl, hinf⟩
    obtain ⟨β, hβ, rfl⟩ := infix1 els hch hs (by rw [← hl.length_eq]) hinf
    exact ⟨β, hβ, c, hg, (pattern_cl els hall hnp β).mp hl⟩
  · rintro ⟨β, hβ, c, hg, hv⟩
    exact ⟨c, ⟨hall c, hg, viol_nopn hv⟩, vw els β, (pattern_cl els hall (viol_nopn hv) β).mpr hv,
      infix1_of_mem els hβ⟩

theorem mem_K2 (hall : ∀ a, a ∈ els) {ch : List (ℕ × (A → Bool))} (hch : ∀ c ∈ ch, IsSep c.1)
    {s : ℕ} (hs : IsSep s) (b : Bool) :
    wordOf els ch ∈ (K2 els s b).matches' ↔
      ∃ pre post β s' β', ch = pre ++ (s, β) :: (s', β') :: post ∧ (s' = 11 ∨ s' = 12) ∧
        ∃ x z, RelMap tsStateVar ![x] ∧ cond2 s x z ∧ β z = b ∧ β' x = !b := by
  rw [K2, mem_pfold_plus_zero]
  simp only [List.mem_filter, decide_eq_true_eq, mem_pfold_plus_zero,
    mem_term2 els (wordOf_letters els ch hch)]
  constructor
  · rintro ⟨x, ⟨-, hx⟩, z, ⟨-, hz⟩, l, t, l', hl, ht, hl', hinf⟩
    have hts : IsSep t := by rcases ht with rfl | rfl <;> simp [IsSep]
    obtain ⟨pre, post, β, β', rfl, rfl, rfl⟩ :=
      infix2 els hch hs hts (by rw [← hl.length_eq]) (by rw [← hl'.length_eq]) hinf
    exact ⟨pre, post, β, t, β', rfl, ht, x, z, hx, hz, (pattern_q els b z (hall z) β).mp hl,
      (pattern_q els (!b) x (hall x) β').mp hl'⟩
  · rintro ⟨pre, post, β, s', β', rfl, ht, x, z, hx, hz, hb, hb'⟩
    exact ⟨x, ⟨hall x, hx⟩, z, ⟨hall z, hz⟩, vw els β, s', vw els β',
      (pattern_q els b z (hall z) β).mpr hb, ht, (pattern_q els (!b) x (hall x) β').mpr hb',
      infix2_of_eq els (c := (s, β)) (c' := (s', β'))⟩

theorem mem_regR (hall : ∀ a, a ∈ els) {ch : List (ℕ × (A → Bool))}
    (hch : ∀ c ∈ ch, IsSep c.1) :
    wordOf els ch ∈ (regR els).matches' ↔ Bad1 ch ∨ Bad2 ch := by
  have s10 : IsSep 10 := Or.inl rfl
  have s11 : IsSep 11 := Or.inr (Or.inl rfl)
  have s12 : IsSep 12 := Or.inr (Or.inr rfl)
  simp only [regR, mem_plus, mem_K1 els hall hch s10, mem_K1 els hall hch s11,
    mem_K1 els hall hch s12, mem_K2 els hall hch s10, mem_K2 els hall hch s11]
  constructor
  · rintro (⟨β, h1, h2⟩ | ⟨β, h1, h2⟩ | ⟨β, h1, h2⟩ | ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hb, hb'⟩ |
      ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hb, hb'⟩ | ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hb, hb'⟩ |
      ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hb, hb'⟩)
    · exact Or.inl ⟨10, β, h1, h2⟩
    · exact Or.inl ⟨11, β, h1, h2⟩
    · exact Or.inl ⟨12, β, h1, h2⟩
    all_goals exact Or.inr ⟨pre, post, _, β, s', β', h1, h2, x, z, hx, hz, by rw [hb, hb']; simp⟩
  · rintro (⟨s, β, h1, h2⟩ | ⟨pre, post, s, β, s', β', h1, h2, x, z, hx, hz, hne⟩)
    · have : IsSep s := hch _ h1
      rcases this with rfl | rfl | rfl
      · exact Or.inl ⟨β, h1, h2⟩
      · exact Or.inr (Or.inl ⟨β, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨β, h1, h2⟩))
    · have hs : s = 10 ∨ s = 11 := by rcases hz with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have key : ∀ b : Bool, β z = b → β' x = !b := by
        intro b hb; subst hb; revert hne; cases β z <;> cases β' x <;> simp
      rcases hs with rfl | rfl
      · cases hbz : β z
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hbz, key _ hbz⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hbz, key _ hbz⟩))))
      · cases hbz : β z
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hbz, key _ hbz⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pre, post, β, s', β', h1, h2, x, z, hx, hz, hbz, key _ hbz⟩)))))

end SR

end Sem
