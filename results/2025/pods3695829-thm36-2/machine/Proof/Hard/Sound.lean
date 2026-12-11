import Proof.Hard.Inv

/-!
# The hardness reduction: soundness

A non-recursive proof tree of `Q(qc 0)` for `red x` with the prescribed multiplicities of the
facts `Next` and `Last` contains a complete verifying tree of the formula, so the formula is true.
-/

namespace Hard

open Problem Cslib.Logic.PL Cslib.Complexity

variable (x : List (ℕ × ℕ) × CNF ℕ)

/-- The fact `Next` at position `j < 2n`, or `Last` at position `2n`. -/
def NF (j : ℕ) : Fact :=
  if j < 2 * x.1.length then fNx (qc j) (qc (j + 1)) else fLs (qc (2 * x.1.length)) (cc 0)

/-- The number of leaves labeled `NF j`. -/
def cnt (j : ℕ) (T : PTree) : ℕ := T.leaves.count (NF x j)

/-- The number of such leaves in a complete verifying tree below `Q(qc i)`. -/
def bnd (i j : ℕ) : ℕ := if j < i then 0 else 2 ^ ((j + 1) / 2 - i / 2)

theorem bnd_even {i : ℕ} (hi : i % 2 = 0) (j : ℕ) :
    bnd i j = (if j = i then 1 else 0) + bnd (i + 1) j := by
  unfold bnd
  obtain ⟨a, rfl⟩ : ∃ a, i = 2 * a := ⟨i / 2, by omega⟩
  by_cases h1 : j < 2 * a
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
  · by_cases h2 : j = 2 * a
    · subst h2; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      rw [show (2 * a + 1) / 2 - 2 * a / 2 = 0 by omega]; rfl
    · rw [if_neg h1, if_neg h2, if_neg (by omega)]
      rw [show (2 * a + 1) / 2 = 2 * a / 2 by omega]; simp

theorem bnd_odd {i : ℕ} (hi : i % 2 = 1) (j : ℕ) :
    bnd i j = 2 * ((if j = i then 1 else 0) + bnd (i + 1) j) := by
  unfold bnd
  obtain ⟨a, rfl⟩ : ∃ a, i = 2 * a + 1 := ⟨i / 2, by omega⟩
  by_cases h1 : j < 2 * a + 1
  · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]
  · by_cases h2 : j = 2 * a + 1
    · subst h2; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      rw [show (2 * a + 1 + 1) / 2 - (2 * a + 1) / 2 = 1 by omega]; rfl
    · rw [if_neg h1, if_neg h2, if_neg (by omega)]
      rw [show (j + 1) / 2 - (2 * a + 1) / 2 = ((j + 1) / 2 - (2 * a + 1 + 1) / 2) + 1 by omega,
        pow_succ]
      ring

theorem bnd_zero_lt {i j : ℕ} (h : j < i) : bnd i j = 0 := by simp [bnd, h]

/-! ### Counting leaves -/

theorem cnt_one (j : ℕ) (a : Fact) (T1 : PTree) : cnt x j (.node a [T1]) = cnt x j T1 := by
  simp [cnt, PTree.leaves_cons, PTree.leavesList]

theorem cnt_two (j : ℕ) (a : Fact) (T1 T2 : PTree) :
    cnt x j (.node a [T1, T2]) = cnt x j T1 + cnt x j T2 := by
  simp [cnt, PTree.leaves_cons, PTree.leavesList, List.count_append]

theorem cnt_three (j : ℕ) (a : Fact) (T1 T2 T3 : PTree) :
    cnt x j (.node a [T1, T2, T3]) = cnt x j T1 + cnt x j T2 + cnt x j T3 := by
  simp [cnt, PTree.leaves_cons, PTree.leavesList, List.count_append]; ring

theorem cnt_leaf_other (j : ℕ) {a : Fact} (h5 : a.pred ≠ 5) (h6 : a.pred ≠ 6) :
    cnt x j (.node a []) = 0 := by
  simp only [cnt, PTree.leaves_nil, List.count_singleton', beq_iff_eq]
  unfold NF
  split_ifs with h h' h' <;> (try subst h') <;> simp_all [fNx, fLs]

theorem cnt_leaf_next (j k : ℕ) (hk : k < 2 * x.1.length) (hj : j ≤ 2 * x.1.length) :
    cnt x j (.node (fNx (qc k) (qc (k + 1))) []) = if j = k then 1 else 0 := by
  simp only [cnt, PTree.leaves_nil, List.count_singleton', beq_iff_eq]
  unfold NF
  split_ifs with h1 h2 h2 <;> simp_all [fNx, fLs, qc_inj]

theorem cnt_leaf_last (j : ℕ) (hj : j ≤ 2 * x.1.length) :
    cnt x j (.node (fLs (qc (2 * x.1.length)) (cc 0)) []) =
      if j = 2 * x.1.length then 1 else 0 := by
  simp only [cnt, PTree.leaves_nil, List.count_singleton', beq_iff_eq]
  unfold NF
  split_ifs with h1 h2 h2 <;> simp_all [fNx, fLs] <;> omega

/-! ### Probes -/

/-- A probe `A(c, b)` below the whole quantifier chain and the start of the check chain is derived
from a `Lit` fact: it has no `Next` or `Last` leaf. -/
theorem probe_sound {T : PTree} {P : List Fact} (hT : Valid x T) {c b : ℕ}
    (hl : T.label = fA c b) (hav : Avoid P T) (hQ : ∀ j ≤ 2 * x.1.length, fQ (qc j) ∈ P)
    (hK : fK (cc 0) 0 ∈ P) (j : ℕ) : cnt x j T = 0 := by
  obtain ⟨a, cs⟩ := T
  simp only [PTree.label_node] at hl
  subst hl
  obtain ⟨hc, g, h⟩ := invA x hT
  rcases h with ⟨-, hcs⟩ | ⟨-, hcs⟩ | ⟨-, hcs⟩
  · obtain ⟨T1, T2, rfl, h1, h2⟩ := map_label_two hcs
    obtain ⟨-, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
    obtain ⟨k, hk, -, h0, -, -⟩ := decNx x hD
    exfalso
    apply (hav.child (c := T2) (by simp)).label_notMem
    rw [h2, h0]
    exact List.mem_cons_of_mem _ (hQ (k + 1) (by omega))
  · obtain ⟨T1, T2, rfl, h1, h2⟩ := map_label_two hcs
    obtain ⟨-, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
    obtain ⟨-, h4, h1', -⟩ := decLs x hD
    exfalso
    apply (hav.child (c := T2) (by simp)).label_notMem
    rw [h2, h4, h1']
    exact List.mem_cons_of_mem _ hK
  · obtain ⟨T1, rfl, h1⟩ := map_label_one hcs
    obtain ⟨rfl, -⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
    rw [cnt_one, cnt_leaf_other] <;> simp

theorem drop_of_getElem? {α : Type} {L : List α} {t : ℕ} {a : α} (h : L[t]? = some a) :
    L.drop t = a :: L.drop (t + 1) := by
  have ht : t < L.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons ht]
  congr
  rw [List.getElem?_eq_getElem ht] at h
  exact Option.some.inj h

theorem lt_of_getElem? {α : Type} {L : List α} {t : ℕ} {a : α} (h : L[t]? = some a) :
    t < L.length := by
  by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h

theorem bitc_eq_zero {b : Bool} (h : bitc b = 0) : b = false := by cases b <;> simp_all [bitc]
theorem bitc_eq_one {b : Bool} (h : bitc b = 1) : b = true := by cases b <;> simp_all [bitc]

/-- The literal of a probe that succeeds: if `A(qc k, bitc c)` is not on the path while
`A(qc k, bitc (α k))` is, then `α k = !c`. -/
theorem probe_val {P : List Fact} {k : ℕ} {α : ℕ → Bool} {c : Bool}
    (hin : fA (qc k) (bitc (α k)) ∈ P) (hout : fA (qc k) (bitc c) ∉ P) : α k = !c := by
  cases hα : α k <;> cases c <;> simp_all

/-! ### The check chain -/

theorem chain_sound (α : ℕ → Bool) : ∀ (d t : ℕ), (items x.2).length - t = d →
    ∀ (f : Bool) (T : PTree) (P : List Fact), Valid x T → T.label = fK (cc t) (bitc f) →
    Avoid P T → (∀ j ≤ 2 * x.1.length, fQ (qc j) ∈ P) → fK (cc 0) 0 ∈ T.label :: P →
    (∀ k < 2 * x.1.length, fA (qc k) (bitc (α k)) ∈ P) →
    (∀ j, cnt x j T = 0) ∧ chainSem x α ((items x.2).drop t) f := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro t hd f T P hT hl hav hQ hK hA
  obtain ⟨a, cs⟩ := T
  simp only [PTree.label_node] at hl
  subst hl
  obtain ⟨hc, g, h⟩ := invK x hT
  have hqs : (qs x.1).length = 2 * x.1.length := QBF.length_roundVars _
  have hQ' : ∀ j ≤ 2 * x.1.length, fQ (qc j) ∈ fK (cc t) (bitc f) :: P :=
    fun j hj => List.mem_cons_of_mem _ (hQ j hj)
  have hK' : fK (cc 0) 0 ∈ fK (cc t) (bitc f) :: P := hK
  have hA' : ∀ k < 2 * x.1.length, fA (qc k) (bitc (α k)) ∈ fK (cc t) (bitc f) :: P :=
    fun k hk => List.mem_cons_of_mem _ (hA k hk)
  rcases h with ⟨hf, hcs⟩ | ⟨hf, hcs⟩ | ⟨hf, hcs⟩ | ⟨hf, hcs⟩ | ⟨hf, hcs⟩ | ⟨hf, hcs⟩
  all_goals first
    | (obtain ⟨T1, T2, T3, rfl, h1, h2, h3⟩ := map_label_three hcs
       obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
       obtain ⟨t', l, k, ht', hk, e1, e2, e3, e4, e5, e6, e7⟩ := decLt x hD
       rw [cc_inj] at e1
       subst e1
       have hklt : k < 2 * x.1.length := hqs ▸ lastIdx_lt hk
       have htlt := lt_of_getElem? ht'
       have hp := (hav.child (c := T2) (by simp)).label_notMem
       have hcnt2 : ∀ j, cnt x j T2 = 0 := probe_sound x (hc T2 (by simp)) (by rw [h2]; rfl)
         (hav.child (by simp)) hQ' hK'
       have hlv : litVal x α l = some (α k == l.2) := by simp [litVal, hk]
       rw [drop_of_getElem? ht']
       simp only [chainSem]
       first
         | (obtain ⟨ih1, ih2⟩ := ih ((items x.2).length - (t + 1)) (by omega) (t + 1) rfl true T3
              (fK (cc t) (bitc f) :: P) (hc T3 (by simp)) (by rw [h3, e3, e7]; rfl)
              (hav.child (by simp)) hQ' (List.mem_cons_of_mem _ hK') hA'
            refine ⟨fun j => ?_, ?_⟩
            · rw [cnt_three, cnt_leaf_other x j (by simp) (by simp), hcnt2, ih1]
            · first
                | (rw [h2, e2, e4] at hp
                   have hv := probe_val (hA' k hklt) hp
                   refine ⟨true, by rw [hlv, hv]; cases l.2 <;> rfl, ?_⟩
                   simpa using ih2)
                | (rw [h2, e2, e5] at hp
                   have hv := probe_val (hA' k hklt) hp
                   have hf' : f = true := bitc_eq_one (hf.trans e7)
                   subst hf'
                   refine ⟨false, by rw [hlv, hv]; cases l.2 <;> rfl, ?_⟩
                   simpa using ih2))
         | (obtain ⟨ih1, ih2⟩ := ih ((items x.2).length - (t + 1)) (by omega) (t + 1) rfl false T3
              (fK (cc t) (bitc f) :: P) (hc T3 (by simp)) (by rw [h3, e3, e6]; rfl)
              (hav.child (by simp)) hQ' (List.mem_cons_of_mem _ hK') hA'
            refine ⟨fun j => ?_, ?_⟩
            · rw [cnt_three, cnt_leaf_other x j (by simp) (by simp), hcnt2, ih1]
            · rw [h2, e2, e5] at hp
              have hv := probe_val (hA' k hklt) hp
              have hf' : f = false := bitc_eq_zero (hf.trans e6)
              subst hf'
              refine ⟨false, by rw [hlv, hv]; cases l.2 <;> rfl, ?_⟩
              simpa using ih2))
    | (obtain ⟨T1, T2, rfl, h1, h2⟩ := map_label_two hcs
       obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
       obtain ⟨t', ht', e1, e2, e3, e4⟩ := decEn x hD
       rw [cc_inj] at e1
       subst e1
       have htlt := lt_of_getElem? ht'
       obtain ⟨ih1, ih2⟩ := ih ((items x.2).length - (t + 1)) (by omega) (t + 1) rfl false T2
         (fK (cc t) (bitc f) :: P) (hc T2 (by simp)) (by rw [h2, e2, e3]; rfl)
         (hav.child (by simp)) hQ' (List.mem_cons_of_mem _ hK') hA'
       have hf' : f = true := bitc_eq_one (hf.trans e4)
       subst hf'
       refine ⟨fun j => ?_, ?_⟩
       · rw [cnt_two, cnt_leaf_other x j (by simp) (by simp), ih1]
       · rw [drop_of_getElem? ht']
         exact ⟨rfl, ih2⟩)
    | (obtain ⟨T1, rfl, h1⟩ := map_label_one hcs
       obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
       obtain ⟨e1, e2, -⟩ := decFn x hD
       rw [cc_inj] at e1
       subst e1
       have hf' : f = false := bitc_eq_zero (hf.trans e2)
       subst hf'
       refine ⟨fun j => ?_, ?_⟩
       · rw [cnt_one, cnt_leaf_other x j (by simp) (by simp)]
       · simp [chainSem])

/-! ### The quantifier game -/

/-- The semantics expected after choosing the value of position `i`. -/
def Cont : ℕ → ℕ → (ℕ → Bool) → Prop
  | 0, _, α => chainSem x α (items x.2) false
  | d + 1, i, α => sv x d (i + 1) α

theorem sv_zero (i : ℕ) (α : ℕ → Bool) :
    sv x 0 i α ↔ ∃ b, Cont x 0 i (Function.update α i b) := Iff.rfl

theorem sv_succ (d i : ℕ) (α : ℕ → Bool) :
    sv x (d + 1) i α ↔ if i % 2 = 0 then ∃ b, Cont x (d + 1) i (Function.update α i b)
      else ∀ b, Cont x (d + 1) i (Function.update α i b) := Iff.rfl

/-- Soundness below `Q(qc i)`, with `d` positions before the dummy position. -/
def GameStmt (d i : ℕ) : Prop :=
  ∀ (α : ℕ → Bool) (T : PTree) (P : List Fact), Valid x T → T.label = fQ (qc i) → Avoid P T →
    (∀ j < i, fQ (qc j) ∈ P) → (∀ k < i, fA (qc k) (bitc (α k)) ∈ P) →
    (∀ j ≤ 2 * x.1.length, cnt x j T ≤ bnd i j) ∧
    ((∀ j ≤ 2 * x.1.length, i ≤ j → cnt x j T = bnd i j) → sv x d i α)

theorem anode_sound {i d : ℕ} (hid : i + d = 2 * x.1.length)
    (ih : ∀ d', d = d' + 1 → GameStmt x d' (i + 1))
    (b : Bool) (α : ℕ → Bool) (T : PTree) (P : List Fact) (hT : Valid x T)
    (hl : T.label = fA (qc i) (bitc b)) (hav : Avoid P T) (hQ : ∀ j ≤ i, fQ (qc j) ∈ P)
    (hA : ∀ k < i, fA (qc k) (bitc (α k)) ∈ P) :
    (∀ j ≤ 2 * x.1.length, cnt x j T ≤ (if j = i then 1 else 0) + bnd (i + 1) j) ∧
    ((∀ j ≤ 2 * x.1.length, i ≤ j → cnt x j T = (if j = i then 1 else 0) + bnd (i + 1) j) →
      Cont x d i (Function.update α i b)) := by
  obtain ⟨a, cs⟩ := T
  simp only [PTree.label_node] at hl
  subst hl
  obtain ⟨hc, g, h⟩ := invA x hT
  have hQ' : ∀ j < i + 1, fQ (qc j) ∈ fA (qc i) (bitc b) :: P :=
    fun j hj => List.mem_cons_of_mem _ (hQ j (by omega))
  have hA' : ∀ k < i + 1, fA (qc k) (bitc (Function.update α i b k)) ∈ fA (qc i) (bitc b) :: P := by
    intro k hk
    by_cases hki : k = i
    · subst hki; simp
    · rw [Function.update_of_ne hki]; exact List.mem_cons_of_mem _ (hA k (by omega))
  rcases h with ⟨-, hcs⟩ | ⟨-, hcs⟩ | ⟨-, hcs⟩
  · obtain ⟨T1, T2, rfl, h1, h2⟩ := map_label_two hcs
    obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
    obtain ⟨k, hk, e0, e1, e2, e3⟩ := decNx x hD
    rw [qc_inj] at e0
    subst e0
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hl1 : (⟨5, [qc i, g 0, g 1, g 2]⟩ : Fact) = fNx (qc i) (qc (i + 1)) := by
      simp [fNx, e1, e2, e3]
    obtain ⟨ih1, ih2⟩ := ih d' rfl (Function.update α i b) T2 (fA (qc i) (bitc b) :: P)
      (hc T2 (by simp)) (by rw [h2, e1]; rfl) (hav.child (by simp)) hQ' hA'
    have hcnt : ∀ j ≤ 2 * x.1.length, cnt x j (.node (fA (qc i) (bitc b))
        [.node ⟨5, [qc i, g 0, g 1, g 2]⟩ [], T2]) = (if j = i then 1 else 0) + cnt x j T2 := by
      intro j hj; rw [cnt_two, hl1, cnt_leaf_next x j i hk hj]
    refine ⟨fun j hj => ?_, fun heq => ?_⟩
    · rw [hcnt j hj]; have := ih1 j hj; omega
    · apply ih2
      intro j hj hkj
      have := heq j hj (by omega)
      rw [hcnt j hj] at this
      rw [if_neg (by omega)] at this
      omega
  · obtain ⟨T1, T2, rfl, h1, h2⟩ := map_label_two hcs
    obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
    obtain ⟨e0, e4, e1, e2⟩ := decLs x hD
    rw [qc_inj] at e0
    subst e0
    obtain rfl : d = 0 := by omega
    have hl1 : (⟨6, [qc (2 * x.1.length), g 4, g 1, g 2]⟩ : Fact) =
        fLs (qc (2 * x.1.length)) (cc 0) := by
      simp [fLs, e4, e1, e2]
    have hch := chain_sound x (Function.update α (2 * x.1.length) b) _ 0 rfl false T2
      (fA (qc (2 * x.1.length)) (bitc b) :: P) (hc T2 (by simp)) (by rw [h2, e4, e1]; rfl)
      (hav.child (by simp)) (fun j hj => hQ' j (by omega)) (by rw [h2, e4, e1]; simp [fK])
      (fun k hk => hA' k (by omega))
    obtain ⟨hch1, hch2⟩ := hch
    have hcnt : ∀ j ≤ 2 * x.1.length, cnt x j (.node (fA (qc (2 * x.1.length)) (bitc b))
        [.node ⟨6, [qc (2 * x.1.length), g 4, g 1, g 2]⟩ [], T2]) =
          (if j = 2 * x.1.length then 1 else 0) := by
      intro j hj; rw [cnt_two, hl1, cnt_leaf_last x j hj, hch1, Nat.add_zero]
    refine ⟨fun j hj => ?_, fun _ => ?_⟩
    · rw [hcnt j hj, bnd_zero_lt (by omega)]; simp
    · simpa [Cont] using hch2
  · obtain ⟨T1, rfl, h1⟩ := map_label_one hcs
    obtain ⟨rfl, -⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
    have hcnt : ∀ j, cnt x j (.node (fA (qc i) (bitc b))
        [.node ⟨7, [g 4, qc i, g 5, g 6, g 7, g 1, g 2]⟩ []]) = 0 := by
      intro j; rw [cnt_one, cnt_leaf_other x j (by simp) (by simp)]
    refine ⟨fun j hj => by rw [hcnt j]; omega, fun heq => ?_⟩
    have := heq i (by omega) le_rfl
    rw [hcnt i, if_pos rfl] at this
    omega

theorem q_ex_case {i d : ℕ} (hid : i + d = 2 * x.1.length)
    (ihA : ∀ d', d = d' + 1 → GameStmt x d' (i + 1)) (hi : i % 2 = 0) (b : Bool)
    (α : ℕ → Bool) (T1 Ta : PTree) (P : List Fact) (hTa : Valid x Ta)
    (hl : Ta.label = fA (qc i) (bitc b)) (hav : Avoid (fQ (qc i) :: P) Ta)
    (hQ' : ∀ j ≤ i, fQ (qc j) ∈ fQ (qc i) :: P) (hA' : ∀ k < i, fA (qc k) (bitc (α k)) ∈ fQ (qc i) :: P)
    (hT1 : ∀ j, cnt x j T1 = 0) :
    (∀ j ≤ 2 * x.1.length, cnt x j (.node (fQ (qc i)) [T1, Ta]) ≤ bnd i j) ∧
    ((∀ j ≤ 2 * x.1.length, i ≤ j → cnt x j (.node (fQ (qc i)) [T1, Ta]) = bnd i j) →
      Cont x d i (Function.update α i b)) := by
  obtain ⟨an1, an2⟩ := anode_sound x hid ihA b α Ta (fQ (qc i) :: P) hTa hl hav hQ' hA'
  refine ⟨fun j hj => ?_, fun heq => an2 fun j hj hij => ?_⟩
  · rw [cnt_two, hT1, bnd_even hi]
    simpa using an1 j hj
  · have := heq j hj hij
    rw [cnt_two, hT1, bnd_even hi] at this
    simpa using this

theorem q_un_case {i d : ℕ} (hid : i + d = 2 * x.1.length)
    (ihA : ∀ d', d = d' + 1 → GameStmt x d' (i + 1)) (hi : i % 2 = 1)
    (α : ℕ → Bool) (T1 Ta Tb : PTree) (P : List Fact) (hTa : Valid x Ta) (hTb : Valid x Tb)
    (hla : Ta.label = fA (qc i) (bitc false)) (hlb : Tb.label = fA (qc i) (bitc true))
    (hava : Avoid (fQ (qc i) :: P) Ta) (havb : Avoid (fQ (qc i) :: P) Tb)
    (hQ' : ∀ j ≤ i, fQ (qc j) ∈ fQ (qc i) :: P) (hA' : ∀ k < i, fA (qc k) (bitc (α k)) ∈ fQ (qc i) :: P)
    (hT1 : ∀ j, cnt x j T1 = 0) :
    (∀ j ≤ 2 * x.1.length, cnt x j (.node (fQ (qc i)) [T1, Ta, Tb]) ≤ bnd i j) ∧
    ((∀ j ≤ 2 * x.1.length, i ≤ j → cnt x j (.node (fQ (qc i)) [T1, Ta, Tb]) = bnd i j) →
      ∀ b, Cont x d i (Function.update α i b)) := by
  obtain ⟨a1, a2⟩ := anode_sound x hid ihA false α Ta (fQ (qc i) :: P) hTa hla hava hQ' hA'
  obtain ⟨b1, b2⟩ := anode_sound x hid ihA true α Tb (fQ (qc i) :: P) hTb hlb havb hQ' hA'
  refine ⟨fun j hj => ?_, fun heq => ?_⟩
  · rw [cnt_three, hT1, bnd_odd hi]
    have := a1 j hj; have := b1 j hj; omega
  · intro b
    have key : ∀ j ≤ 2 * x.1.length, i ≤ j →
        cnt x j Ta = (if j = i then 1 else 0) + bnd (i + 1) j ∧
        cnt x j Tb = (if j = i then 1 else 0) + bnd (i + 1) j := by
      intro j hj hij
      have h0 := heq j hj hij
      rw [cnt_three, hT1, bnd_odd hi] at h0
      have := a1 j hj; have := b1 j hj
      omega
    cases b
    · exact a2 fun j hj hij => (key j hj hij).1
    · exact b2 fun j hj hij => (key j hj hij).2

theorem game_step (d : ℕ)
    (ihA0 : ∀ i, i + d = 2 * x.1.length → ∀ d', d = d' + 1 → GameStmt x d' (i + 1)) :
    ∀ i, i + d = 2 * x.1.length → GameStmt x d i := by
    intro i hid α T P hT hl hav hQ hA
    obtain ⟨a, cs⟩ := T
    simp only [PTree.label_node] at hl
    subst hl
    obtain ⟨hc, g, h⟩ := invQ x hT
    have hQ' : ∀ j ≤ i, fQ (qc j) ∈ fQ (qc i) :: P := by
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · exact List.mem_cons_of_mem _ (hQ j (by omega))
    have hA' : ∀ k < i, fA (qc k) (bitc (α k)) ∈ fQ (qc i) :: P :=
      fun k hk => List.mem_cons_of_mem _ (hA k hk)
    have ihA := ihA0 i hid
    rcases h with hcs | hcs | hcs
    · obtain ⟨T1, Ta, rfl, h1, h2⟩ := map_label_two hcs
      obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
      obtain ⟨k, hk, hk2, e0, e1, e2⟩ := decEx x hD
      rw [qc_inj] at e0
      subst e0
      obtain ⟨q1, q2⟩ := q_ex_case x hid ihA hk2 false α (.node ⟨3, [qc i, g 1, g 2]⟩ []) Ta P (hc Ta (by simp))
        (by rw [h2, e1]; rfl) (hav.child (by simp)) hQ' hA'
        (fun j => cnt_leaf_other x j (by simp) (by simp))
      refine ⟨q1, fun heq => ?_⟩
      cases d with
      | zero => exact (sv_zero x _ α).2 ⟨false, q2 heq⟩
      | succ d => rw [sv_succ, if_pos hk2]; exact ⟨false, q2 heq⟩
    · obtain ⟨T1, Ta, rfl, h1, h2⟩ := map_label_two hcs
      obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
      obtain ⟨k, hk, hk2, e0, e1, e2⟩ := decEx x hD
      rw [qc_inj] at e0
      subst e0
      obtain ⟨q1, q2⟩ := q_ex_case x hid ihA hk2 true α (.node ⟨3, [qc i, g 1, g 2]⟩ []) Ta P (hc Ta (by simp))
        (by rw [h2, e2]; rfl) (hav.child (by simp)) hQ' hA'
        (fun j => cnt_leaf_other x j (by simp) (by simp))
      refine ⟨q1, fun heq => ?_⟩
      cases d with
      | zero => exact (sv_zero x _ α).2 ⟨true, q2 heq⟩
      | succ d => rw [sv_succ, if_pos hk2]; exact ⟨true, q2 heq⟩
    · obtain ⟨T1, Ta, Tb, rfl, h1, h2, h3⟩ := map_label_three hcs
      obtain ⟨rfl, hD⟩ := leaf_eq x (hc T1 (by simp)) h1 (by simp)
      obtain ⟨k, hk, hk2, e0, e1, e2⟩ := decUn x hD
      rw [qc_inj] at e0
      subst e0
      cases d with
      | zero => omega
      | succ d =>
        obtain ⟨q1, q2⟩ := q_un_case x hid ihA hk2 α (.node ⟨4, [qc i, g 1, g 2]⟩ []) Ta Tb P (hc Ta (by simp))
          (hc Tb (by simp)) (by rw [h2, e1]; rfl) (by rw [h3, e2]; rfl) (hav.child (by simp))
          (hav.child (by simp)) hQ' hA' (fun j => cnt_leaf_other x j (by simp) (by simp))
        refine ⟨q1, fun heq => ?_⟩
        rw [sv_succ, if_neg (by omega)]
        exact q2 heq

theorem game_sound : ∀ d i, i + d = 2 * x.1.length → GameStmt x d i := by
  intro d
  induction d with
  | zero => exact game_step x 0 fun _ _ d' h => absurd h (by omega)
  | succ d ih =>
    exact game_step x (d + 1) fun i hid d' h => by
      obtain rfl : d = d' := by omega
      exact ih (i + 1) (by omega)

/-- **Soundness of the reduction.** -/
theorem sound (h : IsYes query (red x)) : x ∈ TQBFCNF := by
  obtain ⟨-, T, hT, hl, hnr, hbag⟩ := h
  have hcount : ∀ j ≤ 2 * x.1.length, 0 ≤ j → cnt x j T = bnd 0 j := by
    intro j hj _
    apply hbag.2 (NF x j, bnd 0 j)
    simp only [red, List.mem_toFinset]
    unfold NF bnd pairs
    simp only [Nat.not_lt_zero, if_false, Nat.zero_div, Nat.sub_zero]
    split_ifs with hj'
    · simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj', rfl⟩)))
    · obtain rfl : j = 2 * x.1.length := by omega
      simp only [List.mem_append, List.mem_singleton]
      refine Or.inl (Or.inl (Or.inr ?_))
      congr 2
      omega
  have := (game_sound x (2 * x.1.length) 0 (by omega) (fun _ => false) T [] hT hl
    (avoid_nil_iff.2 hnr) (by simp) (by simp)).2 hcount
  exact (mem_TQBFCNF_iff_sv x _).2 this

end Hard
