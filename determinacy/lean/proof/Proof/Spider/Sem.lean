import Proof.Spider.Basic

/-!
# Semantics of the spider queries

`SpAt` says that some elements of a structure form a (possibly lame) real spider; the bodies of
the queries of `inst s R` are satisfied exactly by such elements.
-/

namespace Spider

open CQ3 ColoredStructure

theorem cL_lt {s i : ℕ} (h : i < s) : cL i < (sig s).numConsts := by simp [cL, sig]; omega
theorem cU_lt {s i : ℕ} (h : i < s) : cU i < (sig s).numConsts := by simp [cU, sig]; omega

variable {s : ℕ} (D : ColoredStructure (sig s))

/-- Values of the variables of one copy of a spider. -/
structure Vals (α : Type) where
  z : α
  t : α
  a : α
  kl : ℕ → α
  ku : ℕ → α

/-- Elements forming a real spider of colour `col` (head `z`, tail `t`, antenna `a`, knees `kl`,
`ku`) whose lower (upper) calf `i` has colour `cl i` (`cu i`), or is absent if `none`. -/
def SpAt (col : Color) (v : Vals D.Dom) (cl cu : ℕ → Option Color) : Prop :=
  [v.z, v.t, v.a] ∈ D.interp col rH ∧ ∀ i (hi : i < s),
    [v.z, v.kl i] ∈ D.interp col (rTL i) ∧ [v.z, v.ku i] ∈ D.interp col (rTU i) ∧
    (∀ c, cl i = some c → [v.kl i, D.const ⟨cL i, cL_lt hi⟩] ∈ D.interp c (rCL i)) ∧
    (∀ c, cu i = some c → [v.ku i, D.const ⟨cU i, cU_lt hi⟩] ∈ D.interp c (rCU i))

/-- Calf colours of a copy of a spider query of colour `col`. -/
def qcl (col : Color) (o : Option ℕ) (i : ℕ) : Option Color := if o = some i then none else some col

/-- Satisfaction of an atom. -/
def AtomSat (h : ℕ → Option D.Dom) (col : Color) (at' : Atom) : Prop :=
  ∃ t : List D.Dom, at'.args.mapM (D.evalTerm h) = some t ∧ t ∈ D.interp col at'.rel

theorem mapM_two {α : Type} (f : Term → Option α) (p q : Term) (t : List α) :
    [p, q].mapM f = some t ↔ ∃ a b, f p = some a ∧ f q = some b ∧ t = [a, b] := by
  simp only [List.mapM_cons, List.mapM_nil, bind_pure_comp]
  cases hp : f p <;> cases hq : f q <;> simp [eq_comm]

theorem mapM_three {α : Type} (f : Term → Option α) (p q r : Term) (t : List α) :
    [p, q, r].mapM f = some t ↔
      ∃ a b c, f p = some a ∧ f q = some b ∧ f r = some c ∧ t = [a, b, c] := by
  simp only [List.mapM_cons, List.mapM_nil, bind_pure_comp]
  cases hp : f p <;> cases hq : f q <;> cases hr : f r <;> simp [eq_comm]

@[simp] theorem evalTerm_var (h : ℕ → Option D.Dom) (x : ℕ) : D.evalTerm h (.var x) = h x := rfl

theorem evalTerm_cL (h : ℕ → Option D.Dom) {i : ℕ} (hi : i < s) :
    D.evalTerm h (.const (cL i)) = some (D.const ⟨cL i, cL_lt hi⟩) := by
  simp [evalTerm, cL_lt hi]

theorem evalTerm_cU (h : ℕ → Option D.Dom) {i : ℕ} (hi : i < s) :
    D.evalTerm h (.const (cU i)) = some (D.const ⟨cU i, cU_lt hi⟩) := by
  simp [evalTerm, cU_lt hi]

theorem atomSat_two (h : ℕ → Option D.Dom) (col : Color) (r x y : ℕ) :
    AtomSat D h col ⟨r, [.var x, .var y]⟩ ↔
      ∃ a b, h x = some a ∧ h y = some b ∧ [a, b] ∈ D.interp col r := by
  simp only [AtomSat, mapM_two, evalTerm_var]
  constructor
  · rintro ⟨t, ⟨a, b, ha, hb, rfl⟩, ht⟩; exact ⟨a, b, ha, hb, ht⟩
  · rintro ⟨a, b, ha, hb, ht⟩; exact ⟨_, ⟨a, b, ha, hb, rfl⟩, ht⟩

theorem atomSat_cL (h : ℕ → Option D.Dom) (col : Color) (r x : ℕ) {i : ℕ} (hi : i < s) :
    AtomSat D h col ⟨r, [.var x, .const (cL i)]⟩ ↔
      ∃ a, h x = some a ∧ [a, D.const ⟨cL i, cL_lt hi⟩] ∈ D.interp col r := by
  simp only [AtomSat, mapM_two, evalTerm_var, evalTerm_cL D h hi]
  constructor
  · rintro ⟨t, ⟨a, b, ha, hb, rfl⟩, ht⟩; cases hb; exact ⟨a, ha, ht⟩
  · rintro ⟨a, ha, ht⟩; exact ⟨_, ⟨a, _, ha, rfl, rfl⟩, ht⟩

theorem atomSat_cU (h : ℕ → Option D.Dom) (col : Color) (r x : ℕ) {i : ℕ} (hi : i < s) :
    AtomSat D h col ⟨r, [.var x, .const (cU i)]⟩ ↔
      ∃ a, h x = some a ∧ [a, D.const ⟨cU i, cU_lt hi⟩] ∈ D.interp col r := by
  simp only [AtomSat, mapM_two, evalTerm_var, evalTerm_cU D h hi]
  constructor
  · rintro ⟨t, ⟨a, b, ha, hb, rfl⟩, ht⟩; cases hb; exact ⟨a, ha, ht⟩
  · rintro ⟨a, ha, ht⟩; exact ⟨_, ⟨a, _, ha, rfl, rfl⟩, ht⟩

theorem atomSat_three (h : ℕ → Option D.Dom) (col : Color) (r x y z : ℕ) :
    AtomSat D h col ⟨r, [.var x, .var y, .var z]⟩ ↔
      ∃ a b c, h x = some a ∧ h y = some b ∧ h z = some c ∧ [a, b, c] ∈ D.interp col r := by
  simp only [AtomSat, mapM_three, evalTerm_var]
  constructor
  · rintro ⟨t, ⟨a, b, c, ha, hb, hc, rfl⟩, ht⟩; exact ⟨a, b, c, ha, hb, hc, ht⟩
  · rintro ⟨a, b, c, ha, hb, hc, ht⟩; exact ⟨_, ⟨a, b, c, ha, hb, hc, rfl⟩, ht⟩

/-- Values of a copy read off an assignment (default `d`). -/
def readVals (h : ℕ → Option D.Dom) (nm : Names) (d : D.Dom) : Vals D.Dom :=
  ⟨(h nm.head).getD d, (h nm.tail).getD d, (h nm.ant).getD d, fun i => (h (nm.kl i)).getD d,
    fun i => (h (nm.ku i)).getD d⟩

/-- The assignment agrees with the values on the names of a copy. -/
def Agree (h : ℕ → Option D.Dom) (nm : Names) (v : Vals D.Dom) : Prop :=
  h nm.head = some v.z ∧ h nm.tail = some v.t ∧ h nm.ant = some v.a ∧
    ∀ i < s, h (nm.kl i) = some (v.kl i) ∧ h (nm.ku i) = some (v.ku i)

theorem body_iff (h : ℕ → Option D.Dom) (nm : Names) (oU oL : Option ℕ) (col : Color) :
    (∀ at' ∈ spBody s nm oU oL, AtomSat D h col at') ↔
      ∃ v : Vals D.Dom, Agree D h nm v ∧ SpAt D col v (qcl col oL) (qcl col oU) := by
  constructor
  · intro hb
    have hH := hb _ (List.mem_cons_self ..)
    rw [atomSat_three] at hH
    obtain ⟨z, t, a, hz, ht, ha, hzta⟩ := hH
    have hleg : ∀ i < s, ∀ at' ∈ legAtoms nm oU oL i, AtomSat D h col at' := by
      intro i hi at' hat
      exact hb at' (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, hat⟩))
    have hk : ∀ i < s, ∃ k k', h (nm.kl i) = some k ∧ h (nm.ku i) = some k' := by
      intro i hi
      have h1 := hleg i hi ⟨rTL i, [.var nm.head, .var (nm.kl i)]⟩ (by simp [legAtoms])
      have h2 := hleg i hi ⟨rTU i, [.var nm.head, .var (nm.ku i)]⟩ (by simp [legAtoms])
      rw [atomSat_two] at h1 h2
      obtain ⟨-, k, -, hk, -⟩ := h1
      obtain ⟨-, k', -, hk', -⟩ := h2
      exact ⟨k, k', hk, hk'⟩
    refine ⟨readVals D h nm z, ⟨by simp [readVals, hz], by simp [readVals, ht, hz],
      by simp [readVals, ha, hz], fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩⟩
    · obtain ⟨k, k', hk, hk'⟩ := hk i hi
      simp [readVals, hk, hk']
    · simpa [readVals, hz, ht, ha] using hzta
    · obtain ⟨k, k', hk, hk'⟩ := hk i hi
      have h1 := hleg i hi ⟨rTL i, [.var nm.head, .var (nm.kl i)]⟩ (by simp [legAtoms])
      have h2 := hleg i hi ⟨rTU i, [.var nm.head, .var (nm.ku i)]⟩ (by simp [legAtoms])
      rw [atomSat_two] at h1 h2
      obtain ⟨z1, k1, hz1, hk1, h1⟩ := h1
      obtain ⟨z2, k2, hz2, hk2, h2⟩ := h2
      rw [hz] at hz1 hz2; cases hz1; cases hz2
      rw [hk] at hk1; rw [hk'] at hk2; cases hk1; cases hk2
      refine ⟨by simpa [readVals, hz, hk] using h1, by simpa [readVals, hz, hk'] using h2, ?_, ?_⟩
      · intro c hc
        unfold qcl at hc
        split_ifs at hc with hO
        cases hc
        have h3 := hleg i hi ⟨rCL i, [.var (nm.kl i), .const (cL i)]⟩ (by simp [legAtoms, hO])
        rw [atomSat_cL D h _ _ _ hi] at h3
        obtain ⟨k3, hk3, h3⟩ := h3
        rw [hk] at hk3; cases hk3
        simpa [readVals, hk] using h3
      · intro c hc
        unfold qcl at hc
        split_ifs at hc with hO
        cases hc
        have h3 := hleg i hi ⟨rCU i, [.var (nm.ku i), .const (cU i)]⟩ (by simp [legAtoms, hO])
        rw [atomSat_cU D h _ _ _ hi] at h3
        obtain ⟨k3, hk3, h3⟩ := h3
        rw [hk'] at hk3; cases hk3
        simpa [readVals, hk'] using h3
  · rintro ⟨v, ⟨hz, ht, ha, hk⟩, hH, hL⟩ at' hat
    simp only [spBody, List.mem_cons, List.mem_flatMap, List.mem_range] at hat
    rcases hat with rfl | ⟨i, hi, hat⟩
    · rw [atomSat_three]; exact ⟨_, _, _, hz, ht, ha, hH⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hL i hi
      obtain ⟨hkl, hku⟩ := hk i hi
      simp only [legAtoms, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hat
      rcases hat with (rfl | rfl) | hat1 | hat2
      · rw [atomSat_two]; exact ⟨_, _, hz, hkl, h1⟩
      · rw [atomSat_two]; exact ⟨_, _, hz, hku, h2⟩
      · split_ifs at hat1 with hO
        · simp at hat1
        · simp only [List.mem_singleton] at hat1; subst hat1
          rw [atomSat_cL D h _ _ _ hi]; exact ⟨_, hkl, h3 col (by simp [qcl, hO])⟩
      · split_ifs at hat2 with hO
        · simp at hat2
        · simp only [List.mem_singleton] at hat2; subst hat2
          rw [atomSat_cU D h _ _ _ hi]; exact ⟨_, hku, h4 col (by simp [qcl, hO])⟩

variable {α : Type}

/-- Values of the free knee variables of a copy. -/
def kneeVals (v : Vals α) (f : Q1) : List α :=
  (match f.J with | none => [] | some j => [v.kl j]) ++
    (match f.I with | none => [] | some i => [v.ku i])

/-- Values of the free tails (`&`) or antennas (`/`). -/
def endsV (amp : Bool) (v0 v1 : Vals α) : List α :=
  match amp with
  | true => [v0.t, v1.t]
  | false => [v0.a, v1.a]

/-- Values of the free variables of a binary query. -/
def freeVals (amp : Bool) (f1 f2 : Q1) (v0 v1 : Vals α) : List α :=
  endsV amp v0 v1 ++ kneeVals v0 f1 ++ kneeVals v1 f2

/-- The vertex shared by the two copies. -/
def Shared (amp : Bool) (v0 v1 : Vals α) : Prop :=
  match amp with
  | true => v1.a = v0.a
  | false => v1.t = v0.t

theorem kneeFree_map (h : ℕ → Option D.Dom) (nm : Names) (v : Vals D.Dom) (hA : Agree D h nm v)
    (f : Q1) (hf : f.Bnd s) : (kneeFree nm f).map h = (kneeVals v f).map some := by
  obtain ⟨hI, hJ⟩ := hf
  unfold kneeFree kneeVals
  rcases hJ' : f.J with _ | j <;> rcases hI' : f.I with _ | i <;>
    simp only [hJ', hI', obnd] at hI hJ
  · simp
  · simp [(hA.2.2.2 _ hI).2]
  · simp [(hA.2.2.2 _ hJ).1]
  · simp [(hA.2.2.2 _ hJ).1, (hA.2.2.2 _ hI).2]

/-- Value of a role of a copy (`role = n / 2` for the name `n`). -/
def roleVal (v : Vals α) (r : ℕ) : α :=
  if r = 0 then v.z else if r = 1 then v.t else if r = 2 then v.a else
    if r % 2 = 1 then v.kl ((r - 3) / 2) else v.ku ((r - 4) / 2)

/-- The canonical assignment of two copies. -/
def pickV (v0 v1 : Vals α) (n : ℕ) : α :=
  if n % 2 = 0 then roleVal v0 (n / 2) else roleVal v1 (n / 2)

theorem agree0 (v0 v1 : Vals D.Dom) : Agree D (fun n => some (pickV v0 v1 n)) (nmC 0) v0 := by
  refine ⟨by simp [pickV, roleVal, nmC], by simp [pickV, roleVal, nmC],
    by simp [pickV, roleVal, nmC], fun i _ => ⟨?_, ?_⟩⟩
  · have h1 : (6 + 4 * i + 0) % 2 = 0 := by omega
    have h2 : (6 + 4 * i + 0) / 2 = 3 + 2 * i := by omega
    have h3 : (3 + 2 * i - 3) / 2 = i := by omega
    simp only [pickV, nmC, h1, h2, roleVal, if_true]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), h3]
  · have h1 : (8 + 4 * i + 0) % 2 = 0 := by omega
    have h2 : (8 + 4 * i + 0) / 2 = 4 + 2 * i := by omega
    have h3 : (4 + 2 * i - 4) / 2 = i := by omega
    simp only [pickV, nmC, h1, h2, roleVal, if_true]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), h3]

theorem agree1 (amp : Bool) (v0 v1 : Vals D.Dom) (hs : Shared amp v0 v1) :
    Agree D (fun n => some (pickV v0 v1 n)) (nm1 amp) v1 := by
  have hk : ∀ i < s, some (pickV v0 v1 (6 + 4 * i + 1)) = some (v1.kl i) ∧
      some (pickV v0 v1 (8 + 4 * i + 1)) = some (v1.ku i) := by
    intro i _
    constructor
    · have h1 : (6 + 4 * i + 1) % 2 = 1 := by omega
      have h2 : (6 + 4 * i + 1) / 2 = 3 + 2 * i := by omega
      have h3 : (3 + 2 * i - 3) / 2 = i := by omega
      simp only [pickV, h1, h2, roleVal]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), h3]
    · have h1 : (8 + 4 * i + 1) % 2 = 1 := by omega
      have h2 : (8 + 4 * i + 1) / 2 = 4 + 2 * i := by omega
      have h3 : (4 + 2 * i - 4) / 2 = i := by omega
      simp only [pickV, h1, h2, roleVal]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), h3]
  cases amp with
  | true =>
    refine ⟨by simp [pickV, roleVal, nm1, nmC], by simp [pickV, roleVal, nm1, nmC], ?_, hk⟩
    simp only [Shared] at hs
    simp [pickV, roleVal, nm1, nmC, hs]
  | false =>
    refine ⟨by simp [pickV, roleVal, nm1, nmC], ?_, by simp [pickV, roleVal, nm1, nmC], hk⟩
    simp only [Shared] at hs
    simp [pickV, roleVal, nm1, nmC, hs]

theorem query_iff (ρ : Rule) (hρ : ρ.Bnd s) (col : Color) (b : List D.Dom) :
    D.SatCQ col (query s ρ) b ↔ ∃ v0 v1 : Vals D.Dom, Shared ρ.amp v0 v1 ∧
      SpAt D col v0 (qcl col ρ.f1.J) (qcl col ρ.f1.I) ∧
      SpAt D col v1 (qcl col ρ.f2.J) (qcl col ρ.f2.I) ∧
      b = freeVals ρ.amp ρ.f1 ρ.f2 v0 v1 := by
  constructor
  · rintro ⟨h, hfree, hbody⟩
    have hb0 : ∀ at' ∈ spBody s (nmC 0) ρ.f1.I ρ.f1.J, AtomSat D h col at' :=
      fun at' hat => hbody at' (List.mem_append_left _ hat)
    have hb1 : ∀ at' ∈ spBody s (nm1 ρ.amp) ρ.f2.I ρ.f2.J, AtomSat D h col at' :=
      fun at' hat => hbody at' (List.mem_append_right _ hat)
    obtain ⟨v0, hA0, hS0⟩ := (body_iff D h _ _ _ col).1 hb0
    obtain ⟨v1, hA1, hS1⟩ := (body_iff D h _ _ _ col).1 hb1
    refine ⟨v0, v1, ?_, hS0, hS1, ?_⟩
    · cases hamp : ρ.amp with
      | true =>
        have := hA1.2.2.1
        simp only [hamp, nm1, nmC] at this
        have h4 := hA0.2.2.1
        simp only [nmC] at h4
        simp only [Shared]
        rw [h4] at this; exact (Option.some_injective _ this).symm
      | false =>
        have := hA1.2.1
        simp only [hamp, nm1, nmC] at this
        have h4 := hA0.2.1
        simp only [nmC] at h4
        simp only [Shared]
        rw [h4] at this; exact (Option.some_injective _ this).symm
    · have hm : (query s ρ).free.map h = (freeVals ρ.amp ρ.f1 ρ.f2 v0 v1).map some := by
        simp only [query, freeVals, endsV, List.map_append]
        rw [kneeFree_map D h _ v0 hA0 _ hρ.1, kneeFree_map D h _ v1 hA1 _ hρ.2]
        congr 2
        cases hamp : ρ.amp with
        | true =>
          have e1 := hA0.2.1; have e2 := hA1.2.1
          simp only [nmC, hamp, nm1] at e1 e2
          simp [e1, e2]
        | false =>
          have e1 := hA0.2.2.1; have e2 := hA1.2.2.1
          simp only [nmC, hamp, nm1] at e1 e2
          simp [e1, e2]
      rw [hfree] at hm
      exact List.map_injective_iff.2 (Option.some_injective _) hm
  · rintro ⟨v0, v1, hsh, hS0, hS1, rfl⟩
    refine ⟨fun n => some (pickV v0 v1 n), ?_, ?_⟩
    · simp only [query, freeVals, endsV, List.map_append]
      rw [kneeFree_map D _ _ v0 (agree0 D v0 v1) _ hρ.1,
        kneeFree_map D _ _ v1 (agree1 D ρ.amp v0 v1 hsh) _ hρ.2]
      congr 2
      cases hamp : ρ.amp with
      | true =>
        have e1 := (agree0 D v0 v1).2.1; have e2 := (agree1 D ρ.amp v0 v1 hsh).2.1
        simp only [nmC, hamp, nm1] at e1 e2
        simp [e1, e2]
      | false =>
        have e1 := (agree0 D v0 v1).2.2.1; have e2 := (agree1 D ρ.amp v0 v1 hsh).2.2.1
        simp only [nmC, hamp, nm1] at e1 e2
        simp [e1, e2]
    · intro at' hat
      rcases List.mem_append.1 hat with hat | hat
      · exact (body_iff D _ _ _ _ col).2 ⟨v0, agree0 D v0 v1, hS0⟩ at' hat
      · exact (body_iff D _ _ _ _ col).2 ⟨v1, agree1 D ρ.amp v0 v1 hsh, hS1⟩ at' hat

theorem query0_iff (col : Color) :
    D.SatCQ col (query0 s) [] ↔ ∃ v : Vals D.Dom, SpAt D col v (qcl col none) (qcl col none) := by
  constructor
  · rintro ⟨h, -, hbody⟩
    obtain ⟨v, -, hS⟩ := (body_iff D h _ _ _ col).1 hbody
    exact ⟨v, hS⟩
  · rintro ⟨v, hS⟩
    exact ⟨fun n => some (pickV v v n), rfl, (body_iff D _ _ _ _ col).2 ⟨v, agree0 D v v, hS⟩⟩

end Spider
