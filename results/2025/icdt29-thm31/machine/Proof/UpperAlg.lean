import Proof.Semantics

/-!
# The naive evaluation algorithm (upper bound), and its correctness

One round of the algorithm handles the rule/assignment pair encoded by a counter.
-/

namespace FCProof.Upper

open Problem FCProof

/-- All factors of `w`, with repetitions. -/
def factors (w : Word) : List Word :=
  (List.range (w.length + 1)).flatMap fun i =>
    (List.range (w.length + 1)).map fun l => (w.drop i).take l

/-- A list containing all variables of a rule. -/
def ruleVars (ρ : Rule) : List Var := ρ.headArgs ++ ρ.body.flatMap atomVars

/-- The assignment encoded by `c`: the `i`-th variable gets the `i`-th digit of `c` in base
`|F|`, read as an index in `F`. -/
def asgOf (F : List Word) (c : ℕ) (xs : List Var) : List (Var × Word) :=
  xs.zipIdx.map fun p => (p.1, F.getD (min F.length (c / F.length ^ p.2 % F.length)) [])

/-- The substitution given by an assignment list. -/
def substOf (u : Var) (w : Word) (asg : List (Var × Word)) : Subst := fun x =>
  if x = u then w else ((asg.find? fun p => decide (p.1 = x)).map Prod.snd).getD []

/-- Check an atom against a list of facts. -/
def atomOK (facts : List (RelSym × List Word)) (θ : Subst) : Atom → Bool
  | .eq x α => decide (θ x = applySubst θ α)
  | .rel R args => decide ((R, args.map θ) ∈ facts)

def dfltRule : Rule := ⟨0, [], []⟩

abbrev State := List (RelSym × List Word) × ℕ

/-- The rule index handled at counter `c`. -/
def ruleIdx (P : Program) (c : ℕ) : ℕ := min P.rules.length (c % P.rules.length)

def ruleAt (P : Program) (c : ℕ) : Rule := P.rules.getD (ruleIdx P c) dfltRule

def substAt (P : Program) (w : Word) (c : ℕ) : Subst :=
  substOf P.univ w (asgOf (factors w) (c / P.rules.length) (ruleVars (ruleAt P c)))

def factAt (P : Program) (w : Word) (c : ℕ) : RelSym × List Word :=
  ((ruleAt P c).head, (ruleAt P c).headArgs.map (substAt P w c))

def fires (P : Program) (w : Word) (facts : List (RelSym × List Word)) (c : ℕ) : Bool :=
  decide (ruleIdx P c < P.rules.length) && (ruleAt P c).body.all (atomOK facts (substAt P w c))
    && !decide (factAt P w c ∈ facts)

def stepFn (P : Program) (w : Word) (s : State) : State :=
  if fires P w s.1 s.2 then (s.1 ++ [factAt P w s.2], s.2 + 1) else (s.1, s.2 + 1)

def run (P : Program) (w : Word) (N : ℕ) : State := (stepFn P w)^[N] ([], 0)

/-! ### Factors -/

theorem mem_factors {w v : Word} : v ∈ factors w ↔ v <:+: w := by
  constructor
  · intro h
    simp only [factors, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, -, l, -, rfl⟩ := h
    exact ((List.take_prefix l _).isInfix).trans (List.drop_suffix i w).isInfix
  · rintro ⟨s, t, rfl⟩
    simp only [factors, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨s.length, by simp, v.length, by simp; omega, ?_⟩
    simp

theorem nil_mem_factors (w : Word) : [] ∈ factors w := mem_factors.mpr (List.nil_infix)

theorem self_mem_factors (w : Word) : w ∈ factors w := mem_factors.mpr (List.infix_refl _)

theorem factors_length (w : Word) : (factors w).length = (w.length + 1) ^ 2 := by
  simp [factors, List.length_flatMap, sq]

theorem factors_length_pos (w : Word) : 0 < (factors w).length :=
  List.length_pos_of_mem (nil_mem_factors w)

/-! ### Substitutions -/

theorem getD_mem {F : List Word} (hF : [] ∈ F) (i : ℕ) : F.getD i [] ∈ F := by
  rw [List.getD_eq_getElem?_getD]
  cases h : F[i]? with
  | none => simpa using hF
  | some v => simpa using List.mem_of_getElem? h

theorem substOf_mem {u : Var} {w : Word} {asg : List (Var × Word)}
    (hasg : ∀ p ∈ asg, p.2 ∈ factors w) (x : Var) : substOf u w asg x ∈ factors w := by
  unfold substOf
  split_ifs
  · exact self_mem_factors w
  · cases h : asg.find? (fun p => decide (p.1 = x)) with
    | none => simpa using nil_mem_factors w
    | some p => simpa using hasg p (List.mem_of_find?_eq_some h)

theorem asgOf_mem (w : Word) (c : ℕ) (xs : List Var) :
    ∀ p ∈ asgOf (factors w) c xs, p.2 ∈ factors w := by
  intro p hp
  simp only [asgOf, List.mem_map] at hp
  obtain ⟨q, -, rfl⟩ := hp
  exact getD_mem (nil_mem_factors w) _

theorem isWSubst_substOf {u : Var} {w : Word} {asg : List (Var × Word)}
    (hasg : ∀ p ∈ asg, p.2 ∈ factors w) : IsWSubst u w (substOf u w asg) :=
  ⟨by simp [substOf], fun x => mem_factors.mp (substOf_mem hasg x)⟩

theorem isWSubst_substAt (P : Program) (w : Word) (c : ℕ) :
    IsWSubst P.univ w (substAt P w c) :=
  isWSubst_substOf (asgOf_mem w _ _)

/-! ### Dependence of the semantics on the variables -/

theorem applySubst_congr {θ₁ θ₂ : Subst} :
    ∀ {α : Pattern}, (∀ x ∈ patternVars α, θ₁ x = θ₂ x) → applySubst θ₁ α = applySubst θ₂ α
  | [], _ => rfl
  | s :: α, h => by
    have ih := applySubst_congr (α := α) fun x hx => h x (by
      cases s <;> simp [patternVars] at hx ⊢ <;> simp [hx])
    cases s with
    | term a => simp [applySubst] at ih ⊢; exact ih
    | var y =>
      have hy := h y (by simp [patternVars])
      simp [applySubst] at ih ⊢; rw [hy, ih]

theorem atomHolds_congr {w : Word} {I : Interp} {θ₁ θ₂ : Subst} {φ : Atom}
    (h : ∀ x ∈ atomVars φ, θ₁ x = θ₂ x) : AtomHolds w I θ₁ φ ↔ AtomHolds w I θ₂ φ := by
  cases φ with
  | eq x α =>
    have hx := h x (by simp [atomVars])
    have hα := applySubst_congr (θ₁ := θ₁) (θ₂ := θ₂) (α := α)
      fun y hy => h y (by simp [atomVars, hy])
    simp only [AtomHolds, hx, hα]
  | rel R args =>
    have hmap : args.map θ₁ = args.map θ₂ := List.map_congr_left fun y hy => h y hy
    simp only [AtomHolds, hmap]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun y hy => h y hy ▸ h2 y hy⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun y hy => (h y hy).symm ▸ h2 y hy⟩

/-- The interpretation given by a list of facts. -/
def interp (facts : List (RelSym × List Word)) : Interp := fun R => {t | (R, t) ∈ facts}

theorem atomOK_iff {u : Var} {w : Word} {facts : List (RelSym × List Word)} {θ : Subst}
    (hθ : IsWSubst u w θ) (φ : Atom) : atomOK facts θ φ = true ↔ AtomHolds w (interp facts) θ φ := by
  cases φ with
  | eq x α =>
    simp only [atomOK, decide_eq_true_eq, AtomHolds]
    constructor
    · intro h; exact ⟨h, hθ.2 x, h ▸ hθ.2 x⟩
    · exact fun h => h.1
  | rel R args =>
    simp only [atomOK, decide_eq_true_eq, AtomHolds, interp, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h, fun y _ => hθ.2 y⟩, fun h => h.1⟩

/-! ### Digits -/

theorem digit_ofDigits {b : ℕ} (hb : 0 < b) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < b) → ∀ (Q K i : ℕ), ds.length ≤ K → (hi : i < ds.length) →
      (Q * b ^ K + Nat.ofDigits b ds) / b ^ i % b = ds[i]
  | [], _, _, _, _, _, hi => absurd hi (by simp)
  | d :: ds, hds, Q, K, i, hK, hi => by
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at hK; omega⟩
    have hd : d < b := hds d (by simp)
    have hX : Q * b ^ (K + 1) + Nat.ofDigits b (d :: ds) =
        d + b * (Q * b ^ K + Nat.ofDigits b ds) := by
      rw [Nat.ofDigits_cons, pow_succ]; ring
    rw [hX]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ i =>
      have h1 : (d + b * (Q * b ^ K + Nat.ofDigits b ds)) / b ^ (i + 1) =
          (Q * b ^ K + Nat.ofDigits b ds) / b ^ i := by
        rw [pow_succ, mul_comm (b ^ i) b, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd, zero_add]
      rw [h1]
      simp only [List.getElem_cons_succ]
      exact digit_ofDigits hb ds (fun d hd => hds d (by simp [hd])) Q K i
        (by simp at hK; omega) (by simpa using hi)

theorem ofDigits_lt {b : ℕ} (hb : 0 < b) :
    ∀ (ds : List ℕ), (∀ d ∈ ds, d < b) → Nat.ofDigits b ds < b ^ ds.length
  | [], _ => by simp
  | d :: ds, hds => by
    have hd : d < b := hds d (by simp)
    have ih := ofDigits_lt hb ds fun d hd => hds d (by simp [hd])
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    calc d + b * Nat.ofDigits b ds < b + b * Nat.ofDigits b ds := by omega
      _ = b * (Nat.ofDigits b ds + 1) := by ring
      _ ≤ b * b ^ ds.length := Nat.mul_le_mul_left _ ih
      _ = b ^ ds.length * b := by ring

/-- The substitution decoded from a suitable counter agrees with any given substitution on the
listed variables. -/
theorem substOf_asgOf_eq {u : Var} {w : Word} {θ : Subst} (hθ : IsWSubst u w θ)
    (xs : List Var) (Q K : ℕ) (hK : xs.length ≤ K) :
    let F := factors w
    let code := Nat.ofDigits F.length (xs.map fun x => F.idxOf (θ x))
    ∀ x ∈ xs, substOf u w (asgOf F (Q * F.length ^ K + code) xs) x = θ x := by
  intro F code x hx
  have hFpos : 0 < F.length := factors_length_pos w
  have hmemF : ∀ y, θ y ∈ F := fun y => mem_factors.mpr (hθ.2 y)
  unfold substOf
  split_ifs with hxu
  · rw [hxu, hθ.1]
  · have hfind : ∃ p, (asgOf F (Q * F.length ^ K + code) xs).find?
        (fun p => decide (p.1 = x)) = some p := by
      apply Option.isSome_iff_exists.mp
      rw [List.find?_isSome]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      refine ⟨(xs[i], F.getD (min F.length ((Q * F.length ^ K + code) / F.length ^ i % F.length)) []), ?_, by simp⟩
      simp only [asgOf, List.mem_map]
      exact ⟨(xs[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]), rfl⟩
    obtain ⟨p, hp⟩ := hfind
    have hpmem := List.mem_of_find?_eq_some hp
    have hpx : p.1 = x := by simpa using List.find?_some hp
    simp only [hp, Option.map_some, Option.getD_some]
    simp only [asgOf, List.mem_map] at hpmem
    obtain ⟨⟨y, i⟩, hyi, rfl⟩ := hpmem
    have hyi' := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hyi)
    obtain ⟨hi, hy⟩ := hyi'
    simp only at hpx
    subst hpx
    have hdig := digit_ofDigits hFpos (xs.map fun x => F.idxOf (θ x))
      (by
        intro d hd
        simp only [List.mem_map] at hd
        obtain ⟨z, -, rfl⟩ := hd
        exact List.idxOf_lt_length_of_mem (hmemF z))
      Q K i (by simpa using hK) (by simpa using hi)
    simp only [List.getElem_map] at hdig
    simp only
    simp only at hy
    rw [Nat.min_eq_right (Nat.mod_lt _ hFpos).le, hdig, hy, List.getD_eq_getElem?_getD, List.getElem?_idxOf (hmemF _), Option.getD_some]

end FCProof.Upper
