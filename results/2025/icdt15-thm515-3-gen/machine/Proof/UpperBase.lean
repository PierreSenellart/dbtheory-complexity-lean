import Proof.UpperBounds

/-!
# Base problems: existence of a homomorphism (NP) and being a core (coNP)
-/

set_option linter.unusedSimpArgs false

namespace Upper

open Problem Turing.MultiTapeTM Cslib.Complexity

@[fun_prop] theorem lookupD_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupD p.1 p.2)
    (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  unfold lookupD; polytime

@[fun_prop] theorem lookupD_comp {γ : Type} {encIn : γ ↪ List Bool} {σ : γ → List (ℕ × ℕ)}
    {v : γ → ℕ} (hσ : ComputableInPolyTime σ encIn (encList (encPair encNat encNat)))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => lookupD (σ x) (v x)) encIn encNat :=
  lookupD_pt.comp (hσ.prod hv)

/-- Finite maps. -/
abbrev encMap : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)

def decMap : Decoder encMap := Decoder.list (Decoder.pair Decoder.nat Decoder.nat)

/-- Inputs of the homomorphism problem: `(I, a, J, b)`. -/
abbrev HomIn := List Atom × List ℕ × List Atom × List ℕ

abbrev encHomIn : HomIn ↪ List Bool :=
  encPair (encList Spec.encAtom) (encPair (encList encNat) (encPair (encList Spec.encAtom)
    (encList encNat)))

/-- Check that a finite map is a homomorphism. -/
def homB (σ : List (ℕ × ℕ)) (y : HomIn) : Bool :=
  y.1.all (fun α => y.2.2.1.contains (α.1, α.2.map (lookupD σ))) &&
    decide (y.2.1.map (lookupD σ) = y.2.2.2)

theorem homB_iff (σ : List (ℕ × ℕ)) (y : HomIn) :
    homB σ y = true ↔
      IsHom (lookupD σ) y.1.toFinset y.2.1 y.2.2.1.toFinset y.2.2.2 := by
  simp [homB, IsHom, renameAtom]

@[fun_prop] theorem homB_pt : ComputableInPolyTime (fun p : HomIn × List (ℕ × ℕ) => homB p.2 p.1)
    (encPair encHomIn encMap) encBool := by
  unfold homB; polytime

@[fun_prop] theorem homB_comp {γ : Type} {encIn : γ ↪ List Bool} {σ : γ → List (ℕ × ℕ)}
    {y : γ → HomIn} (hσ : ComputableInPolyTime σ encIn encMap)
    (hy : ComputableInPolyTime y encIn encHomIn) :
    ComputableInPolyTime (fun x => homB (σ x) (y x)) encIn encBool :=
  homB_pt.comp (hy.prod hσ)

def HomSet : Set HomIn := {y | ∃ h, IsHom h y.1.toFinset y.2.1 y.2.2.1.toFinset y.2.2.2}

/-- The restriction of a map to the variables of `I` and `a`, as a finite map. -/
def restrictMap (I : List Atom) (a : List ℕ) (f : ℕ → ℕ) : List (ℕ × ℕ) :=
  (vars I ++ a).map fun w => (w, f w)

theorem lookupD_restrict {I : List Atom} {a : List ℕ} (f : ℕ → ℕ) {w : ℕ}
    (hw : w ∈ vars I ∨ w ∈ a) : lookupD (restrictMap I a f) w = f w :=
  lookupD_map f (List.mem_append.mpr hw)

theorem isHom_restrict {I : List Atom} {a b : List ℕ} {J : Finset Atom} {h : ℕ → ℕ}
    (hh : IsHom h I.toFinset a J b) : IsHom (lookupD (restrictMap I a h)) I.toFinset a J b := by
  refine hh.congr fun v hv => (lookupD_restrict h ?_).symm
  rcases hv with ⟨α, hα, hvα⟩ | hv
  · exact Or.inl (mem_vars.mpr ⟨α, List.mem_toFinset.mp hα, hvα⟩)
  · exact Or.inr hv

theorem encMap_restrict_le {I J : List Atom} {a b : List ℕ} {h : ℕ → ℕ}
    (hh : IsHom h I.toFinset a J.toFinset b) :
    (encMap (restrictMap I a h)).length ≤ 6 * ((encHomIn (I, a, J, b)).length + 1) ^ 2 := by
  set n := (encHomIn (I, a, J, b)).length
  have hn : n = 2 * (encList Spec.encAtom I).length + 1 + (2 * (encList encNat a).length + 1 +
      (2 * (encList Spec.encAtom J).length + 1 + (encList encNat b).length)) := by
    simp [n, length_encPair]
  have hentry : ∀ e ∈ restrictMap I a h, (encPair encNat encNat e).length ≤ 3 * n + 1 := by
    intro e he
    simp only [restrictMap, List.mem_map] at he
    obtain ⟨w, hw, rfl⟩ := he
    simp only [length_encPair, len_encNat]
    rcases List.mem_append.mp hw with hw | hw
    · have h1 := size_var_le hw
      obtain ⟨α, hα, hwα⟩ := mem_vars.mp hw
      obtain ⟨β, hβ, hβw⟩ := hh.mem_adom ⟨α, List.mem_toFinset.mpr hα, hwα⟩
      have h2 := (size_arg_le_encAtom hβw).trans (elem_le_encList _ (List.mem_toFinset.mp hβ))
      omega
    · have h1 := size_le_encListNat hw
      have hb : h w ∈ b := by rw [← hh.2]; exact List.mem_map_of_mem hw
      have h2 := size_le_encListNat hb
      omega
  have hcount : (restrictMap I a h).length ≤ n := by
    simp only [restrictMap, List.length_map, List.length_append]
    have := length_vars_le I
    have := length_le_encList encNat a
    omega
  have := encList_le_of_forall _ _ _ hentry
  calc (encMap (restrictMap I a h)).length ≤ n * (2 * (3 * n + 1) + 1) :=
        this.trans (Nat.mul_le_mul_right _ hcount)
    _ ≤ 6 * (n + 1) ^ 2 := by nlinarith

theorem homSet_mem : HomSet ∈ SigmaP 1 encHomIn := by
  have hC : {p : HomIn × List (ℕ × ℕ) | homB p.2 p.1 = true} ∈ SigmaP 1 (encPair encHomIn encMap) :=
    mem_SigmaP_of_decide 1 _ homB_pt fun _ => Iff.rfl
  have := mem_SigmaP_of_exists_value le_rfl decMap hC (6 * (Polynomial.X + 1) ^ 2) fun y σ hσ => by
    simp only [Set.mem_setOf_eq] at hσ ⊢
    rw [homB_iff] at hσ
    obtain ⟨I, a, J, b⟩ := y
    refine ⟨restrictMap I a (lookupD σ), (homB_iff _ _).mpr (isHom_restrict hσ), ?_⟩
    simpa using encMap_restrict_le hσ
  convert this using 1
  ext y
  simp only [HomSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨restrictMap y.1 y.2.1 h, (homB_iff _ _).mpr (isHom_restrict hh)⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, (homB_iff _ _).mp hσ⟩

/-! ## Cores -/

abbrev CoreIn := List Atom × List ℕ

abbrev encCoreIn : CoreIn ↪ List Bool := encPair (encList Spec.encAtom) (encList encNat)

def notCoreB (σ : List (ℕ × ℕ)) (y : CoreIn) : Bool :=
  homB σ (y.1, y.2, y.1, y.2) &&
    (vars y.1).any (fun v => !((vars y.1).any fun u => lookupD σ u == v))

@[fun_prop] theorem notCoreB_pt :
    ComputableInPolyTime (fun p : CoreIn × List (ℕ × ℕ) => notCoreB p.2 p.1)
      (encPair encCoreIn encMap) encBool := by
  unfold notCoreB vars
  polytime

theorem mem_adom_toFinset {C : List Atom} {v : ℕ} : v ∈ adom C.toFinset ↔ v ∈ vars C := by
  simp [adom, mem_vars]

theorem notCoreB_iff (σ : List (ℕ × ℕ)) (y : CoreIn) :
    notCoreB σ y = true ↔ IsHom (lookupD σ) y.1.toFinset y.2 y.1.toFinset y.2 ∧
      ∃ v ∈ adom y.1.toFinset, ∀ u ∈ adom y.1.toFinset, lookupD σ u ≠ v := by
  simp only [notCoreB, Bool.and_eq_true, homB_iff, List.any_eq_true, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq, mem_adom_toFinset]

def CoreSet : Set CoreIn := {y | IsCoreExample y.1.toFinset y.2}

theorem coreSet_mem : CoreSet ∈ PiP 1 encCoreIn := by
  have hC : {p : CoreIn × List (ℕ × ℕ) | notCoreB p.2 p.1 = true} ∈
      SigmaP 1 (encPair encCoreIn encMap) :=
    mem_SigmaP_of_decide 1 _ notCoreB_pt fun _ => Iff.rfl
  have := mem_SigmaP_of_exists_value le_rfl decMap hC (54 * (Polynomial.X + 1) ^ 2) fun y σ hσ => by
    simp only [Set.mem_setOf_eq] at hσ ⊢
    rw [notCoreB_iff] at hσ
    obtain ⟨C, a⟩ := y
    obtain ⟨hh, v, hv, hnv⟩ := hσ
    have hagree : ∀ u ∈ adom C.toFinset, lookupD (restrictMap C a (lookupD σ)) u = lookupD σ u :=
      fun u hu => lookupD_restrict _ (Or.inl (mem_adom_toFinset.mp hu))
    refine ⟨restrictMap C a (lookupD σ), (notCoreB_iff _ _).mpr
      ⟨isHom_restrict hh, v, hv, fun u hu => by rw [hagree u hu]; exact hnv u hu⟩, ?_⟩
    have := encMap_restrict_le hh
    simp only [encHomIn, length_encPair] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, encCoreIn, length_encPair]
    refine this.trans ?_
    set e := ((encList Spec.encAtom) C).length
    set d := ((encList encNat) a).length
    have h1 : 2 * e + 1 + (2 * d + 1 + (2 * e + 1 + d)) + 1 ≤ 3 * (2 * e + 1 + d + 1) := by omega
    have h2 := Nat.pow_le_pow_left h1 2
    calc _ ≤ 6 * (3 * (2 * e + 1 + d + 1)) ^ 2 := Nat.mul_le_mul_left 6 h2
      _ = 54 * (2 * e + 1 + d + 1) ^ 2 := by ring
  have h2 := compl_mem_PiP_of_mem_SigmaP this
  convert h2 using 1
  ext y
  simp only [CoreSet, Set.mem_setOf_eq, Set.mem_compl_iff, not_exists]
  constructor
  · intro hcore σ hσ
    rw [notCoreB_iff] at hσ
    obtain ⟨hh, v, hv, hnv⟩ := hσ
    obtain ⟨u, hu, he⟩ := hcore _ hh v hv
    exact hnv u hu he
  · intro hno g hg v hv
    by_contra hcon
    push Not at hcon
    apply hno (restrictMap y.1 y.2 g)
    rw [notCoreB_iff]
    have hagree : ∀ u ∈ adom y.1.toFinset, lookupD (restrictMap y.1 y.2 g) u = g u :=
      fun u hu => lookupD_restrict _ (Or.inl (mem_adom_toFinset.mp hu))
    exact ⟨isHom_restrict hg, v, hv, fun u hu => by rw [hagree u hu]; exact hcon u hu⟩

end Upper
