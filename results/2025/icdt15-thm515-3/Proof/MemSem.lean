import Proof.MemPos
import Proof.MemCQ

/-!
# Queries described by positions, and homomorphisms between them

Variables and values are *terms*: pairs of positions. A diagonal term `(p, p)`
names the value of the number closed at `p`; any other pair names a fresh
value, larger than every number of the word.
-/

open Problem

namespace PF

namespace MS

open WPos MP

variable (w : List Spec.Tok)

/-- Terms. -/
abbrev Tm := Pos w × Pos w

/-- A bound on the values of the word. -/
noncomputable def big : ℕ := (Finset.univ.sup (val w)) + 1

theorem val_lt_big (p : Pos w) : val w p < big w :=
  Nat.lt_succ_of_le (Finset.le_sup (f := val w) (Finset.mem_univ p))

/-- The name of a term. -/
noncomputable def name (t : Tm w) : ℕ :=
  if t.1 = t.2 then val w t.1 else big w + (t.1.val * w.length + t.2.val)

theorem name_diag (p : Pos w) : name w (p, p) = val w p := by simp [name]

theorem name_eq_iff (t u : Tm w) : name w t = name w u ↔
    (t.1 = t.2 ∧ u.1 = u.2 ∧ val w t.1 = val w u.1) ∨ (t.1 ≠ t.2 ∧ u.1 ≠ u.2 ∧ t = u) := by
  have hb := val_lt_big w
  unfold name
  by_cases ht : t.1 = t.2 <;> by_cases hu : u.1 = u.2
  · simp [ht, hu]
  · rw [if_pos ht, if_neg hu]
    have := hb t.1; constructor
    · intro h; omega
    · rintro (⟨-, h, -⟩ | ⟨h, -⟩) <;> contradiction
  · rw [if_neg ht, if_pos hu]
    have := hb u.1; constructor
    · intro h; omega
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩) <;> contradiction
  · rw [if_neg ht, if_neg hu]
    simp only [ht, hu, ne_eq, not_false_eq_true, true_and, false_and, false_or]
    constructor
    · intro h
      have h' : t.1.val * w.length + t.2.val = u.1.val * w.length + u.2.val := by omega
      have ht2 := t.2.2
      have hu2 := u.2.2
      have h2 : t.1.val = u.1.val := by
        rcases lt_trichotomy t.1.val u.1.val with hl | hl | hl
        · have : (t.1.val + 1) * w.length ≤ u.1.val * w.length := Nat.mul_le_mul_right _ hl
          nlinarith
        · exact hl
        · have : (u.1.val + 1) * w.length ≤ t.1.val * w.length := Nat.mul_le_mul_right _ hl
          nlinarith
      have h1 : t.2.val = u.2.val := by rw [h2] at h'; omega
      exact Prod.ext (Fin.ext h2) (Fin.ext h1)
    · rintro rfl; rfl

/-! ### Atoms -/

/-- The argument positions of a list. -/
noncomputable def args (d : Pos w) : List (Pos w) := (kids w 1 d).tail

/-- The relation name of a list. -/
noncomputable def relV (d : Pos w) : ℕ := ((kids w 1 d).map (val w)).headD 0

/-- The atom of the list `d`, with the arguments named by `T`. -/
noncomputable def atomT (d : Pos w) (T : Pos w → Tm w) : Atom :=
  ⟨relV w d, (args w d).map fun j => name w (T j)⟩

theorem atomT_diag (d : Pos w) : atomT w d (fun j => (j, j)) = Spec.numsAtom (numsV w d) := by
  simp only [atomT, Spec.numsAtom, numsV, relV, args, name_diag]
  congr 1
  rw [List.map_tail]

theorem args_getElem (d : Pos w) (m : ℕ) (j : Pos w) :
    (args w d)[m]? = some j ↔ j ∈ args w d ∧ numIdx w j = m + 1 := by
  rw [args, List.getElem?_tail, nums_getElem]
  constructor
  · rintro ⟨hj, hk⟩
    refine ⟨?_, hk⟩
    have h := (nums_getElem w d (m + 1) j).mpr ⟨hj, hk⟩
    rw [← List.getElem?_tail] at h
    exact List.mem_of_getElem? h
  · rintro ⟨hj, hk⟩
    exact ⟨List.mem_of_mem_tail hj, hk⟩

theorem numIdx_pos_of_mem_args {d j : Pos w} (h : j ∈ args w d) : 1 ≤ numIdx w j := by
  obtain ⟨m, hm, he⟩ := List.getElem_of_mem h
  have := (args_getElem w d m j).mp (by rw [List.getElem?_eq_getElem hm, he])
  omega

/-! ### Queries described by positions -/

/-- A query (or example) described by positions: atoms indexed by `ι`, each with
the list giving its relation symbol and the terms of its arguments, and a list of
answer terms. -/
structure PQ where
  ι : Type
  [fin : Fintype ι]
  mem : ι → Prop
  src : ι → Pos w
  tm : ι → Pos w → Tm w
  head : List (Tm w)

attribute [instance] PQ.fin

variable {w}

open Classical in
/-- The atoms of a positional query. -/
noncomputable def PQ.atoms (P : PQ w) : Finset Atom :=
  (Finset.univ.filter P.mem).image fun i => atomT w (P.src i) (P.tm i)

/-- The example of a positional query. -/
noncomputable def PQ.ex (P : PQ w) : Ex := (P.atoms, P.head.map (name w))

variable (w)

/-- Equality of relation symbols. -/
def SymEq (a b : Pos w) : Prop := relV w a = relV w b ∧ (args w a).length = (args w b).length

/-- Arguments of the same index. -/
def ArgPair (a j b j' : Pos w) : Prop := j ∈ args w a ∧ j' ∈ args w b ∧ numIdx w j = numIdx w j'

variable {w}

/-- **A homomorphism, by positions.** -/
def HomP (P P' : PQ w) (M : Tm w → Tm w → Prop) : Prop :=
  (∀ t u t' u', M t u → M t' u' → name w t = name w t' → name w u = name w u') ∧
  (∀ i, P.mem i → ∃ i', P'.mem i' ∧ SymEq w (P.src i) (P'.src i') ∧
     ∀ j j', ArgPair w (P.src i) j (P'.src i') j' →
       ∃ u, M (P.tm i j) u ∧ name w u = name w (P'.tm i' j')) ∧
  P.head.length = P'.head.length ∧
  (∀ (k : ℕ) (t t' : Tm w), P.head[k]? = some t → P'.head[k]? = some t' →
    ∃ u, M t u ∧ name w u = name w t')

theorem list_eq_of_getElem {α : Type*} {l l' : List α} (hl : l.length = l'.length)
    (h : ∀ (k : ℕ) (a a' : α), l[k]? = some a → l'[k]? = some a' → a = a') : l = l' := by
  apply List.ext_getElem hl
  intro k h1 h2
  exact h k _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)

theorem hom_of_homP {P P' : PQ w} {M : Tm w → Tm w → Prop} (hM : HomP P P' M) :
    ∃ h : ℕ → ℕ, IsHom P.ex P'.ex h ∧ ∀ t u, M t u → h (name w t) = name w u := by
  classical
  obtain ⟨hfun, hat, hlen, hhd⟩ := hM
  let h : ℕ → ℕ := fun v =>
    if hv : ∃ t u, name w t = v ∧ M t u then name w hv.choose_spec.choose else v
  have hh : ∀ t u, M t u → h (name w t) = name w u := by
    intro t u hM
    have hv : ∃ t' u', name w t' = name w t ∧ M t' u' := ⟨t, u, rfl, hM⟩
    simp only [h, dif_pos hv]
    exact hfun _ _ _ _ hv.choose_spec.choose_spec.2 hM hv.choose_spec.choose_spec.1
  refine ⟨h, ⟨?_, ?_⟩, hh⟩
  · simp only [PQ.ex, List.map_map]
    refine list_eq_of_getElem (by simpa using hlen) fun k a a' ha ha' => ?_
    simp only [List.getElem?_map] at ha ha'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ha'
    obtain ⟨u, hu, hne⟩ := hhd k t t' ht ht'
    simp only [Function.comp]; rw [hh t u hu, hne]
  · intro α hα
    simp only [PQ.ex, PQ.atoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hα
    obtain ⟨i, hi, rfl⟩ := hα
    obtain ⟨i', hi', ⟨hrel, hlen'⟩, harg⟩ := hat i hi
    simp only [PQ.ex, PQ.atoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨i', hi', ?_⟩
    simp only [atomT, Atom.rename, List.map_map]
    congr 1
    · exact hrel.symm
    · refine list_eq_of_getElem (by simpa using hlen'.symm) fun m a a' ha ha' => ?_
      simp only [List.getElem?_map] at ha ha'
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp ha'
      have h1 := (args_getElem w _ m j).mp hj
      have h2 := (args_getElem w _ m j').mp hj'
      obtain ⟨u, hu, hne⟩ := harg j j' ⟨h1.1, h2.1, by rw [h1.2, h2.2]⟩
      simp only [Function.comp]; rw [hh _ u hu, hne]

theorem homP_of_hom {P P' : PQ w} {h : ℕ → ℕ} (hh : IsHom P.ex P'.ex h) :
    HomP P P' (fun t u => name w u = h (name w t)) := by
  classical
  obtain ⟨hhd, hat⟩ := hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t u t' u' h1 h2 h3; rw [h1, h2, h3]
  · intro i hi
    have hmem : atomT w (P.src i) (P.tm i) ∈ P.atoms := by
      simp only [PQ.atoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, rfl⟩
    have := hat _ hmem
    simp only [PQ.ex, PQ.atoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at this
    obtain ⟨i', hi', he⟩ := this
    simp only [atomT, Atom.rename, List.map_map, Atom.mk.injEq] at he
    obtain ⟨hrel, hargs⟩ := he
    refine ⟨i', hi', ⟨hrel.symm, by simpa using congrArg List.length hargs.symm⟩, ?_⟩
    intro j j' ⟨hj, hj', hidx⟩
    refine ⟨P'.tm i' j', ?_, rfl⟩
    obtain ⟨m, hm, hjm⟩ := List.getElem_of_mem hj
    have hm' : (args w (P.src i))[m]? = some j := by rw [List.getElem?_eq_getElem hm, hjm]
    have h1 := ((args_getElem w _ m j).mp hm').2
    have hm'' : (args w (P'.src i'))[m]? = some j' := (args_getElem w _ m j').mpr ⟨hj', by omega⟩
    have := congrArg (fun l => l[m]?) hargs
    simp only [List.getElem?_map, hm', hm'', Option.map_some, Option.some.injEq,
      Function.comp] at this
    exact this
  · simpa [PQ.ex] using congrArg List.length hhd
  · intro k t t' ht ht'
    refine ⟨t', ?_, rfl⟩
    have := congrArg (fun l => l[k]?) hhd
    simp only [PQ.ex, List.map_map, List.getElem?_map, ht, ht', Option.map_some,
      Option.some.injEq, Function.comp] at this
    exact this.symm

/-- **Homomorphisms by positions are homomorphisms.** -/
theorem homP_iff (P P' : PQ w) : (∃ M, HomP P P' M) ↔ HomTo P.ex P'.ex :=
  ⟨fun ⟨_, hM⟩ => let ⟨h, hh, _⟩ := hom_of_homP hM; ⟨h, hh⟩, fun ⟨_, hh⟩ => ⟨_, homP_of_hom hh⟩⟩

theorem mem_adom_ex (P : PQ w) (v : ℕ) :
    v ∈ adom P.ex.1 ↔ ∃ i, P.mem i ∧ ∃ j ∈ args w (P.src i), v = name w (P.tm i j) := by
  classical
  rw [mem_adom]
  simp only [PQ.ex, PQ.atoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hv⟩
    simp only [atomT, List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simp only [atomT, List.mem_map]; exact ⟨j, hj, rfl⟩⟩

end MS

end PF
