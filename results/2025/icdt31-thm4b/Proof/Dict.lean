import Spec
import Proof.Rank

/-!
# Reading a well-formed structure

For a well-formed structure without junk presenting an instance `I`, the
correspondence between the structure and `I`: names of objects, slices, the active
domain, and binary digits.
-/

namespace Proof

open Spec Problem FirstOrder Language Structure

set_option autoImplicit false

variable {q : Param} {A : Type} [(L q).Structure A]

/-- The consequences of the well-formedness sentence, as plain facts. -/
structure WF (q : Param) (A : Type) [(L q).Structure A] : Prop where
  sorts : ∀ x : A,
    (Rel1 (q := q) .pos x ∨ Rel1 (q := q) .obj x ∨ Rel1 (q := q) .tm x ∨ Rel1 (q := q) .junk x) ∧
    ¬(Rel1 (q := q) .pos x ∧ Rel1 (q := q) .obj x) ∧ ¬(Rel1 (q := q) .pos x ∧ Rel1 (q := q) .tm x) ∧
    ¬(Rel1 (q := q) .pos x ∧ Rel1 (q := q) .junk x) ∧ ¬(Rel1 (q := q) .obj x ∧ Rel1 (q := q) .tm x) ∧
    ¬(Rel1 (q := q) .obj x ∧ Rel1 (q := q) .junk x) ∧ ¬(Rel1 (q := q) .tm x ∧ Rel1 (q := q) .junk x)
  posOrd : SOrd (Rel1 (q := q) (A := A) .pos) (Rel2 (q := q) .posLt)
  tmOrd : SOrd (Rel1 (q := q) (A := A) .tm) (Rel2 (q := q) .tmLt)
  bitDom : ∀ x y : A, Rel2 (q := q) .objBit x y → Rel1 (q := q) .obj x ∧ Rel1 (q := q) .pos y
  numDom : ∀ k (x : A), RelMap (sNum q k) ![x] → Rel1 (q := q) .pos x
  atomDom : ∀ j (x : Fin (edbArity q j + 1) → A), RelMap (sAtom q j) x →
    Rel1 (q := q) .tm (x 0) ∧ ∀ i : Fin (edbArity q j), Rel1 (q := q) .obj (x i.succ)
  names : ∀ x y : A, Rel1 (q := q) .obj x → Rel1 (q := q) .obj y → x ≠ y →
    ∃ p : A, ¬ (Rel2 (q := q) .objBit x p ↔ Rel2 (q := q) .objBit y p)

theorem sord_of {srt : (L q).Relations 1} {lt : (L q).Relations 2}
    (h : A ⊨ orderClause q srt lt) :
    SOrd (fun x : A => RelMap srt ![x]) (fun x y : A => RelMap lt ![x, y]) := by
  rw [realize_orderClause] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, fun x y z hxy hyz => h3 x y z ⟨hxy, hyz⟩, fun x y hx hy => h4 x y ⟨hx, hy⟩⟩

theorem wf_of (h : A ⊨ wfSentence q) : WF q A := by
  rw [realize_wfSentence] at h
  obtain ⟨hs, hp, ht, hb, ha, hn⟩ := h
  rw [realize_bitsClause] at hb
  refine ⟨realize_sortsClause.mp hs, sord_of hp, sord_of ht, hb.1, hb.2,
    fun j x hx => (realize_atomClause j).mp (ha j) x hx, fun x y hx hy hxy => ?_⟩
  exact (realize_namesClause.mp hn) x y ⟨hx, hy, hxy⟩

/-! ## Numbers on the positions -/

section Numbers

variable [Finite A]

open Classical in
/-- The number written by the positions satisfying `X`. -/
noncomputable def bval (X : A → Prop) : ℕ :=
  letI := Fintype.ofFinite A
  ∑ i ∈ (Finset.univ.filter fun p => Rel1 (q := q) .pos p ∧ X p).image (posRank q A), 2 ^ i

theorem bitVal_bval (X : A → Prop) : BitVal q X (bval (q := q) X) := by
  classical
  intro i
  rw [bval, testBit_sum_two_pow]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨hp, hx⟩, hr⟩; exact ⟨p, hp, hr, hx⟩
  · rintro ⟨p, hp, hr, hx⟩; exact ⟨p, ⟨hp, hx⟩, hr⟩

/-- The name of an object. -/
noncomputable def name (o : A) : ℕ := bval (q := q) (Rel2 (q := q) .objBit o)

variable (hW : WF q A)
include hW

theorem bitVal_iff {X : A → Prop} {v : ℕ} (h : BitVal q X v) {p : A} (hp : Rel1 (q := q) .pos p) :
    v.testBit (posRank q A p) = true ↔ X p := by
  rw [h]
  constructor
  · rintro ⟨p', hp', hr, hx⟩
    rwa [hW.posOrd.rk_inj hp' hp hr] at hx
  · exact fun hx => ⟨p, hp, rfl, hx⟩

theorem bitVal_lt {X : A → Prop} {v : ℕ} (h : BitVal q X v) :
    v < 2 ^ cnt (Rel1 (q := q) (A := A) .pos) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra hne
  rw [Bool.not_eq_false] at hne
  obtain ⟨p, hp, hr, -⟩ := (h i).mp hne
  have := hW.posOrd.rk_lt_cnt hp
  change posRank q A p < _ at this
  omega

theorem bitVal_eq_iff {X Y : A → Prop} {v w : ℕ} (hX : BitVal q X v) (hY : BitVal q Y w) :
    v = w ↔ ∀ p, Rel1 (q := q) .pos p → (X p ↔ Y p) := by
  constructor
  · rintro rfl p hp
    rw [← bitVal_iff hW hX hp, ← bitVal_iff hW hY hp]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, hX i, hY i]
    exact exists_congr fun p => and_congr_right fun hp => and_congr_right' (h p hp)

theorem name_inj {x y : A} (hx : Rel1 (q := q) .obj x) (hy : Rel1 (q := q) .obj y)
    (he : name (q := q) x = name (q := q) y) : x = y := by
  by_contra hne
  obtain ⟨p, hp⟩ := hW.names x y hx hy hne
  have hpos : Rel1 (q := q) .pos p := by
    by_cases h1 : Rel2 (q := q) .objBit x p
    · exact (hW.bitDom _ _ h1).2
    · have h2 : Rel2 (q := q) .objBit y p := by tauto
      exact (hW.bitDom _ _ h2).2
  exact hp ((bitVal_eq_iff hW (bitVal_bval _) (bitVal_bval _)).mp he p hpos)

theorem name_eq_iff {o : A} {X : A → Prop} {v : ℕ} (hX : BitVal q X v)
    (hXpos : ∀ p, X p → Rel1 (q := q) .pos p) :
    name (q := q) o = v ↔ ∀ p, (Rel2 (q := q) .objBit o p ↔ X p) := by
  rw [name, bitVal_eq_iff hW (bitVal_bval _) hX]
  constructor
  · intro h p
    by_cases hp : Rel1 (q := q) .pos p
    · exact h p hp
    · exact ⟨fun h' => absurd (hW.bitDom _ _ h').2 hp, fun h' => absurd (hXpos p h') hp⟩
  · exact fun h p _ => h p

end Numbers

/-! ## Slices -/

section Slices

variable [Finite A] (hW : WF q A) {I : Instance} (hI : Presents q A I)
include hW hI

theorem atomAt_iff {j : ℕ} {g : GroundAtom} :
    AtomAt q A j g ↔ ∃ (r : Fin (edbList q).length) (x : Fin (edbArity q r + 1) → A),
      RelMap (L := L q) (Rel.atom r) x ∧ Rel1 (q := q) .tm (x 0) ∧ tmIndex q A (x 0) = j ∧
      g = ⟨(edbList q)[r], List.ofFn fun i => name (q := q) (x i.succ)⟩ := by
  constructor
  · rintro ⟨r, x, v, hx, ht, hi, hv, rfl⟩
    refine ⟨r, x, hx, ht, hi, ?_⟩
    congr 2
    funext i
    exact (hv i).unique (bitVal_bval _)
  · rintro ⟨r, x, hx, ht, hi, rfl⟩
    exact ⟨r, x, _, hx, ht, hi, fun i => bitVal_bval _, rfl⟩

theorem holds_iff {ℓ : ℤ} {g : GroundAtom} :
    I.db.Holds ℓ g ↔ ∃ j : ℕ, ℓ = I.db.start + j ∧ j < tmCount q A ∧ AtomAt q A j g := by
  constructor
  · rintro ⟨i, S, hS, rfl, hg⟩
    have hlt := (List.getElem?_eq_some_iff.mp hS).1
    exact ⟨i, rfl, hI.length ▸ hlt, (hI.slice i S hS g).mp hg⟩
  · rintro ⟨j, rfl, hj, hg⟩
    have hlt : j < I.db.slices.length := hI.length ▸ hj
    exact ⟨j, _, List.getElem?_eq_getElem hlt, rfl, (hI.slice j _ (List.getElem?_eq_getElem hlt) g).mpr hg⟩

theorem inDomain_iff {d : ℕ} :
    I.db.InDomain d ↔ ∃ o : A, Rel1 (q := q) .obj o ∧ name (q := q) o = d ∧
      ∃ (r : Fin (edbList q).length) (x : Fin (edbArity q r + 1) → A),
        RelMap (L := L q) (Rel.atom r) x ∧ ∃ i : Fin (edbArity q r), x i.succ = o := by
  constructor
  · rintro ⟨S, hS, a, ha, hd⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hS
    obtain ⟨r, x, hx, ht, hi, rfl⟩ := (atomAt_iff hW hI).mp ((hI.slice j S hj a).mp ha)
    simp only [List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    exact ⟨x i.succ, (hW.atomDom r x hx).2 i, rfl, r, x, hx, i, rfl⟩
  · rintro ⟨o, ho, rfl, r, x, hx, i, rfl⟩
    have ht := (hW.atomDom r x hx).1
    have hj : tmIndex q A (x 0) < I.db.slices.length := hI.length ▸ hW.tmOrd.rk_lt_cnt ht
    refine ⟨_, List.getElem_mem hj, ⟨(edbList q)[r], List.ofFn fun i => name (q := q) (x i.succ)⟩,
      (hI.slice _ _ (List.getElem?_eq_getElem hj) _).mpr
        ((atomAt_iff hW hI).mpr ⟨r, x, hx, ht, rfl, rfl⟩), ?_⟩
    simp only [List.mem_ofFn]
    exact ⟨i, rfl⟩

/-- An extensional atom over objects at a time point. -/
theorem holds_atom_iff {r : Fin (edbList q).length} {t : A} (ht : Rel1 (q := q) .tm t)
    {o : Fin (edbArity q r) → A} (ho : ∀ i, Rel1 (q := q) .obj (o i)) :
    I.db.Holds (I.db.start + tmIndex q A t)
        ⟨(edbList q)[r], List.ofFn fun i => name (q := q) (o i)⟩ ↔
      RelMap (L := L q) (Rel.atom r) (Fin.cons t o) := by
  rw [holds_iff hW hI]
  constructor
  · rintro ⟨j, hj, -, hg⟩
    obtain ⟨r', x, hx, ht', hi, he⟩ := (atomAt_iff hW hI).mp hg
    have hj' : j = tmIndex q A t := by omega
    subst hj'
    simp only [GroundAtom.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have hr : r' = r := (List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp he1.symm |> Fin.ext
    subst hr
    have hx0 : x 0 = t := hW.tmOrd.rk_inj ht' ht hi
    have hxs : ∀ i, x i.succ = o i := by
      intro i
      have := congrArg (fun l => l[(i : ℕ)]?) he2
      simp only [List.getElem?_ofFn, Fin.is_lt, Option.some.injEq] at this
      exact name_inj hW ((hW.atomDom r' x hx).2 i) (ho i) (by simpa using this.symm)
    have : x = Fin.cons t o := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [hx0]
      · simp [hxs i]
    rwa [this] at hx
  · intro hx
    have hlt := hW.tmOrd.rk_lt_cnt ht
    refine ⟨tmIndex q A t, rfl, hlt, (atomAt_iff hW hI).mpr ⟨r, Fin.cons t o, hx, by simpa using ht,
      by simp, by simp⟩⟩

/-- Every timestamp of `D` is the timestamp of a time point. -/
theorem holds_time_point {ℓ : ℤ} {g : GroundAtom} (h : I.db.Holds ℓ g) :
    ∃ t : A, Rel1 (q := q) .tm t ∧ ℓ = I.db.start + tmIndex q A t := by
  obtain ⟨j, rfl, hj, -⟩ := (holds_iff hW hI).mp h
  obtain ⟨t, ht, hr⟩ := hW.tmOrd.exists_rk hj
  exact ⟨t, ht, by rw [← hr]; rfl⟩

theorem tmCount_eq : tmCount q A = I.db.slices.length := hI.length.symm

end Slices

end Proof
