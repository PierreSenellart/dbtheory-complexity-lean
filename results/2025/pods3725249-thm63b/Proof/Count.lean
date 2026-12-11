import Problem
import DescriptiveComplexity.Problems.Hamilton.Counting

set_option linter.unusedSectionVars false

namespace ProofHam
open Problem

/-- The `i`-th atom of the path query: `E(y_i, y_{i+1})` with `E = 0`, `y_i = 2 ^ i`. -/
def atm (i : ℕ) : Atom := ⟨0, [.var (2 ^ i), .var (2 ^ (i + 1))]⟩

/-- The path query with `n` atoms. -/
def qry (n : ℕ) : CQ := (List.range n).map atm

/-- The fact `E(c a, c b)`. -/
def fct {A : Type} (c : A → ℕ) (a b : A) : Fact := ⟨0, [c a, c b]⟩

theorem mem_atoms_qry {n : ℕ} {a : Atom} : a ∈ (qry n).atoms ↔ ∃ i < n, a = atm i := by
  simp [CQ.atoms, qry, eq_comm]

theorem atm_vars (i : ℕ) : (atm i).vars = {2 ^ i, 2 ^ (i + 1)} := by
  simp [Atom.vars, atm, Term.vars]

theorem mem_vars_qry {n x : ℕ} : x ∈ (qry n).vars ↔ ∃ i < n, x = 2 ^ i ∨ x = 2 ^ (i + 1) := by
  simp only [CQ.vars, Finset.mem_biUnion, mem_atoms_qry]
  constructor
  · rintro ⟨a, ⟨i, hi, rfl⟩, hx⟩
    rw [atm_vars] at hx
    simp at hx
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨atm i, ⟨i, hi, rfl⟩, by rw [atm_vars]; simpa using hx⟩

section Walks

variable {A : Type} {c : A → ℕ}

theorem fct_inj (hc : Function.Injective c) {a b a' b' : A} (h : fct c a b = fct c a' b') :
    a = a' ∧ b = b' := by
  simp only [fct, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at h
  exact ⟨hc h.1, hc h.2⟩

theorem sat_of_walk {n : ℕ} {S : Database} (w : ℕ → A)
    (hw : ∀ t < n, fct c (w t) (w (t + 1)) ∈ S) : Satisfies S (qry n) := by
  have hmem : ∀ x ∈ (qry n).vars, c (w (Nat.log 2 x)) ∈ S.consts := by
    intro x hx
    obtain ⟨i, hi, rfl | rfl⟩ := mem_vars_qry.1 hx
    · rw [Nat.log_pow (by norm_num)]
      simp only [Database.consts, Finset.mem_biUnion]
      exact ⟨_, hw i hi, by simp [fct]⟩
    · rw [Nat.log_pow (by norm_num)]
      simp only [Database.consts, Finset.mem_biUnion]
      exact ⟨_, hw i hi, by simp [fct]⟩
  refine ⟨fun x => ⟨c (w (Nat.log 2 x.1)), hmem x.1 x.2⟩, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_atoms_qry.1 ha
  have h1 : 2 ^ i ∈ (qry n).vars := mem_vars_qry.2 ⟨i, hi, Or.inl rfl⟩
  have h2 : 2 ^ (i + 1) ∈ (qry n).vars := mem_vars_qry.2 ⟨i, hi, Or.inr rfl⟩
  have := hw i hi
  simpa [Atom.image, atm, Term.image, h1, h2, Nat.log_pow, fct] using this

theorem walk_of_sat [Nonempty A] {n : ℕ} {S : Database} (hS : ∀ x ∈ S, ∃ a b, x = fct c a b)
    (h : Satisfies S (qry n)) : ∃ w : ℕ → A, ∀ t < n, fct c (w t) (w (t + 1)) ∈ S := by
  classical
  obtain ⟨h, hh⟩ := h
  let v : ℕ → ℕ := fun x => Term.image h (.var x)
  have key : ∀ t < n, (⟨0, [v (2 ^ t), v (2 ^ (t + 1))]⟩ : Fact) ∈ S := fun t ht =>
    hh (atm t) (mem_atoms_qry.2 ⟨t, ht, rfl⟩)
  let w : ℕ → A := fun t =>
    if hx : ∃ a, c a = v (2 ^ t) then hx.choose else Classical.arbitrary A
  have hw : ∀ t, (∃ a, c a = v (2 ^ t)) → c (w t) = v (2 ^ t) := fun t hx => by
    simp only [w, dite_eq_left hx]; exact hx.choose_spec
  refine ⟨w, fun t ht => ?_⟩
  obtain ⟨a, b, hab⟩ := hS _ (key t ht)
  simp only [fct, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hab
  have e1 := hw t ⟨a, hab.1.symm⟩
  have e2 := hw (t + 1) ⟨b, hab.2.symm⟩
  have : fct c (w t) (w (t + 1)) = ⟨0, [v (2 ^ t), v (2 ^ (t + 1))]⟩ := by
    simp only [fct, e1, e2]
  rw [this]; exact key t ht

theorem succ_mod_eq {t L : ℕ} (hL : 0 < L) :
    (t + 1) % L = if t % L + 1 = L then 0 else t % L + 1 := by
  have h1 := Nat.mod_lt t hL
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 L with h2 | h2
  · rw [Nat.mod_eq_of_lt h2]
    split_ifs with h3
    · rw [h3, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · have hL1 : L = 1 := by omega
    subst hL1
    simp [Nat.mod_one]

/-- A closed walk supports the path query of any length. -/
theorem closed_walk_sat {n : ℕ} (w : ℕ → A) {a L : ℕ} (hL : 0 < L)
    (hcl : w (a + L) = w a) :
    Satisfies ((Finset.range L).image (fun s => fct c (w (a + s)) (w (a + s + 1)))) (qry n) := by
  refine sat_of_walk (c := c) (fun t => w (a + t % L)) fun t _ => ?_
  refine Finset.mem_image.2 ⟨t % L, Finset.mem_range.2 (Nat.mod_lt _ hL), ?_⟩
  show _ = fct c (w (a + t % L)) (w (a + (t + 1) % L))
  rw [succ_mod_eq hL]
  split_ifs with h
  · have e : a + t % L + 1 = a + L := by omega
    rw [e, hcl]
    rfl
  · rfl

end Walks

/-! ### Cyclic successor on `Fin n` -/

/-- The next index, cyclically. -/
def nx {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by have := i.2; omega)⟩

theorem nx_val {n : ℕ} (i : Fin n) : (nx i).1 = if i.1 + 1 = n then 0 else i.1 + 1 := by
  have := i.2
  simp only [nx]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

section MS

variable {A : Type} [Fintype A] {c : A → ℕ}

/-- The support of the circuit enumerated by `f`. -/
def psi {n : ℕ} (c : A → ℕ) (f : Fin n ≃ A) : Database :=
  Finset.univ.image fun i => fct c (f i) (f (nx i))

theorem card_psi (hc : Function.Injective c) {n : ℕ} (f : Fin n ≃ A) : (psi c f).card = n := by
  rw [psi, Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro i j h
  exact f.injective (fct_inj hc h).1

/-- A walk inside the support of a circuit goes around the circuit. -/
theorem psi_subset_of_walk (hc : Function.Injective c) {n : ℕ} (f : Fin n ≃ A) {S' : Database}
    (hS' : S' ⊆ psi c f) (w : ℕ → A) (hw : ∀ t < n, fct c (w t) (w (t + 1)) ∈ S') :
    psi c f ⊆ S' := by
  have step : ∀ t < n, w (t + 1) = f (nx (f.symm (w t))) := by
    intro t ht
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hS' (hw t ht))
    obtain ⟨h1, h2⟩ := fct_inj hc hi
    rw [← h1, ← h2, Equiv.symm_apply_apply]
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  have hn : 0 < n := by have := i.2; omega
  set i0 := (f.symm (w 0)).1
  have pos : ∀ t ≤ n, (f.symm (w t)).1 = (i0 + t) % n := by
    intro t
    induction t with
    | zero => intro _; simp [i0, Nat.mod_eq_of_lt (f.symm (w 0)).2]
    | succ t ih =>
      intro ht
      rw [step t (by omega), Equiv.symm_apply_apply]
      show ((f.symm (w t)).1 + 1) % n = _
      rw [ih (by omega), Nat.mod_add_mod, Nat.add_assoc]
  set t := (i.1 + n - i0) % n
  have ht : t < n := Nat.mod_lt _ hn
  have hwt : w t = f i := by
    have h := pos t ht.le
    have hi0 : i0 < n := (f.symm (w 0)).2
    have : (i0 + t) % n = i.1 := by
      rw [Nat.add_mod_mod, show i0 + (i.1 + n - i0) = i.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2]
    rw [this] at h
    rw [← Equiv.apply_symm_apply f (w t)]
    exact congrArg f (Fin.ext h)
  have := hw t ht
  rwa [step t ht, hwt, Equiv.symm_apply_apply] at this

theorem ms_psi (hc : Function.Injective c) {n : ℕ} (hn : 0 < n) (f : Fin n ≃ A) :
    IsMinimalSupport (qry n) (psi c f) := by
  classical
  have : Nonempty A := ⟨f ⟨0, hn⟩⟩
  refine ⟨sat_of_walk (c := c) (fun t => f ⟨t % n, Nat.mod_lt _ hn⟩) fun t _ => ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨⟨t % n, Nat.mod_lt _ hn⟩, Finset.mem_univ _, ?_⟩
    have : nx (⟨t % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨(t + 1) % n, Nat.mod_lt _ hn⟩ :=
      Fin.ext (by simp only [nx, Nat.mod_add_mod])
    rw [this]
  · intro S' hS' hsat
    have hsub := hS'.subset
    obtain ⟨w, hw⟩ := walk_of_sat (c := c) (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hsub hx)
      exact ⟨_, _, rfl⟩) hsat
    exact hS'.not_subset (psi_subset_of_walk hc f hsub w hw)

theorem enum_of_ms {n : ℕ} (hcard : Fintype.card A = n)
    {S : Database} (hS : ∀ x ∈ S, ∃ a b, x = fct c a b) (hSn : S.card = n)
    (hms : IsMinimalSupport (qry n) S) [Nonempty A] : ∃ f : Fin n ≃ A, S = psi c f := by
  obtain ⟨w, hw⟩ := walk_of_sat hS hms.1
  have sub : ∀ a b, a < b → b ≤ n → w a = w b →
      (Finset.range (b - a)).image (fun s => fct c (w (a + s)) (w (a + s + 1))) = S := by
    intro a b hab hbn heq
    have hsub : (Finset.range (b - a)).image (fun s => fct c (w (a + s)) (w (a + s + 1))) ⊆ S := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hs
      exact hw (a + s) (by omega)
    have hsat := closed_walk_sat (c := c) (n := n) w (a := a) (L := b - a) (by omega)
      (by rw [show a + (b - a) = b by omega, heq])
    by_contra hne
    exact hms.2 _ (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩) hsat
  have cardle : ∀ a b, a < b → b ≤ n → w a = w b → n ≤ b - a := by
    intro a b hab hbn heq
    rw [← hSn, ← sub a b hab hbn heq]
    exact (Finset.card_image_le).trans (by simp)
  -- pigeonhole
  obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => w i.1)
    (by simp [hcard])
  have hw0n : w 0 = w n := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := cardle i j h (by omega) hg
      have hi : i.1 = 0 := by omega
      have hj : j.1 = n := by omega
      simpa [hi, hj] using hg
    · have := cardle j i h (by omega) hg.symm
      have hi : j.1 = 0 := by omega
      have hj : i.1 = n := by omega
      simpa [hi, hj] using hg.symm
  have hn : 0 < n := by rw [← hcard]; exact Fintype.card_pos
  have hinj : Function.Injective fun i : Fin n => w i.1 := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := cardle i j h j.2.le hij; omega
    · have := cardle j i h i.2.le hij.symm; omega
  have hbij : Function.Bijective fun i : Fin n => w i.1 :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective _ hbij, ?_⟩
  rw [← sub 0 n hn le_rfl hw0n]
  ext x
  simp only [psi, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and,
    Equiv.ofBijective_apply, Nat.zero_add, Nat.sub_zero]
  have key : ∀ i : Fin n, w (nx i).1 = w (i.1 + 1) := by
    intro i
    rw [nx_val]
    split_ifs with h
    · rw [h, hw0n]
    · rfl
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, by rw [key]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.1, i.2, by rw [key]⟩

end MS

/-! ### Circuits as enumerations -/

section Circ

open DescriptiveComplexity

variable {A : Type}

theorem cycSucc_enum {n : ℕ} (f : Fin n ≃ A) (Le : A → A → Prop)
    (hmono : ∀ i j, Le (f i) (f j) ↔ i ≤ j) (i j : Fin n) :
    CycSucc Le (f i) (f j) ↔ j = nx i := by
  have hall : ∀ P : A → Prop, (∀ z, P z) ↔ ∀ k, P (f k) := fun P =>
    ⟨fun h k => h _, fun h z => by simpa using h (f.symm z)⟩
  simp only [CycSucc, SuccOf, hall, hmono, ne_eq, f.injective.eq_iff, Fin.ext_iff, nx_val]
  have hi := i.2
  have hj := j.2
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · have hlt : i.1 < j.1 := by
        rw [Fin.le_iff_val_le_val] at h1; omega
      have hk := h3 ⟨i.1 + 1, by omega⟩ (by rw [Fin.le_iff_val_le_val]; simp)
        (by rw [Fin.le_iff_val_le_val]; simp; omega)
      simp only at hk
      split_ifs with h <;> omega
    · have a1 := h1 ⟨n - 1, by omega⟩
      have a2 := h2 ⟨0, by omega⟩
      rw [Fin.le_iff_val_le_val] at a1 a2
      simp only at a1 a2
      split_ifs with h <;> omega
  · intro h
    split_ifs at h with hh
    · right
      refine ⟨fun k => ?_, fun k => ?_⟩ <;> rw [Fin.le_iff_val_le_val] <;> omega
    · left
      refine ⟨by rw [Fin.le_iff_val_le_val]; omega, by omega, fun k h1 h2 => ?_⟩
      rw [Fin.le_iff_val_le_val] at h1 h2
      omega

theorem isCircuit_iff [Fintype A] {n : ℕ} (hcard : Fintype.card A = n) (R N : A → A → Prop) :
    IsCircuit R N ↔
      ∃ f : Fin n ≃ A, (∀ x y, N x y ↔ y = f (nx (f.symm x))) ∧ ∀ i, R (f i) (f (nx i)) := by
  constructor
  · rintro ⟨Le, hlin, hiff, hR⟩
    obtain ⟨f, hmono⟩ : ∃ f : Fin n ≃ A, ∀ i j, Le (f i) (f j) ↔ i ≤ j := by
      let := hlin.toLinearOrder
      exact ⟨(Fintype.orderIsoFinOfCardEq A hcard).toEquiv,
        fun i j => (Fintype.orderIsoFinOfCardEq A hcard).le_iff_le⟩
    have hN : ∀ x y, N x y ↔ y = f (nx (f.symm x)) := by
      intro x y
      rw [hiff, ← f.apply_symm_apply x, ← f.apply_symm_apply y,
        cycSucc_enum _ Le hmono, Equiv.symm_apply_apply]
      exact f.injective.eq_iff.symm
    refine ⟨f, hN, fun i => hR _ _ ((hN _ _).2 (by rw [Equiv.symm_apply_apply]))⟩
  · rintro ⟨f, hN, hR⟩
    refine ⟨fun x y => f.symm x ≤ f.symm y, ?_, fun x y => ?_, fun x y hxy => ?_⟩
    · exact ⟨fun a => le_rfl, fun a b c => le_trans, fun a b h1 h2 => f.symm.injective
        (le_antisymm h1 h2), fun a b => le_total _ _⟩
    · rw [hN, ← f.apply_symm_apply x, ← f.apply_symm_apply y,
        cycSucc_enum f _ (fun i j => by simp)]
      rw [Equiv.symm_apply_apply]
      exact f.injective.eq_iff
    · rw [hN] at hxy
      subst hxy
      simpa using hR (f.symm x)

end Circ

/-! ### The count -/

section Count

open DescriptiveComplexity

variable {A : Type} [Fintype A] [DecidableEq A] {c : A → ℕ}

/-- The database of a digraph. -/
def dbOf (c : A → ℕ) (R : A → A → Prop) [DecidableRel R] : Database :=
  (Finset.univ.filter fun p : A × A => R p.1 p.2).image fun p => fct c p.1 p.2

open Classical in
/-- The support of a relation. -/
noncomputable def phi (c : A → ℕ) (N : A → A → Prop) : Database :=
  (Finset.univ.filter fun p : A × A => N p.1 p.2).image fun p => fct c p.1 p.2

theorem phi_eq_psi {n : ℕ} (f : Fin n ≃ A) (N : A → A → Prop)
    (hN : ∀ x y, N x y ↔ y = f (nx (f.symm x))) : phi c N = psi c f := by
  ext x
  simp only [phi, psi, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hN]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    simp only at hab
    subst hab
    exact ⟨f.symm a, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(f i, f (nx i)), by simp⟩

theorem mem_phi (hc : Function.Injective c) (N : A → A → Prop) (a b : A) :
    fct c a b ∈ phi c N ↔ N a b := by
  simp only [phi, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a', b'⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := fct_inj hc he
    exact h
  · intro h
    exact ⟨(a, b), h, rfl⟩

/-- **The count of the path query is the number of Hamilton circuits.** -/
theorem count_eq [Nonempty A] (hc : Function.Injective c) (R : A → A → Prop) [DecidableRel R] :
    countFixedSizeMS (qry (Fintype.card A)) (Fintype.card A) (dbOf c R) =
      Nat.card {N : A → A → Prop // IsCircuit R N} := by
  classical
  set n := Fintype.card A with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hmemD : ∀ a b, fct c a b ∈ dbOf c R ↔ R a b := by
    intro a b
    simp only [dbOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a', b'⟩, h, he⟩
      obtain ⟨rfl, rfl⟩ := fct_inj hc he
      exact h
    · intro h
      exact ⟨(a, b), h, rfl⟩
  have hset : (minimalSupports (qry n) (dbOf c R)).filter (fun S => S.card = n) =
      (Finset.univ.filter fun N : A → A → Prop => IsCircuit R N).image (phi c) := by
    ext S
    simp only [minimalSupports, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hSD, hms⟩, hSn⟩
      have hS : ∀ x ∈ S, ∃ a b, x = fct c a b := by
        intro x hx
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hSD hx)
        exact ⟨_, _, rfl⟩
      obtain ⟨f, rfl⟩ := enum_of_ms (c := c) hn.symm hS hSn hms
      refine ⟨fun x y => y = f (nx (f.symm x)), (isCircuit_iff hn.symm _ _).2
        ⟨f, fun _ _ => Iff.rfl, fun i => ?_⟩, phi_eq_psi f _ fun _ _ => Iff.rfl⟩
      rw [← hmemD]
      exact hSD (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    · rintro ⟨N, hN, rfl⟩
      obtain ⟨f, hNf, hR⟩ := (isCircuit_iff hn.symm R N).1 hN
      rw [phi_eq_psi f N hNf]
      refine ⟨⟨fun x hx => ?_, ms_psi hc hn0 f⟩, card_psi hc f⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (hmemD _ _).2 (hR i)
  unfold countFixedSizeMS
  rw [hset, Finset.card_image_of_injective _ ?_, Nat.card_eq_fintype_card, Fintype.card_subtype]
  intro N N' h
  funext a b
  exact propext ((mem_phi hc N a b).symm.trans (h ▸ mem_phi hc N' a b))

end Count

end ProofHam
