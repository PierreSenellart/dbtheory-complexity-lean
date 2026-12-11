import Proof.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Characterisation of `CQ¹¬_HT` membership by unfoldings

For a query `q` with a single negated atom `n` (its tgd-version is `pos → n`), membership in
`CQ¹¬_HT` is equivalent to: for every choice of positive atoms (among those that can unify with
`n`) unfolded with fresh copies of the tgd, the most general unfolding either contains its head in
its body, or receives a homomorphism from `q` (mapping `n` to the head).
-/

open Problem

namespace Problem

/-! ### Reading numbers from bits, and renamings -/

/-- Little-endian bits read as a number. -/
def natOfBits (w : List Bool) : ℕ := w.foldr Nat.bit 0

theorem natOfBits_bits (n : ℕ) : natOfBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [natOfBits]
  | bit b m h ih =>
    rw [Nat.bits_append_bit _ _ h]
    simp only [natOfBits, List.foldr_cons] at ih ⊢
    rw [ih]

theorem bits_last (n : ℕ) : n.bits = [] ∨ n.bits.getLast? = some true := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m h ih =>
    right
    rw [Nat.bits_append_bit _ _ h]
    rcases ih with ih | ih
    · have hm : m = 0 := by rw [← natOfBits_bits m, ih]; rfl
      rw [ih, h hm]; rfl
    · rw [List.getLast?_cons, ih]; rfl

theorem bits_natOfBits : ∀ (w : List Bool), (w = [] ∨ w.getLast? = some true) →
    (natOfBits w).bits = w
  | [], _ => by simp [natOfBits]
  | [b], h => by
    have hb : b = true := by simpa using h
    subst hb
    simp [natOfBits]
  | b :: c :: w, h => by
    have h' : (c :: w) = [] ∨ (c :: w).getLast? = some true := by
      right
      rcases h with h | h
      · simp at h
      · simpa [List.getLast?_cons_cons] using h
    have ih := bits_natOfBits (c :: w) h'
    show (Nat.bit b (natOfBits (c :: w))).bits = b :: c :: w
    rw [Nat.bits_append_bit _ _ (fun h0 => by rw [h0] at ih; simp at ih), ih]

/-- The renaming of variable `v` in copy `c`: the binary word `1^c 0 1 bits(v)`. -/
def ren (c v : ℕ) : ℕ := natOfBits (List.replicate c true ++ false :: true :: v.bits)

theorem bits_ren (c v : ℕ) : (ren c v).bits = List.replicate c true ++ false :: true :: v.bits := by
  apply bits_natOfBits
  right
  rw [List.getLast?_append, List.getLast?_cons, List.getLast?_cons]
  rcases bits_last v with h | h
  · rw [h]; rfl
  · rw [h]; rfl

private theorem replicate_append_inj : ∀ (c c' : ℕ) (l l' : List Bool),
    List.replicate c true ++ false :: l = List.replicate c' true ++ false :: l' → c = c' ∧ l = l'
  | 0, 0, l, l', h => by simpa using h
  | 0, c' + 1, l, l', h => by simp [List.replicate_succ] at h
  | c + 1, 0, l, l', h => by simp [List.replicate_succ] at h
  | c + 1, c' + 1, l, l', h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    have := replicate_append_inj c c' l l' h
    exact ⟨by omega, this.2⟩

theorem ren_inj {c v c' v' : ℕ} (h : ren c v = ren c' v') : c = c' ∧ v = v' := by
  have hb := congrArg Nat.bits h
  rw [bits_ren, bits_ren] at hb
  obtain ⟨h1, h2⟩ := replicate_append_inj _ _ _ _ hb
  simp only [List.cons.injEq, true_and] at h2
  refine ⟨h1, ?_⟩
  rw [← natOfBits_bits v, h2, natOfBits_bits]

/-- Renaming of an atom into copy `c`. -/
def renA (c : ℕ) (a : Atom) : Atom := a.subst (fun v => .var (ren c v))

theorem renA_subst (c : ℕ) (a : Atom) (ρ : ℕ → Term) :
    (renA c a).subst ρ = a.subst (fun v => ρ (ren c v)) := by
  rw [renA, Atom.subst_subst]; rfl

theorem renA_ground (c : ℕ) (a : Atom) (τ : ℕ → GroundTerm) :
    (renA c a).ground τ = a.ground (fun v => τ (ren c v)) := by
  rw [renA, Atom.ground_subst]; rfl

/-! ### Unfoldings -/

/-- The body of the unfolding: positive atoms not unfolded (copy `0`), and, for each unfolded atom
with copy index `c`, a copy (index `c`) of all positive atoms. -/
def ubody (Pl : List Atom) (Sl : List (Atom × ℕ)) : List Atom :=
  (Pl.filter (fun a => a ∉ Sl.map Prod.fst)).map (renA 0) ++ Sl.flatMap (fun p => Pl.map (renA p.2))

/-- The head of the unfolding. -/
def uhead (n : Atom) : Atom := renA 0 n

/-- The equations unifying each unfolded atom with the head of its copy. -/
def ueqs (n : Atom) (Sl : List (Atom × ℕ)) : List (Term × Term) :=
  Sl.flatMap (fun p => (renA 0 p.1).args.zip (renA p.2 n).args)

/-- The unfolded atoms have the predicate and arity of the head. -/
def uok (n : Atom) (Sl : List (Atom × ℕ)) : Prop :=
  ∀ p ∈ Sl, p.1.pred = n.pred ∧ p.1.args.length = n.args.length

/-! ### Unification of flat terms -/

/-- The substitution binding `v` to `r`. -/
def single (v : ℕ) (r : Term) : ℕ → Term := fun u => if u = v then r else .var u

/-- Compose `θ` with the binding of `v` to `r`. -/
def bind1 (θ : ℕ → Term) (v : ℕ) (r : Term) : ℕ → Term := fun u => (θ u).subst (single v r)

/-- Most general unifier of a list of equations between flat terms, starting from `θ`. -/
def unifyF : List (Term × Term) → (ℕ → Term) → Option (ℕ → Term)
  | [], θ => some θ
  | e :: E, θ =>
    if e.1.subst θ = e.2.subst θ then unifyF E θ else
    match e.1.subst θ with
    | .var v => unifyF E (bind1 θ v (e.2.subst θ))
    | .const _ =>
      match e.2.subst θ with
      | .var w => unifyF E (bind1 θ w (e.1.subst θ))
      | .const _ => none

/-- `ρ` unifies the equations `E`. -/
def Unifies (ρ : ℕ → Term) (E : List (Term × Term)) : Prop := ∀ e ∈ E, e.1.subst ρ = e.2.subst ρ

theorem single_self (v : ℕ) (r : Term) : (Term.var v).subst (single v r) = r := by
  simp [single]

theorem subst_single_of_ne {v : ℕ} {r : Term} (hr : r ≠ Term.var v) : r.subst (single v r) = r := by
  cases r with
  | var u =>
    have : u ≠ v := fun h => hr (h ▸ rfl)
    simp [single, this]
  | const c => rfl

theorem single_absorb {v : ℕ} {r : Term} {ρ : ℕ → Term} (h : ρ v = r.subst ρ) (u : ℕ) :
    (single v r u).subst ρ = ρ u := by
  by_cases hu : u = v
  · subst hu; simp [single, h]
  · simp [single, hu]

theorem subst_bind1 (θ : ℕ → Term) (v : ℕ) (r t : Term) :
    t.subst (bind1 θ v r) = (t.subst θ).subst (single v r) := by
  rw [Term.subst_subst]; rfl

/-- Binding a variable of one side to the other side unifies the equation. -/
theorem bind_unif {s t : Term} {θ : ℕ → Term} {v : ℕ} (hs : s.subst θ = .var v)
    (hne : t.subst θ ≠ .var v) :
    s.subst (bind1 θ v (t.subst θ)) = t.subst (bind1 θ v (t.subst θ)) := by
  rw [subst_bind1, subst_bind1, hs, single_self, subst_single_of_ne hne]

theorem comp_subst_eq {θ ρ : ℕ → Term} (hρ : ∀ u, (θ u).subst ρ = ρ u) (t : Term) :
    (t.subst θ).subst ρ = t.subst ρ := by
  rw [Term.subst_subst]; exact Term.subst_congr fun w _ => hρ w

theorem bind_absorb {θ ρ : ℕ → Term} {v : ℕ} {r : Term} (hρ : ∀ u, (θ u).subst ρ = ρ u)
    (hv : ρ v = r.subst ρ) (u : ℕ) : (bind1 θ v r u).subst ρ = ρ u := by
  show ((θ u).subst (single v r)).subst ρ = ρ u
  rw [Term.subst_subst]
  rw [show (θ u).subst (fun w => (single v r w).subst ρ) = (θ u).subst ρ from
    Term.subst_congr fun w _ => single_absorb hv w]
  exact hρ u

theorem unifyF_spec : ∀ (E : List (Term × Term)) (θ₀ θ : ℕ → Term), unifyF E θ₀ = some θ →
    Unifies θ E ∧ (∃ δ : ℕ → Term, ∀ v, θ v = (θ₀ v).subst δ) ∧
    (∀ ρ : ℕ → Term, (∀ v, (θ₀ v).subst ρ = ρ v) → Unifies ρ E → ∀ v, (θ v).subst ρ = ρ v)
  | [], θ₀, θ, h => by
    simp only [unifyF, Option.some.injEq] at h
    subst h
    exact ⟨fun e he => by simp at he, ⟨Term.var, fun v => (Term.subst_id _).symm⟩,
      fun ρ hρ _ => hρ⟩
  | e :: E, θ₀, θ, h => by
    -- the generic step
    have step : ∀ θ₁ : ℕ → Term, unifyF E θ₁ = some θ →
        (∃ δ : ℕ → Term, ∀ v, θ₁ v = (θ₀ v).subst δ) →
        e.1.subst θ₁ = e.2.subst θ₁ →
        (∀ ρ : ℕ → Term, (∀ v, (θ₀ v).subst ρ = ρ v) → e.1.subst ρ = e.2.subst ρ →
          ∀ v, (θ₁ v).subst ρ = ρ v) →
        Unifies θ (e :: E) ∧ (∃ δ : ℕ → Term, ∀ v, θ v = (θ₀ v).subst δ) ∧
        (∀ ρ : ℕ → Term, (∀ v, (θ₀ v).subst ρ = ρ v) → Unifies ρ (e :: E) →
          ∀ v, (θ v).subst ρ = ρ v) := by
      intro θ₁ h1 ⟨δ₁, hδ₁⟩ hu1 habs
      obtain ⟨hU, ⟨δ, hδ⟩, hM⟩ := unifyF_spec E θ₁ θ h1
      refine ⟨?_, ⟨fun v => (δ₁ v).subst δ, fun v => ?_⟩, ?_⟩
      · intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · have : ∀ t : Term, t.subst θ = (t.subst θ₁).subst δ := by
            intro t; rw [Term.subst_subst]; exact Term.subst_congr fun v _ => hδ v
          rw [this, this, hu1]
        · exact hU e' he'
      · rw [hδ, hδ₁, Term.subst_subst]
      · intro ρ hρ hUρ
        apply hM ρ (habs ρ hρ (hUρ e List.mem_cons_self))
        exact fun e' he' => hUρ e' (List.mem_cons_of_mem _ he')
    by_cases heq : e.1.subst θ₀ = e.2.subst θ₀
    · rw [unifyF, if_pos heq] at h
      exact step θ₀ h ⟨Term.var, fun v => (Term.subst_id _).symm⟩ heq (fun ρ hρ _ v => hρ v)
    rw [unifyF, if_neg heq] at h
    rcases hs : e.1.subst θ₀ with v | c
    · rw [hs] at h heq
      refine step _ h ⟨single v (e.2.subst θ₀), fun u => rfl⟩
        (bind_unif hs (fun h' => heq h'.symm)) ?_
      intro ρ hρ he
      apply bind_absorb hρ
      have h1 := comp_subst_eq hρ e.1
      rw [hs] at h1
      rw [comp_subst_eq hρ]; exact h1.trans he
    · rw [hs] at h heq
      rcases ht : e.2.subst θ₀ with w | d
      · rw [ht] at h
        simp only at h
        refine step _ h ⟨single w (Term.const c), fun u => rfl⟩ ?_ ?_
        · rw [subst_bind1, subst_bind1, hs, ht, single_self]; rfl
        · intro ρ hρ he
          apply bind_absorb hρ
          have h2 := comp_subst_eq hρ e.2
          have h1 := comp_subst_eq hρ e.1
          rw [ht] at h2
          rw [hs] at h1
          exact h2.trans (he.symm.trans h1.symm)
      · rw [ht] at h
        simp at h

theorem unifyF_none : ∀ (E : List (Term × Term)) (θ₀ : ℕ → Term), unifyF E θ₀ = none →
    ∀ ρ : ℕ → Term, (∀ v, (θ₀ v).subst ρ = ρ v) → ¬ Unifies ρ E
  | [], θ₀, h => by simp [unifyF] at h
  | e :: E, θ₀, h => by
    intro ρ hρ hU
    have hU' : Unifies ρ E := fun e' he' => hU e' (List.mem_cons_of_mem _ he')
    have he : e.1.subst ρ = e.2.subst ρ := hU e List.mem_cons_self
    have h1 := comp_subst_eq hρ e.1
    have h2 := comp_subst_eq hρ e.2
    by_cases heq : e.1.subst θ₀ = e.2.subst θ₀
    · rw [unifyF, if_pos heq] at h
      exact unifyF_none E θ₀ h ρ hρ hU'
    rw [unifyF, if_neg heq] at h
    rcases hs : e.1.subst θ₀ with v | c
    · rw [hs] at h
      refine unifyF_none E _ h ρ (bind_absorb hρ ?_) hU'
      rw [hs] at h1
      rw [comp_subst_eq hρ]; exact h1.trans he
    · rw [hs] at h
      rcases ht : e.2.subst θ₀ with w | d
      · rw [ht] at h
        simp only at h
        refine unifyF_none E _ h ρ (bind_absorb hρ ?_) hU'
        rw [ht] at h2
        rw [hs] at h1
        exact h2.trans (he.symm.trans h1.symm)
      · rw [hs] at h1; rw [ht] at h2
        simp only [Term.subst_const'] at h1 h2
        rw [← h1, ← h2] at he
        simp only [Term.const.injEq] at he
        apply heq
        rw [hs, ht, he]

/-! ### The test -/

/-- The unfolding either contains its head in its body or receives a homomorphism from the
query `(Pl, n)` mapping `n` to the head. -/
def GoodAt (Pl : List Atom) (n : Atom) (B : List Atom) (h0 : Atom) : Prop :=
  h0 ∈ B ∨ ∃ σ : ℕ → Term, (∀ a ∈ Pl, a.subst σ ∈ B) ∧ n.subst σ = h0

/-- The test for the unfolding of the atoms of `Sl` (each with its copy index). -/
def Good (Pl : List Atom) (n : Atom) (Sl : List (Atom × ℕ)) : Prop :=
  uok n Sl → ∀ θ, unifyF (ueqs n Sl) Term.var = some θ →
    GoodAt Pl n ((ubody Pl Sl).map (·.subst θ)) ((uhead n).subst θ)

/-! ### Auxiliary list facts -/

theorem map_eq_map_zip {α β γ : Type*} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g → ∀ p ∈ l₁.zip l₂, f p.1 = g p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | a :: l₁, b :: l₂, h, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact map_eq_map_zip h.2 p hp

theorem map_eq_map_of_zip {α β γ : Type*} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (∀ p ∈ l₁.zip l₂, f p.1 = g p.2) →
      l₁.map f = l₂.map g
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l₁, b :: l₂, h, hz => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨hz (a, b) (by simp), map_eq_map_of_zip (by simpa using h) fun p hp => hz p ?_⟩
    simp [hp]

/-- A unifier of the equations identifies each unfolded atom with the head of its copy. -/
theorem unif_atoms {n : Atom} {Sl : List (Atom × ℕ)} (hok : uok n Sl) {θ : ℕ → Term}
    (hθ : Unifies θ (ueqs n Sl)) : ∀ p ∈ Sl, (renA 0 p.1).subst θ = (renA p.2 n).subst θ := by
  intro p hp
  apply Atom.ext'
  · simp [renA, (hok p hp).1]
  · simp only [Atom.subst_args]
    apply map_eq_map_of_zip
    · simp [renA, (hok p hp).2]
    · intro e he
      exact hθ e (List.mem_flatMap.2 ⟨p, hp, he⟩)

/-! ### Databases closed under the tgd -/

/-- The atoms derived in one chase step from `D`. -/
def Tset (P : Finset Atom) (n : Atom) (D : Set GroundAtom) : Set GroundAtom :=
  {g | ∃ τ : ℕ → GroundTerm, (∀ a ∈ P, a.ground τ ∈ D) ∧ n.ground τ = g}

theorem trueIn_iff_of_neg {q : Query} {n : Atom} (hn : q.neg = {n}) (D : Database) :
    q.TrueIn D ↔ ∃ τ : ℕ → GroundTerm, (∀ a ∈ q.pos, a.ground τ ∈ D) ∧ n.ground τ ∉ D := by
  simp [Query.TrueIn, hn]

theorem tset_finite {P : Finset Atom} {n : Atom}
    (hsafe : ∀ v, Term.var v ∈ n.args → ∃ a ∈ P, Term.var v ∈ a.args) (F : Database) :
    (Tset P n ↑F).Finite := by
  classical
  let S : Finset GroundTerm := F.biUnion (fun g => g.args.toFinset) ∪
    (n.args.map (Term.ground fun _ => GroundTerm.const 0)).toFinset
  have hfin : {l : List S | l.length = n.args.length}.Finite := List.finite_length_eq _ _
  refine (hfin.image fun l => (⟨n.pred, l.map Subtype.val⟩ : GroundAtom)).subset ?_
  rintro g ⟨τ, hτ, rfl⟩
  have hmem : ∀ x ∈ (n.ground τ).args, x ∈ S := by
    intro x hx
    simp only [Atom.ground_args, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    cases t with
    | var v =>
      obtain ⟨a, ha, hva⟩ := hsafe v ht
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a.ground τ, hτ a ha, ?_⟩)
      simp only [Atom.ground_args, List.mem_toFinset, List.mem_map]
      exact ⟨_, hva, rfl⟩
    | const c =>
      refine Finset.mem_union_right _ ?_
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨_, ht, rfl⟩
  refine ⟨(n.ground τ).args.attach.map fun x => ⟨x.1, hmem x.1 x.2⟩, by simp, ?_⟩
  simp only [List.map_map, Function.comp_def, List.map_attach_eq_pmap, List.pmap_eq_map]
  simp [Atom.ground]

/-! ### From closure to the Homomorphism Theorem -/

theorem HT_of_closure {q : Query} {n : Atom} (hq : q.InCQ1) (hn : q.neg = {n})
    (hcl : ∀ (F : Database) (τ : ℕ → GroundTerm),
      (∀ a ∈ q.pos, a.ground τ ∈ (↑F ∪ Tset q.pos n ↑F : Set GroundAtom)) →
      n.ground τ ∈ (↑F ∪ Tset q.pos n ↑F : Set GroundAtom)) : q.InCQ1HT := by
  classical
  rw [inCQ1HT_iff]
  refine ⟨hq, fun q₁ _ hc => ?_⟩
  by_cases hcon : ∃ a ∈ q₁.pos, a ∈ q₁.neg
  · exact Or.inr hcon
  left
  have hsafe : ∀ v, Term.var v ∈ n.args → ∃ a ∈ q.pos, Term.var v ∈ a.args :=
    hq.1 n (by simp [hn])
  let F : Database := q₁.pos.image Atom.frz
  let Dst : Database := F ∪ (tset_finite hsafe F).toFinset
  have hD : (↑Dst : Set GroundAtom) = ↑F ∪ Tset q.pos n ↑F := by simp [Dst]
  have hnot : ¬ q.TrueIn Dst := by
    rw [trueIn_iff_of_neg hn]
    rintro ⟨τ, h1, h2⟩
    apply h2
    have := hcl F τ (fun a ha => by rw [← hD]; exact h1 a ha)
    rw [← hD] at this
    exact this
  have h1 : ¬ q₁.TrueIn Dst := fun h => hnot (hc Dst h)
  have hsub : F ⊆ Dst := Finset.subset_union_left
  obtain ⟨b, hb, hbD⟩ : ∃ b ∈ q₁.neg, b.frz ∈ Dst := by
    by_contra hne
    push Not at hne
    apply h1
    refine ⟨GroundTerm.null, fun a ha => ?_, fun b hb => ?_⟩
    · rw [← Atom.frz_eq_ground]; exact hsub (Finset.mem_image_of_mem _ ha)
    · rw [← Atom.frz_eq_ground]; exact hne b hb
  have hbD' : b.frz ∈ (↑F ∪ Tset q.pos n ↑F : Set GroundAtom) := by rw [← hD]; exact hbD
  rcases hbD' with hF | ⟨τ, hτ, heq⟩
  · exfalso
    simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hF
    obtain ⟨a, ha, he⟩ := hF
    exact hcon ⟨b, Atom.frz_injective he ▸ ha, hb⟩
  · refine ⟨fun v => unG (τ v), fun a ha => ?_, fun b' hb' => ?_⟩
    · have := hτ a ha
      simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe] at this
      obtain ⟨c, hc', he⟩ := this
      rw [← Atom.unG_ground, ← he, GroundAtom.unG_frz]
      exact hc'
    · simp only [hn, Finset.mem_singleton] at hb'
      subst hb'
      rw [← Atom.unG_ground, heq, GroundAtom.unG_frz]
      exact hb

/-! ### From the test to closure -/

theorem closure_of_good {q : Query} {n : Atom} (hn : q.neg = {n}) {Pl : List Atom}
    (hPl : ∀ a, a ∈ Pl ↔ a ∈ q.pos) {Ul : List Atom} (hUl1 : ∀ a ∈ Ul, a ∈ q.pos)
    (hUl2 : ∀ a ∈ q.pos, CanUnify a n → a ∈ Ul) (d : Atom)
    (hgood : ∀ I : List ℕ, I.Sublist (List.range Ul.length) →
      Good Pl n (I.map fun i => (Ul.getD i d, i + 1)))
    (F : Database) (τ : ℕ → GroundTerm)
    (hτ : ∀ a ∈ q.pos, a.ground τ ∈ (↑F ∪ Tset q.pos n ↑F : Set GroundAtom)) :
    n.ground τ ∈ (↑F ∪ Tset q.pos n ↑F : Set GroundAtom) := by
  classical
  let A : ℕ → Atom := fun i => Ul.getD i d
  let I : List ℕ := (List.range Ul.length).filter fun i => (A i).ground τ ∉ F
  let Sl : List (Atom × ℕ) := I.map fun i => (A i, i + 1)
  have hI : ∀ i ∈ I, i < Ul.length ∧ (A i).ground τ ∉ F := by
    intro i hi
    simp only [I, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact hi
  have hApos : ∀ i < Ul.length, A i ∈ q.pos := by
    intro i hi
    apply hUl1
    simp only [A, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have hT : ∀ i ∈ I, ∃ τ' : ℕ → GroundTerm, (∀ a ∈ q.pos, a.ground τ' ∈ F) ∧
      n.ground τ' = (A i).ground τ := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := hI i hi
    rcases hτ (A i) (hApos i hi1) with h | h
    · exact absurd h hi2
    · obtain ⟨τ', h1, h2⟩ := h
      exact ⟨τ', h1, h2⟩
  let τi : ℕ → ℕ → GroundTerm := fun i => if h : i ∈ I then Classical.choose (hT i h) else τ
  have hτi : ∀ i ∈ I, (∀ a ∈ q.pos, a.ground (τi i) ∈ F) ∧ n.ground (τi i) = (A i).ground τ := by
    intro i hi
    simp only [τi, dif_pos hi]
    exact Classical.choose_spec (hT i hi)
  -- the joint substitution
  let f : ℕ → ℕ → Term := fun c v => if c = 0 then unG (τ v) else unG (τi (c - 1) v)
  let ρ : ℕ → Term := fun u =>
    if h : ∃ p : ℕ × ℕ, ren p.1 p.2 = u then f (Classical.choose h).1 (Classical.choose h).2
    else Term.var u
  have hρ : ∀ c v, ρ (ren c v) = f c v := by
    intro c v
    have h : ∃ p : ℕ × ℕ, ren p.1 p.2 = ren c v := ⟨(c, v), rfl⟩
    simp only [ρ, dif_pos h]
    obtain ⟨h1, h2⟩ := ren_inj (Classical.choose_spec h)
    rw [h1, h2]
  have hρ0 : ∀ a : Atom, (renA 0 a).subst ρ = (a.ground τ).unG := by
    intro a
    rw [renA_subst, Atom.unG_ground]
    congr 1; funext v; rw [hρ]; simp [f]
  have hρi : ∀ i : ℕ, ∀ a : Atom, (renA (i + 1) a).subst ρ = (a.ground (τi i)).unG := by
    intro i a
    rw [renA_subst, Atom.unG_ground]
    congr 1; funext v; rw [hρ]; simp [f]
  have hok : uok n Sl := by
    intro p hp
    simp only [Sl, List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have := congrArg GroundAtom.pred (hτi i hi).2
    have h2 := congrArg (fun g => g.args.length) (hτi i hi).2
    simp only [Atom.ground_pred, Atom.ground_args, List.length_map] at this h2
    exact ⟨this.symm, h2.symm⟩
  have hUρ : Unifies ρ (ueqs n Sl) := by
    intro e he
    simp only [ueqs, List.mem_flatMap, Sl, List.mem_map] at he
    obtain ⟨p, ⟨i, hi, rfl⟩, he⟩ := he
    have heq : (renA 0 (A i)).subst ρ = (renA (i + 1) n).subst ρ := by
      rw [hρ0, hρi, (hτi i hi).2]
    have := congrArg Atom.args heq
    simp only [Atom.subst_args] at this
    exact map_eq_map_zip this e he
  obtain ⟨θ, hθ⟩ : ∃ θ, unifyF (ueqs n Sl) Term.var = some θ := by
    cases h : unifyF (ueqs n Sl) Term.var with
    | none => exact absurd hUρ (unifyF_none _ _ h ρ (fun v => rfl))
    | some θ => exact ⟨θ, rfl⟩
  obtain ⟨-, -, hmgu⟩ := unifyF_spec _ _ _ hθ
  have hρθ : ∀ a : Atom, (a.subst θ).subst ρ = a.subst ρ := by
    intro a
    rw [Atom.subst_subst]
    exact Atom.subst_congr fun v _ => hmgu ρ (fun _ => rfl) hUρ v
  have hgoodSl := hgood I (List.filter_sublist) hok θ hθ
  -- every atom of the body is sent into `F`
  have hbody : ∀ a' ∈ ubody Pl Sl, ∃ g ∈ F, a'.subst ρ = g.unG := by
    intro a' ha'
    simp only [ubody, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at ha'
    rcases ha' with ⟨a, ⟨haP, hnot⟩, rfl⟩ | ⟨p, hp, a, haP, rfl⟩
    · refine ⟨a.ground τ, ?_, hρ0 a⟩
      have haq := (hPl a).1 haP
      rcases hτ a haq with h | ⟨τ', h1, h2⟩
      · exact h
      · by_contra hF
        have hcu : CanUnify a n := ⟨fun v => unG (τ v), fun v => unG (τ' v), by
          rw [← Atom.unG_ground, ← Atom.unG_ground, h2]⟩
        obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 (hUl2 a haq hcu)
        have hAi : A i = a := by
          simp only [A, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hia
        apply of_decide_eq_true hnot
        refine ⟨(A i, i + 1), ?_, hAi⟩
        simp only [Sl, List.mem_map]
        refine ⟨i, ?_, rfl⟩
        simp only [I, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hi, hAi ▸ hF⟩
    · simp only [Sl, List.mem_map] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      exact ⟨a.ground (τi i), (hτi i hi).1 a ((hPl a).1 haP), hρi i a⟩
  have hhead : (uhead n).subst ρ = (n.ground τ).unG := hρ0 n
  rcases hgoodSl with hin | ⟨σ, hσ1, hσ2⟩
  · left
    obtain ⟨a', ha', he⟩ := List.mem_map.1 hin
    obtain ⟨g, hg, hge⟩ := hbody a' ha'
    have : (n.ground τ).unG = g.unG := by
      rw [← hhead, ← hρθ, ← he, hρθ, hge]
    rw [GroundAtom.unG_injective this]
    exact hg
  · right
    refine ⟨fun v => toG ((σ v).subst ρ), fun a ha => ?_, ?_⟩
    · have hm := hσ1 a ((hPl a).2 ha)
      obtain ⟨a', ha', he⟩ := List.mem_map.1 hm
      obtain ⟨g, hg, hge⟩ := hbody a' ha'
      have : a.ground (fun v => toG ((σ v).subst ρ)) = ((a.subst σ).subst ρ).frz := by
        rw [Atom.subst_subst, Atom.frz_subst]
      rw [this, ← he, hρθ, hge, Atom.frz_unG]
      exact hg
    · have : n.ground (fun v => toG ((σ v).subst ρ)) = ((n.subst σ).subst ρ).frz := by
        rw [Atom.subst_subst, Atom.frz_subst]
      rw [this, hσ2, hρθ, hhead, Atom.frz_unG]

/-! ### From the Homomorphism Theorem to the test -/

theorem good_of_HT {q : Query} {n : Atom} (hS : q.Safe) (hn : q.neg = {n}) {Pl : List Atom}
    (hPl : ∀ a, a ∈ Pl ↔ a ∈ q.pos) (hHT : q.InCQ1HT) (Sl : List (Atom × ℕ))
    (hSl : ∀ p ∈ Sl, p.1 ∈ q.pos) : Good Pl n Sl := by
  classical
  intro hok θ hθ
  obtain ⟨hU, -, -⟩ := unifyF_spec _ _ _ hθ
  have hua := unif_atoms hok hU
  let B := (ubody Pl Sl).map (·.subst θ)
  let h0 := (uhead n).subst θ
  let q₁ : Query := ⟨B.toFinset, {h0}⟩
  have hnS : ∀ v, Term.var v ∈ n.args → ∃ a ∈ q.pos, Term.var v ∈ a.args :=
    hS n (by simp [hn])
  -- variables of an atom `renA c a` after `θ`
  have hvar : ∀ (c : ℕ) (a : Atom) (w : ℕ), Term.var w ∈ ((renA c a).subst θ).args →
      ∃ v, Term.var v ∈ a.args ∧ θ (ren c v) = Term.var w := by
    intro c a w hw
    simp only [renA, Atom.subst_subst, Atom.subst_args, List.mem_map] at hw
    obtain ⟨t, ht, he⟩ := hw
    cases t with
    | var v => exact ⟨v, ht, he⟩
    | const c' => simp at he
  have hvar' : ∀ (c : ℕ) (a : Atom) (v : ℕ), Term.var v ∈ a.args →
      θ (ren c v) ∈ ((renA c a).subst θ).args := by
    intro c a v hv
    simp only [renA, Atom.subst_subst, Atom.subst_args, List.mem_map]
    exact ⟨_, hv, rfl⟩
  have hq₁ : q₁.InCQ1 := by
    refine ⟨?_, by simp [q₁]⟩
    intro b hb w hw
    simp only [q₁, Finset.mem_singleton] at hb
    subst hb
    obtain ⟨v, hv, hθv⟩ := hvar 0 n w hw
    obtain ⟨b, hb, hvb⟩ := hnS v hv
    by_cases hbS : b ∈ Sl.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hbS
      have h1 := hvar' 0 p.1 v hvb
      rw [hua p hp, hθv] at h1
      obtain ⟨v', hv', hθv'⟩ := hvar p.2 n w h1
      obtain ⟨b', hb', hvb'⟩ := hnS v' hv'
      refine ⟨(renA p.2 b').subst θ, ?_, hθv' ▸ hvar' p.2 b' v' hvb'⟩
      simp only [q₁, B, List.mem_toFinset, List.mem_map, ubody, List.mem_append, List.mem_flatMap]
      exact ⟨_, Or.inr ⟨p, hp, b', (hPl b').2 hb', rfl⟩, rfl⟩
    · refine ⟨(renA 0 b).subst θ, ?_, hθv ▸ hvar' 0 b v hvb⟩
      have hmem : renA 0 b ∈ ubody Pl Sl :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨(hPl b).2 hb,
          decide_eq_true hbS⟩))
      simp only [q₁, B, List.mem_toFinset]
      exact List.mem_map_of_mem hmem
  have hcont : Contained q₁ q := by
    rintro D ⟨τ, hτp, hτn⟩
    by_contra hq
    rw [trueIn_iff_of_neg hn] at hq
    push Not at hq
    let τθ : ℕ → GroundTerm := fun u => (θ u).ground τ
    have hB : ∀ a' ∈ ubody Pl Sl, a'.ground τθ ∈ D := by
      intro a' ha'
      rw [← Atom.ground_subst]
      exact hτp _ (by simp only [q₁, B, List.mem_toFinset]; exact List.mem_map_of_mem ha')
    have hcopy : ∀ p ∈ Sl, (renA 0 p.1).ground τθ ∈ D := by
      intro p hp
      have h1 : n.ground (fun v => τθ (ren p.2 v)) ∈ D := by
        apply hq
        intro a ha
        rw [← renA_ground]
        apply hB
        simp only [ubody, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨p, hp, List.mem_map_of_mem ((hPl a).2 ha)⟩
      rw [← renA_ground] at h1
      have : (renA 0 p.1).ground τθ = (renA p.2 n).ground τθ := by
        simp only [τθ]
        rw [← Atom.ground_subst, ← Atom.ground_subst, hua p hp]
      rw [this]; exact h1
    have h0 : n.ground (fun v => τθ (ren 0 v)) ∈ D := by
      apply hq
      intro a ha
      rw [← renA_ground]
      by_cases haS : a ∈ Sl.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 haS
        exact hcopy p hp
      · apply hB
        simp only [ubody, List.mem_append]
        exact Or.inl (List.mem_map_of_mem (List.mem_filter.2 ⟨(hPl a).2 ha, decide_eq_true haS⟩))
    rw [← renA_ground] at h0
    exact hτn ((uhead n).subst θ) (Finset.mem_singleton_self _) (by rw [Atom.ground_subst]; exact h0)
  have := ((inCQ1HT_iff q).1 hHT).2 q₁ hq₁ hcont
  rcases this with ⟨σ, hσp, hσn⟩ | ⟨a, ha1, ha2⟩
  · right
    refine ⟨σ, fun a ha => ?_, ?_⟩
    · have := hσp a ((hPl a).1 ha)
      simpa [q₁, B] using this
    · have := hσn n (by simp [hn])
      simpa [q₁] using this
  · left
    simp only [q₁, Finset.mem_singleton] at ha2
    subst ha2
    simpa [q₁, B] using ha1

/-! ### The characterisation -/

theorem charact {q : Query} {n : Atom} (hq : q.InCQ1) (hn : q.neg = {n}) {Pl : List Atom}
    (hPl : ∀ a, a ∈ Pl ↔ a ∈ q.pos) {Ul : List Atom} (hUl1 : ∀ a ∈ Ul, a ∈ q.pos)
    (hUl2 : ∀ a ∈ q.pos, CanUnify a n → a ∈ Ul) (d : Atom) :
    q.InCQ1HT ↔ ∀ I : List ℕ, I.Sublist (List.range Ul.length) →
      Good Pl n (I.map fun i => (Ul.getD i d, i + 1)) := by
  constructor
  · intro hHT I hI
    apply good_of_HT hq.1 hn hPl hHT
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hi' : i < Ul.length := List.mem_range.1 (hI.subset hi)
    apply hUl1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact List.getElem_mem hi'
  · intro h
    exact HT_of_closure hq hn (closure_of_good hn hPl hUl1 hUl2 d h)

end Problem
