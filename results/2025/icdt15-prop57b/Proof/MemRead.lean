import Proof.MemFormulas

/-!
# Membership in NP: reading atoms and well-formedness

Facts about a structure that reads (`Spec.ReadsWith`) as an instance:

* `SameS` and `MatchS` express equality of atoms, resp. of an atom of `q₂` renamed by
  `ρ` and an atom of `q₁`, as soon as the guessed relation `F` is the graph of `ρ` on
  variables (`sameS_iff`, `matchS_iff`);
* on clean finite structures, `WFS` is equivalent to `Problem.WellFormed`
  (`wfs_iff`).
-/

namespace Proof.Mem

open FirstOrder Language Structure DescriptiveComplexity Spec Problem

variable {A : Type} [L.Structure A] {ν : A → ℕ}

section Lists

variable {H H' : A → A → Prop} {l l' : List ℕ}

theorem lr_mem (h : ListReads ν H l) {p x : A} (hpx : H p x) :
    IsPos p ∧ IsVar x ∧ l[rank p]? = some (ν x) := (h.1 p x).mp hpx

theorem lr_get (h : ListReads ν H l) {k v : ℕ} (hk : l[k]? = some v) :
    ∃ p x, H p x ∧ rank p = k ∧ ν x = v := by
  obtain ⟨p, x, hpx, hr⟩ := h.2 k (List.getElem?_eq_some_iff.mp hk).1
  have := (lr_mem h hpx).2.2
  rw [hr, hk] at this
  exact ⟨p, x, hpx, hr, (Option.some.inj this).symm⟩

theorem lr_exists_iff (h : ListReads ν H l) (p : A) :
    (∃ x, H p x) ↔ IsPos p ∧ rank p < l.length := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hp, -, he⟩ := lr_mem h hx
    exact ⟨hp, (List.getElem?_eq_some_iff.mp he).1⟩
  · rintro ⟨hp, hlt⟩
    obtain ⟨p', x, hpx, hr⟩ := h.2 _ hlt
    obtain ⟨-, hx, he⟩ := lr_mem h hpx
    rw [hr] at he
    exact ⟨x, (h.1 p x).mpr ⟨hp, hx, he⟩⟩

theorem lr_len_iff (h : ListReads ν H l) (h' : ListReads ν H' l') :
    (∀ p, (∃ x, H p x) ↔ (∃ y, H' p y)) ↔ l.length = l'.length := by
  constructor
  · intro hall
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨p, y, hpy, hr⟩ := h'.2 l.length hlt
      have := (hall p).mpr ⟨y, hpy⟩
      rw [lr_exists_iff h, hr] at this
      exact lt_irrefl _ this.2
    · obtain ⟨p, x, hpx, hr⟩ := h.2 l'.length hlt
      have := (hall p).mp ⟨x, hpx⟩
      rw [lr_exists_iff h', hr] at this
      exact lt_irrefl _ this.2
  · intro heq p
    rw [lr_exists_iff h, lr_exists_iff h', heq]

end Lists

/-! ### Atoms -/

theorem atomReads_unique {a : A} {α β : Atom} (h1 : AtomReads ν a α) (h2 : AtomReads ν a β) :
    α = β := by
  have := atomReads_rn (σ := 1) (τ := 1) h1 h2 (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨r, l⟩ := α
  simpa [rnAtom] using this

theorem atom_ext {α β : Atom} (h1 : α.rel = β.rel) (h2 : α.args = β.args) : α = β := by
  cases α; cases β; simp_all

theorem sameS_iff {a b : A} {α β : Atom} (ha : AtomReads ν a α) (hb : AtomReads ν b β) :
    SameS a b ↔ α = β := by
  constructor
  · rintro ⟨⟨r, hra, hrb⟩, hargs⟩
    refine atom_ext (((ha.1 r).mp hra).2.symm.trans ((hb.1 r).mp hrb).2) ?_
    have harg : Arg b = Arg a := funext₂ fun p x => propext (hargs p x).symm
    have hb' := hb.2.2
    rw [harg] at hb'
    have := listReads_map (σ := 1) ha.2.2 hb' (fun _ _ => rfl)
    simpa using this
  · rintro rfl
    obtain ⟨r, hr⟩ := ha.2.1
    refine ⟨⟨r, hr, (hb.1 r).mpr ((ha.1 r).mp hr)⟩, fun p x => ?_⟩
    rw [ha.2.2.1, hb.2.2.1]

theorem matchS_iff {F : A → A → Prop} {ρ : Equiv.Perm ℕ}
    (hF : ∀ x y, IsVar x → IsVar y → (F x y ↔ ρ (ν x) = ν y)) {a b : A} {α β : Atom}
    (hb : AtomReads ν b β) (ha : AtomReads ν a α) : MatchS F b a ↔ β.rename ρ = α := by
  constructor
  · rintro ⟨⟨r, hrb, hra⟩, h2, h3⟩
    refine atom_ext (((hb.1 r).mp hrb).2.symm.trans ((ha.1 r).mp hra).2) ?_
    apply List.ext_getElem?
    intro k
    rw [rename_args, List.getElem?_map]
    rcases hk : β.args[k]? with _ | v
    · rcases hk' : α.args[k]? with _ | u
      · rfl
      · obtain ⟨p, x, hpx, hr, -⟩ := lr_get ha.2.2 hk'
        obtain ⟨y, hpy⟩ := h3 p x hpx
        have := (lr_mem hb.2.2 hpy).2.2
        rw [hr, hk] at this
        exact absurd this (by simp)
    · obtain ⟨p, y, hpy, hr, hv⟩ := lr_get hb.2.2 hk
      obtain ⟨x, hpx, hfx⟩ := h2 p y hpy
      obtain ⟨-, hx, he⟩ := lr_mem ha.2.2 hpx
      obtain ⟨-, hy, -⟩ := lr_mem hb.2.2 hpy
      rw [hr] at he
      rw [he, ← hv, Option.map_some, (hF y x hy hx).mp hfx]
  · intro he
    have hargs : α.args = β.args.map ρ := by rw [← he]; rfl
    refine ⟨?_, fun p y hpy => ?_, fun p x hpx => ?_⟩
    · obtain ⟨r, hrb⟩ := hb.2.1
      obtain ⟨hr, hνr⟩ := (hb.1 r).mp hrb
      exact ⟨r, hrb, (ha.1 r).mpr ⟨hr, hνr.trans (by rw [← he]; rfl)⟩⟩
    · obtain ⟨hp, hy, hey⟩ := lr_mem hb.2.2 hpy
      have hk : α.args[rank p]? = some (ρ (ν y)) := by rw [hargs, List.getElem?_map, hey]; rfl
      obtain ⟨p', x, hpx, hr, hv⟩ := lr_get ha.2.2 hk
      obtain ⟨-, hx, -⟩ := lr_mem ha.2.2 hpx
      refine ⟨x, (ha.2.2.1 p x).mpr ⟨hp, hx, by rw [hk, hv]⟩, (hF y x hy hx).mpr hv.symm⟩
    · obtain ⟨hp, hx, hex⟩ := lr_mem ha.2.2 hpx
      rw [hargs, List.getElem?_map] at hex
      obtain ⟨w, hw, -⟩ := Option.map_eq_some_iff.mp hex
      obtain ⟨p', y, hpy, hr, hv⟩ := lr_get hb.2.2 hw
      obtain ⟨-, hy, -⟩ := lr_mem hb.2.2 hpy
      exact ⟨y, (hb.2.2.1 p y).mpr ⟨hp, hy, by rw [hw, hv]⟩⟩

/-! ### Ranks on clean structures -/

theorem rank_lt [Finite A] (hc : Clean A) {p q : A} (h : Lt p q) : rank p < rank q := by
  unfold rank
  change Nat.card ({r | IsPos r ∧ Lt r p} : Set A) < Nat.card ({r | IsPos r ∧ Lt r q} : Set A)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine ⟨fun r hr => ⟨hr.1, hc.2.2.1 r p q hr.2 h⟩, fun hsub => ?_⟩
  have := hsub ⟨(hc.1 p q h).1, h⟩
  exact hc.2.1 p this.2

theorem rank_inj [Finite A] (hc : Clean A) {p q : A} (hp : IsPos p) (hq : IsPos q)
    (h : rank p = rank q) : p = q := by
  rcases hc.2.2.2.1 p q hp hq with e | hpq | hqp
  · exact e
  · exact absurd h (rank_lt hc hpq).ne
  · exact absurd h (rank_lt hc hqp).ne'

/-! ### Well-formedness -/

section WF

variable {i : Instance}

theorem nodup_iff [Finite A] (hc : Clean A) (hvar : ∀ x y, IsVar x → IsVar y → ν x = ν y → x = y)
    {H : A → A → Prop} {l : List ℕ} (hl : ListReads ν H l) :
    (∀ p p' x, H p x → H p' x → p = p') ↔ l.Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  constructor
  · intro h j k hj hk e
    obtain ⟨p, x, hpx, hr, hv⟩ := lr_get hl (List.getElem?_eq_getElem hj)
    obtain ⟨p', x', hpx', hr', hv'⟩ := lr_get hl (List.getElem?_eq_getElem hk)
    have hxx : x = x' := hvar x x' (lr_mem hl hpx).2.1 (lr_mem hl hpx').2.1 (by rw [hv, hv', e])
    subst hxx
    rw [← hr, ← hr', h p p' x hpx hpx']
  · intro h p p' x hpx hpx'
    obtain ⟨hp, -, he⟩ := lr_mem hl hpx
    obtain ⟨hp', -, he'⟩ := lr_mem hl hpx'
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp he
    obtain ⟨h1', h2'⟩ := List.getElem?_eq_some_iff.mp he'
    exact rank_inj hc hp hp' (h _ _ h1 h1' (h2.trans h2'.symm))

theorem safe_iff (hvar : ∀ x y, IsVar x → IsVar y → ν x = ν y → x = y)
    {H : A → A → Prop} {l : List ℕ} (hl : ListReads ν H l) {P : A → Prop} {body : List Atom}
    (hb : BodyReads ν P body) :
    (∀ p x, H p x → ∃ a q, P a ∧ Arg a q x) ↔ ∀ v ∈ l, ∃ α ∈ body, v ∈ α.args := by
  constructor
  · intro h v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨p, x, hpx, -, hv⟩ := lr_get hl (List.getElem?_eq_getElem hk)
    obtain ⟨a, q, ha, haq⟩ := h p x hpx
    obtain ⟨α, hα, hr⟩ := hb.1 a ha
    refine ⟨α, hα, ?_⟩
    rw [← hv]
    exact List.mem_of_getElem? (lr_mem hr.2.2 haq).2.2
  · intro h p x hpx
    obtain ⟨-, hx, he⟩ := lr_mem hl hpx
    obtain ⟨α, hα, hmem⟩ := h _ (List.mem_of_getElem? he)
    obtain ⟨a, ha, hr⟩ := hb.2 α hα
    obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hmem
    obtain ⟨q, y, hqy, -, hv⟩ := lr_get hr.2.2 (List.getElem?_eq_getElem hk)
    have : y = x := hvar y x (lr_mem hr.2.2 hqy).2.1 hx (hv.trans hk')
    subst this
    exact ⟨a, q, ha, hqy⟩

theorem wfs_iff [Finite A] (hc : Clean A) (h : ReadsWith ν i) : WFS A ↔ WellFormed i := by
  have hatom : ∀ a, InQ1 a ∨ InQ2 a → ∃ α ∈ i.q1.body ++ i.q2.body, AtomReads ν a α := by
    rintro a (ha | ha)
    · obtain ⟨α, hα, hr⟩ := h.body1.1 a ha
      exact ⟨α, List.mem_append_left _ hα, hr⟩
    · obtain ⟨α, hα, hr⟩ := h.body2.1 a ha
      exact ⟨α, List.mem_append_right _ hα, hr⟩
  have hatom' : ∀ α ∈ i.q1.body ++ i.q2.body, ∃ a, (InQ1 a ∨ InQ2 a) ∧ AtomReads ν a α := by
    intro α hα
    rcases List.mem_append.mp hα with hα | hα
    · obtain ⟨a, ha, hr⟩ := h.body1.2 α hα
      exact ⟨a, Or.inl ha, hr⟩
    · obtain ⟨a, ha, hr⟩ := h.body2.2 α hα
      exact ⟨a, Or.inr ha, hr⟩
  constructor
  · rintro ⟨w1, w2, w3, w4, w5, w6⟩
    refine ⟨(lr_len_iff h.head1 h.head2).mp w1, (nodup_iff hc h.var_inj h.head1).mp w2,
      (nodup_iff hc h.var_inj h.head2).mp w3, (safe_iff h.var_inj h.head1 h.body1).mp w4,
      (safe_iff h.var_inj h.head2 h.body2).mp w5, ?_⟩
    intro α hα β hβ hrel
    obtain ⟨a, ha, hra⟩ := hatom' α hα
    obtain ⟨b, hb, hrb⟩ := hatom' β hβ
    obtain ⟨r, hr⟩ := hra.2.1
    obtain ⟨hrr, hνr⟩ := (hra.1 r).mp hr
    have hr' : RelOf b r := (hrb.1 r).mpr ⟨hrr, hνr.trans hrel⟩
    exact (lr_len_iff hra.2.2 hrb.2.2).mp (w6 a b r ha hb hr hr')
  · rintro ⟨w1, w2, w3, w4, w5, w6⟩
    refine ⟨(lr_len_iff h.head1 h.head2).mpr w1, (nodup_iff hc h.var_inj h.head1).mpr w2,
      (nodup_iff hc h.var_inj h.head2).mpr w3, (safe_iff h.var_inj h.head1 h.body1).mpr w4,
      (safe_iff h.var_inj h.head2 h.body2).mpr w5, ?_⟩
    intro a b r ha hb hra hrb
    obtain ⟨α, hα, ha'⟩ := hatom a ha
    obtain ⟨β, hβ, hb'⟩ := hatom b hb
    refine (lr_len_iff ha'.2.2 hb'.2.2).mpr (w6 α hα β hβ ?_)
    exact ((ha'.1 r).mp hra).2.symm.trans ((hb'.1 r).mp hrb).2

end WF

end Proof.Mem
