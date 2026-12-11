import Spec

/-!
# A relational certificate for `Frame.Holds`

Schedulability is in NP (Theorem 10 of the paper, first half): a schedule is a polynomial
witness. Over finite structures a witness must be given by relations, so we replace the
two schedules `s` and `s'` of `Frame.Holds` by:

* a strict linear order `Lt` on the elements of the bound set, and a map `Tm` from
  operations to bound elements (the time of an operation is the rank of its image);
* a strict linear order `Sl` on the operations (the serial schedule).

`Frame.holds_iff_cert` proves the equivalence.
-/

namespace SchedProof

open Spec

section Rank

variable {α : Type} [Fintype α]

open Classical in
/-- The rank of `x` for a relation `R`: the number of `R`-predecessors of `x`. -/
noncomputable def rk (R : α → α → Prop) (x : α) : ℕ :=
  (Finset.univ.filter (fun z => R z x)).card

variable {R : α → α → Prop} {S : α → Prop}

theorem rk_lt_of_rel (htr : ∀ x y z, R x y → R y z → R x z) (hirr : ∀ x, ¬R x x)
    {x y : α} (h : R x y) : rk R x < rk R y := by
  classical
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [h], by simp [hirr x]⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    convert htr _ _ _ hz h

theorem rk_lt_iff (htr : ∀ x y z, R x y → R y z → R x z) (hirr : ∀ x, ¬R x x)
    (htot : ∀ x y, S x → S y → x ≠ y → R x y ∨ R y x) {x y : α} (hx : S x) (hy : S y) :
    rk R x < rk R y ↔ R x y := by
  refine ⟨fun h => ?_, rk_lt_of_rel htr hirr⟩
  by_contra hn
  rcases eq_or_ne x y with rfl | hne
  · exact lt_irrefl _ h
  · rcases htot x y hx hy hne with h' | h'
    · exact hn h'
    · exact absurd h (not_lt.2 (rk_lt_of_rel htr hirr h').le)

theorem rk_lt_card (hR : ∀ x y, R x y → S x ∧ S y) (hirr : ∀ x, ¬R x x) {x : α}
    (hx : S x) : rk R x < Nat.card {c // S c} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [hx], by simp [hirr x]⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact (hR _ _ hz).1

end Rank

end SchedProof

namespace Spec.Frame

open SchedProof

variable {α : Type} (F : Frame α)

/-- The relational certificate: `Lt` a strict linear order of the bound set `Bd`, `Tm` a
map from operations into `Bd` along which the in-transaction order is increasing and
conflicting operations are separated, `Sl` a strict linear order of the operations that
extends the in-transaction order, is non-interleaving, and orders conflicting operations
as `Lt` orders their times. -/
def Cert (Bd : α → Prop) (Lt Tm Sl : α → α → Prop) : Prop :=
  (∀ c d, Lt c d → Bd c ∧ Bd d) ∧ (∀ c, ¬ Lt c c) ∧
  (∀ c d e, Lt c d → Lt d e → Lt c e) ∧ (∀ c d, Bd c → Bd d → c ≠ d → Lt c d ∨ Lt d c) ∧
  (∀ x, F.op x → ∃ c, Bd c ∧ Tm x c) ∧ (∀ x c d, Tm x c → Tm x d → c = d) ∧
  (∀ x y c d, F.op x → F.op y → F.prec x y → Tm x c → Tm y d → Lt c d) ∧
  (∀ x y c d, F.Conflict x y → Tm x c → Tm y d → c ≠ d) ∧
  (∀ x y, Sl x y → F.op x ∧ F.op y) ∧ (∀ x, ¬ Sl x x) ∧
  (∀ x y z, Sl x y → Sl y z → Sl x z) ∧ (∀ x y, F.op x → F.op y → x ≠ y → Sl x y ∨ Sl y x) ∧
  (∀ x y, F.op x → F.op y → F.prec x y → Sl x y) ∧
  (∀ x x' y, F.op x → F.op x' → F.op y → F.sameTxn x x' → x ≠ x' → ¬ F.sameTxn y x →
      ¬ (Sl x y ∧ Sl y x')) ∧
  (∀ x y c d, F.Conflict x y → Tm x c → Tm y d → (Lt c d ↔ Sl x y))

variable {F}

theorem holds_iff_cert [Finite α] (Bd : α → Prop) (hb : Nat.card {c // Bd c} = F.bound) :
    F.Holds ↔ F.RWOnce ∧ ∃ Lt Tm Sl : α → α → Prop, F.Cert Bd Lt Tm Sl := by
  classical
  have := Fintype.ofFinite α
  constructor
  · rintro ⟨hrw, s, ⟨hs1, hs2⟩, ⟨s', ⟨⟨h1, h2⟩, h3c, h3n⟩, hce⟩, hspan⟩
    refine ⟨hrw, ?_⟩
    have e : {c // Bd c} ≃ Fin F.bound := Finite.equivFinOfCardEq hb
    let Lt : α → α → Prop := fun c d => ∃ (hc : Bd c) (hd : Bd d), e ⟨c, hc⟩ < e ⟨d, hd⟩
    let Tm : α → α → Prop := fun x c => ∃ hc : Bd c, (e ⟨c, hc⟩ : ℕ) = s x
    let Sl : α → α → Prop := fun x y => F.op x ∧ F.op y ∧ s' x < s' y
    refine ⟨Lt, Tm, Sl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro c d ⟨hc, hd, -⟩
      exact ⟨hc, hd⟩
    · rintro c ⟨hc, _, h⟩
      exact lt_irrefl _ h
    · rintro c d f ⟨hc, hd, h⟩ ⟨_, hf, h'⟩
      exact ⟨hc, hf, h.trans h'⟩
    · intro c d hc hd hne
      rcases lt_trichotomy (e ⟨c, hc⟩) (e ⟨d, hd⟩) with h | h | h
      · exact Or.inl ⟨hc, hd, h⟩
      · exact absurd (congrArg Subtype.val (e.injective h)) hne
      · exact Or.inr ⟨hd, hc, h⟩
    · intro x hx
      have hlt : s x < F.bound := by have := hspan x hx; omega
      refine ⟨(e.symm ⟨s x, hlt⟩).1, (e.symm ⟨s x, hlt⟩).2, (e.symm ⟨s x, hlt⟩).2, ?_⟩
      simp
    · rintro x c d ⟨hc, hxc⟩ ⟨hd, hxd⟩
      have : e ⟨c, hc⟩ = e ⟨d, hd⟩ := Fin.ext (hxc.trans hxd.symm)
      exact congrArg Subtype.val (e.injective this)
    · rintro x y c d hx hy hp ⟨hc, hxc⟩ ⟨hd, hyd⟩
      refine ⟨hc, hd, ?_⟩
      rw [Fin.lt_def, hxc, hyd]
      exact hs1 x y hx hy hp
    · rintro x y c d hconf ⟨hc, hxc⟩ ⟨hd, hyd⟩ rfl
      have := hs2 x y hconf
      omega
    · rintro x y ⟨hx, hy, -⟩
      exact ⟨hx, hy⟩
    · rintro x ⟨-, -, h⟩
      exact lt_irrefl _ h
    · rintro x y z ⟨hx, -, h⟩ ⟨-, hz, h'⟩
      exact ⟨hx, hz, h.trans h'⟩
    · intro x y hx hy hne
      rcases h3c x y hx hy hne with h | h
      · exact Or.inl ⟨hx, hy, h⟩
      · exact Or.inr ⟨hy, hx, h⟩
    · intro x y hx hy hp
      exact ⟨hx, hy, h1 x y hx hy hp⟩
    · rintro x x' y hx hx' hy hs hne hny ⟨⟨-, -, a⟩, ⟨-, -, b⟩⟩
      exact h3n x x' y hx hx' hy hs hne hny (a.trans b) ⟨a, b⟩
    · rintro x y c d hconf ⟨hc, hxc⟩ ⟨hd, hyd⟩
      have hce' := hce x y hconf
      unfold Depends at hce'
      constructor
      · rintro ⟨_, _, h⟩
        rw [Fin.lt_def, hxc, hyd] at h
        exact ⟨hconf.1, hconf.2.1, (hce'.1 ⟨hconf, h⟩).2⟩
      · rintro ⟨-, -, h⟩
        refine ⟨hc, hd, ?_⟩
        rw [Fin.lt_def, hxc, hyd]
        exact (hce'.2 ⟨hconf, h⟩).2
  · rintro ⟨hrw, Lt, Tm, Sl, hLtB, hLtirr, hLttr, hLttot, hTmex, hTmfun, hTmprec, hTmconf,
      hSlop, hSlirr, hSltr, hSltot, hSlprec, hSlni, hSlce⟩
    let τ : α → α := fun x => if h : F.op x then Classical.choose (hTmex x h) else x
    have hτ : ∀ x, F.op x → Bd (τ x) ∧ Tm x (τ x) := by
      intro x hx
      simp only [τ, dite_eq_left hx]
      exact Classical.choose_spec (hTmex x hx)
    let s : α → ℕ := fun x => rk Lt (τ x)
    let s' : α → ℕ := rk Sl
    have hs : ∀ x y, F.op x → F.op y → (s x < s y ↔ Lt (τ x) (τ y)) := fun x y hx hy =>
      rk_lt_iff hLttr hLtirr hLttot (hτ x hx).1 (hτ y hy).1
    have hs' : ∀ x y, F.op x → F.op y → (s' x < s' y ↔ Sl x y) := fun x y hx hy =>
      rk_lt_iff (S := F.op) hSltr hSlirr hSltot hx hy
    refine ⟨hrw, s, ⟨?_, ?_⟩, ⟨s', ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro x y hx hy hp
      exact (hs x y hx hy).2 (hTmprec x y _ _ hx hy hp (hτ x hx).2 (hτ y hy).2)
    · intro x y hconf
      have hx := hconf.1
      have hy := hconf.2.1
      have hne := hTmconf x y _ _ hconf (hτ x hx).2 (hτ y hy).2
      rcases hLttot _ _ (hτ x hx).1 (hτ y hy).1 hne with h | h
      · exact Or.inl ((hs x y hx hy).2 h)
      · exact Or.inr ((hs y x hy hx).2 h)
    · intro x y hx hy hp
      exact (hs' x y hx hy).2 (hSlprec x y hx hy hp)
    · intro x y hconf
      have hx := hconf.1
      have hy := hconf.2.1
      have hne : x ≠ y := by
        rintro rfl
        exact hTmconf x x _ _ hconf (hτ x hx).2 (hτ x hx).2 rfl
      rcases hSltot x y hx hy hne with h | h
      · exact Or.inl ((hs' x y hx hy).2 h)
      · exact Or.inr ((hs' y x hy hx).2 h)
    · intro x y hx hy hne
      rcases hSltot x y hx hy hne with h | h
      · exact Or.inl ((hs' x y hx hy).2 h)
      · exact Or.inr ((hs' y x hy hx).2 h)
    · rintro x x' y hx hx' hy hsame hne hny - ⟨a, b⟩
      exact hSlni x x' y hx hx' hy hsame hne hny ⟨(hs' x y hx hy).1 a, (hs' y x' hy hx').1 b⟩
    · intro x y hconf
      have hx := hconf.1
      have hy := hconf.2.1
      unfold Depends
      rw [hs x y hx hy, hs' x y hx hy, hSlce x y _ _ hconf (hτ x hx).2 (hτ y hy).2]
    · intro x hx
      have := rk_lt_card hLtB hLtirr (hτ x hx).1
      rw [hb] at this
      exact this

end Spec.Frame
