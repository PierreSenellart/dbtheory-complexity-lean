import Proof.QueryPM

/-!
# Every PGQext query is definable over the interface
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered Problem

namespace Problem

/-- The result of a query, empty when it is undefined. -/
def Rsel (D : Database) (q : Query) : Set (List ℕ) := {t | ∃ R, q.Denotes D R ∧ t ∈ R}

theorem Rsel_eq {D : Database} {q : Query} {R : Set (List ℕ)} (h : q.Denotes D R) :
    Rsel D q = R := by
  ext t
  exact ⟨fun ⟨R', h', ht⟩ => Query.Denotes.unique h h' ▸ ht, fun ht => ⟨R, h, ht⟩⟩

theorem Rsel_arity {S : List ℕ} {D : Database} (hc : Conforms S D) {q : Query} {n : ℕ}
    (hq : q.HasArity S n) : ∀ t ∈ Rsel D q, t.length = n ∧ ∀ c ∈ t, c ∈ D.adom :=
  fun t ⟨R, hR, ht⟩ => Query.denotes_arity hc hq hR t ht

section Rsel

variable {D : Database}

theorem def_iff_rel (r : ℕ) : (∃ R, (Query.rel r).Denotes D R) ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩

theorem mem_Rsel_rel {r : ℕ} {t : List ℕ} : t ∈ Rsel D (.rel r) ↔ t ∈ D.getD r ∅ := by
  simp only [Rsel, Query.Denotes, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, rfl, h⟩; exact h
  · intro h; exact ⟨_, rfl, h⟩

theorem def_iff_proj (is : List ℕ) (q : Query) :
    (∃ R, (Query.proj is q).Denotes D R) ↔ ∃ R, q.Denotes D R := by
  simp only [Query.Denotes]
  constructor
  · rintro ⟨R, R', h, -⟩; exact ⟨R', h⟩
  · rintro ⟨R', h⟩; exact ⟨_, R', h, rfl⟩

theorem mem_Rsel_proj {is : List ℕ} {q : Query} {u : List ℕ} :
    u ∈ Rsel D (.proj is q) ↔
      ∃ t ∈ Rsel D q, List.Forall₂ (fun i v => 1 ≤ i ∧ t[i - 1]? = some v) is u := by
  simp only [Rsel, Query.Denotes, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, ⟨R', h, rfl⟩, t, ht, hf⟩; exact ⟨t, ⟨R', h, ht⟩, hf⟩
  · rintro ⟨t, ⟨R', h, ht⟩, hf⟩; exact ⟨_, ⟨R', h, rfl⟩, t, ht, hf⟩

theorem def_iff_sel (θ : SelCond) (q : Query) :
    (∃ R, (Query.sel θ q).Denotes D R) ↔ ∃ R, q.Denotes D R := by
  simp only [Query.Denotes]
  constructor
  · rintro ⟨R, R', h, -⟩; exact ⟨R', h⟩
  · rintro ⟨R', h⟩; exact ⟨_, R', h, rfl⟩

theorem mem_Rsel_sel {θ : SelCond} {q : Query} {t : List ℕ} :
    t ∈ Rsel D (.sel θ q) ↔ t ∈ Rsel D q ∧ θ.Sat t := by
  simp only [Rsel, Query.Denotes, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, ⟨R', h, rfl⟩, ht, hs⟩; exact ⟨⟨R', h, ht⟩, hs⟩
  · rintro ⟨⟨R', h, ht⟩, hs⟩; exact ⟨_, ⟨R', h, rfl⟩, ht, hs⟩

theorem def_iff_prod (q q' : Query) :
    (∃ R, (Query.prod q q').Denotes D R) ↔ (∃ R, q.Denotes D R) ∧ ∃ R, q'.Denotes D R := by
  simp only [Query.Denotes]
  constructor
  · rintro ⟨R, R₁, R₂, h₁, h₂, -⟩; exact ⟨⟨R₁, h₁⟩, R₂, h₂⟩
  · rintro ⟨⟨R₁, h₁⟩, R₂, h₂⟩; exact ⟨_, R₁, R₂, h₁, h₂, rfl⟩

theorem mem_Rsel_prod {q q' : Query} {t : List ℕ} :
    t ∈ Rsel D (.prod q q') ↔ ∃ a ∈ Rsel D q, ∃ b ∈ Rsel D q', t = a ++ b := by
  simp only [Rsel, Query.Denotes, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, ⟨R₁, R₂, h₁, h₂, rfl⟩, a, ha, b, hb, rfl⟩
    exact ⟨a, ⟨R₁, h₁, ha⟩, b, ⟨R₂, h₂, hb⟩, rfl⟩
  · rintro ⟨a, ⟨R₁, h₁, ha⟩, b, ⟨R₂, h₂, hb⟩, rfl⟩
    exact ⟨_, ⟨R₁, R₂, h₁, h₂, rfl⟩, a, ha, b, hb, rfl⟩

theorem def_iff_union (q q' : Query) :
    (∃ R, (Query.union q q').Denotes D R) ↔ (∃ R, q.Denotes D R) ∧ ∃ R, q'.Denotes D R := by
  simp only [Query.Denotes]
  constructor
  · rintro ⟨R, R₁, R₂, h₁, h₂, -⟩; exact ⟨⟨R₁, h₁⟩, R₂, h₂⟩
  · rintro ⟨⟨R₁, h₁⟩, R₂, h₂⟩; exact ⟨_, R₁, R₂, h₁, h₂, rfl⟩

theorem mem_Rsel_union {q q' : Query} {t : List ℕ} :
    t ∈ Rsel D (.union q q') ↔ (∃ R, q.Denotes D R) ∧ (∃ R, q'.Denotes D R) ∧
      (t ∈ Rsel D q ∨ t ∈ Rsel D q') := by
  simp only [Rsel, Query.Denotes, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, ⟨R₁, R₂, h₁, h₂, rfl⟩, ht⟩
    exact ⟨⟨R₁, h₁⟩, ⟨R₂, h₂⟩, ht.imp (fun h => ⟨R₁, h₁, h⟩) (fun h => ⟨R₂, h₂, h⟩)⟩
  · rintro ⟨⟨R₁, h₁⟩, ⟨R₂, h₂⟩, ht⟩
    refine ⟨_, ⟨R₁, R₂, h₁, h₂, rfl⟩, ?_⟩
    rcases ht with ⟨R, h, ht⟩ | ⟨R, h, ht⟩
    · exact Or.inl (Query.Denotes.unique h h₁ ▸ ht)
    · exact Or.inr (Query.Denotes.unique h h₂ ▸ ht)

theorem def_iff_diff (q q' : Query) :
    (∃ R, (Query.diff q q').Denotes D R) ↔ (∃ R, q.Denotes D R) ∧ ∃ R, q'.Denotes D R := by
  simp only [Query.Denotes]
  constructor
  · rintro ⟨R, R₁, R₂, h₁, h₂, -⟩; exact ⟨⟨R₁, h₁⟩, R₂, h₂⟩
  · rintro ⟨⟨R₁, h₁⟩, R₂, h₂⟩; exact ⟨_, R₁, R₂, h₁, h₂, rfl⟩

theorem mem_Rsel_diff {q q' : Query} {t : List ℕ} :
    t ∈ Rsel D (.diff q q') ↔ t ∈ Rsel D q ∧ (∃ R, q'.Denotes D R) ∧ t ∉ Rsel D q' := by
  simp only [Rsel, Query.Denotes, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, ⟨R₁, R₂, h₁, h₂, rfl⟩, ht, ht'⟩
    refine ⟨⟨R₁, h₁, ht⟩, ⟨R₂, h₂⟩, ?_⟩
    rintro ⟨R, h, ht''⟩; exact ht' (Query.Denotes.unique h h₂ ▸ ht'')
  · rintro ⟨⟨R₁, h₁, ht⟩, ⟨R₂, h₂⟩, ht'⟩
    exact ⟨_, ⟨R₁, R₂, h₁, h₂, rfl⟩, ht, fun h => ht' ⟨R₂, h₂, h⟩⟩

theorem def_iff_const (c : ℕ) : (∃ R, (Query.const c).Denotes D R) ↔ c ∈ D.adom := by
  simp only [Query.Denotes]
  exact ⟨fun ⟨R, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem mem_Rsel_const {c : ℕ} {t : List ℕ} : t ∈ Rsel D (.const c) ↔ c ∈ D.adom ∧ t = [c] := by
  simp only [Rsel, Query.Denotes, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, ⟨hc, rfl⟩, ht⟩; exact ⟨hc, ht⟩
  · rintro ⟨hc, rfl⟩; exact ⟨_, ⟨hc, rfl⟩, rfl⟩

/-- The view of the six subqueries of a pattern-matching query. -/
def pmView (D : Database) (q₁ q₂ q₃ q₄ q₅ q₆ : Query) : View :=
  ⟨Rsel D q₁, Rsel D q₂, Rsel D q₃, Rsel D q₄, Rsel D q₅, Rsel D q₆⟩

theorem def_iff_pm (kind : ViewKind) (ψ : Pattern) (Ω : List OutItem) (q₁ q₂ q₃ q₄ q₅ q₆ : Query) :
    (∃ R, (Query.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆).Denotes D R) ↔
      ((∃ R, q₁.Denotes D R) ∧ (∃ R, q₂.Denotes D R) ∧ (∃ R, q₃.Denotes D R) ∧
        (∃ R, q₄.Denotes D R) ∧ (∃ R, q₅.Denotes D R) ∧ (∃ R, q₆.Denotes D R)) ∧
      kind.Defined (pmView D q₁ q₂ q₃ q₄ q₅ q₆) := by
  simp only [Query.Denotes]
  constructor
  · rintro ⟨R, R₁, R₂, R₃, R₄, R₅, R₆, h₁, h₂, h₃, h₄, h₅, h₆, hd, -⟩
    refine ⟨⟨⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₅⟩, ⟨_, h₆⟩⟩, ?_⟩
    rwa [pmView, Rsel_eq h₁, Rsel_eq h₂, Rsel_eq h₃, Rsel_eq h₄, Rsel_eq h₅, Rsel_eq h₆]
  · rintro ⟨⟨⟨R₁, h₁⟩, ⟨R₂, h₂⟩, ⟨R₃, h₃⟩, ⟨R₄, h₄⟩, ⟨R₅, h₅⟩, ⟨R₆, h₆⟩⟩, hd⟩
    rw [pmView, Rsel_eq h₁, Rsel_eq h₂, Rsel_eq h₃, Rsel_eq h₄, Rsel_eq h₅, Rsel_eq h₆] at hd
    exact ⟨_, R₁, R₂, R₃, R₄, R₅, R₆, h₁, h₂, h₃, h₄, h₅, h₆, hd, rfl⟩

theorem mem_Rsel_pm {kind : ViewKind} {ψ : Pattern} {Ω : List OutItem} {q₁ q₂ q₃ q₄ q₅ q₆ : Query}
    {t : List ℕ} :
    t ∈ Rsel D (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆) ↔
      (∃ R, (Query.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆).Denotes D R) ∧
        t ∈ outSem (pmView D q₁ q₂ q₃ q₄ q₅ q₆) ψ Ω := by
  constructor
  · rintro ⟨R, hR, ht⟩
    refine ⟨⟨R, hR⟩, ?_⟩
    simp only [Query.Denotes] at hR
    obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, h₁, h₂, h₃, h₄, h₅, h₆, -, rfl⟩ := hR
    rwa [pmView, Rsel_eq h₁, Rsel_eq h₂, Rsel_eq h₃, Rsel_eq h₄, Rsel_eq h₅, Rsel_eq h₆]
  · rintro ⟨⟨R, hR⟩, ht⟩
    refine ⟨R, hR, ?_⟩
    have hR' := hR
    simp only [Query.Denotes] at hR'
    obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆, h₁, h₂, h₃, h₄, h₅, h₆, -, rfl⟩ := hR'
    rwa [pmView, Rsel_eq h₁, Rsel_eq h₂, Rsel_eq h₃, Rsel_eq h₄, Rsel_eq h₅, Rsel_eq h₆] at ht

end Rsel

end Problem

namespace PGQ

variable {L : FirstOrder.Language.{0, 0}} {ι : Type} {M : ι → Ordered.Structure L}
  {C : ι → Prop} {S : List ℕ} (I : Iface M C S)

/-- The relation defined by a query on tuples of elements. -/
def Iface.QRel (q : Query) (n : ℕ) (i : ι) (x : Fin n → Fin (M i).size) : Prop :=
  (∀ j, I.num i (x j)) ∧ I.tv i x ∈ Rsel (I.D i) q

/-- The sentence saying that a query is defined. -/
def Iface.QDef (q : Query) (i : ι) (_ : Empty → Fin (M i).size) : Prop :=
  ∃ R, q.Denotes (I.D i) R

variable {I}

theorem Iface.qDef_of_qRel {q : Query} {n : ℕ} {i : ι} {x : Fin n → Fin (M i).size}
    (h : I.QRel q n i x) (e : Empty → Fin (M i).size) : I.QDef q i e :=
  let ⟨R, hR, _⟩ := h.2; ⟨R, hR⟩

/-! ### Selection conditions -/

theorem Iface.defSel {n : ℕ} : ∀ θ : SelCond, ∃ R : ∀ i, (Fin n → Fin (M i).size) → Prop,
    Def M C R ∧ ∀ i, C i → ∀ x, (∀ j, I.num i (x j)) → (R i x ↔ θ.Sat (I.tv i x))
  | .eq a b => by
    by_cases h : 1 ≤ a ∧ a - 1 < n ∧ 1 ≤ b ∧ b - 1 < n
    · refine ⟨_, I.defEqAt ⟨a - 1, h.2.1⟩ ⟨b - 1, h.2.2.2⟩, fun i _ x hx => ?_⟩
      simp only [SelCond.Sat, Iface.tv, List.getElem?_ofFn, dif_pos h.2.1, dif_pos h.2.2.2]
      constructor
      · rintro ⟨-, -, he⟩; exact ⟨h.1, h.2.2.1, _, rfl, by rw [he]⟩
      · rintro ⟨-, -, v, h1, h2⟩
        exact ⟨hx _, hx _, by rw [Option.some.injEq] at h1 h2; rw [h1, h2]⟩
    · refine ⟨_, Def.bot, fun i _ x hx => ?_⟩
      simp only [SelCond.Sat, false_iff]
      rintro ⟨h1, h2, v, hv1, hv2⟩
      have h3 := (List.getElem?_eq_some_iff.mp hv1).1
      have h4 := (List.getElem?_eq_some_iff.mp hv2).1
      simp only [I.length_tv] at h3 h4
      omega
  | .not θ => by
    obtain ⟨R, hR, hs⟩ := Iface.defSel (n := n) θ
    exact ⟨_, hR.not, fun i hi x hx => by simp only [SelCond.Sat, hs i hi x hx]⟩
  | .or θ θ' => by
    obtain ⟨R, hR, hs⟩ := Iface.defSel (n := n) θ
    obtain ⟨R', hR', hs'⟩ := Iface.defSel (n := n) θ'
    exact ⟨_, hR.or hR', fun i hi x hx => by simp only [SelCond.Sat, hs i hi x hx, hs' i hi x hx]⟩
  | .and θ θ' => by
    obtain ⟨R, hR, hs⟩ := Iface.defSel (n := n) θ
    obtain ⟨R', hR', hs'⟩ := Iface.defSel (n := n) θ'
    exact ⟨_, hR.and hR', fun i hi x hx => by simp only [SelCond.Sat, hs i hi x hx, hs' i hi x hx]⟩

/-! ### The relational operators -/

theorem Iface.defQRel_rel (r n : ℕ) : Def M C (I.QRel (.rel r) n) :=
  (I.defRel r n).congr fun i _ x => by simp only [Iface.QRel, mem_Rsel_rel]; rfl

theorem Iface.defQDef_rel (r : ℕ) : Def M C (I.QDef (.rel r)) :=
  Def.top.congr fun i _ _ => (def_iff_rel r).symm

theorem Iface.defQRel_proj {is : List ℕ} {q : Query} {n' : ℕ} (hq : q.HasArity S n')
    (h : Def M C (I.QRel q n')) : Def M C (I.QRel (.proj is q) is.length) := by
  have hj : ∀ j : Fin is.length, Def M C (fun i (w : Fin is.length ⊕ Fin n' → Fin (M i).size) =>
      ∃ h : 1 ≤ is[j.1] ∧ is[j.1] - 1 < n', I.num i (w (.inl j)) ∧
        I.num i (w (.inr ⟨is[j.1] - 1, h.2⟩)) ∧ I.val i (w (.inl j)) = I.val i (w (.inr ⟨is[j.1] - 1, h.2⟩))) := by
    intro j
    by_cases h : 1 ≤ is[j.1] ∧ is[j.1] - 1 < n'
    · exact (I.defEqAt (Sum.inl j) (Sum.inr ⟨is[j.1] - 1, h.2⟩)).congr fun i _ w =>
        ⟨fun hh => ⟨h, hh⟩, fun ⟨_, hh⟩ => hh⟩
    · exact Def.bot.congr fun i _ w => ⟨False.elim, fun ⟨h', _⟩ => h h'⟩
  refine ((I.defAllNum id).and ((h.relabel Sum.inr).and (Def.finAll hj)).exFin).congr
    fun i hi x => ?_
  simp only [Iface.QRel, mem_Rsel_proj, Function.comp_def, id, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hx, y, ⟨hy, hyR⟩, hp⟩
    refine ⟨hx, _, hyR, List.forall₂_iff_get.mpr ⟨by simp [I.length_tv], fun j h1 h2 => ?_⟩⟩
    obtain ⟨hh, -, -, he⟩ := hp ⟨j, h1⟩
    refine ⟨hh.1, ?_⟩
    simp only [List.get_eq_getElem, Iface.tv, List.getElem?_ofFn, List.getElem_ofFn]
    rw [dif_pos hh.2, he]
  · rintro ⟨hx, t, ht, hf⟩
    obtain ⟨hl, had⟩ := Rsel_arity (I.conf i hi) hq t ht
    obtain ⟨y, hy, rfl⟩ := I.exists_rep' hi hl had
    refine ⟨hx, y, ⟨hy, ht⟩, fun j => ?_⟩
    obtain ⟨-, hf⟩ := List.forall₂_iff_get.mp hf
    obtain ⟨h1, h2⟩ := hf j.1 j.2 (by simp [I.length_tv])
    simp only [List.get_eq_getElem, Iface.tv, List.getElem?_ofFn, List.getElem_ofFn] at h1 h2
    split_ifs at h2 with hlt
    · exact ⟨⟨h1, hlt⟩, hx j, hy _, (Option.some.inj h2).symm⟩

theorem Iface.defQDef_proj (is : List ℕ) {q : Query} (h : Def M C (I.QDef q)) :
    Def M C (I.QDef (.proj is q)) :=
  h.congr fun i _ _ => (def_iff_proj is q).symm

theorem Iface.defQRel_sel (θ : SelCond) {q : Query} {n : ℕ} (h : Def M C (I.QRel q n)) :
    Def M C (I.QRel (.sel θ q) n) := by
  obtain ⟨R, hR, hs⟩ := I.defSel (n := n) θ
  refine (h.and hR).congr fun i hi x => ?_
  simp only [Iface.QRel, mem_Rsel_sel]
  constructor
  · rintro ⟨⟨hx, ht⟩, hr⟩; exact ⟨hx, ht, (hs i hi x hx).mp hr⟩
  · rintro ⟨hx, ht, hr⟩; exact ⟨⟨hx, ht⟩, (hs i hi x hx).mpr hr⟩

theorem Iface.defQDef_sel (θ : SelCond) {q : Query} (h : Def M C (I.QDef q)) :
    Def M C (I.QDef (.sel θ q)) :=
  h.congr fun i _ _ => (def_iff_sel θ q).symm

theorem Iface.tv_add (i : ι) {a b : ℕ} (x : Fin (a + b) → Fin (M i).size) :
    I.tv i x = I.tv i (fun j => x (Fin.castAdd b j)) ++ I.tv i (fun j => x (Fin.natAdd a j)) := by
  simp only [Iface.tv]; rw [List.ofFn_add]; rfl

theorem Iface.defQRel_prod {q q' : Query} {a b : ℕ} (hq : q.HasArity S a) (hq' : q'.HasArity S b)
    (h : Def M C (I.QRel q a)) (h' : Def M C (I.QRel q' b)) :
    Def M C (I.QRel (.prod q q') (a + b)) := by
  refine ((h.relabel (Fin.castAdd b)).and (h'.relabel (Fin.natAdd a))).congr fun i hi x => ?_
  simp only [Iface.QRel, mem_Rsel_prod, Function.comp_def]
  constructor
  · rintro ⟨⟨hx1, h1⟩, hx2, h2⟩
    refine ⟨fun j => ?_, _, h1, _, h2, I.tv_add i x⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact hx1 j
    · exact hx2 j
  · rintro ⟨hx, a', ha, b', hb, he⟩
    rw [I.tv_add] at he
    have hl := (Rsel_arity (I.conf i hi) hq a' ha).1
    have := List.append_inj he (by rw [I.length_tv, hl])
    exact ⟨⟨fun j => hx _, this.1 ▸ ha⟩, fun j => hx _, this.2 ▸ hb⟩

theorem Iface.defQDef_prod {q q' : Query} (h : Def M C (I.QDef q)) (h' : Def M C (I.QDef q')) :
    Def M C (I.QDef (.prod q q')) :=
  (h.and h').congr fun i _ _ => (def_iff_prod q q').symm

theorem Iface.defQRel_union {q q' : Query} {n : ℕ} (hd : Def M C (I.QDef q))
    (hd' : Def M C (I.QDef q')) (h : Def M C (I.QRel q n)) (h' : Def M C (I.QRel q' n)) :
    Def M C (I.QRel (.union q q') n) := by
  refine ((hd.relabel (Empty.elim : Empty → Fin n)).and ((hd'.relabel (Empty.elim : Empty → Fin n)).and
    (h.or h'))).congr fun i hi x => ?_
  simp only [Iface.QRel, Iface.QDef, mem_Rsel_union]
  tauto

theorem Iface.defQDef_union {q q' : Query} (h : Def M C (I.QDef q)) (h' : Def M C (I.QDef q')) :
    Def M C (I.QDef (.union q q')) :=
  (h.and h').congr fun i _ _ => (def_iff_union q q').symm

theorem Iface.defQRel_diff {q q' : Query} {n : ℕ} (hd' : Def M C (I.QDef q'))
    (h : Def M C (I.QRel q n)) (h' : Def M C (I.QRel q' n)) :
    Def M C (I.QRel (.diff q q') n) := by
  refine (h.and ((hd'.relabel (Empty.elim : Empty → Fin n)).and h'.not)).congr fun i hi x => ?_
  simp only [Iface.QRel, Iface.QDef, mem_Rsel_diff]
  tauto

theorem Iface.defQDef_diff {q q' : Query} (h : Def M C (I.QDef q)) (h' : Def M C (I.QDef q')) :
    Def M C (I.QDef (.diff q q')) :=
  (h.and h').congr fun i _ _ => (def_iff_diff q q').symm

theorem Iface.defQRel_const (c : ℕ) : Def M C (I.QRel (.const c) 1) := by
  refine (I.defConstAt c (0 : Fin 1)).congr fun i hi x => ?_
  simp only [Iface.QRel, mem_Rsel_const, Iface.tv, List.ofFn_succ, List.ofFn_zero,
    List.cons.injEq, and_true, Fin.forall_fin_one]
  constructor
  · rintro ⟨hx, rfl⟩; exact ⟨hx, I.val_adom i hi _ hx, rfl⟩
  · rintro ⟨hx, -, he⟩; exact ⟨hx, he⟩

theorem Iface.defQDef_const (c : ℕ) : Def M C (I.QDef (.const c)) := by
  refine (Def.exTuples (β := Fin 1) (I.defConstAt c 0)).congr fun i hi _ => ?_
  rw [Iface.QDef, def_iff_const]
  constructor
  · rintro ⟨w, hw, rfl⟩; exact I.val_adom i hi _ hw
  · intro h
    obtain ⟨p, hp, rfl⟩ := I.adom_rep i hi c h
    exact ⟨fun _ => p, hp, rfl⟩

/-! ### Pattern matching -/

theorem Iface.mem_outSem_iff {k B : ℕ} {G : ι → View} (VD : ViewDef I G k) (hk1 : 1 ≤ k)
    {ψ : Pattern} (hwf : ψ.WF) (hB : ∀ x ∈ ψ.fv, x < B) (Ω : List OutItem)
    {i : ι} (hi : C i) {n : ℕ} (x : Fin n → Fin (M i).size) (hx : ∀ j, I.num i (x j)) :
    I.tv i x ∈ outSem (G i) ψ Ω ↔
      ∃ v : PV k B → Fin (M i).size, I.PatRel G ψ i v ∧ I.OutP G ψ.fv Ω 0 i x v := by
  constructor
  · rintro ⟨s, t, μ, hm, hout⟩
    obtain ⟨hs, ht, hdom, hval⟩ := Pattern.mem_sem hwf hm
    obtain ⟨hls, hads⟩ := VD.arN i hi s hs
    obtain ⟨hlt, hadt⟩ := VD.arN i hi t ht
    obtain ⟨a, ha, rfl⟩ := I.exists_rep' hi hls hads
    obtain ⟨b, hb, rfl⟩ := I.exists_rep' hi hlt hadt
    obtain ⟨y, hy, hmu⟩ := I.exists_vars hi hB hdom (fun x l hl => by
      rcases hval x l hl with h | h
      · exact VD.arN i hi l h
      · exact VD.arE i hi l h) a b
    refine ⟨Sum.elim (Sum.elim a b) y, ⟨⟨ha, hb, hy⟩, ?_⟩, ?_⟩
    · change (I.tv i a, I.tv i b, _) ∈ _
      rw [hmu]; exact hm
    · rw [Iface.outP_iff VD hk1 hi x hx _ hy, hmu, List.drop_zero]
      exact hout
  · rintro ⟨v, ⟨hg, hm⟩, hout⟩
    refine ⟨_, _, _, hm, ?_⟩
    rw [Iface.outP_iff VD hk1 hi x hx _ hg.2.2, List.drop_zero] at hout
    exact hout

theorem viewKind_defined_iff {kind : ViewKind} {k : ℕ} (hk1 : 1 ≤ k) (hku : kind = .unary → k = 1)
    {G : View} (har : (∀ t ∈ G.N, t.length = k) ∧ (∀ t ∈ G.E, t.length = k) ∧
      (∀ t ∈ G.src, t.length = 2 * k) ∧ (∀ t ∈ G.tgt, t.length = 2 * k) ∧
      (∀ t ∈ G.lab, t.length = k + 1) ∧ (∀ t ∈ G.prop, t.length = k + 2)) :
    kind.Defined G ↔ G.ValidNA := by
  cases kind with
  | unary =>
    have := hku rfl; subst this
    simp only [ViewKind.Defined, View.valid_iff]
    exact ⟨fun h => h.2, fun h => ⟨har, h⟩⟩
  | ext =>
    simp only [ViewKind.Defined, View.valid_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.2, fun h => ⟨k, hk1, har, h⟩⟩

theorem Iface.defPM {kind : ViewKind} {ψ : Pattern} {Ω : List OutItem}
    {q₁ q₂ q₃ q₄ q₅ q₆ : Query} {k : ℕ} (hk1 : 1 ≤ k) (hku : kind = .unary → k = 1)
    (a₁ : q₁.HasArity S k) (a₂ : q₂.HasArity S k) (a₃ : q₃.HasArity S (2 * k))
    (a₄ : q₄.HasArity S (2 * k)) (a₅ : q₅.HasArity S (k + 1)) (a₆ : q₆.HasArity S (k + 2))
    (hwf : ψ.WF)
    (r₁ : Def M C (I.QRel q₁ k)) (r₂ : Def M C (I.QRel q₂ k)) (r₃ : Def M C (I.QRel q₃ (2 * k)))
    (r₄ : Def M C (I.QRel q₄ (2 * k))) (r₅ : Def M C (I.QRel q₅ (k + 1)))
    (r₆ : Def M C (I.QRel q₆ (k + 2)))
    (d₁ : Def M C (I.QDef q₁)) (d₂ : Def M C (I.QDef q₂)) (d₃ : Def M C (I.QDef q₃))
    (d₄ : Def M C (I.QDef q₄)) (d₅ : Def M C (I.QDef q₅)) (d₆ : Def M C (I.QDef q₆)) :
    Def M C (I.QDef (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆)) ∧
      ∀ n, Def M C (I.QRel (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆) n) := by
  let G : ι → View := fun i => pmView (I.D i) q₁ q₂ q₃ q₄ q₅ q₆
  have VD : ViewDef I G k :=
    { dN := r₁, dE := r₂, dSrc := r₃, dTgt := r₄, dLab := r₅, dProp := r₆
      arN := fun i hi => Rsel_arity (I.conf i hi) a₁
      arE := fun i hi => Rsel_arity (I.conf i hi) a₂
      arSrc := fun i hi => Rsel_arity (I.conf i hi) a₃
      arTgt := fun i hi => Rsel_arity (I.conf i hi) a₄
      arLab := fun i hi => Rsel_arity (I.conf i hi) a₅
      arProp := fun i hi => Rsel_arity (I.conf i hi) a₆ }
  have hdef : ∀ i, C i → (kind.Defined (G i) ↔ (G i).ValidNA) := fun i hi =>
    viewKind_defined_iff hk1 hku ⟨fun t ht => (VD.arN i hi t ht).1, fun t ht => (VD.arE i hi t ht).1,
      fun t ht => (VD.arSrc i hi t ht).1, fun t ht => (VD.arTgt i hi t ht).1,
      fun t ht => (VD.arLab i hi t ht).1, fun t ht => (VD.arProp i hi t ht).1⟩
  have hD : Def M C (I.QDef (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆)) :=
    ((d₁.and (d₂.and (d₃.and (d₄.and (d₅.and d₆))))).and (Iface.defValidNA VD)).congr
      fun i hi _ => by
        simp only [Iface.QDef]
        rw [def_iff_pm, hdef i hi]
  refine ⟨hD, fun n => ?_⟩
  let B := ψ.vars.sup id + 1
  have hB : ∀ x ∈ ψ.vars, x < B := fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have hBf : ∀ x ∈ ψ.fv, x < B := fun x hx => hB x (Pattern.fv_subset_vars ψ hx)
  have hP := (I.defPat (B := B) VD ψ hwf hB).relabel (Sum.inr : PV k B → Fin n ⊕ PV k B)
  have hO := I.defOutP (B := B) VD (n := n) ψ.fv Ω 0
  refine ((I.defAllNum id).and ((hD.relabel (Empty.elim : Empty → Fin n)).and
    (hP.and hO).exFintype)).congr fun i hi x => ?_
  simp only [Iface.QRel, mem_Rsel_pm, id, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hx, hd, v, hp, ho⟩
    refine ⟨hx, hd, ?_⟩
    rw [Iface.mem_outSem_iff VD hk1 hwf hBf Ω hi x hx]
    exact ⟨v, hp, ho⟩
  · rintro ⟨hx, hd, ho⟩
    rw [Iface.mem_outSem_iff VD hk1 hwf hBf Ω hi x hx] at ho
    obtain ⟨v, hp, ho⟩ := ho
    exact ⟨hx, hd, v, hp, ho⟩

/-! ### The main induction -/

/-- **Every well-formed query is definable over the interface**, together with its
definedness. -/
theorem Iface.defQuery : ∀ (q : Query) (n : ℕ), q.HasArity S n →
    Def M C (I.QRel q n) ∧ Def M C (I.QDef q)
  | .rel r, n, h => ⟨I.defQRel_rel r n, I.defQDef_rel r⟩
  | .proj is q, n, h => by
    simp only [Query.HasArity] at h
    obtain ⟨⟨n', hn'⟩, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Iface.defQuery q n' hn'
    exact ⟨I.defQRel_proj hn' h1, I.defQDef_proj is h2⟩
  | .sel θ q, n, h => by
    simp only [Query.HasArity] at h
    obtain ⟨h1, h2⟩ := Iface.defQuery q n h
    exact ⟨I.defQRel_sel θ h1, I.defQDef_sel θ h2⟩
  | .prod q q', n, h => by
    simp only [Query.HasArity] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Iface.defQuery q a ha
    obtain ⟨h1', h2'⟩ := Iface.defQuery q' b hb
    exact ⟨I.defQRel_prod ha hb h1 h1', I.defQDef_prod h2 h2'⟩
  | .union q q', n, h => by
    simp only [Query.HasArity] at h
    obtain ⟨h1, h2⟩ := Iface.defQuery q n h.1
    obtain ⟨h1', h2'⟩ := Iface.defQuery q' n h.2
    exact ⟨I.defQRel_union h2 h2' h1 h1', I.defQDef_union h2 h2'⟩
  | .diff q q', n, h => by
    simp only [Query.HasArity] at h
    obtain ⟨h1, h2⟩ := Iface.defQuery q n h.1
    obtain ⟨h1', h2'⟩ := Iface.defQuery q' n h.2
    exact ⟨I.defQRel_diff h2' h1 h1', I.defQDef_diff h2 h2'⟩
  | .const c, n, h => by
    simp only [Query.HasArity] at h
    subst h
    exact ⟨I.defQRel_const c, I.defQDef_const c⟩
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, n, h => by
    simp only [Query.HasArity] at h
    obtain ⟨k, hk1, hku, a₁, a₂, a₃, a₄, a₅, a₆, hwf, -, -⟩ := h
    obtain ⟨r₁, d₁⟩ := Iface.defQuery q₁ k a₁
    obtain ⟨r₂, d₂⟩ := Iface.defQuery q₂ k a₂
    obtain ⟨r₃, d₃⟩ := Iface.defQuery q₃ _ a₃
    obtain ⟨r₄, d₄⟩ := Iface.defQuery q₄ _ a₄
    obtain ⟨r₅, d₅⟩ := Iface.defQuery q₅ _ a₅
    obtain ⟨r₆, d₆⟩ := Iface.defQuery q₆ _ a₆
    obtain ⟨hD, hR⟩ := I.defPM hk1 hku a₁ a₂ a₃ a₄ a₅ a₆ hwf r₁ r₂ r₃ r₄ r₅ r₆ d₁ d₂ d₃ d₄ d₅ d₆
    exact ⟨hR n, hD⟩

end PGQ
