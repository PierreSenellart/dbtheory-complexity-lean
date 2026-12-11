import Proof.Generic
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# The database built from a list of triples

Triples `(c, v, s)` stand for an occurrence of the monotone variable `v` in the clause `c`, whose
sign is `s`. Each variable `u` of `q` gets a category `cat u = (C, V, S)`; the value of `u` under
the triple `t` records the components of `t` selected by its category.
-/

namespace Proof

open Problem

abbrev Trip := ℕ × ℕ × ℕ

def code (b : Bool × Bool × Bool) (t : Trip) : ℕ :=
  Nat.pair (if b.1 then t.1 + 1 else 0)
    (Nat.pair (if b.2.1 then t.2.1 + 1 else 0) (if b.2.2 then t.2.2 + 1 else 0))

theorem code_eq_iff {b : Bool × Bool × Bool} {t t' : Trip} :
    code b t = code b t' ↔ (b.1 = true → t.1 = t'.1) ∧ (b.2.1 = true → t.2.1 = t'.2.1) ∧
      (b.2.2 = true → t.2.2 = t'.2.2) := by
  obtain ⟨b1, b2, b3⟩ := b
  cases b1 <;> cases b2 <;> cases b3 <;> simp [code, Nat.pair_eq_pair]

structure Setup (keys : KeySpec) (q : Query) where
  F : Atom
  G : Atom
  hF : F ∈ q
  hG : G ∈ q
  hFG : F.rel ≠ G.rel
  cat : ℕ → Bool × Bool × Bool
  keyF_C : ∀ y ∈ keyVars keys F, (cat y).1 = false
  keyF_S : ∀ y ∈ keyVars keys F, (cat y).2.2 = false
  keyF_V : ∃ y ∈ keyVars keys F, (cat y).2.1 = true
  argsF_C : ∀ u ∈ F.args, (cat u).1 = false
  argsF_S : ∃ u ∈ F.args, (cat u).2.2 = true
  keyG_V : ∀ y ∈ keyVars keys G, (cat y).2.1 = false
  keyG_C : ∃ y ∈ keyVars keys G, (cat y).1 = true
  argsG_V : ∃ u ∈ G.args, (cat u).2.1 = true
  argsG_S : ∃ u ∈ G.args, (cat u).2.2 = true
  clos_C : ∀ H ∈ q, (∀ y ∈ keyVars keys H, (cat y).1 = false) → ∀ u ∈ H.args, (cat u).1 = false
  clos_V : ∀ H ∈ q, H ≠ G → (∀ y ∈ keyVars keys H, (cat y).2.1 = false) →
    ∀ u ∈ H.args, (cat u).2.1 = false
  clos_S : ∀ H ∈ q, H ≠ F → (∀ y ∈ keyVars keys H, (cat y).2.2 = false) →
    ∀ u ∈ H.args, (cat u).2.2 = false
  pathS : ∃ x ∈ F.args, ∃ y ∈ G.args, (cat x).2.2 = true ∧
    Relation.ReflTransGen (Adj q (fun v => (cat v).2.2 = true)) x y
  pathV : ∃ x ∈ G.args, ∃ y ∈ F.args, (cat x).2.1 = true ∧
    Relation.ReflTransGen (Adj q (fun v => (cat v).2.1 = true)) x y

namespace Setup

variable {keys : KeySpec} {q : Query} (S : Setup keys q)

def θ (t : Trip) (u : ℕ) : ℕ := code (S.cat u) t

def ann (M : ℕ) (a : Atom) : ℕ := if a.rel = S.F.rel then M else 1

def factsRaw (M : ℕ) (T : List Trip) : List (ℕ × List ℕ × ℕ) :=
  T.flatMap fun t => q.map fun a => (a.rel, a.args.map (S.θ t), S.ann M a)

def db (M : ℕ) (T : List Trip) : Instance :=
  ⟨(S.factsRaw M T).eraseDupsBy (fun a b => decide (a = b))⟩

theorem mem_db_facts {M : ℕ} {T : List Trip} {f : ℕ × List ℕ × ℕ} :
    f ∈ (S.db M T).facts ↔ ∃ t ∈ T, ∃ a ∈ q, f = (a.rel, a.args.map (S.θ t), S.ann M a) := by
  unfold db factsRaw
  rw [List.mem_eraseDupsBy_eq, List.mem_flatMap]
  simp only [List.mem_map]
  constructor
  · rintro ⟨t, ht, a, ha, rfl⟩
    exact ⟨t, ht, a, ha, rfl⟩
  · rintro ⟨t, ht, a, ha, rfl⟩
    exact ⟨t, ht, a, ha, rfl⟩

def InDB (T : List Trip) (R : ℕ) (tup : List ℕ) : Prop :=
  ∃ t ∈ T, ∃ a ∈ q, a.rel = R ∧ tup = a.args.map (S.θ t)

theorem lookup_getD {l : List ((ℕ × List ℕ) × ℕ)} {k : ℕ × List ℕ} {v : ℕ}
    (hv : ∀ p ∈ l, p.1 = k → p.2 = v) :
    (l.lookup k).getD 0 = if ∃ p ∈ l, p.1 = k then v else 0 := by
  classical
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨k', n⟩ := p
    rw [List.lookup_cons]
    by_cases hk : k = k'
    · subst hk
      have := hv _ List.mem_cons_self rfl
      simp only at this
      simp [this]
    · have hb : (k == k') = false := by simpa using hk
      rw [hb]
      simp only
      rw [ih (fun p hp => hv p (List.mem_cons_of_mem _ hp))]
      have : (∃ p ∈ (k', n) :: l, p.1 = k) ↔ ∃ p ∈ l, p.1 = k := by
        constructor
        · rintro ⟨p, hp, hpk⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · exact absurd hpk.symm hk
          · exact ⟨p, hp, hpk⟩
        · rintro ⟨p, hp, hpk⟩
          exact ⟨p, List.mem_cons_of_mem _ hp, hpk⟩
      simp only [this]

theorem toDB_eq (M : ℕ) (T : List Trip) (R : ℕ) (tup : List ℕ) :
    (S.db M T).toDB R tup = by
      classical
      exact if S.InDB T R tup then (if R = S.F.rel then M else 1) else 0 := by
  classical
  unfold Instance.toDB
  rw [lookup_getD (v := if R = S.F.rel then M else 1)]
  · congr 1
    apply propext
    constructor
    · rintro ⟨p, hp, hk⟩
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, ht, a, ha, rfl⟩ := (S.mem_db_facts (M := M)).1 hf
      simp only [Prod.mk.injEq] at hk
      exact ⟨t, ht, a, ha, hk.1, hk.2.symm⟩
    · rintro ⟨t, ht, a, ha, hR, htup⟩
      exact ⟨_, List.mem_map_of_mem ((S.mem_db_facts (M := M)).2 ⟨t, ht, a, ha, rfl⟩),
        by simp [hR, htup]⟩
  · intro p hp hpk
    simp only [List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    obtain ⟨t, ht, a, ha, rfl⟩ := (S.mem_db_facts (M := M)).1 hf
    simp only [Prod.mk.injEq] at hpk
    simp only [ann, hpk.1]

theorem toDB_ne_zero {M : ℕ} (hM : 1 ≤ M) {T : List Trip} {R : ℕ} {tup : List ℕ} :
    (S.db M T).toDB R tup ≠ 0 ↔ S.InDB T R tup := by
  classical
  rw [toDB_eq]
  by_cases h : S.InDB T R tup
  · simp only [h, if_true, iff_true]
    split_ifs <;> omega
  · simp [h]

theorem inDB_atom (sjf : q.SelfJoinFree) {T : List Trip} {H : Atom} (hH : H ∈ q)
    {tup : List ℕ} : S.InDB T H.rel tup ↔ ∃ t ∈ T, tup = H.args.map (S.θ t) := by
  constructor
  · rintro ⟨t, ht, a, ha, hr, rfl⟩
    rw [rel_inj sjf ha hH hr]
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, H, hH, rfl, rfl⟩

theorem wellTyped {M : ℕ} (hM : 1 ≤ M) (T : List Trip) : WellTyped q (S.db M T).toDB := by
  intro R tup h
  obtain ⟨t, _, a, ha, rfl, rfl⟩ := (S.toDB_ne_zero hM).1 h
  exact ⟨a, ha, rfl, by simp⟩

theorem θ_eq_iff {t t' : Trip} {u : ℕ} :
    S.θ t u = S.θ t' u ↔ ((S.cat u).1 = true → t.1 = t'.1) ∧
      ((S.cat u).2.1 = true → t.2.1 = t'.2.1) ∧ ((S.cat u).2.2 = true → t.2.2 = t'.2.2) :=
  code_eq_iff

theorem map_θ_eq_iff {t t' : Trip} {l : List ℕ} :
    l.map (S.θ t) = l.map (S.θ t') ↔ ∀ u ∈ l, S.θ t u = S.θ t' u :=
  List.map_inj_left

theorem take_map_θ (H : Atom) (t : Trip) :
    (H.args.map (S.θ t)).take (keys H.rel) = (keyVars keys H).map (S.θ t) := by
  unfold keyVars
  rw [List.map_take]

theorem key_eq_iff {H : Atom} {t t' : Trip} :
    (H.args.map (S.θ t)).take (keys H.rel) = (H.args.map (S.θ t')).take (keys H.rel) ↔
      ∀ y ∈ keyVars keys H, S.θ t y = S.θ t' y := by
  rw [take_map_θ, take_map_θ, map_θ_eq_iff]

/-- Two triples agreeing on the components selected by the key of an atom other than `F`
and `G` agree on all of its variables. -/
theorem args_of_key {H : Atom} (hH : H ∈ q) (hHF : H ≠ S.F) (hHG : H ≠ S.G) {t t' : Trip}
    (hk : ∀ y ∈ keyVars keys H, S.θ t y = S.θ t' y) : ∀ u ∈ H.args, S.θ t u = S.θ t' u := by
  intro u hu
  rw [θ_eq_iff]
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · by_contra hne
    have := S.clos_C H hH (fun y hy => by
      by_contra hy'
      simp only [Bool.not_eq_false] at hy'
      exact hne ((S.θ_eq_iff.1 (hk y hy)).1 hy')) u hu
    rw [hc] at this
    exact absurd this (by simp)
  · by_contra hne
    have := S.clos_V H hH hHG (fun y hy => by
      by_contra hy'
      simp only [Bool.not_eq_false] at hy'
      exact hne ((S.θ_eq_iff.1 (hk y hy)).2.1 hy')) u hu
    rw [hc] at this
    exact absurd this (by simp)
  · by_contra hne
    have := S.clos_S H hH hHF (fun y hy => by
      by_contra hy'
      simp only [Bool.not_eq_false] at hy'
      exact hne ((S.θ_eq_iff.1 (hk y hy)).2.2 hy')) u hu
    rw [hc] at this
    exact absurd this (by simp)

/-- The tuple of `F` under `t` determines `t.2.1` and `t.2.2`. -/
theorem F_determines {t t' : Trip} (h : ∀ u ∈ S.F.args, S.θ t u = S.θ t' u) :
    t.2.1 = t'.2.1 ∧ t.2.2 = t'.2.2 := by
  obtain ⟨y, hy, hyv⟩ := S.keyF_V
  obtain ⟨u, hu, hus⟩ := S.argsF_S
  exact ⟨(S.θ_eq_iff.1 (h y (keyVars_sub_args hy))).2.1 hyv, (S.θ_eq_iff.1 (h u hu)).2.2 hus⟩

theorem F_of {t t' : Trip} (hv : t.2.1 = t'.2.1) (hs : t.2.2 = t'.2.2) :
    ∀ u ∈ S.F.args, S.θ t u = S.θ t' u := by
  intro u hu
  rw [θ_eq_iff]
  refine ⟨fun hc => ?_, fun _ => hv, fun _ => hs⟩
  rw [S.argsF_C u hu] at hc
  exact absurd hc (by simp)

theorem keyF_of {t t' : Trip} (hv : t.2.1 = t'.2.1) :
    ∀ y ∈ keyVars keys S.F, S.θ t y = S.θ t' y := by
  intro y hy
  rw [θ_eq_iff]
  refine ⟨fun hc => ?_, fun _ => hv, fun hc => ?_⟩
  · rw [S.keyF_C y hy] at hc
    exact absurd hc (by simp)
  · rw [S.keyF_S y hy] at hc
    exact absurd hc (by simp)

theorem keyF_determines {t t' : Trip} (h : ∀ y ∈ keyVars keys S.F, S.θ t y = S.θ t' y) :
    t.2.1 = t'.2.1 := by
  obtain ⟨y, hy, hyv⟩ := S.keyF_V
  exact (S.θ_eq_iff.1 (h y hy)).2.1 hyv

theorem G_determines {t t' : Trip} (h : ∀ u ∈ S.G.args, S.θ t u = S.θ t' u) :
    t.2.1 = t'.2.1 ∧ t.2.2 = t'.2.2 := by
  obtain ⟨y, hy, hyv⟩ := S.argsG_V
  obtain ⟨u, hu, hus⟩ := S.argsG_S
  exact ⟨(S.θ_eq_iff.1 (h y hy)).2.1 hyv, (S.θ_eq_iff.1 (h u hu)).2.2 hus⟩

theorem keyG_determines {t t' : Trip} (h : ∀ y ∈ keyVars keys S.G, S.θ t y = S.θ t' y) :
    t.1 = t'.1 := by
  obtain ⟨y, hy, hyc⟩ := S.keyG_C
  exact (S.θ_eq_iff.1 (h y hy)).1 hyc

theorem keyG_of {t t' : Trip} (hc : t.1 = t'.1) (hs : t.2.2 = t'.2.2) :
    ∀ y ∈ keyVars keys S.G, S.θ t y = S.θ t' y := by
  intro y hy
  rw [θ_eq_iff]
  refine ⟨fun _ => hc, fun h => ?_, fun _ => hs⟩
  rw [S.keyG_V y hy] at h
  exact absurd h (by simp)

/-- Agreement propagates along paths of variables of a category. -/
theorem chain {T : List Trip} {μ : ℕ → ℕ} (c : ℕ → Prop) (π : Trip → ℕ)
    (hθ : ∀ t t' u, c u → S.θ t u = S.θ t' u → π t = π t')
    (hlab : ∀ H ∈ q, ∃ t ∈ T, ∀ u ∈ H.args, μ u = S.θ t u)
    {x y : ℕ} (h : Relation.ReflTransGen (Adj q c) x y) (hcx : c x) {tA : Trip}
    (hA : μ x = S.θ tA x) : ∀ tB, μ y = S.θ tB y → π tA = π tB := by
  induction h with
  | refl => exact fun tB hB => hθ _ _ _ hcx (hA.symm.trans hB)
  | @tail b c' _ hbc ih =>
    intro tB hB
    obtain ⟨_, hc', a, ha, hb, hc⟩ := hbc
    obtain ⟨ta, _, hta⟩ := hlab a ha
    rw [ih ta (hta b hb)]
    exact hθ _ _ _ hc' ((hta c' hc).symm.trans hB)

/-! ## The two directions -/

/-- A literal `t` holds under `α`. -/
def Lit (α : ℕ → Bool) (t : Trip) : Prop := (α t.2.1 = true ↔ t.2.2 = 1)

/-- Every clause of `T` has a true literal under `α`. -/
def MSat (T : List Trip) (α : ℕ → Bool) : Prop :=
  ∀ t ∈ T, ∃ t' ∈ T, t'.1 = t.1 ∧ Lit α t'

structure TripsOK (T : List Trip) : Prop where
  sign : ∀ t ∈ T, t.2.2 = 0 ∨ t.2.2 = 1
  clause_sign : ∀ t ∈ T, ∀ t' ∈ T, t.1 = t'.1 → t.2.2 = t'.2.2
  both : ∀ t ∈ T, ∀ s, s = 0 ∨ s = 1 → ∃ t' ∈ T, t'.2.1 = t.2.1 ∧ t'.2.2 = s

theorem lit_congr {α : ℕ → Bool} {t t' : Trip} (hv : t.2.1 = t'.2.1) (hs : t.2.2 = t'.2.2) :
    Lit α t ↔ Lit α t' := by
  unfold Lit
  rw [hv, hs]

theorem falsifying_of_msat (sjf : q.SelfJoinFree) {M : ℕ} (hM : 1 ≤ M) {T : List Trip}
    (hT : TripsOK T) {α : ℕ → Bool} (hα : MSat T α) :
    ∃ D', IsRepair keys q (S.db M T).toDB D' ∧ valueOn q (S.db M T) D' = 0 := by
  classical
  let D := (S.db M T).toDB
  let pref : ℕ → List ℕ → Prop := fun R tup =>
    (R = S.F.rel → ∃ t ∈ T, tup = S.F.args.map (S.θ t) ∧ ¬ Lit α t) ∧
    (R = S.G.rel → ∃ t ∈ T, tup = S.G.args.map (S.θ t) ∧ Lit α t)
  refine ⟨selRepair keys D pref, selRepair_isRepair sjf (S.wellTyped hM T) pref, ?_⟩
  by_contra hne
  obtain ⟨μ, hμ⟩ := exists_of_value_ne_zero hne
  have hlab : ∀ H ∈ q, ∃ t ∈ T, ∀ u ∈ H.args, μ u = S.θ t u := by
    intro H hH
    have h1 := (selRepair_ne_zero (hμ H hH)).1
    obtain ⟨t, ht, he⟩ := (S.inDB_atom sjf hH).1 ((S.toDB_ne_zero hM).1 h1)
    exact ⟨t, ht, List.map_inj_left.1 he⟩
  obtain ⟨tF, htF, hF⟩ := hlab S.F S.hF
  obtain ⟨tG, htG, hG⟩ := hlab S.G S.hG
  -- agreement of `tF` and `tG`
  have hs : tF.2.2 = tG.2.2 := by
    obtain ⟨x, hx, y, hy, hcx, hr⟩ := S.pathS
    exact S.chain (T := T) (fun v => (S.cat v).2.2 = true) (fun t => t.2.2)
      (fun t t' u hc he => (S.θ_eq_iff.1 he).2.2 hc) hlab hr hcx (hF x hx) tG (hG y hy)
  have hv : tG.2.1 = tF.2.1 := by
    obtain ⟨x, hx, y, hy, hcx, hr⟩ := S.pathV
    exact S.chain (T := T) (fun v => (S.cat v).2.1 = true) (fun t => t.2.1)
      (fun t t' u hc he => (S.θ_eq_iff.1 he).2.1 hc) hlab hr hcx (hG x hx) tF (hF y hy)
  have hFmap : S.F.args.map μ = S.F.args.map (S.θ tF) := List.map_congr_left hF
  have hGmap : S.G.args.map μ = S.G.args.map (S.θ tG) := List.map_congr_left hG
  -- the preference on `F`
  have hpF := selRepair_pref (hμ S.F S.hF) (by
    obtain ⟨t1, ht1, hv1, hs1⟩ := hT.both tF htF (if α tF.2.1 then 0 else 1)
      (by split_ifs <;> simp)
    refine ⟨S.F.args.map (S.θ t1), ?_, ?_, ?_⟩
    · exact (S.toDB_ne_zero hM).2 ((S.inDB_atom sjf S.hF).2 ⟨t1, ht1, rfl⟩)
    · rw [hFmap, S.key_eq_iff]
      exact S.keyF_of hv1
    · refine ⟨fun _ => ⟨t1, ht1, rfl, ?_⟩, fun h => absurd h S.hFG⟩
      unfold Lit
      rw [hv1, hs1]
      cases α tF.2.1 <;> simp)
  obtain ⟨t2, _, ht2, hnl⟩ := hpF.1 rfl
  rw [hFmap, S.map_θ_eq_iff] at ht2
  obtain ⟨hv2, hs2⟩ := S.F_determines ht2
  have hnF : ¬ Lit α tF := by rwa [lit_congr hv2 hs2]
  -- the preference on `G`
  have hpG := selRepair_pref (hμ S.G S.hG) (by
    obtain ⟨t1, ht1, hc1, hl1⟩ := hα tG htG
    refine ⟨S.G.args.map (S.θ t1), ?_, ?_, ?_⟩
    · exact (S.toDB_ne_zero hM).2 ((S.inDB_atom sjf S.hG).2 ⟨t1, ht1, rfl⟩)
    · rw [hGmap, S.key_eq_iff]
      exact S.keyG_of hc1 (hT.clause_sign t1 ht1 tG htG hc1)
    · exact ⟨fun h => absurd h.symm S.hFG, fun _ => ⟨t1, ht1, rfl, hl1⟩⟩)
  obtain ⟨t3, _, ht3, hl3⟩ := hpG.2 rfl
  rw [hGmap, S.map_θ_eq_iff] at ht3
  obtain ⟨hv3, hs3⟩ := S.G_determines ht3
  have hlG : Lit α tG := by rwa [lit_congr hv3 hs3]
  exact hnF ((lit_congr hv.symm hs).2 hlG)

theorem msat_of_falsifying (sjf : q.SelfJoinFree) {M : ℕ} (hM : 1 ≤ M) {T : List Trip}
    (hT : TripsOK T) {D' : BagDB} (hR : IsRepair keys q (S.db M T).toDB D')
    (h0 : valueOn q (S.db M T) D' = 0) : ∃ α, MSat T α := by
  classical
  let D := (S.db M T).toDB
  have hW := S.wellTyped hM T
  -- facts of `D'` in the relation of an atom come from triples
  have hfact : ∀ H ∈ q, ∀ tup, D' H.rel tup ≠ 0 → ∃ t ∈ T, tup = H.args.map (S.θ t) := by
    intro H hH tup h
    exact (S.inDB_atom sjf hH).1 ((S.toDB_ne_zero hM).1 (repair_sub hR h).1)
  have hblock : ∀ H ∈ q, ∀ t ∈ T, ∃ t' ∈ T, D' H.rel (H.args.map (S.θ t')) ≠ 0 ∧
      ∀ y ∈ keyVars keys H, S.θ t' y = S.θ t y := by
    intro H hH t ht
    obtain ⟨tup', h1, h2⟩ := repair_block sjf hR hH (tup := H.args.map (S.θ t))
      ((S.toDB_ne_zero hM).2 ((S.inDB_atom sjf hH).2 ⟨t, ht, rfl⟩))
    obtain ⟨t', ht', rfl⟩ := hfact H hH tup' h1
    exact ⟨t', ht', h1, S.key_eq_iff.1 h2⟩
  let α : ℕ → Bool := fun v =>
    decide (∃ t ∈ T, t.2.1 = v ∧ t.2.2 = 0 ∧ D' S.F.rel (S.F.args.map (S.θ t)) ≠ 0)
  refine ⟨α, fun t ht => ?_⟩
  obtain ⟨t', ht', hG', hk'⟩ := hblock S.G S.hG t ht
  refine ⟨t', ht', S.keyG_determines hk', ?_⟩
  by_contra hnl
  obtain ⟨t'', ht'', hF'', hk''⟩ := hblock S.F S.hF t' ht'
  have hv'' := S.keyF_determines hk''
  by_cases hs : t''.2.2 = t'.2.2
  · -- then the embedding of `t'` lies in the repair
    apply absurd h0
    apply value_ne_zero_of (S.db M T) D' (S.θ t')
    · intro H hH
      by_cases hHF : H = S.F
      · subst hHF
        have := List.map_congr_left (S.F_of hv'' hs)
        rwa [← this]
      by_cases hHG : H = S.G
      · subst hHG
        exact hG'
      obtain ⟨t3, _, h3, hk3⟩ := hblock H hH t' ht'
      have := List.map_congr_left (S.args_of_key hH hHF hHG hk3)
      rwa [← this]
    · intro H hH
      exact ⟨S.ann M H, S.mem_db_facts.2 ⟨t', ht', H, hH, rfl⟩⟩
  · rcases hT.sign t' ht' with h0' | h1'
    · -- `t'` is negative, `t''` positive: no negative fact of `F` is kept for this variable
      apply hnl
      unfold Lit
      simp only [h0', zero_ne_one, iff_false, Bool.not_eq_true]
      simp only [α, decide_eq_false_iff_not]
      rintro ⟨t3, _, hv3, hs3, h3⟩
      have heq := repair_key sjf hW hR S.hF h3 hF''
        (by rw [S.key_eq_iff]; exact S.keyF_of (hv3.trans hv''.symm))
      rw [S.map_θ_eq_iff] at heq
      have := (S.F_determines heq).2
      rcases hT.sign t'' ht'' with h | h <;> omega
    · apply hnl
      unfold Lit
      simp only [h1', iff_true]
      simp only [α, decide_eq_true_iff]
      refine ⟨t'', ht'', hv'', ?_, hF''⟩
      rcases hT.sign t'' ht'' with h | h <;> omega

end Setup

end Proof
