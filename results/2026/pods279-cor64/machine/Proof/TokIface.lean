import Proof.TokDef
import Proof.Iface

/-!
# The interface of token structures
-/

set_option linter.unusedVariables false
set_option linter.deprecated false

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered

namespace PGQ

variable {S : List ℕ} {n : ℕ}

local notation "TS" => tokStruct S n

variable (S n) in
/-- The instances on which the interface is exact. -/
def Good (i : Problem.Instance) : Prop := Problem.Conforms S i.db ∧ i.tuple.length = n

variable (S n) in
/-- The positions of database occurrences. -/
def numP (i : Problem.Instance) (p : Fin (tokStruct S n i).size) : Prop :=
  ∃ r j : Fin (bound S n), (W S n i)[p.1]? = some (.ne (.db r j))

variable (S n) in
/-- The value of the number ending at a position. -/
noncomputable def valP (i : Problem.Instance) (p : Fin (tokStruct S n i).size) : ℕ :=
  valAt (allItems S n i) p.1

theorem mem_tupItems_adom {K : ℕ} (r : ℕ) : ∀ (tup : List ℕ) (j : ℕ) {tg : Tag K} {x : ℕ},
    Item.num tg x ∈ tupItems (K := K) r j tup → x ∈ tup
  | [], _, _, _, h => by simp [tupItems] at h
  | y :: ys, j, tg, x, h => by
    simp only [tupItems, List.mem_cons, Item.num.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_tupItems_adom r ys (j + 1) h)

theorem mem_dbItems_adom {K : ℕ} : ∀ (D : List (Finset (List ℕ))) (r : ℕ) {tg : Tag K} {x : ℕ},
    Item.num tg x ∈ dbItems (K := K) r D → x ∈ Problem.Database.adom D
  | [], _, _, _, h => by simp [dbItems] at h
  | R :: D, r, tg, x, h => by
    simp only [dbItems, List.mem_append, relItems, List.mem_flatMap] at h
    rcases h with ⟨tup, ht, h⟩ | h
    · exact ⟨R, by simp, tup, (Finset.mem_sort _).mp ht, mem_tupItems_adom r tup 0 h⟩
    · obtain ⟨R', hR', t, ht, hx⟩ := mem_dbItems_adom D (r + 1) h
      exact ⟨R', by simp [hR'], t, ht, hx⟩

theorem ne_pos {i : Problem.Instance} {p : ℕ} {tg : Tag (bound S n)}
    (h : (W S n i)[p]? = some (.ne tg)) :
    ∃ m x, (allItems S n i)[m]? = some (.num tg x) ∧ p = endP (allItems S n i) m x :=
  (word_ne_iff (allItems_wf i) p tg).mp h

theorem numP_iff {i : Problem.Instance} {p : Fin (tokStruct S n i).size} (h : numP S n i p) :
    ∃ m r j x, (dbItems (K := bound S n) 0 i.db)[m]? = some (.num (.db r j) x) ∧
      (allItems S n i)[m]? = some (.num (.db r j) x) ∧ p.1 = endP (allItems S n i) m x ∧
      valP S n i p = x := by
  obtain ⟨r, j, h⟩ := h
  obtain ⟨m, x, hm, hp⟩ := ne_pos h
  refine ⟨m, r, j, x, (allItems_num_db S n i m r j x).mp hm, hm, hp, ?_⟩
  rw [valP, hp, valAt_eq hm]

theorem valP_adom {i : Problem.Instance} {p : Fin (tokStruct S n i).size} (h : numP S n i p) :
    valP S n i p ∈ Problem.Database.adom i.db := by
  obtain ⟨m, r, j, x, hm, -, -, rfl⟩ := numP_iff h
  exact mem_dbItems_adom i.db 0 (List.mem_of_getElem? hm)

theorem capTag_eq_db {K : ℕ} {r j : ℕ} (hr : r < K) (hj : j < K) :
    capTag (K := K) r j = .db ⟨r, hr⟩ ⟨j, hj⟩ := by
  unfold capTag; rw [dif_pos ⟨hr, hj⟩]

/-- Positions of the occurrences of a database tuple. -/
theorem tuple_positions {i : Problem.Instance} (hi : Good S n i) {r : ℕ} (hr : r < S.length)
    {k : ℕ} (hk : k = S.getD r 0) (hk1 : 1 ≤ k) (xs : Fin k → ℕ) (hmem : List.ofFn xs ∈ i.db.getD r ∅) :
    ∃ m₀, ∀ j : Fin k, ∃ hp : endP (allItems S n i) (m₀ + j) (xs j) < (tokStruct S n i).size,
      (W S n i)[endP (allItems S n i) (m₀ + j) (xs j)]? =
        some (.ne (.db ⟨r, by have := length_lt_bound S n; omega⟩
          ⟨j, by have := getD_lt_bound S n r; omega⟩)) ∧
      (allItems S n i)[m₀ + j]? = some (.num (.db ⟨r, by have := length_lt_bound S n; omega⟩
          ⟨j, by have := getD_lt_bound S n r; omega⟩) (xs j)) := by
  obtain ⟨m₀, hm₀⟩ := (dbItems_tuple_iff hi.1 (length_lt_bound S n) (getD_lt_bound S n) hr hk hk1
    xs).mpr hmem
  refine ⟨m₀, fun j => ?_⟩
  have h := hm₀ j
  rw [capTag_eq_db (by have := length_lt_bound S n; omega)
    (by have := getD_lt_bound S n r; omega)] at h
  have h' := (allItems_num_db S n i _ _ _ _).mpr h
  have hw := (word_ne_iff (allItems_wf i) _ _).mpr ⟨_, _, h', rfl⟩
  exact ⟨lt_of_getElem?_some hw, hw, h'⟩

theorem adom_repP {i : Problem.Instance} (hi : Good S n i) {c : ℕ}
    (hc : c ∈ Problem.Database.adom i.db) :
    ∃ p, numP S n i p ∧ valP S n i p = c := by
  obtain ⟨R, hR, t, ht, hct⟩ := hc
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hR
  have hlen := hi.1.length_eq
  have htl : t.length = S.getD r 0 := by
    have := (List.forall₂_iff_get.mp hi.1).2 r hr (by omega)
    simp only [List.get_eq_getElem] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact this t ht
  obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hct
  have hmem : List.ofFn (fun j : Fin t.length => t[j.1]) ∈ i.db.getD r ∅ := by
    rw [List.ofFn_getElem, List.getD_eq_getElem _ _ hr]; exact ht
  obtain ⟨m₀, h⟩ := tuple_positions hi (by omega) htl (by omega) _ hmem
  obtain ⟨hp, hw, hm⟩ := h ⟨j', hj'⟩
  exact ⟨⟨_, hp⟩, ⟨_, _, hw⟩, by rw [valP]; exact valAt_eq hm⟩

/-! ### Definability -/

theorem Def.numAt {C : Problem.Instance → Prop} {α : Type} (x : α) :
    Def TS C (fun i v => PGQ.numP S n i (v x)) :=
  (Def.fintypeEx (β := Fin (bound S n) × Fin (bound S n)) fun rj =>
    Def.tok (.ne (.db rj.1 rj.2)) x).congr fun i _ v => by
    simp only [PGQ.numP, Prod.exists]

theorem eqAny_iff {i : Problem.Instance} {p q : Fin (tokStruct S n i).size} {m m' : ℕ}
    {tg tg' : Tag (bound S n)} {x x' : ℕ}
    (hm : (allItems S n i)[m]? = some (.num tg x)) (hp : p.1 = endP (allItems S n i) m x)
    (hm' : (allItems S n i)[m']? = some (.num tg' x')) (hq : q.1 = endP (allItems S n i) m' x') :
    (∃ a b, Relation.ReflTransGen (BitStep (W S n i)) (p.1, q.1) (a, b) ∧
      StartOK (W S n i) a ∧ StartOK (W S n i) b) ↔ x = x' := by
  rw [hp, hq]
  exact eqv_iff (allItems_wf i) hm hm'

theorem Def.eqNum {α : Type} (x y : α) :
    Def TS (Good S n) (fun i v => numP S n i (v x) ∧ numP S n i (v y) ∧
      valP S n i (v x) = valP S n i (v y)) :=
  ((Def.numAt x).and ((Def.numAt y).and (Def.eqAny x y))).congr fun i hi v => by
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨m, r, j, xv, -, hm, hp, hv⟩ := numP_iff h1
      obtain ⟨m', r', j', xv', -, hm', hq, hv'⟩ := numP_iff h2
      exact ⟨h1, h2, by rw [hv, hv']; exact (eqAny_iff hm hp hm' hq).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨m, r, j, xv, -, hm, hp, hv⟩ := numP_iff h1
      obtain ⟨m', r', j', xv', -, hm', hq, hv'⟩ := numP_iff h2
      exact ⟨h1, h2, (eqAny_iff hm hp hm' hq).mpr (by rw [← hv, ← hv']; exact h3)⟩

theorem Def.constNum {α : Type} (c : ℕ) (x : α) :
    Def TS (Good S n) (fun i v => numP S n i (v x) ∧ valP S n i (v x) = c) :=
  ((Def.numAt x).and (Def.constAt c x)).congr fun i hi v => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨m, r, j, xv, -, hm, hp, hv⟩ := numP_iff h1
      rw [hp] at h2
      exact ⟨h1, by rw [hv]; exact (const_iff (allItems_wf i) hm c).mp h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨m, r, j, xv, -, hm, hp, hv⟩ := numP_iff h1
      refine ⟨h1, ?_⟩
      rw [hp]
      exact (const_iff (allItems_wf i) hm c).mpr (by rw [← hv]; exact h2)

/-! ### Database relations -/

theorem mem_tupItems_num {K : ℕ} (r : ℕ) : ∀ (tup : List ℕ) (j : ℕ) {it : Item K},
    it ∈ tupItems (K := K) r j tup → ∃ tg x, it = .num tg x
  | [], _, _, h => by simp [tupItems] at h
  | y :: ys, j, it, h => by
    simp only [tupItems, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, _, rfl⟩
    · exact mem_tupItems_num r ys (j + 1) h

theorem mem_dbItems_num {K : ℕ} : ∀ (D : List (Finset (List ℕ))) (r : ℕ) {it : Item K},
    it ∈ dbItems (K := K) r D → ∃ tg x, it = .num tg x
  | [], _, _, h => by simp [dbItems] at h
  | R :: D, r, it, h => by
    simp only [dbItems, List.mem_append, relItems, List.mem_flatMap] at h
    rcases h with ⟨tup, -, h⟩ | h
    · exact mem_tupItems_num r tup 0 h
    · exact mem_dbItems_num D (r + 1) h

/-- The next end-of-number position after another one. -/
def NextNE (W : List (Tok (bound S n))) (a b : ℕ) : Prop :=
  a < b ∧ ∀ z, ¬ (a < z ∧ z < b ∧ ∃ tg, W[z]? = some (.ne tg))

theorem Def.nextNE {C : Problem.Instance → Prop} {α : Type} (x y : α) :
    Def TS C (fun i v => NextNE (S := S) (n := n) (W S n i) (v x).1 (v y).1) := by
  have h := ((Def.lt (S := S) (n := n) (C := C) (Sum.inl x : α ⊕ Fin 1) (Sum.inr 0)).and
    ((Def.lt (Sum.inr 0) (Sum.inl y)).and (Def.isNE (Sum.inr 0)))).not.allFin
  refine ((Def.lt x y).and h).congr fun i _ v => ?_
  simp only [NextNE, Sum.elim_inl, Sum.elim_inr, Fin.lt_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z ⟨hz1, hz2, hz3⟩ => ?_⟩
    have hzl : z < (tokStruct S n i).size := by have := (v y).2; omega
    exact h2 (fun _ => ⟨z, hzl⟩) ⟨hz1, hz2, hz3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun w hw => h2 _ hw⟩

/-- Consecutive database occurrences. -/
theorem nextNE_db {i : Problem.Instance} {m m' : ℕ} {tg tg' : Tag (bound S n)} {x x' : ℕ}
    (hm : (allItems S n i)[m]? = some (.num tg x)) (hm' : (allItems S n i)[m']? = some (.num tg' x'))
    (hm'db : m' < (dbItems (K := bound S n) 0 i.db).length) :
    NextNE (S := S) (n := n) (W S n i) (endP (allItems S n i) m x) (endP (allItems S n i) m' x') ↔
      m' = m + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hlt := (endP_lt_iff hm hm').mp h1
    by_contra hne
    have hlt' : m + 1 < m' := by omega
    have hdb : m + 1 < (dbItems (K := bound S n) 0 i.db).length := by omega
    obtain ⟨tg'', x'', he⟩ := mem_dbItems_num i.db 0 (List.getElem_mem hdb)
    have hm'' : (allItems S n i)[m + 1]? = some (.num tg'' x'') := by
      rw [allItems_getElem?_db S n i _ hdb, List.getElem?_eq_getElem hdb, he]
    apply h2 (endP (allItems S n i) (m + 1) x'')
    refine ⟨(endP_lt_iff hm hm'').mpr (by omega), (endP_lt_iff hm'' hm').mpr hlt', tg'', ?_⟩
    exact (word_ne_iff (allItems_wf i) _ _).mpr ⟨_, _, hm'', rfl⟩
  · rintro rfl
    refine ⟨(endP_lt_iff hm hm').mpr (by omega), fun z ⟨hz1, hz2, tg'', hz3⟩ => ?_⟩
    obtain ⟨m'', x'', hm'', rfl⟩ := ne_pos hz3
    have := (endP_lt_iff hm hm'').mp hz1
    have := (endP_lt_iff hm'' hm').mp hz2
    omega

theorem Def.relNum (hS : ∀ a ∈ S, 1 ≤ a) (r k : ℕ) :
    Def TS (Good S n) (fun i (v : Fin k → Fin (tokStruct S n i).size) =>
      (∀ j, numP S n i (v j)) ∧ List.ofFn (fun j => valP S n i (v j)) ∈ i.db.getD r ∅) := by
  by_cases h : r < S.length ∧ k = S.getD r 0
  · obtain ⟨hr, hk⟩ := h
    have hk1 : 1 ≤ k := by
      rw [hk, List.getD_eq_getElem _ _ hr]; exact hS _ (List.getElem_mem hr)
    have hrK : r < bound S n := by have := length_lt_bound S n; omega
    have hjK : ∀ j : Fin k, j.1 < bound S n := fun j => by
      have := getD_lt_bound S n r; omega
    let tag : Fin k → Tag (bound S n) := fun j => .db ⟨r, hrK⟩ ⟨j, hjK j⟩
    let vV : Fin k → Fin k ⊕ Fin k := Sum.inl
    let eV : Fin k → Fin k ⊕ Fin k := Sum.inr
    have hnext : ∀ j : Fin k, Def TS (Good S n) (fun i (w : Fin k ⊕ Fin k → Fin (tokStruct S n i).size) =>
        ∀ h : j.1 + 1 < k, NextNE (S := S) (n := n) (W S n i) (w (eV j)).1 (w (eV ⟨j + 1, h⟩)).1) := by
      intro j
      by_cases hj : j.1 + 1 < k
      · exact (Def.nextNE (eV j) (eV ⟨j + 1, hj⟩)).congr fun i _ w =>
          ⟨fun h _ => h, fun h => h hj⟩
      · exact Def.top.congr fun i _ w => ⟨fun _ h => absurd h hj, fun _ => trivial⟩
    have hbody := (Def.finAll fun j => Def.tok (S := S) (n := n) (C := Good S n) (.ne (tag j)) (eV j)).and
      ((Def.finAll hnext).and (Def.finAll fun j => Def.eqAny (S := S) (n := n) (C := Good S n)
        (eV j) (vV j)))
    refine ((Def.finAll fun j => Def.numAt (S := S) (n := n) (C := Good S n) j).and
      hbody.exFin).congr fun i hi v => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, eV, vV]
    constructor
    · rintro ⟨hv, e, he, hn, heq⟩
      -- the occurrences at the positions `e j`
      have hocc : ∀ j : Fin k, ∃ m x, (allItems S n i)[m]? = some (.num (tag j) x) ∧
          (e j).1 = endP (allItems S n i) m x := fun j => ne_pos (he j)
      choose m x hmx hpos using hocc
      have hdb : ∀ j, m j < (dbItems (K := bound S n) 0 i.db).length := fun j =>
        lt_of_getElem?_some ((allItems_num_db S n i _ _ _ _).mp (hmx j))
      have hcons : ∀ j : Fin k, m j = m ⟨0, hk1⟩ + j.1 := by
        intro ⟨j, hj⟩
        induction j with
        | zero => rfl
        | succ j ih =>
          have h1 := hn ⟨j, by omega⟩ hj
          rw [hpos, hpos] at h1
          rw [(nextNE_db (hmx _) (hmx _) (hdb _)).mp h1, ih (by omega)]
          rfl
      have hval : ∀ j, x j = valP S n i (v j) := by
        intro j
        obtain ⟨m', r', j', xv, -, hm', hq, hv'⟩ := numP_iff (hv j)
        rw [hv']; exact (eqAny_iff (hmx j) (hpos j) hm' hq).mp (heq j)
      refine ⟨hv, ?_⟩
      have := (dbItems_tuple_iff hi.1 (length_lt_bound S n) (getD_lt_bound S n) hr hk hk1 x).mp
        ⟨m ⟨0, hk1⟩, fun j => by
          rw [← hcons j, capTag_eq_db hrK (hjK j)]
          exact (allItems_num_db S n i _ _ _ _).mp (hmx j)⟩
      convert this using 2
      funext j; exact (hval j).symm
    · rintro ⟨hv, hmem⟩
      obtain ⟨m₀, hpos⟩ := tuple_positions hi hr hk hk1 _ hmem
      choose hp hw hm using hpos
      refine ⟨hv, fun j => ⟨_, hp j⟩, fun j => hw j, fun j hj => ?_, fun j => ?_⟩
      · exact (nextNE_db (hm j) (hm ⟨j + 1, hj⟩)
          (lt_of_getElem?_some ((allItems_num_db S n i _ _ _ _).mp (hm ⟨j + 1, hj⟩)))).mpr
          (by simp; omega)
      · obtain ⟨m', r', j', xv, -, hm', hq, hv'⟩ := numP_iff (hv j)
        exact (eqAny_iff (hm j) rfl hm' hq).mpr hv'
  · refine Def.bot.congr fun i hi v => ?_
    simp only [false_iff, not_and]
    intro _ hmem
    have hlen := hi.1.length_eq
    by_cases hr : r < i.db.length
    · rw [List.getD_eq_getElem _ _ hr] at hmem
      have := (List.forall₂_iff_get.mp hi.1).2 r hr (by omega)
      simp only [List.get_eq_getElem] at this
      have hl := this _ hmem
      simp only [List.length_ofFn] at hl
      exact h ⟨by omega, by rw [hl, List.getD_eq_getElem _ _ (by omega)]⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hmem
      simp at hmem

/-! ### The candidate tuple -/

theorem Def.cand :
    Def TS (Good S n) (fun i (v : Fin n → Fin (tokStruct S n i).size) =>
      (∀ j, numP S n i (v j)) ∧ ∀ j : Fin n, i.tuple[j.1]? = some (valP S n i (v j))) := by
  have hjK : ∀ j : Fin n, j.1 < bound S n := fun j => by have := n_lt_bound S n; omega
  have h := (Def.finAll fun j : Fin n =>
    ((Def.tok (S := S) (n := n) (C := Good S n) (.ne (.cand ⟨j, hjK j⟩))
      (Sum.inr 0 : Fin n ⊕ Fin 1)).and (Def.eqAny (Sum.inr 0) (Sum.inl j))).exFin)
  refine ((Def.finAll fun j => Def.numAt (S := S) (n := n) (C := Good S n) j).and h).congr
    fun i hi v => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine and_congr_right fun hv => forall_congr' fun j => ?_
  obtain ⟨m', r', j', xv, -, hm', hq, hv'⟩ := numP_iff (hv j)
  constructor
  · rintro ⟨w, hw, heq⟩
    obtain ⟨m, x, hm, hp⟩ := ne_pos hw
    obtain ⟨-, -, hx⟩ := (allItems_num_cand S n i hi.2 m _ x).mp hm
    rw [hx, (eqAny_iff hm hp hm' hq).mp heq, hv']
  · intro hx
    have hm := (allItems_num_cand S n i hi.2 _ ⟨j, hjK j⟩ _).mpr ⟨j.2, rfl, hx⟩
    have hw := (word_ne_iff (allItems_wf i) _ _).mpr ⟨_, _, hm, rfl⟩
    exact ⟨fun _ => ⟨_, lt_of_getElem?_some hw⟩, hw, (eqAny_iff hm rfl hm' hq).mpr hv'⟩

/-! ### The flags -/

theorem allItems_flag_okdb (i : Problem.Instance) (m : ℕ) (b : Bool) :
    (allItems S n i)[m]? = some (.flag (.okdb b)) ↔
      m = (dbItems (K := bound S n) 0 i.db).length ∧ b = confB S n i.db := by
  constructor
  · intro h
    by_cases hm : m < (dbItems (K := bound S n) 0 i.db).length
    · rw [allItems_getElem?_db S n i m hm] at h
      obtain ⟨tg, x, he⟩ := mem_dbItems_num i.db 0 (List.mem_of_getElem? h)
      cases he
    · obtain ⟨j', rfl⟩ : ∃ j', m = (dbItems (K := bound S n) 0 i.db).length + j' :=
        ⟨m - (dbItems (K := bound S n) 0 i.db).length, by omega⟩
      cases j' with
      | zero =>
        rw [allItems_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)] at h
        simp at h; exact ⟨rfl, h.symm⟩
      | succ j' =>
        exfalso
        rw [show (dbItems (K := bound S n) 0 i.db).length + (j' + 1) =
          (dbItems (K := bound S n) 0 i.db).length + 1 + j' by omega, allItems_getElem?_cand] at h
        by_cases hj : j' < (candItems (K := bound S n) 0 i.tuple).length
        · rw [List.getElem?_append_left hj, getElem?_candItems] at h
          rw [length_candItems] at hj
          rw [List.getElem?_eq_getElem hj] at h
          simp at h
        · rw [List.getElem?_append_right (by omega)] at h
          rcases Nat.lt_or_ge (j' - (candItems (K := bound S n) 0 i.tuple).length) 1 with h' | h'
          · rw [List.getElem?_eq_getElem (by simpa using h')] at h; simp at h
          · rw [List.getElem?_eq_none (by simpa using h')] at h; cases h
  · rintro ⟨rfl, rfl⟩
    rw [allItems_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)]
    simp

theorem allItems_flag_okc (i : Problem.Instance) (m : ℕ) (b : Bool) :
    (allItems S n i)[m]? = some (.flag (.okc b)) ↔
      m = (dbItems (K := bound S n) 0 i.db).length + 1 + (candItems (K := bound S n) 0 i.tuple).length ∧
        b = decide (i.tuple.length = n) := by
  constructor
  · intro h
    by_cases hm : m < (dbItems (K := bound S n) 0 i.db).length
    · rw [allItems_getElem?_db S n i m hm] at h
      obtain ⟨tg, x, he⟩ := mem_dbItems_num i.db 0 (List.mem_of_getElem? h)
      cases he
    · obtain ⟨j', rfl⟩ : ∃ j', m = (dbItems (K := bound S n) 0 i.db).length + j' :=
        ⟨m - (dbItems (K := bound S n) 0 i.db).length, by omega⟩
      cases j' with
      | zero =>
        rw [allItems_eq, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega)] at h
        simp at h
      | succ j' =>
        rw [show (dbItems (K := bound S n) 0 i.db).length + (j' + 1) =
          (dbItems (K := bound S n) 0 i.db).length + 1 + j' by omega, allItems_getElem?_cand] at h
        by_cases hj : j' < (candItems (K := bound S n) 0 i.tuple).length
        · rw [List.getElem?_append_left hj, getElem?_candItems] at h
          rw [length_candItems] at hj
          rw [List.getElem?_eq_getElem hj] at h
          simp at h
        · rw [List.getElem?_append_right (by omega)] at h
          rcases Nat.lt_or_ge (j' - (candItems (K := bound S n) 0 i.tuple).length) 1 with h' | h'
          · rw [List.getElem?_eq_getElem (by simpa using h')] at h
            simp at h
            simp at h'
            exact ⟨by omega, h.symm⟩
          · rw [List.getElem?_eq_none (by simpa using h')] at h; cases h
  · rintro ⟨rfl, rfl⟩
    rw [allItems_getElem?_cand, List.getElem?_append_right (by omega)]
    simp

theorem Def.okdb {C : Problem.Instance → Prop} :
    Def TS C (fun i (_ : Empty → Fin (tokStruct S n i).size) => Problem.Conforms S i.db) := by
  refine (Def.exTuples (β := Fin 1) (Def.tok (S := S) (n := n) (C := C) (.okdb true) 0)).congr
    fun i _ _ => ?_
  rw [← confB_iff (n := n)]
  constructor
  · rintro ⟨w, hw⟩
    rw [W, word_flag_iff _ _ (fun c h => by cases h) (fun tg h => by cases h)] at hw
    obtain ⟨m, hm, -⟩ := hw
    exact ((allItems_flag_okdb i m true).mp hm).2.symm
  · intro h
    have hm := (allItems_flag_okdb (S := S) (n := n) i _ true).mpr ⟨rfl, h.symm⟩
    have hw := (word_flag_iff (items := allItems S n i) _ _ (fun c h => by cases h)
      (fun tg h => by cases h)).mpr ⟨_, hm, rfl⟩
    exact ⟨fun _ => ⟨_, lt_of_getElem?_some hw⟩, hw⟩

theorem Def.okc {C : Problem.Instance → Prop} :
    Def TS C (fun i (_ : Empty → Fin (tokStruct S n i).size) => i.tuple.length = n) := by
  refine (Def.exTuples (β := Fin 1) (Def.tok (S := S) (n := n) (C := C) (.okc true) 0)).congr
    fun i _ _ => ?_
  constructor
  · rintro ⟨w, hw⟩
    rw [W, word_flag_iff _ _ (fun c h => by cases h) (fun tg h => by cases h)] at hw
    obtain ⟨m, hm, -⟩ := hw
    exact of_decide_eq_true ((allItems_flag_okc i m true).mp hm).2.symm
  · intro h
    have hm := (allItems_flag_okc (S := S) i _ true).mpr ⟨rfl, (decide_eq_true h).symm⟩
    have hw := (word_flag_iff (items := allItems S n i) _ _ (fun c h => by cases h)
      (fun tg h => by cases h)).mpr ⟨_, hm, rfl⟩
    exact ⟨fun _ => ⟨_, lt_of_getElem?_some hw⟩, hw⟩

/-! ### The interface -/

variable (S n) in
/-- **The interface of token structures**: database occurrences represent domain values. -/
noncomputable def tokIface (hS : ∀ a ∈ S, 1 ≤ a) : Iface (tokStruct S n) (Good S n) S where
  D i := i.db
  num := numP S n
  val := valP S n
  conf i hi := hi.1
  val_adom i hi p hp := valP_adom hp
  adom_rep i hi c hc := adom_repP hi hc
  defNum := Def.numAt 0
  defEq := Def.eqNum 0 1
  defConst c := Def.constNum c 0
  defRel r k := Def.relNum hS r k

end PGQ
