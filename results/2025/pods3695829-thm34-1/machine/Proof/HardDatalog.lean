import Proof.Derive

/-!
# The Datalog query of the lower bound

A fixed Datalog query `Q⋆ = (Σ⋆, Ans)` evaluating a Boolean circuit stored in a database in the
manner of Lemma 4.4 of the paper: besides the circuit, the database contains a chain through all
its facts (each wire fact points to the next wire), and the only rule for the answer predicate
requires the chain to be walked from its first to its last element. Hence every proof tree of
`Ans()` has the whole database as support, so the database is in the whyminimal-provenance of
`Ans()` exactly when `Ans()` is derivable, i.e. when the circuit outputs true.

The database of a circuit with wires `0, …, total - 1` (each wire is an input or a gate whose
arguments are earlier wires) consists of
* `Meta(id 0, id total, id out, 0, 1, 2, 3, 4)`: the first and last elements of the chain, the
  output wire and the codes of the types true, false, and, or, not;
* `W(id v, ty v, id (a v), id (b v), id (v + 1))` for each wire `v < total`: its type, its
  arguments and the next element of the chain.
-/

namespace Problem.Hard

/-! ### The program -/

def pMeta : Pred := ⟨0, 8⟩
def pW : Pred := ⟨1, 5⟩
def pCur : Pred := ⟨2, 1⟩
def pV1 : Pred := ⟨3, 1⟩
def pV0 : Pred := ⟨4, 1⟩
def pAns : Pred := ⟨5, 0⟩

/-- `W(g, x, a, b, n)` with variables `0, 1, 2, 3, 4`. -/
def wAtom : Atom := ⟨pW, [0, 1, 2, 3, 4]⟩

/-- The `Meta` atom whose type position `k` holds the variable `1` (no position if `k ≥ 5`). -/
def metaT (k : ℕ) : Atom :=
  ⟨pMeta, [10, 11, 12, if k = 0 then 1 else 13, if k = 1 then 1 else 14,
    if k = 2 then 1 else 15, if k = 3 then 1 else 16, if k = 4 then 1 else 17]⟩

def u1 (x : ℕ) : Atom := ⟨pV1, [x]⟩
def u0 (x : ℕ) : Atom := ⟨pV0, [x]⟩

def rAns : Rule := ⟨⟨pAns, []⟩, [metaT 5, ⟨pCur, [10]⟩, u1 12]⟩
def rNext : Rule := ⟨⟨pCur, [0]⟩, [wAtom, ⟨pCur, [4]⟩]⟩
def rLast : Rule := ⟨⟨pCur, [11]⟩, [metaT 5]⟩
def rT : Rule := ⟨u1 0, [wAtom, metaT 0]⟩
def rF : Rule := ⟨u0 0, [wAtom, metaT 1]⟩
def rAnd1 : Rule := ⟨u1 0, [wAtom, metaT 2, u1 2, u1 3]⟩
def rAnd0a : Rule := ⟨u0 0, [wAtom, metaT 2, u0 2]⟩
def rAnd0b : Rule := ⟨u0 0, [wAtom, metaT 2, u0 3]⟩
def rOr1a : Rule := ⟨u1 0, [wAtom, metaT 3, u1 2]⟩
def rOr1b : Rule := ⟨u1 0, [wAtom, metaT 3, u1 3]⟩
def rOr0 : Rule := ⟨u0 0, [wAtom, metaT 3, u0 2, u0 3]⟩
def rNot1 : Rule := ⟨u1 0, [wAtom, metaT 4, u0 2]⟩
def rNot0 : Rule := ⟨u0 0, [wAtom, metaT 4, u1 2]⟩

/-- The program `Σ⋆`. -/
def hSig : Program :=
  {rAns, rNext, rLast, rT, rF, rAnd1, rAnd0a, rAnd0b, rOr1a, rOr1b, rOr0, rNot1, rNot0}

theorem mem_hSig {r : Rule} : r ∈ hSig ↔ r = rAns ∨ r = rNext ∨ r = rLast ∨ r = rT ∨ r = rF ∨
    r = rAnd1 ∨ r = rAnd0a ∨ r = rAnd0b ∨ r = rOr1a ∨ r = rOr1b ∨ r = rOr0 ∨ r = rNot1 ∨
    r = rNot0 := by
  simp [hSig]

theorem hSig_wf : ∀ r ∈ hSig, r.WellFormed := by
  intro r hr
  rw [mem_hSig] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Rule.WellFormed Atom.WellFormed <;> decide

theorem pAns_idb : pAns ∈ idb hSig := ⟨rAns, by simp [hSig], rfl⟩

theorem head_pred {r : Rule} (hr : r ∈ hSig) :
    r.head.pred = pAns ∨ r.head.pred = pCur ∨ r.head.pred = pV1 ∨ r.head.pred = pV0 := by
  rw [mem_hSig] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rAns, rNext, rLast, rT, rF, rAnd1, rAnd0a, rAnd0b, rOr1a, rOr1b, rOr0, rNot1, rNot0, u1,
      u0]

theorem pMeta_not_idb : pMeta ∉ idb hSig := by
  rintro ⟨r, hr, he⟩
  rcases head_pred hr with h | h | h | h <;> rw [h] at he <;> simp [pMeta, pAns, pCur, pV1, pV0] at he

theorem pW_not_idb : pW ∉ idb hSig := by
  rintro ⟨r, hr, he⟩
  rcases head_pred hr with h | h | h | h <;> rw [h] at he <;> simp [pW, pAns, pCur, pV1, pV0] at he

theorem pMeta_edb : pMeta ∈ edb hSig :=
  ⟨⟨rAns, by simp [hSig], Or.inr ⟨metaT 5, by simp [rAns], rfl⟩⟩, pMeta_not_idb⟩

theorem pW_edb : pW ∈ edb hSig :=
  ⟨⟨rNext, by simp [hSig], Or.inr ⟨wAtom, by simp [rNext], rfl⟩⟩, pW_not_idb⟩

/-! ### The database of a circuit -/

/-- A circuit description: `total` wires, an output wire, the type and the two arguments of each
wire, and the identifiers of the wires (and of the end of the chain). -/
structure Circ where
  total : ℕ
  out : ℕ
  ty : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  id : ℕ → ℕ

variable (C : Circ)

def metaFact : Fact := ⟨pMeta, [C.id 0, C.id C.total, C.id C.out, 0, 1, 2, 3, 4]⟩

def wFact (v : ℕ) : Fact := ⟨pW, [C.id v, C.ty v, C.id (C.a v), C.id (C.b v), C.id (v + 1)]⟩

/-- The database of the circuit. -/
def db : Finset Fact := insert (metaFact C) ((Finset.range C.total).image (wFact C))

theorem mem_db {f : Fact} : f ∈ db C ↔ f = metaFact C ∨ ∃ v < C.total, f = wFact C v := by
  simp only [db, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  exact or_congr Iff.rfl ⟨fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩, fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩⟩

/-- The circuit is well formed and `val` gives the values of its wires. -/
structure Good (val : ℕ → Bool) : Prop where
  out_lt : C.out < C.total
  id_inj : ∀ u v, u ≤ C.total → v ≤ C.total → C.id u = C.id v → u = v
  wire : ∀ v < C.total, C.ty v ≤ 4 ∧ (C.ty v = 0 → val v = true) ∧ (C.ty v = 1 → val v = false) ∧
    (C.ty v = 2 → C.a v < v ∧ C.b v < v ∧ val v = (val (C.a v) && val (C.b v))) ∧
    (C.ty v = 3 → C.a v < v ∧ C.b v < v ∧ val v = (val (C.a v) || val (C.b v))) ∧
    (C.ty v = 4 → C.a v < v ∧ val v = !val (C.a v))

theorem db_over : DatabaseOver hSig (db C) := by
  intro f hf
  rcases (mem_db C).mp hf with rfl | ⟨v, -, rfl⟩
  · exact ⟨pMeta_edb, rfl⟩
  · exact ⟨pW_edb, rfl⟩

/-! ### Semantics -/

variable {C}

theorem mem_of_derivable_edb {S : Set Fact} {f : Fact} (hf : Derivable hSig S f)
    (hp : f.pred = pMeta ∨ f.pred = pW) : f ∈ S := by
  cases hf with
  | base hf => exact hf
  | @rule r h hr _ =>
    exfalso
    simp only [Atom.inst] at hp
    rcases head_pred hr with h1 | h1 | h1 | h1 <;> rcases hp with hp | hp <;> rw [h1] at hp <;>
      simp [pMeta, pW, pAns, pCur, pV1, pV0] at hp

theorem wInst_mem {h : ℕ → ℕ} (hm : wAtom.inst h ∈ db C) :
    ∃ v < C.total, h 0 = C.id v ∧ h 1 = C.ty v ∧ h 2 = C.id (C.a v) ∧ h 3 = C.id (C.b v) ∧
      h 4 = C.id (v + 1) ∧ wAtom.inst h = wFact C v := by
  rcases (mem_db C).mp hm with he | ⟨v, hv, he⟩
  · simp [wAtom, Atom.inst, metaFact, pW, pMeta] at he
  · have he' := he
    simp only [wAtom, Atom.inst, wFact, Fact.mk.injEq, List.map_cons, List.map_nil,
      List.cons.injEq, and_true, true_and] at he
    exact ⟨v, hv, he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2, he'⟩

theorem metaInst_mem {h : ℕ → ℕ} {k : ℕ} (hm : (metaT k).inst h ∈ db C) :
    h 10 = C.id 0 ∧ h 11 = C.id C.total ∧ h 12 = C.id C.out ∧ (k < 5 → h 1 = k) ∧
      (metaT k).inst h = metaFact C := by
  rcases (mem_db C).mp hm with he | ⟨v, hv, he⟩
  · have he' := he
    simp only [metaT, Atom.inst, metaFact, Fact.mk.injEq, List.map_cons, List.map_nil,
      List.cons.injEq, and_true, true_and] at he
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := he
    refine ⟨h1, h2, h3, fun hk => ?_, he'⟩
    interval_cases k <;> simp_all
  · simp [metaT, Atom.inst, wFact, pW, pMeta] at he

theorem derivable_edb_mem {S : Set Fact} {a : Atom} {h : ℕ → ℕ}
    (hd : Derivable hSig S (a.inst h)) (hp : a.pred = pMeta ∨ a.pred = pW) : a.inst h ∈ S :=
  mem_of_derivable_edb hd hp

/-- Derived values are the values of the wires. -/
theorem val_of_derivable {val : ℕ → Bool} (hC : Good C val) {f : Fact}
    (hf : Derivable hSig ↑(db C) f) :
    (∀ c, f = (u1 c).inst id → ∃ v < C.total, c = C.id v ∧ val v = true) ∧
      (∀ c, f = (u0 c).inst id → ∃ v < C.total, c = C.id v ∧ val v = false) := by
  induction hf with
  | base hf =>
    constructor <;> rintro c rfl <;> rcases (mem_db C).mp hf with he | ⟨v, -, he⟩ <;>
      simp [u1, u0, Atom.inst, metaFact, wFact, pV1, pV0, pMeta, pW] at he
  | @rule r h hr hb ih =>
    have hW (hw : wAtom ∈ r.body) := wInst_mem (derivable_edb_mem (hb _ hw) (Or.inr rfl))
    have hM (k : ℕ) (hk : metaT k ∈ r.body) := metaInst_mem (derivable_edb_mem (hb _ hk)
      (Or.inl rfl))
    have hV1 (x : ℕ) (hx : u1 x ∈ r.body) : ∃ v < C.total, h x = C.id v ∧ val v = true :=
      (ih _ hx).1 (h x) (by simp [u1, Atom.inst])
    have hV0 (x : ℕ) (hx : u0 x ∈ r.body) : ∃ v < C.total, h x = C.id v ∧ val v = false :=
      (ih _ hx).2 (h x) (by simp [u0, Atom.inst])
    have hinj (u v : ℕ) (hu : u < C.total) (hv : v < C.total) (he : C.id u = C.id v) : u = v :=
      hC.id_inj u v hu.le hv.le he
    rw [mem_hSig] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · constructor <;> intro c hc <;> simp [rAns, u1, u0, Atom.inst, pAns, pV1, pV0] at hc
    · constructor <;> intro c hc <;> simp [rNext, u1, u0, Atom.inst, pCur, pV1, pV0] at hc
    · constructor <;> intro c hc <;> simp [rLast, u1, u0, Atom.inst, pCur, pV1, pV0] at hc
    · -- rT
      obtain ⟨v, hv, h0, h1, -⟩ := hW (by simp [rT])
      have hk := (hM 0 (by simp [rT])).2.2.2.1 (by norm_num)
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [rT, u1, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], (hC.wire v hv).2.1 (by omega)⟩
      · simp [rT, u1, u0, Atom.inst, pV1, pV0] at hc
    · -- rF
      obtain ⟨v, hv, h0, h1, -⟩ := hW (by simp [rF])
      have hk := (hM 1 (by simp [rF])).2.2.2.1 (by norm_num)
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp [rF, u1, u0, Atom.inst, pV1, pV0] at hc
      · simp only [rF, u0, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], (hC.wire v hv).2.2.1 (by omega)⟩
    · -- rAnd1
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rAnd1])
      have hk := (hM 2 (by simp [rAnd1])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hb', hval⟩ := (hC.wire v hv).2.2.2.1 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV1 2 (by simp [rAnd1])
      obtain ⟨u', hu', hu1', hu2'⟩ := hV1 3 (by simp [rAnd1])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h2)
      have e2 := hinj _ _ hu' (by omega) (hu1'.symm.trans h3)
      subst e1 e2
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [rAnd1, u1, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2, hu2']; rfl⟩
      · simp [rAnd1, u1, u0, Atom.inst, pV1, pV0] at hc
    · -- rAnd0a
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rAnd0a])
      have hk := (hM 2 (by simp [rAnd0a])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hb', hval⟩ := (hC.wire v hv).2.2.2.1 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV0 2 (by simp [rAnd0a])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h2)
      subst e1
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp [rAnd0a, u1, u0, Atom.inst, pV1, pV0] at hc
      · simp only [rAnd0a, u0, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2]; rfl⟩
    · -- rAnd0b
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rAnd0b])
      have hk := (hM 2 (by simp [rAnd0b])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hb', hval⟩ := (hC.wire v hv).2.2.2.1 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV0 3 (by simp [rAnd0b])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h3)
      subst e1
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp [rAnd0b, u1, u0, Atom.inst, pV1, pV0] at hc
      · simp only [rAnd0b, u0, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2]; simp⟩
    · -- rOr1a
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rOr1a])
      have hk := (hM 3 (by simp [rOr1a])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hb', hval⟩ := (hC.wire v hv).2.2.2.2.1 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV1 2 (by simp [rOr1a])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h2)
      subst e1
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [rOr1a, u1, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2]; rfl⟩
      · simp [rOr1a, u1, u0, Atom.inst, pV1, pV0] at hc
    · -- rOr1b
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rOr1b])
      have hk := (hM 3 (by simp [rOr1b])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hb', hval⟩ := (hC.wire v hv).2.2.2.2.1 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV1 3 (by simp [rOr1b])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h3)
      subst e1
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [rOr1b, u1, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2]; simp⟩
      · simp [rOr1b, u1, u0, Atom.inst, pV1, pV0] at hc
    · -- rOr0
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rOr0])
      have hk := (hM 3 (by simp [rOr0])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hb', hval⟩ := (hC.wire v hv).2.2.2.2.1 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV0 2 (by simp [rOr0])
      obtain ⟨u', hu', hu1', hu2'⟩ := hV0 3 (by simp [rOr0])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h2)
      have e2 := hinj _ _ hu' (by omega) (hu1'.symm.trans h3)
      subst e1 e2
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp [rOr0, u1, u0, Atom.inst, pV1, pV0] at hc
      · simp only [rOr0, u0, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2, hu2']; rfl⟩
    · -- rNot1
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rNot1])
      have hk := (hM 4 (by simp [rNot1])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hval⟩ := (hC.wire v hv).2.2.2.2.2 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV0 2 (by simp [rNot1])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h2)
      subst e1
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp only [rNot1, u1, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2]; rfl⟩
      · simp [rNot1, u1, u0, Atom.inst, pV1, pV0] at hc
    · -- rNot0
      obtain ⟨v, hv, h0, h1, h2, h3, -⟩ := hW (by simp [rNot0])
      have hk := (hM 4 (by simp [rNot0])).2.2.2.1 (by norm_num)
      obtain ⟨ha, hval⟩ := (hC.wire v hv).2.2.2.2.2 (by omega)
      obtain ⟨u, hu, hu1, hu2⟩ := hV1 2 (by simp [rNot0])
      have e1 := hinj _ _ hu (by omega) (hu1.symm.trans h2)
      subst e1
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · simp [rNot0, u1, u0, Atom.inst, pV1, pV0] at hc
      · simp only [rNot0, u0, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq,
          List.cons.injEq, and_true, true_and, id_eq] at hc
        exact ⟨v, hv, by rw [← hc, h0], by rw [hval, hu2]; rfl⟩


/-! ### Derivations from the values -/

variable (C) in
/-- The assignment of the variables of the rules for the wire `v`. -/
def asgW (v : ℕ) : ℕ → ℕ
  | 0 => C.id v
  | 1 => C.ty v
  | 2 => C.id (C.a v)
  | 3 => C.id (C.b v)
  | 4 => C.id (v + 1)
  | 10 => C.id 0
  | 11 => C.id C.total
  | 12 => C.id C.out
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 3
  | 17 => 4
  | _ => 0

theorem wInst_asgW (v : ℕ) : wAtom.inst (asgW C v) = wFact C v := rfl

theorem metaInst_asgW (v : ℕ) {k : ℕ} (hk : k < 5 → C.ty v = k) :
    (metaT k).inst (asgW C v) = metaFact C := by
  by_cases h5 : k < 5
  · have := hk h5
    interval_cases k <;> simp [metaT, Atom.inst, metaFact, asgW, this]
  · have h1 : k ≠ 0 := by omega
    have h2 : k ≠ 1 := by omega
    have h3 : k ≠ 2 := by omega
    have h4 : k ≠ 3 := by omega
    have h6 : k ≠ 4 := by omega
    simp [metaT, Atom.inst, metaFact, asgW, h1, h2, h3, h4, h6]

theorem wFact_mem {v : ℕ} (hv : v < C.total) : wFact C v ∈ db C :=
  (mem_db C).mpr (Or.inr ⟨v, hv, rfl⟩)

theorem metaFact_mem : metaFact C ∈ db C := (mem_db C).mpr (Or.inl rfl)

/-- Values of wires are derived. -/
theorem derivable_of_val {val : ℕ → Bool} (hC : Good C val) :
    ∀ v < C.total, (val v = true → Derivable hSig ↑(db C) ⟨pV1, [C.id v]⟩) ∧
      (val v = false → Derivable hSig ↑(db C) ⟨pV0, [C.id v]⟩) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  obtain ⟨hle, hT, hF, hAnd, hOr, hNot⟩ := hC.wire v hv
  have hWm : Derivable hSig ↑(db C) (wAtom.inst (asgW C v)) :=
    .base (by rw [wInst_asgW]; exact wFact_mem hv)
  have hMm (k : ℕ) (hk : k < 5 → C.ty v = k) :
      Derivable hSig ↑(db C) ((metaT k).inst (asgW C v)) :=
    .base (by rw [metaInst_asgW v hk]; exact metaFact_mem)
  have hr (r : Rule) (hr : r ∈ hSig) (hb : ∀ a ∈ r.body, Derivable hSig ↑(db C) (a.inst (asgW C v))) :
      Derivable hSig ↑(db C) (r.head.inst (asgW C v)) := .rule _ hr hb
  rcases (show C.ty v = 0 ∨ C.ty v = 1 ∨ C.ty v = 2 ∨ C.ty v = 3 ∨ C.ty v = 4 by omega) with
    ht | ht | ht | ht | ht
  · refine ⟨fun _ => hr rT (by simp [hSig]) ?_, fun h => by rw [hT ht] at h; cases h⟩
    simp only [rT, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    exacts [hWm, hMm 0 fun _ => ht]
  · refine ⟨fun h => (by rw [hF ht] at h; cases h), fun _ => hr rF (by simp [hSig]) ?_⟩
    simp only [rF, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    exacts [hWm, hMm 1 fun _ => ht]
  · obtain ⟨ha, hb, hval⟩ := hAnd ht
    refine ⟨fun h => hr rAnd1 (by simp [hSig]) ?_, fun h => ?_⟩
    · rw [hval, Bool.and_eq_true] at h
      simp only [rAnd1, List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl | rfl)
      exacts [hWm, hMm 2 fun _ => ht, (ih _ ha (by omega)).1 h.1, (ih _ hb (by omega)).1 h.2]
    · rw [hval, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · refine hr rAnd0a (by simp [hSig]) ?_
        simp only [rAnd0a, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl)
        exacts [hWm, hMm 2 fun _ => ht, (ih _ ha (by omega)).2 h]
      · refine hr rAnd0b (by simp [hSig]) ?_
        simp only [rAnd0b, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl)
        exacts [hWm, hMm 2 fun _ => ht, (ih _ hb (by omega)).2 h]
  · obtain ⟨ha, hb, hval⟩ := hOr ht
    refine ⟨fun h => ?_, fun h => hr rOr0 (by simp [hSig]) ?_⟩
    · rw [hval, Bool.or_eq_true] at h
      rcases h with h | h
      · refine hr rOr1a (by simp [hSig]) ?_
        simp only [rOr1a, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl)
        exacts [hWm, hMm 3 fun _ => ht, (ih _ ha (by omega)).1 h]
      · refine hr rOr1b (by simp [hSig]) ?_
        simp only [rOr1b, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl)
        exacts [hWm, hMm 3 fun _ => ht, (ih _ hb (by omega)).1 h]
    · rw [hval, Bool.or_eq_false_iff] at h
      simp only [rOr0, List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl | rfl)
      exacts [hWm, hMm 3 fun _ => ht, (ih _ ha (by omega)).2 h.1, (ih _ hb (by omega)).2 h.2]
  · obtain ⟨ha, hval⟩ := hNot ht
    refine ⟨fun h => hr rNot1 (by simp [hSig]) ?_, fun h => hr rNot0 (by simp [hSig]) ?_⟩
    · rw [hval, Bool.not_eq_true'] at h
      simp only [rNot1, List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl)
      exacts [hWm, hMm 4 fun _ => ht, (ih _ ha (by omega)).2 h]
    · rw [hval, Bool.not_eq_false'] at h
      simp only [rNot0, List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl)
      exacts [hWm, hMm 4 fun _ => ht, (ih _ ha (by omega)).1 h]

/-- The chain is walked from every wire to its end. -/
theorem derivable_cur : ∀ k ≤ C.total, Derivable hSig ↑(db C) ⟨pCur, [C.id (C.total - k)]⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    have := Derivable.rule (Sig := hSig) (S := ↑(db C)) (r := rLast) (asgW C 0)
      (by simp [hSig]) (by
        simp only [rLast, List.mem_cons, List.not_mem_nil, or_false]
        rintro a rfl
        exact .base (by rw [metaInst_asgW 0 (by omega)]; exact metaFact_mem))
    exact this
  | succ k ih =>
    intro hk
    have hv : C.total - (k + 1) < C.total := by omega
    have := Derivable.rule (Sig := hSig) (S := ↑(db C)) (r := rNext) (asgW C (C.total - (k + 1)))
      (by simp [hSig]) (by
        simp only [rNext, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl)
        · exact .base (by rw [wInst_asgW]; exact wFact_mem hv)
        · have e : C.total - (k + 1) + 1 = C.total - k := by omega
          have := ih (by omega)
          simpa [Atom.inst, asgW, e] using this)
    exact this

theorem derivable_ans_iff {val : ℕ → Bool} (hC : Good C val) :
    Derivable hSig ↑(db C) ⟨pAns, []⟩ ↔ val C.out = true := by
  constructor
  · intro hf
    have key : ∀ f, Derivable hSig ↑(db C) f → f = ⟨pAns, []⟩ → val C.out = true := by
      intro f hf he
      cases hf with
      | base hf =>
        subst he
        rcases (mem_db C).mp hf with he | ⟨v, -, he⟩ <;>
          simp [metaFact, wFact, pAns, pMeta, pW] at he
      | @rule r h hr hb =>
        rw [mem_hSig] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (simp [rNext, rLast, rT, rF, rAnd1, rAnd0a, rAnd0b, rOr1a, rOr1b, rOr0, rNot1, rNot0,
            u1, u0, Atom.inst, pAns, pCur, pV1, pV0] at he)
        have hm := metaInst_mem (derivable_edb_mem (hb (metaT 5) (by simp [rAns])) (Or.inl rfl))
        have hv := (val_of_derivable hC (hb (u1 12) (by simp [rAns]))).1 (h 12) rfl
        obtain ⟨v, hv, he1, hval⟩ := hv
        rw [hm.2.2.1] at he1
        rwa [hC.id_inj _ _ hC.out_lt.le hv.le he1]
    exact key _ hf rfl
  · intro hval
    have := Derivable.rule (Sig := hSig) (S := ↑(db C)) (r := rAns) (asgW C 0)
      (by simp [hSig]) (by
        simp only [rAns, List.mem_cons, List.not_mem_nil, or_false]
        rintro a (rfl | rfl | rfl)
        · exact .base (by rw [metaInst_asgW 0 (by omega)]; exact metaFact_mem)
        · simpa [Atom.inst, asgW] using derivable_cur (C := C) C.total le_rfl
        · exact (derivable_of_val hC C.out hC.out_lt).1 hval)
    simpa [rAns, Atom.inst] using this

/-! ### Every proof tree uses the whole database -/

theorem support_mono {s T : PTree} (h : IsSubtree s T) : support s ⊆ support T := by
  rintro f ⟨u, hu, hl, rfl⟩
  exact ⟨u, IsSubtree.trans hu h, hl, rfl⟩

theorem mem_support_of_leaf {s : PTree} (hl : s.children = []) : s.label ∈ support s :=
  ⟨s, IsSubtree.refl s, hl, rfl⟩

theorem node_children {Sig : Program} {D : Finset Fact} {α : Fact} {T s : PTree}
    (hT : IsProofTree Sig D α T) (hs : IsSubtree s T) (hne : s.children ≠ []) :
    ∃ r ∈ Sig, ∃ h : ℕ → ℕ, s.label = r.head.inst h ∧
      ∀ a ∈ r.body, ∃ c ∈ s.children, c.label = a.inst h := by
  obtain ⟨r, hr, h, hl, hperm⟩ := (hT.2 s hs).2.2 hne
  refine ⟨r, hr, h, hl, fun a ha => ?_⟩
  have hm : a.inst h ∈ s.children.map PTree.label := hperm.symm.subset (List.mem_map_of_mem ha)
  exact List.mem_map.mp hm

theorem leaf_of_edb {D : Finset Fact} {α : Fact} {T s : PTree}
    (hT : IsProofTree hSig D α T) (hs : IsSubtree s T)
    (hp : s.label.pred = pMeta ∨ s.label.pred = pW) : s.children = [] ∧ s.label ∈ D := by
  by_cases hne : s.children = []
  · exact ⟨hne, (hT.2 s hs).2.1 hne⟩
  · exfalso
    obtain ⟨r, hr, h, hl, -⟩ := node_children hT hs hne
    rw [hl] at hp
    simp only [Atom.inst] at hp
    rcases head_pred hr with h1 | h1 | h1 | h1 <;> rcases hp with hp | hp <;> rw [h1] at hp <;>
      simp [pMeta, pW, pAns, pCur, pV1, pV0] at hp

theorem chain {val : ℕ → Bool} (hC : Good C val) {α : Fact} {T : PTree}
    (hT : IsProofTree hSig (db C) α T) :
    ∀ s, IsSubtree s T → ∀ v ≤ C.total, s.label = ⟨pCur, [C.id v]⟩ →
      metaFact C ∈ support s ∧ ∀ u, v ≤ u → u < C.total → wFact C u ∈ support s
  | s, hs, v, hv, hl => by
    have hne : s.children ≠ [] := by
      intro hne
      have hm := (hT.2 s hs).2.1 hne
      rw [hl] at hm
      rcases (mem_db C).mp hm with he | ⟨v, -, he⟩ <;> simp [metaFact, wFact, pCur, pMeta, pW] at he
    obtain ⟨r, hr, h, hl', hch⟩ := node_children hT hs hne
    rw [hl] at hl'
    rw [mem_hSig] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try (simp [rAns, rT, rF, rAnd1, rAnd0a, rAnd0b, rOr1a, rOr1b, rOr0, rNot1, rNot0,
            u1, u0, Atom.inst, pAns, pCur, pV1, pV0] at hl')
    · -- rNext
      simp only [rNext, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq,
        and_true, true_and] at hl'
      obtain ⟨cw, hcw, hcwl⟩ := hch wAtom (by simp [rNext])
      obtain ⟨cc, hcc, hccl⟩ := hch ⟨pCur, [4]⟩ (by simp [rNext])
      have hcwT : IsSubtree cw T := IsSubtree.trans (IsSubtree.of_mem hcw) hs
      have hccT : IsSubtree cc T := IsSubtree.trans (IsSubtree.of_mem hcc) hs
      obtain ⟨hleaf, hmem⟩ := leaf_of_edb hT hcwT (by rw [hcwl]; exact Or.inr rfl)
      rw [hcwl] at hmem
      obtain ⟨u', hu', h0, -, -, -, h4, hwe⟩ := wInst_mem hmem
      have e : v = u' := hC.id_inj _ _ hv hu'.le (hl'.2.trans h0)
      subst e
      have hrec := chain hC hT cc hccT (v + 1) (by omega) (by
        rw [hccl]; simp [Atom.inst, h4])
      refine ⟨support_mono (IsSubtree.of_mem hcc) hrec.1, fun u hu hut => ?_⟩
      rcases Nat.eq_or_lt_of_le hu with rfl | hu
      · have := mem_support_of_leaf hleaf
        rw [hcwl, hwe] at this
        exact support_mono (IsSubtree.of_mem hcw) this
      · exact support_mono (IsSubtree.of_mem hcc) (hrec.2 u hu hut)
    · -- rLast
      simp only [rLast, Atom.inst, List.map_cons, List.map_nil, Fact.mk.injEq, List.cons.injEq,
        and_true, true_and] at hl'
      obtain ⟨cm, hcm, hcml⟩ := hch (metaT 5) (by simp [rLast])
      have hcmT : IsSubtree cm T := IsSubtree.trans (IsSubtree.of_mem hcm) hs
      obtain ⟨hleaf, hmem⟩ := leaf_of_edb hT hcmT (by rw [hcml]; exact Or.inl rfl)
      rw [hcml] at hmem
      obtain ⟨-, h11, -, -, hme⟩ := metaInst_mem hmem
      have e : v = C.total := hC.id_inj _ _ hv le_rfl (hl'.2.trans h11)
      refine ⟨?_, fun u hu hut => by omega⟩
      have := mem_support_of_leaf hleaf
      rw [hcml, hme] at this
      exact support_mono (IsSubtree.of_mem hcm) this
termination_by s => sizeOf s
decreasing_by exact sizeOf_lt_of_mem_children hcc

theorem support_eq {val : ℕ → Bool} (hC : Good C val) {T : PTree}
    (hT : IsProofTree hSig (db C) ⟨pAns, []⟩ T) : support T = ↑(db C) := by
  apply Set.Subset.antisymm
  · rintro f ⟨s, hs, hl, rfl⟩
    exact (hT.2 s hs).2.1 hl
  · have hne : T.children ≠ [] := by
      intro hne
      have hm := (hT.2 T (IsSubtree.refl T)).2.1 hne
      rw [hT.1] at hm
      rcases (mem_db C).mp hm with he | ⟨v, -, he⟩ <;> simp [metaFact, wFact, pAns, pMeta, pW] at he
    obtain ⟨r, hr, h, hl', hch⟩ := node_children hT (IsSubtree.refl T) hne
    rw [hT.1] at hl'
    rw [mem_hSig] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try (simp [rNext, rLast, rT, rF, rAnd1, rAnd0a, rAnd0b, rOr1a, rOr1b, rOr0, rNot1, rNot0,
            u1, u0, Atom.inst, pAns, pCur, pV1, pV0] at hl')
    obtain ⟨cm, hcm, hcml⟩ := hch (metaT 5) (by simp [rAns])
    obtain ⟨cc, hcc, hccl⟩ := hch ⟨pCur, [10]⟩ (by simp [rAns])
    have hcmT : IsSubtree cm T := IsSubtree.of_mem hcm
    have hccT : IsSubtree cc T := IsSubtree.of_mem hcc
    obtain ⟨-, hmem⟩ := leaf_of_edb hT hcmT (by rw [hcml]; exact Or.inl rfl)
    rw [hcml] at hmem
    obtain ⟨h10, -, -, -, -⟩ := metaInst_mem hmem
    have hc := chain hC hT cc hccT 0 (Nat.zero_le _) (by rw [hccl]; simp [Atom.inst, h10])
    intro f hf
    rcases (mem_db C).mp hf with rfl | ⟨u, hu, rfl⟩
    · exact support_mono hccT hc.1
    · exact support_mono hccT (hc.2 u (Nat.zero_le _) hu)

/-! ### The instances of the lower bound -/

/-- The fixed part of the lower bound, for the class `pt`. -/
def hParam (pt : Case) : Param := ⟨pt, hSig, pAns, hSig_wf, pAns_idb⟩

/-- The instance `(D, (), D)` of a circuit. -/
def inst (C : Circ) : Instance := ⟨db C, [], db C⟩

/-- **The instance of a circuit is a yes-instance exactly when the circuit outputs true.** -/
theorem isYes_iff {val : ℕ → Bool} (hC : Good C val) (pt : Case) :
    IsYes (hParam pt) (inst C) ↔ val C.out = true := by
  simp only [IsYes, hParam, inst]
  rw [inWhyMin_iff hSig_wf (db_over C) (Finset.Subset.refl _), derivable_ans_iff hC]
  constructor
  · rintro ⟨-, -, -, -, h, -⟩
    exact h
  · intro hval
    refine ⟨db_over C, rfl, by simp, Finset.Subset.refl _, hval, fun β hβ hd => ?_⟩
    have hsub : (↑(db C) \ {β} : Set Fact) ⊆ ↑(db C) := Set.diff_subset
    obtain ⟨T, hT, -, -, hsupp⟩ := exists_good_tree hSig_wf (db_over C) hsub hd
    rw [support_eq hC hT] at hsupp
    have := hsupp (Finset.mem_coe.mpr hβ)
    simp at this

end Problem.Hard
