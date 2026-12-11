import Proof.OutStr

/-!
# The output is well-formed
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section Tuples

variable {A : Type}

@[simp] theorem ix_tupI (ii : Fin 5 → A) (x a0 : A) : ix (tupI ii x a0) = ii := by
  funext j; simp [ix, tupI, j.2]

@[simp] theorem tupI_five (ii : Fin 5 → A) (x a0 : A) : tupI ii x a0 5 = x := by
  simp [tupI]

@[simp] theorem ix_tup2 (ii jj : Fin 5 → A) : ix (tup2 ii jj) = ii := by
  funext j; simp [ix, tup2, j.2]

@[simp] theorem ix2_tup2 (ii jj : Fin 5 → A) : ix2 (tup2 ii jj) = jj := by
  funext j; simp [ix2, tup2]

end Tuples

section WF

variable {A : Type} [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem owner_dom (x : OT × Tup A) (hx : OutDom (amin A) x) (ha : x.1.isAtom) :
    OutDom (amin A) (owner (amin A) x) := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp only [OT.isAtom] at ha
  all_goals first
    | (simp only [owner, OutDom]; done)
    | skip
  case am t ak =>
    simp only [owner]
    split_ifs with hb
    · simp [OutDom]
    · simp only [OutDom, ix_tupI] at hx ⊢
      exact ⟨by simpa using hb, hx.1, trivial⟩
  all_goals (simp only [owner, OutDom, ix_tupI] at hx ⊢; exact ⟨hx.1, hx.2.1, trivial⟩)


theorem relPos_isPos (x : OT × Tup A) : (relPos (amin A) x).1.isPos := by
  obtain ⟨t, w⟩ := x
  cases t <;> simp [relPos, symPos, OT.isPos]

theorem argT_var_isPos {x : OT × Tup A} {o : Option A} {b : OT × Tup A}
    (h : argT (amin A) x o = .var b) : b.1.isPos := by
  obtain ⟨t, w⟩ := x
  cases t <;> cases o <;> simp only [argT] at h <;>
    first
    | (cases h; simp [varPos, alPos, OT.isPos]; done)
    | (split_ifs at h <;> cases h <;> simp [varPos, alPos, OT.isPos]; done)
    | (split at h <;> cases h; simp [varPos, OT.isPos])
    | cases h

theorem posLt_irrefl (x : OT × Tup A) : ¬ PosLt x x := by
  rintro ⟨-, -, h | ⟨-, h⟩⟩
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem posLt_trans {x y z : OT × Tup A} (h1 : PosLt x y) (h2 : PosLt y z) : PosLt x z := by
  obtain ⟨hx, hy, h1⟩ := h1
  obtain ⟨-, hz, h2⟩ := h2
  refine ⟨hx, hz, ?_⟩
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · rw [← e2]; exact Or.inl h1
  · rw [e1]; exact Or.inl h2
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

theorem posLt_total {x y : OT × Tup A} (hx : x.1.isPos) (hy : y.1.isPos) :
    x = y ∨ PosLt x y ∨ PosLt y x := by
  rcases lt_trichotomy x.1.posRank y.1.posRank with h | h | h
  · exact Or.inr (Or.inl ⟨hx, hy, Or.inl h⟩)
  · have ht := OT.posRank_injective hx hy h
    rcases lt_trichotomy (toLex x.2) (toLex y.2) with h' | h' | h'
    · exact Or.inr (Or.inl ⟨hx, hy, Or.inr ⟨ht, h'⟩⟩)
    · exact Or.inl (Prod.ext ht (toLex.injective h'))
    · exact Or.inr (Or.inr ⟨hy, hx, Or.inr ⟨ht.symm, h'⟩⟩)
  · exact Or.inr (Or.inr ⟨hy, hx, Or.inl h⟩)

theorem hasArg_iff (a p : Out A) :
    Spec.HasArg a p ↔ a.1.1.isAtom ∧ ∃ o, argOf (amin A) a.1 p.1 = some o := by
  unfold Spec.HasArg
  rw [argVar_iff, argCnst_iff, argMars_iff, argVenus_iff]
  constructor
  · rintro (⟨h, o, ho, -⟩ | h | ⟨h, o, ho, -⟩ | ⟨h, o, ho, -⟩)
    · exact ⟨h, o, ho⟩
    · exact h.elim
    · exact ⟨h, o, ho⟩
    · exact ⟨h, o, ho⟩
  · rintro ⟨h, o, ho⟩
    cases hT : argT (amin A) a.1 o with
    | var b => exact Or.inl ⟨h, o, ho, b, hT⟩
    | mars => exact Or.inr (Or.inr (Or.inl ⟨h, o, ho, hT⟩))
    | venus => exact Or.inr (Or.inr (Or.inr ⟨h, o, ho, hT⟩))

/-- The output is well-formed. -/
theorem OT.cls (t : OT) : (∃ t', t = .cq t') ∨ t = .big ∨ t.isPos ∨ t.isAtom := by
  cases t <;> simp [OT.isPos, OT.isAtom]

theorem argOf_slot_or_extra {a p : OT × Tup A} {o : Option A} (h : argOf (amin A) a p = some o) :
    p.1 = .slot ∨ (p.1 = .extra ∧ hasExtra (amin A) a.1 = true) := by
  obtain ⟨tp, wp⟩ := p
  unfold argOf at h
  cases tp <;> simp_all

theorem out_wf : Spec.WF (Out A) := by
  have hbig : ∀ c : Out A, c.1.1 = .big → c.1 = (.big, cTup (amin A)) := by
    rintro ⟨⟨t, w⟩, hc⟩ (rfl : t = _)
    exact Prod.ext rfl hc
  let b0 : Out A := ⟨(.big, cTup (amin A)), rfl⟩
  have hexatom : ∀ x : Out A, x.1.1.isAtom → ∃ q : Out A, Spec.AtomIn x q := fun x hx =>
    ⟨⟨owner (amin A) x.1, owner_dom x.1 x.2 hx⟩, hx, rfl⟩
  have hown : ∀ x : OT × Tup A, (∃ t, (owner (amin A) x).1 = .cq t) ∨
      (owner (amin A) x).1 = .big := by
    rintro ⟨t, w⟩
    cases t <;> simp only [owner] <;> (try split_ifs) <;> simp
  refine ⟨fun x => ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨b0, rfl, fun c hc => Subtype.ext (hbig c hc)⟩,
    fun a q h => ⟨?_, ?_⟩, ⟨fun x y h => ⟨h.1, h.2.1⟩, fun x h => posLt_irrefl _ h,
      fun x y z h1 h2 => posLt_trans h1 h2, fun x y hx hy => ?_⟩, fun a p h => ?_,
    fun a p => ?_, fun a p r h hr => ?_, fun a p b h => ?_⟩
  · rw [small_iff, big_iff, pos_iff]
    rcases OT.cls x.1.1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (hexatom x h)))
  · rw [small_iff, big_iff]; rintro ⟨t, h⟩; rw [h]; simp
  · rw [small_iff, pos_iff]; rintro ⟨t, h⟩; rw [h]; simp [OT.isPos]
  · rw [big_iff, pos_iff]; intro h; rw [h]; simp [OT.isPos]
  · intro q hq
    rw [atomIn_iff] at hq
    rw [small_iff, big_iff, pos_iff]
    have := hq.1
    generalize x.1.1 = t at this ⊢
    cases t <;> simp_all [OT.isAtom, OT.isPos]
  · rw [atomIn_iff] at h
    rw [small_iff, big_iff, h.2]
    exact hown a.1
  · intro r hr
    rw [atomIn_iff] at h hr
    exact Subtype.ext (hr.2.trans h.2.symm)
  · rcases posLt_total hx hy with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rw [relBit_iff, hasArg_iff] at h
    rcases h with ⟨ha, hp⟩ | ⟨ha, o, ho⟩
    · exact ⟨hexatom a ha, by rw [pos_iff, hp]; exact relPos_isPos _⟩
    · refine ⟨hexatom a ha, ?_⟩
      rw [pos_iff]
      rcases argOf_slot_or_extra ho with h | ⟨h, -⟩ <;> rw [h] <;> trivial
  · simp only [argVar_iff, argCnst_iff, argMars_iff, argVenus_iff]
    refine ⟨fun _ h => h, fun ⟨_, o, ho, b, hb⟩ ⟨_, o', ho', hm⟩ => ?_,
      fun ⟨_, o, ho, b, hb⟩ ⟨_, o', ho', hm⟩ => ?_, fun h _ => h, fun h _ => h,
      fun ⟨_, o, ho, hm⟩ ⟨_, o', ho', hv⟩ => ?_⟩
    · rw [ho] at ho'; cases ho'; rw [hb] at hm; cases hm
    · rw [ho] at ho'; cases ho'; rw [hb] at hm; cases hm
    · rw [ho] at ho'; cases ho'; rw [hm] at hv; cases hv
  · rw [hasArg_iff] at h ⊢
    obtain ⟨ha, o, ho⟩ := h
    refine ⟨ha, ?_⟩
    rw [lt_iff] at hr
    obtain ⟨hrp, -, hlt⟩ := hr
    have hslot : ∀ t : OT, t.isPos → t.posRank = 0 → t = .slot := fun t ht h0 =>
      OT.posRank_injective ht (by simp [OT.isPos]) (by rw [h0]; rfl)
    have hr0 : r.1.1 = .slot ∨ (r.1.1 = .extra ∧ r.1.1 = p.1.1) := by
      rcases argOf_slot_or_extra ho with hp | ⟨hp, -⟩ <;> rw [hp] at hlt
      · rcases hlt with hlt | ⟨e, -⟩
        · simp [OT.posRank] at hlt
        · exact Or.inl e
      · rcases hlt with hlt | ⟨e, -⟩
        · exact Or.inl (hslot _ hrp (Nat.lt_one_iff.mp hlt))
        · exact Or.inr ⟨e, e.trans hp.symm⟩
    rcases hr0 with h0 | ⟨h0, e⟩
    · refine ⟨some (r.1.2 0), ?_⟩
      unfold argOf; rw [h0]
    · exfalso
      rcases argOf_slot_or_extra ho with hp | ⟨hp, -⟩
      · rw [hp] at e; rw [e] at h0; cases h0
      · obtain ⟨⟨tr, wr⟩, hrd⟩ := r
        obtain ⟨⟨tp, wp⟩, hpd⟩ := p
        simp only at h0 hp hlt
        subst h0 hp
        have e1 : wr = cTup (amin A) := hrd
        have e2 : wp = cTup (amin A) := hpd
        rcases hlt with hlt | ⟨-, hlex⟩
        · exact lt_irrefl _ hlt
        · rw [e1, e2] at hlex; exact lt_irrefl _ hlex
  · rw [argBit_iff] at h
    obtain ⟨ha, o, ho, hb⟩ := h
    exact ⟨Or.inl ⟨ha, o, ho, _, hb⟩, argT_var_isPos hb⟩

end WF

end Proof
