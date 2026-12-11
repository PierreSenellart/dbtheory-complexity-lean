import Proof.OutRead

/-!
# Names in the output: injectivity, and the shape of padded atoms
-/

namespace Proof

open Problem DescriptiveComplexity FinSat FirstOrder Language

section Names

variable {A : Type} [Language.finsat.Structure A] [LinearOrder A] [Finite A] [Nonempty A]

theorem nameOf_inj {p q : OT × Tup A} (hp : p.1.isPos) (hq : q.1.isPos)
    (hdp : OutDom (amin A) p) (hdq : OutDom (amin A) q) (h : nameOf p = nameOf q) : p = q := by
  rw [nameOf, nameOf, dif_pos hdp, dif_pos hdq] at h
  have := Nat.pow_right_injective (le_refl 2) h
  exact congrArg Subtype.val (rank_inj' ((pos_iff _).mpr hp) ((pos_iff _).mpr hq) this)

theorem tupI_inj {ii jj : Fin 5 → A} {x y a0 : A} (h : tupI ii x a0 = tupI jj y a0) :
    ii = jj ∧ x = y := by
  refine ⟨?_, by simpa using congrFun h 5⟩
  have := congrArg ix h
  simpa using this

theorem symTup_inj {s s' : Sym A} (hk : s.key = s'.key)
    (h : symTup (amin A) s = symTup (amin A) s') : s = s' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  cases s <;> cases s' <;> simp_all [Sym.key, symTup, Sym.idx3]

/-- The name of a symbol. -/
noncomputable def rnO (s : Sym A) : ℕ := nameOf (symPos (amin A) s)
/-- The name of `R`. -/
noncomputable def rRO : ℕ := nameOf ((.nR, cTup (amin A)) : OT × Tup A)
/-- The name of `V`. -/
noncomputable def rVO : ℕ := nameOf ((.nV, cTup (amin A)) : OT × Tup A)
/-- The names of the variables of the monomials. -/
noncomputable def νvO (p : MT × (Fin 5 → A)) (v : RK × A) : ℕ :=
  nameOf (varPos (amin A) p.1 p.2 v)
/-- The names of the aliens. -/
noncomputable def νaO (p : MT × (Fin 5 → A)) : ℕ := nameOf (alPos (amin A) p.1 p.2)

theorem rnO_inj : Function.Injective (rnO (A := A)) := by
  intro s s' h
  have := nameOf_inj (by simp [symPos, OT.isPos]) (by simp [symPos, OT.isPos])
    (by simp [symPos, OutDom]) (by simp [symPos, OutDom]) h
  simp only [symPos, Prod.mk.injEq, OT.nSym.injEq] at this
  exact symTup_inj this.1 this.2

theorem rRO_ne_rVO : rRO (A := A) ≠ rVO (A := A) := by
  intro h
  have := nameOf_inj (by simp [OT.isPos]) (by simp [OT.isPos]) (by simp [OutDom])
    (by simp [OutDom]) h
  simp at this

theorem rnO_ne_rRO (s : Sym A) : rnO s ≠ rRO (A := A) := by
  intro h
  have := nameOf_inj (by simp [symPos, OT.isPos]) (by simp [OT.isPos]) (by simp [symPos, OutDom])
    (by simp [OutDom]) h
  simp [symPos] at this

theorem rnO_ne_rVO (s : Sym A) : rnO s ≠ rVO (A := A) := by
  intro h
  have := nameOf_inj (by simp [symPos, OT.isPos]) (by simp [OT.isPos]) (by simp [symPos, OutDom])
    (by simp [OutDom]) h
  simp [symPos] at this

theorem νvO_inj (p q : MT × (Fin 5 → A)) (v w : RK × A) (h : νvO p v = νvO q w) :
    p = q ∧ v = w := by
  have := nameOf_inj (by simp [varPos, OT.isPos]) (by simp [varPos, OT.isPos])
    (by simp [varPos, OutDom]) (by simp [varPos, OutDom]) h
  simp only [varPos, Prod.mk.injEq, OT.nVar.injEq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  obtain ⟨h4, h5⟩ := tupI_inj h3
  exact ⟨Prod.ext h1 h4, Prod.ext h2 h5⟩

theorem νaO_inj : Function.Injective (νaO (A := A)) := by
  intro p q h
  have := nameOf_inj (by simp [alPos, OT.isPos]) (by simp [alPos, OT.isPos])
    (by simp [alPos, OutDom]) (by simp [alPos, OutDom]) h
  simp only [alPos, Prod.mk.injEq, OT.nAl.injEq] at this
  exact Prod.ext this.1 (tupI_inj this.2).1

theorem νvO_ne_νaO (p : MT × (Fin 5 → A)) (v : RK × A) (q : MT × (Fin 5 → A)) :
    νvO p v ≠ νaO q := by
  intro h
  have := nameOf_inj (by simp [varPos, OT.isPos]) (by simp [alPos, OT.isPos])
    (by simp [varPos, OutDom]) (by simp [alPos, OutDom]) h
  simp [varPos, alPos] at this

/-- The arguments of a padded atom `u, w, …, w`. -/
theorem els_map_pat {X : Type} (u w : X) :
    (els A).map (fun q => if q = amin A then u else w) ++ [w] =
      u :: List.replicate (els A).length w := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Nat.card A = m + 1 := ⟨Nat.card A - 1, by have := card_pos' (A := A); omega⟩
  have hels : els A = List.ofFn (fun j : Fin (m + 1) => ordE A (Fin.cast hm.symm j)) := by
    rw [els, List.ofFn_congr hm]
  rw [hels, List.map_ofFn, List.ofFn_succ, List.length_ofFn, List.replicate_succ', List.cons_append]
  congr 1
  · simp only [Function.comp_apply]
    rw [if_pos]; rw [← ordE_zero]; rfl
  · congr 1
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [Function.comp_apply]
    rw [if_neg]
    exact ordE_ne_amin _ (by simp)

end Names

end Proof
