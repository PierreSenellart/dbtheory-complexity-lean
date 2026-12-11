import Proof.MForm1

open FirstOrder Language Structure DescriptiveComplexity Problem Spec
open Classical

set_option linter.unusedSectionVars false

namespace Mem

variable {q : Param}

def idxN (σ : Prog q) (x : ℕ) (hx : x ∈ vs σ.1) : Fin (NN q) :=
  ⟨vidx σ.1 x hx, lt_of_lt_of_le (vidx σ.1 x hx).2 (nV_le q σ)⟩

theorem hOfN_eq {α : Type} [Inhabited α] (σ : Prog q) (y : Fin (NN q) → α) {x : ℕ}
    (hx : x ∈ vs σ.1) : hOfN σ y x = y (idxN σ x hx) := by
  simp [hOfN, hx, idxN]

def avars {γ : Type} (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    Fin a.vars.length → γ := fun i => v (idxN σ (a.vars[i]) (mem_vs ha (List.getElem_mem i.2)))

theorem harA (σ : Prog q) {a : RAtom} (ha : a ∈ σ.1.atoms) : arity q a.pred = a.vars.length :=
  arity_eq ⟨σ.1, σ.2, a, ha, rfl, rfl⟩

def aargs {γ : Type} (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    Fin (arity q a.pred) → γ := avars σ v a ha ∘ Fin.cast (harA σ ha)

variable {A : Type} [(L q).Structure A] [LinearOrder A] [Inhabited A]

theorem ofFn_avars {γ : Type} (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms)
    (w : γ → A) : List.ofFn (w ∘ avars σ v a ha) = (instN σ (w ∘ v) a).args := by
  simp only [instN, ginst]
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [avars, hOfN_eq σ (w ∘ v) (mem_vs ha (List.getElem_mem (by simpa using h1)))]

theorem ofFn_aargs {γ : Type} (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms)
    (w : γ → A) : List.ofFn (w ∘ aargs σ v a ha) = (instN σ (w ∘ v) a).args := by
  rw [← ofFn_avars σ v a ha w]
  apply List.ext_getElem (by simp [harA σ ha])
  intro n h1 h2
  simp [aargs]

theorem instN_pred (σ : Prog q) (y : Fin (NN q) → A) (a : RAtom) : (instN σ y a).pred = a.pred := rfl

section Builders

variable {γ : Type}

/-- `x` is in the active domain. -/
noncomputable def inDomF (x : γ) : (L2 q).Formula γ :=
  Formula.iSup fun p : Edb q => Formula.iSup fun m : Fin (arity q p) =>
    Formula.iExs (Fin (arity q p))
      (atF (sInp (rDb p)) (fun k => Sum.inr k) ⊓ eqV (Sum.inr m) (Sum.inl x))

noncomputable def inBaseF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    (L2 q).Formula γ :=
  Formula.iInf fun i : Fin a.vars.length => inDomF (avars σ v a ha i)

noncomputable def dbAtF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    (L2 q).Formula γ :=
  if hp : a.pred ∈ edbPreds q then atF (sInp (rDb ⟨a.pred, hp⟩)) (aargs σ v a ha) else ⊥

noncomputable def bagAtF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    (L2 q).Formula γ :=
  if hp : a.pred ∈ edbPreds q then atF (sInp (rBag ⟨a.pred, hp⟩)) (aargs σ v a ha) else ⊥

noncomputable def cntAtF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms)
    (x : γ) : (L2 q).Formula γ :=
  if hp : a.pred ∈ edbPreds q then
    atF (sCur (.inr (.inr ⟨a.pred, hp⟩))) (Fin.snoc (aargs σ v a ha) x : Fin (arity q a.pred + 1) → γ)
  else ⊥

noncomputable def posF2 (x : γ) : (L2 q).Formula γ := atF (sInp (rPos q)) ![x]
noncomputable def leF2 (x y : γ) : (L2 q).Formula γ := atF (sInp (rLe q)) ![x, y]

noncomputable def decF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms)
    (x : γ) : (L2 q).Formula γ :=
  posF2 x ⊓ (cntAtF σ v a ha x).iff (Formula.iExs (Fin 1)
    (posF2 (Sum.inr 0) ⊓ (leF2 (Sum.inr 0) (Sum.inl x) ⊓ (∼(eqV (Sum.inr 0) (Sum.inl x)) ⊓
      cntAtF σ (Sum.inl ∘ v) a ha (Sum.inr 0)))))

noncomputable def factEqF (σ' : Prog q) (y' : Fin (NN q) → γ) (σ : Prog q) (v : Fin (NN q) → γ)
    (a : RAtom) (ha : a ∈ σ.1.atoms) : (L2 q).Formula γ :=
  if h : σ'.1.head.pred = a.pred ∧ σ'.1.head.vars.length = a.vars.length then
    Formula.iInf fun i : Fin a.vars.length =>
      eqV (avars σ' y' σ'.1.head List.mem_cons_self (Fin.cast h.2.symm i)) (avars σ v a ha i)
  else ⊥

end Builders

section Realize

variable {ρ ρ' : MSt q A} {γ : Type} {w : γ → A}

theorem R2_inDomF (x : γ) : R2 ρ ρ' (inDomF x) w ↔ (sInst q A).InDom (w x) := by
  simp only [inDomF, R2_iSup, R2_iExs, R2_inf, R2_inp, R2_eqV, Sum.elim_inr, Sum.elim_inl]
  constructor
  · rintro ⟨p, m, z, hz, hm⟩
    refine ⟨⟨p.1, List.ofFn z⟩, ⟨p.2, (Spec.relOn_ofFn _ _).mpr hz⟩, ?_⟩
    rw [← hm]; exact List.mem_ofFn.mpr ⟨m, rfl⟩
  · rintro ⟨f, ⟨hp, hr⟩, hc⟩
    obtain ⟨z, hz, hR⟩ := (Spec.relOn_iff _ _).mp hr
    rw [hz] at hc
    obtain ⟨m, hm⟩ := List.mem_ofFn.mp hc
    exact ⟨⟨f.pred, hp⟩, m, z, hR, hm⟩

theorem R2_inBaseF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    R2 ρ ρ' (inBaseF σ v a ha) w ↔ (sInst q A).InBase q (instN σ (w ∘ v) a) := by
  simp only [inBaseF, R2_iInf, R2_inDomF]
  unfold Inst.InBase
  rw [← ofFn_avars σ v a ha w]
  constructor
  · intro h
    refine ⟨by rw [List.length_ofFn]; exact ⟨σ.1, σ.2, a, ha, rfl, rfl⟩, fun c hc => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact h i
  · rintro ⟨-, h⟩ i
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem R2_dbAtF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    R2 ρ ρ' (dbAtF σ v a ha) w ↔ (sInst q A).db (instN σ (w ∘ v) a) := by
  unfold dbAtF
  split_ifs with hp
  · rw [R2_inp]
    show _ ↔ ∃ hp : a.pred ∈ edbPreds q, RelOn (rDb ⟨a.pred, hp⟩) (instN σ (w ∘ v) a).args
    rw [← ofFn_aargs σ v a ha w]
    exact ⟨fun h => ⟨hp, (Spec.relOn_ofFn _ _).mpr h⟩, fun ⟨_, h⟩ => (Spec.relOn_ofFn _ _).mp h⟩
  · simp only [R2_bot, false_iff]
    rintro ⟨hp', -⟩; exact hp hp'

theorem R2_bagAtF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) :
    R2 ρ ρ' (bagAtF σ v a ha) w ↔ (sInst q A).inBag (instN σ (w ∘ v) a) := by
  unfold bagAtF
  split_ifs with hp
  · rw [R2_inp]
    show _ ↔ ∃ hp : a.pred ∈ edbPreds q, RelOn (rBag ⟨a.pred, hp⟩) (instN σ (w ∘ v) a).args
    rw [← ofFn_aargs σ v a ha w]
    exact ⟨fun h => ⟨hp, (Spec.relOn_ofFn _ _).mpr h⟩, fun ⟨_, h⟩ => (Spec.relOn_ofFn _ _).mp h⟩
  · simp only [R2_bot, false_iff]
    rintro ⟨hp', -⟩; exact hp hp'

theorem R2_cntAtF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) (x : γ) :
    R2 ρ ρ' (cntAtF σ v a ha x) w ↔ CntF ρ (instN σ (w ∘ v) a) (w x) := by
  unfold cntAtF
  split_ifs with hp
  · exact (R2_cur (ρ := ρ) (σ := ρ') (Sum.inr (Sum.inr ⟨a.pred, hp⟩)) _).trans
      ((iff_of_eq (congrArg _ (Fin.comp_snoc _ _ _))).trans
        (CntF_iff (ρ := ρ) (β := instN σ (w ∘ v) a) hp (ofFn_aargs σ v a ha w) (w x)).symm)
  · simp only [R2_bot, false_iff]
    rintro ⟨hp', -⟩; exact hp hp'

theorem R2_posF2 (x : γ) : R2 ρ ρ' (posF2 x) w ↔ IsPos q (w x) := by
  simp only [posF2, R2_inp]
  unfold IsPos
  congr! 1; funext k; fin_cases k; rfl

theorem R2_leF2 (x y : γ) : R2 ρ ρ' (leF2 x y) w ↔ LeRel q (w x) (w y) := by
  simp only [leF2, R2_inp]
  unfold LeRel
  congr! 1; funext k; fin_cases k <;> rfl

theorem R2_decF (σ : Prog q) (v : Fin (NN q) → γ) (a : RAtom) (ha : a ∈ σ.1.atoms) (x : γ) :
    R2 ρ ρ' (decF σ v a ha x) w ↔
      Dec (LeRel q) (IsPos q) (CntF ρ (instN σ (w ∘ v) a)) (w x) := by
  simp only [decF, R2_inf, R2_iff, R2_iExs, R2_not, R2_eqV, R2_posF2, R2_leF2, R2_cntAtF,
    Sum.elim_inr, Sum.elim_inl, Dec]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.trans ⟨fun ⟨i, hi⟩ => ⟨i 0, hi⟩, fun ⟨z, hz⟩ => ⟨fun _ => z, hz⟩⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.trans ⟨fun ⟨z, hz⟩ => ⟨fun _ => z, hz⟩, fun ⟨i, hi⟩ => ⟨i 0, hi⟩⟩⟩

theorem R2_factEqF (σ' : Prog q) (y' : Fin (NN q) → γ) (σ : Prog q) (v : Fin (NN q) → γ)
    (a : RAtom) (ha : a ∈ σ.1.atoms) :
    R2 ρ ρ' (factEqF σ' y' σ v a ha) w ↔ factN σ' (w ∘ y') = instN σ (w ∘ v) a := by
  unfold factEqF
  have hfa : factN σ' (w ∘ y') = instN σ' (w ∘ y') σ'.1.head := rfl
  rw [hfa]
  split_ifs with h
  · simp only [R2_iInf, R2_eqV]
    have e1 := ofFn_avars σ' y' σ'.1.head List.mem_cons_self w
    have e2 := ofFn_avars σ v a ha w
    constructor
    · intro hi
      show (⟨_, _⟩ : GFact A) = ⟨_, _⟩
      simp only [instN, ginst, GFact.mk.injEq] at e1 e2 ⊢
      refine ⟨h.1, ?_⟩
      rw [← e1, ← e2]
      apply List.ext_getElem (by simp [h.2])
      intro n h1 h2
      simp only [List.getElem_ofFn, Function.comp_apply]
      exact hi ⟨n, by simpa using h2⟩
    · intro he i
      have := congrArg GFact.args he
      simp only [instN, ginst] at e1 e2 this
      rw [← e1, ← e2] at this
      have := congrArg (fun l => l[i.val]?) this
      simp only [List.getElem?_ofFn, Function.comp_apply, List.length_map] at this
      rw [dif_pos (by rw [h.2]; exact i.2), dif_pos i.2] at this
      simp only [Option.some.injEq] at this
      exact this
  · simp only [R2_bot, false_iff]
    intro he
    apply h
    refine ⟨congrArg GFact.pred he, ?_⟩
    have := congrArg (fun g => g.args.length) he
    simpa [instN, ginst] using this

end Realize

end Mem
