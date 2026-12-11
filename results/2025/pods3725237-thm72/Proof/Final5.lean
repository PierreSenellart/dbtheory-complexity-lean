import Proof.Final4

/-!
# The containment condition, transferred to the abstract automata
-/

namespace VM

open DescriptiveComplexity FirstOrder Language Structure Spec

theorem accepts_all {A σ : Type} (M : NFA (Letter A) σ) (P : Letter A → Prop)
    (hstep : ∀ s l s', s' ∈ M.step s l → P l) {w : List (Letter A)} (hw : w ∈ M.accepts) :
    ∀ l ∈ w, P l := by
  obtain ⟨s0, -, sF, -, hr⟩ := accepts_iff_run.mp hw
  have key : ∀ (w : List (Letter A)) (s : σ), Run M s w sF → ∀ l ∈ w, P l := by
    intro w
    induction w with
    | nil => intro _ _ l hl; simp at hl
    | cons a w ih =>
      intro s hr l hl
      obtain ⟨s1, hs1, hr⟩ := Run.cons_iff.mp hr
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hstep _ _ _ hs1
      · exact ih s1 hr l hl
  exact key w s0 hr

variable {A : Type} [Language.wtile.Structure A] [LinearOrder A] (m : A) (hm : ∀ a : A, m ≤ a)
  [Fintype (Out A)] [Nonempty (Out A)]

omit [LinearOrder A] in
theorem real_shape {w : List (Letter A)} (hw : w ∈ (shapeNFA' (tsysOf A)).accepts) :
    ∀ l ∈ w, Real l :=
  accepts_all _ Real (fun s l s' h => by
    change KStep' _ _ _ _ at h
    cases h with
    | bitB h => exact h.1
    | bitT h => exact h.1
    | tileB _ h => exact h
    | tileT _ h => exact h
    | bitD h => exact h.2.1
    | tileD _ h => exact h
    | _ => trivial) hw

omit [Fintype (Out A)] [Nonempty (Out A)] in
theorem shapeLin_iff {w : List (Letter A)} :
    w ∈ (shapeLin (A := A)).accepts ↔ IsLinOrd (WTLe (A := A)) ∧ w ∈ (shapeNFA' (tsysOf A)).accepts := by
  simp only [accepts_iff_run]
  constructor
  · rintro ⟨s0, h0, sF, ⟨rfl, hl⟩, hr⟩
    exact ⟨hl, s0, h0, .kF, rfl, hr⟩
  · rintro ⟨hl, s0, h0, sF, hF, hr⟩
    exact ⟨s0, h0, sF, ⟨hF, hl⟩, hr⟩

include hm

theorem map_num_inj : ∀ {x y : List (Letter A)}, (∀ l ∈ x, Real l) → (∀ l ∈ y, Real l) →
    x.map (num m) = y.map (num m) → x = y
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: x, b :: y, hx, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [num_inj m hm (hx a (List.mem_cons_self ..)) (hy b (List.mem_cons_self ..)) h.1,
      map_num_inj (fun l hl => hx l (List.mem_cons_of_mem _ hl))
        (fun l hl => hy l (List.mem_cons_of_mem _ hl)) h.2]

/-- The kinds of the atoms `Lⱼ`. -/
def LKind (m : A) (a : ATg) (j : Option A) (pa : A) : Prop :=
  (a = .L0 ∧ j = none ∧ pa = m) ∨ (a = .Ld ∧ j = some pa ∧ WTDig pa)

theorem atoms_u {at' : Problem.Atom} (hat : at' ∈ (gamma m).atoms) (hs : at'.src = vnum m .u) :
    ∃ a j pa, LKind m a j pa ∧ at' = atomOfE (mk (.at a, pa) : Out A) := by
  obtain ⟨α, hα, rfl⟩ := mem_gammaOf.mp hat
  obtain ⟨a, pa, rfl, hk⟩ := atom_kinds m hm hα
  have hp : (atomP a 0).eval ![pa, m] := ((atomOf_iff m hm _ _).mp hα).2 |> fun _ => by
    rcases hk with ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hd⟩ <;>
      (try subst pa) <;> first | exact hm | exact hd
  simp only [atomOfE] at hs
  rw [srcOf_mk m hm hp] at hs
  have hv := mk_inj (encE_inj hs)
  simp only [Prod.mk.injEq, Tag.var.injEq] at hv
  rcases hk with ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hpa⟩ | ⟨rfl, hd⟩
  · simp [srcV] at hv
  · simp [srcV] at hv
  · simp [srcV] at hv
  · exact ⟨.L0, none, pa, Or.inl ⟨rfl, rfl, hpa⟩, rfl⟩
  · exact ⟨.Ld, some pa, pa, Or.inr ⟨rfl, rfl, hd⟩, rfl⟩

theorem atom_of_kind {a : ATg} {j : Option A} {pa : A} (hk : LKind m a j pa) :
    atomOfE (mk (.at a, pa) : Out A) ∈ (gamma m).atoms ∧
      (atomOfE (mk (.at a, pa) : Out A)).src = vnum m .u := by
  have hp : (atomP a 0).eval ![pa, m] := by
    rcases hk with ⟨rfl, -, rfl⟩ | ⟨rfl, -, hd⟩
    · exact hm
    · exact hd
  refine ⟨mem_gammaOf.mpr ⟨_, atomOf_mk m hm hp, rfl⟩, ?_⟩
  simp only [atomOfE]
  rw [srcOf_mk m hm hp]
  rcases hk with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> rfl

/-- The indices of the atoms `Lⱼ`, read on the instance. -/
def JS (j : Option A) : Prop := j = none ∨ ∃ d, WTDig d ∧ j = some d

theorem kind_of_JS {j : Option A} (hj : JS j) : ∃ a pa, LKind m a j pa := by
  rcases hj with rfl | ⟨d, hd, rfl⟩
  · exact ⟨.L0, m, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨.Ld, d, Or.inr ⟨rfl, rfl, hd⟩⟩

/-- **The containment condition**, transferred. -/
theorem cont_iff : Cont (vnum m .u) (Klang m) (gamma m) ↔
    (IsLinOrd (WTLe (A := A)) → ∀ w' ∈ (shapeNFA' (tsysOf A)).accepts,
      ∃ z', z' <:+: w' ∧ ∀ j, JS j → z' ∈ (lNFA (tsysOf A) j).accepts) := by
  constructor
  · intro hC hl w' hw'
    have hwK : w'.map (num m) ∈ Klang m :=
      (lang_K m hm _).mpr ⟨w', shapeLin_iff.mpr ⟨hl, hw'⟩, real_shape hw', rfl⟩
    obtain ⟨w1, z, w2, heq, hz⟩ := hC _ hwK
    have hinf : z <:+: w'.map (num m) := ⟨w1, w2, heq.symm⟩
    obtain ⟨z', hz', rfl⟩ := List.infix_map_iff.mp hinf
    refine ⟨z', hz', fun j hj => ?_⟩
    obtain ⟨a, pa, hk⟩ := kind_of_JS m hm hj
    obtain ⟨hmem, hsrc⟩ := atom_of_kind m hm hk
    have := hz _ hmem hsrc
    rw [language_atomOfE, lang_L m hm hk] at this
    obtain ⟨y, hy, hyr, he⟩ := this
    have hz'r : ∀ l ∈ z', Real l := fun l hl => real_shape hw' l (hz'.subset hl)
    rw [map_num_inj m hm hz'r hyr he]
    exact hy
  · intro hR w hw
    obtain ⟨w', hw', hr, rfl⟩ := (lang_K m hm w).mp hw
    obtain ⟨hl, hw'⟩ := shapeLin_iff.mp hw'
    obtain ⟨z', ⟨s, t, hst⟩, hz'⟩ := hR hl w' hw'
    refine ⟨s.map (num m), z'.map (num m), t.map (num m), by rw [← hst]; simp, fun at' hat hs => ?_⟩
    obtain ⟨a, j, pa, hk, rfl⟩ := atoms_u m hm hat hs
    rw [language_atomOfE, lang_L m hm hk]
    have hjs : JS j := by
      rcases hk with ⟨-, rfl, -⟩ | ⟨-, rfl, hd⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨pa, hd, rfl⟩
    exact ⟨z', hz' j hjs, fun l hl => hr l (by rw [← hst]; simp [hl]), rfl⟩

end VM
