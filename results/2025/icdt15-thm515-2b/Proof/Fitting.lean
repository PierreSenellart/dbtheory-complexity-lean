import Proof.Basic

/-!
# A criterion for the existence of a fitting candidate

For a list `es` of positive examples, the candidates fitting them all are the CQs
mapping to the *labelled product* of `es`: its elements are tuples of values together with
a label, `none` or the index `j` of an answer variable (allowed when the tuple is the
`j`-th answer tuple), and its facts are the products of facts, every argument labelled
independently. A fitting candidate exists iff that product is safe and maps to no negative
example (`Crit`).
-/

namespace Problem

/-- `R` occurs with `n` arguments in the instance. -/
def Instance.Sig (x : Instance) (R n : ℕ) : Prop :=
  ∃ β ∈ x.Atoms, β.rel = R ∧ β.args.length = n

/-- A fitting candidate exists. -/
def Instance.FitExists (x : Instance) : Prop :=
  ∃ q', x.Candidate q' ∧ q'.Fits x.pos x.neg

section Criterion

variable (x : Instance) {m : ℕ} (es : Fin m → DataExample)

/-- The `j`-th answer tuple of the product. -/
def aT (j : ℕ) : Fin m → ℕ := fun i => (es i).tuple.getD j 0

/-- `R(V)` is a fact of the product (`V t` is the tuple of values of the `t`-th argument),
over a relation symbol of the instance. -/
def ProdFact (R n : ℕ) (V : Fin n → Fin m → ℕ) : Prop :=
  x.Sig R n ∧ ∀ i, (⟨R, List.ofFn fun t => V t i⟩ : Atom) ∈ (es i).facts

/-- The labels `lab` are allowed for the arguments `V`. -/
def Valid {n : ℕ} (V : Fin n → Fin m → ℕ) (lab : Fin n → Option ℕ) : Prop :=
  ∀ t j, lab t = some j → j < x.query.head.length ∧ V t = aT es j

/-- The labelled product maps to the example `e`. -/
def Crit (e : DataExample) : Prop :=
  ∃ g : (Fin m → ℕ) → Option ℕ → ℕ,
    (∀ j < x.query.head.length, g (aT es j) (some j) = e.tuple.getD j 0) ∧
    ∀ R n V lab, ProdFact x es R n V → Valid x es V lab →
      (⟨R, List.ofFn fun t => g (V t) (lab t)⟩ : Atom) ∈ e.facts

/-- The labelled product is not safe. -/
def Unsafe : Prop :=
  ∃ j < x.query.head.length, ¬ ∃ (R n : ℕ) (V : Fin n → Fin m → ℕ) (t : Fin n),
    ProdFact x es R n V ∧ V t = aT es j

theorem ofFn_getElem_map (l : List ℕ) (f : ℕ → ℕ) :
    (List.ofFn fun t : Fin l.length => f l[t]) = l.map f :=
  List.ofFn_getElem_eq_map l f

theorem fit_sound (hwf : x.WellFormed) (hes : ∀ i, es i ∈ x.pos)
    (h : Unsafe x es ∨ ∃ e ∈ x.neg, Crit x es e) : ¬ x.FitExists := by
  classical
  rintro ⟨q', ⟨hsafe, hnd, hlen, hsig⟩, hpos, hneg⟩
  choose hs hsα hshead using fun i => hpos (es i) (hes i)
  have hhead : ∀ (j : ℕ) (hj : j < q'.head.length), (fun i => hs i q'.head[j]) = aT es j := by
    intro j hj
    funext i
    have := congrArg (fun l => l.getD j 0) (hshead i)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some] at this
    rw [aT, List.getD_eq_getElem?_getD, ← this]
  have hfact : ∀ i, ∀ α ∈ q'.body,
      (⟨α.rel, List.ofFn fun t : Fin α.args.length => hs i α.args[t]⟩ : Atom) ∈ (es i).facts := by
    intro i α hα
    rw [ofFn_getElem_map]
    exact hsα i α hα
  rcases h with ⟨j, hj, hno⟩ | ⟨e, he, g, hg1, hg2⟩
  · rw [← hlen] at hj
    obtain ⟨α, hα, hmem⟩ := hsafe _ (List.getElem_mem hj)
    apply hno
    refine ⟨α.rel, α.args.length, fun t i => hs i α.args[t],
      ⟨α.args.idxOf q'.head[j], List.idxOf_lt_length_iff.mpr hmem⟩,
      ⟨hsig α hα, fun i => hfact i α hα⟩, ?_⟩
    convert hhead j hj using 3
    exact List.getElem_idxOf _
  · apply hneg e he
    let label : ℕ → Option ℕ := fun u => if u ∈ q'.head then some (q'.head.idxOf u) else none
    refine ⟨fun u => g (fun i => hs i u) (label u), fun α hα => ?_, ?_⟩
    · have := hg2 α.rel α.args.length (fun t i => hs i α.args[t])
        (fun t => label α.args[t]) ⟨hsig α hα, fun i => hfact i α hα⟩ ?_
      · rw [ofFn_getElem_map α.args (fun u => g (fun i => hs i u) (label u))] at this
        exact this
      · intro t j' hl
        simp only [label] at hl
        split_ifs at hl with hm
        cases hl
        have hlt := List.idxOf_lt_length_iff.mpr hm
        refine ⟨hlen ▸ hlt, ?_⟩
        rw [← hhead _ hlt]
        simp only [List.getElem_idxOf]
    · have hel : e.tuple.length = q'.head.length := by rw [hlen]; exact hwf.2.2.2.1 e he
      apply List.ext_getElem (by simp [hel])
      intro j h1 h2
      simp only [List.getElem_map]
      have hj : j < q'.head.length := by simpa using h1
      have hlab : label q'.head[j] = some j := by
        simp only [label, List.getElem_mem, ite_true, List.Nodup.idxOf_getElem hnd]
      rw [hlab, hhead j hj, hg1 j (hlen ▸ hj), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2, Option.getD_some]

/-- The variable of the canonical query naming the element `(v, l)` of the product. -/
def enc {m : ℕ} (v : Fin m → ℕ) (l : Option ℕ) : ℕ :=
  Encodable.encode ((List.ofFn v, l) : List ℕ × Option ℕ)

theorem enc_inj {m : ℕ} {v v' : Fin m → ℕ} {l l' : Option ℕ} (h : enc v l = enc v' l') :
    v = v' ∧ l = l' := by
  have h' := Encodable.encode_injective h
  simp only [Prod.mk.injEq, List.ofFn_inj] at h'
  exact h'

/-- The `i`-th projection, on variables of the canonical query. -/
def dec (i : ℕ) (n : ℕ) : ℕ :=
  match (Encodable.decode n : Option (List ℕ × Option ℕ)) with
  | some p => p.1.getD i 0
  | none => 0

theorem dec_enc {m : ℕ} (i : Fin m) (v : Fin m → ℕ) (l : Option ℕ) : dec i (enc v l) = v i := by
  simp [dec, enc, List.getD_eq_getElem?_getD]

/-- The atom of the canonical query for `R(V)` with labels `lab`. -/
def mkAtom {m n : ℕ} (R : ℕ) (V : Fin n → Fin m → ℕ) (lab : Fin n → Option ℕ) : Atom :=
  ⟨R, List.ofFn fun t => enc (V t) (lab t)⟩

/-- The body of the canonical query of the labelled product, as a set. -/
def bodySet : Set Atom :=
  {α | ∃ (R n : ℕ) (V : Fin n → Fin m → ℕ) (lab : Fin n → Option ℕ),
    ProdFact x es R n V ∧ Valid x es V lab ∧ α = mkAtom R V lab}

theorem atoms_finite : x.Atoms.Finite := by
  classical
  refine Set.Finite.subset (x.query.body.toFinset ∪ x.pos.biUnion (·.facts) ∪
    x.neg.biUnion (·.facts) : Finset Atom).finite_toSet ?_
  rintro α (h | ⟨e, he, h⟩ | ⟨e, he, h⟩)
  · simp [h]
  · simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
    exact Or.inl (Or.inr ⟨e, he, h⟩)
  · simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
    exact Or.inr ⟨e, he, h⟩

theorem bodySet_finite : (bodySet x es).Finite := by
  classical
  let D : Fin m → Set ℕ := fun i => {v | ∃ α ∈ (es i).facts, v ∈ α.args}
  have hD : ∀ i, (D i).Finite := by
    intro i
    refine Set.Finite.subset ((es i).facts.biUnion fun α => α.args.toFinset).finite_toSet ?_
    rintro v ⟨α, hα, hv⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, List.mem_toFinset]
    exact ⟨α, hα, hv⟩
  let Lb : Set (Option ℕ) := {l | ∀ j, l = some j → j < x.query.head.length}
  have hLb : Lb.Finite := by
    refine Set.Finite.subset ((Set.finite_Iio x.query.head.length).image some |>.insert none) ?_
    intro l hl
    cases l with
    | none => exact Set.mem_insert _ _
    | some j => exact Set.mem_insert_of_mem _ ⟨j, hl j rfl, rfl⟩
  let sig : Set (ℕ × ℕ) := (fun α : Atom => (α.rel, α.args.length)) '' x.Atoms
  have hsig : sig.Finite := (atoms_finite x).image _
  let T : ℕ × ℕ → Set Atom := fun p => Set.image2 (fun V lab => mkAtom p.1 V lab)
    (Set.univ.pi fun _ : Fin p.2 => Set.univ.pi D) (Set.univ.pi fun _ : Fin p.2 => Lb)
  refine Set.Finite.subset (hsig.biUnion (t := T) fun p _ => Set.Finite.image2 _
    (Set.Finite.pi fun _ => Set.Finite.pi hD) (Set.Finite.pi fun _ => hLb)) ?_
  rintro α ⟨R, n, V, lab, ⟨⟨β, hβ, h1, h2⟩, hf⟩, hv, rfl⟩
  simp only [Set.mem_iUnion]
  refine ⟨(R, n), ⟨β, hβ, by simp only [h1, h2]⟩, V, ?_, lab, ?_, rfl⟩
  · intro t _ i _
    exact ⟨_, hf i, List.mem_ofFn.mpr ⟨t, rfl⟩⟩
  · intro t _ j hj
    exact (hv t j hj).1

/-- The canonical query of the labelled product. -/
noncomputable def canonQ : CQ :=
  ⟨List.ofFn fun j : Fin x.query.head.length => enc (aT es j) (some j),
    (bodySet_finite x es).toFinset.toList⟩

theorem mem_canonQ_body (α : Atom) : α ∈ (canonQ x es).body ↔ α ∈ bodySet x es := by
  simp [canonQ]

theorem fit_complete (hwf : x.WellFormed) (hes : ∀ i, es i ∈ x.pos)
    (hcov : ∀ e ∈ x.pos, ∃ i, es i = e)
    (h : ¬ x.FitExists) : Unsafe x es ∨ ∃ e ∈ x.neg, Crit x es e := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨hsafe, hcrit⟩ := hc
  apply h
  refine ⟨canonQ x es, ⟨?_, ?_, by simp [canonQ], ?_⟩, ?_, ?_⟩
  · -- safety
    intro u hu
    simp only [canonQ, List.mem_ofFn] at hu
    obtain ⟨j, rfl⟩ := hu
    by_contra hno
    refine hsafe ⟨j, j.isLt, ?_⟩
    rintro ⟨R, n, V, t, hp, hVt⟩
    apply hno
    refine ⟨mkAtom R V fun t' => if t' = t then some j else none, (mem_canonQ_body _ _ _).mpr
      ⟨R, n, V, _, hp, ?_, rfl⟩, ?_⟩
    · intro t' j' hl
      simp only at hl
      split_ifs at hl with ht
      cases hl
      subst ht
      exact ⟨j.isLt, hVt⟩
    · simp only [mkAtom, List.mem_ofFn]
      exact ⟨t, by simp [hVt]⟩
  · -- answer variables are distinct
    rw [canonQ, List.nodup_ofFn]
    intro j j' hjj
    have := (enc_inj hjj).2
    simp only [Option.some.injEq] at this
    exact Fin.ext this
  · -- relation symbols
    intro α hα
    obtain ⟨R, n, V, lab, ⟨⟨β, hβ, h1, h2⟩, _⟩, _, rfl⟩ := (mem_canonQ_body _ _ _).mp hα
    exact ⟨β, hβ, h1, by rw [h2]; simp [mkAtom]⟩
  · -- positive examples
    intro e he
    obtain ⟨i, rfl⟩ := hcov e he
    refine ⟨dec i, fun α hα => ?_, ?_⟩
    · obtain ⟨R, n, V, lab, ⟨_, hf⟩, _, rfl⟩ := (mem_canonQ_body _ _ _).mp hα
      simpa [mkAtom, Atom.map, List.map_ofFn, Function.comp_def, dec_enc] using hf i
    · have hl : (es i).tuple.length = x.query.head.length := hwf.2.2.1 _ (hes i)
      simp only [canonQ, List.map_ofFn, Function.comp_def, dec_enc, aT]
      apply List.ext_getElem (by simp [hl])
      intro j h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  · -- negative examples
    intro e he ⟨G, hG1, hG2⟩
    apply hcrit e he
    refine ⟨fun v l => G (enc v l), fun j hj => ?_, fun R n V lab hp hv => ?_⟩
    · have := congrArg (fun l => l.getD j 0) hG2
      simp only [canonQ, List.map_ofFn, Function.comp_def, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn] at this
      simp only [dite_eq_left hj, Option.getD_some] at this
      simp only [List.getD_eq_getElem?_getD]
      exact this
    · have := hG1 _ ((mem_canonQ_body _ _ _).mpr ⟨R, n, V, lab, hp, hv, rfl⟩)
      simpa [mkAtom, Atom.map, List.map_ofFn, Function.comp_def] using this

end Criterion

end Problem

namespace Problem

theorem not_isYes_iff (b : ℕ) (x : Instance) :
    ¬ IsYes b x ↔ ¬ x.WellFormed ∨ b < x.numExamples ∨
      (x.WellFormed ∧ ∃ m ≤ b, ∃ es : Fin m → DataExample, (∀ i, es i ∈ x.pos) ∧
        (Unsafe x es ∨ ∃ e ∈ x.neg, Crit x es e)) := by
  rw [isYes_iff (b : Param) x]
  constructor
  · intro h
    by_cases hwf : x.WellFormed
    · by_cases hb : x.numExamples ≤ b
      · right; right
        have hfit : ¬ x.FitExists := fun hf => h ⟨hwf, hb, hf⟩
        refine ⟨hwf, x.pos.card, le_trans (Nat.le_add_right _ _) hb,
          fun i => x.pos.toList[i]'(by simp), fun i => ?_, ?_⟩
        · exact Finset.mem_toList.mp (List.getElem_mem _)
        · refine fit_complete x _ hwf (fun i => Finset.mem_toList.mp (List.getElem_mem _))
            (fun e he => ?_) hfit
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr he)
          exact ⟨⟨i, by simpa using hi⟩, rfl⟩
      · right; left; omega
    · left; exact hwf
  · rintro (h | h | ⟨hwf, m, _, es, hes, h⟩) ⟨h1, h2, h3⟩
    · exact h h1
    · omega
    · exact fit_sound x es hwf hes h h3

end Problem
