import Proof.Chain

/-!
# Chains as relations: the existential second-order certificate

A chain with pairwise distinct heads is described by relations on tuples of the structure:
the set of its rule applications (`Nd`), the first one (`Rt`), the order in which they
occur (`Lt`), and a matching `Mt` between the leaves and the counters of their labels.
`Cert` lists first-order conditions on these relations; `holdsChain_iff_cert` shows that a
chain exists iff relations satisfying `Cert` do.
-/

namespace WM

open Spec Problem FirstOrder Language Structure

variable {q : Param} {A : Type}

/-- Body positions of the program. -/
abbrev Pos (q : Param) := Σ i : Fin q.program.length, Fin (rule q i).body.length

/-- The atom at a body position. -/
def batom (p : Pos q) : Atom := (rule q p.1).body.get p.2

/-- The instance of the atom at a body position. -/
def inst (p : Pos q) (a : Fin (NV q) → A) : GFact A := ginst (ext q a) (batom p)

theorem batom_mem (p : Pos q) : batom p ∈ (rule q p.1).body := List.get_mem _ _

variable [(L q).Structure A] in
/-- The first-order conditions on the certificate relations. -/
structure Cert (Nd Rt : Node q A → Prop) (Lt : Node q A → Node q A → Prop)
    (Mt : Pos q → (Fin (NV q) → A) → A → Prop) : Prop where
  c1 : ∀ p a, Nd (p.1, a) → isIdb q (batom p) = false → DBOf q A (inst p a)
  c2 : ∀ p a, Nd (p.1, a) → isIdb q (batom p) = true → ∃ m, Nd m ∧ hd q m = inst p a
  c3 : ∀ n m, Nd n → Nd m → hd q n = hd q m → n = m
  c4 : ∀ n, ¬ Lt n n
  c5 : ∀ n m k, Lt n m → Lt m k → Lt n k
  c6 : ∀ p a m, Nd (p.1, a) → isIdb q (batom p) = true → Nd m → hd q m = inst p a →
    Lt (p.1, a) m
  c7 : ∃ n, Nd n ∧ Rt n ∧ ∃ x : Fin (q.ar q.answer) → A, RelMap (tupleR q) x ∧
    hd q n = ⟨q.answer, List.ofFn x⟩
  c8 : ∀ n m, Nd n → Rt n → Nd m → Rt m → n = m
  c9 : ∀ m, Nd m → Rt m ∨ ∃ p a, Nd (p.1, a) ∧ isIdb q (batom p) = true ∧ inst p a = hd q m
  c10 : ∀ p a, Nd (p.1, a) → isIdb q (batom p) = false → ∃ u, Mt p a u ∧ MultOf q A (inst p a) u
  c11 : ∀ α u, MultOf q A α u →
    ∃ p a, Nd (p.1, a) ∧ isIdb q (batom p) = false ∧ inst p a = α ∧ Mt p a u
  c12 : ∀ p a p' b u, Nd (p.1, a) → Nd (p'.1, b) → isIdb q (batom p) = false →
    isIdb q (batom p') = false → inst p a = inst p' b → Mt p a u → Mt p' b u →
    MultOf q A (inst p a) u → p = p' ∧ a = b
  c13 : ∀ p a u u', Nd (p.1, a) → isIdb q (batom p) = false → Mt p a u → Mt p a u' →
    MultOf q A (inst p a) u → MultOf q A (inst p a) u' → u = u'

/-! ### Counting leaves -/

section Count

variable (Nd : Node q A → Prop)

/-- Leaf occurrences of the rule applications of `Nd`. -/
abbrev LO : Type := {y : Pos q × (Fin (NV q) → A) // Nd (y.1.1, y.2) ∧ isIdb q (batom y.1) = false}

/-- The label of a leaf occurrence. -/
def LO.label {Nd : Node q A → Prop} (y : LO Nd) : GFact A := inst y.1.1 y.1.2

open Classical in
theorem count_filter_map_eq_card {β γ : Type} (l : List β) (p : β → Bool) (g : β → γ) (c : γ) :
    ((l.filter p).map g).count c =
      (Finset.univ.filter fun k : Fin l.length => p (l.get k) = true ∧ g (l.get k) = c).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [Finset.card_filter]
    rw [Finset.card_filter] at ih
    show _ = ∑ i : Fin (l.length + 1), _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at ih ⊢
    rw [← ih]
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ↓reduceIte, List.map_cons, List.count_cons, true_and]
      by_cases hg : g x = c
      · simp [hg]; ring
      · simp [hg]
    · simp [List.filter_cons, hx]

open Classical in
theorem count_edbL (n : Node q A) (α : GFact A) :
    (edbL q n).count α = (Finset.univ.filter fun k : Fin (rule q n.1).body.length =>
      isIdb q ((rule q n.1).body.get k) = false ∧
        ginst (ext q n.2) ((rule q n.1).body.get k) = α).card := by
  rw [edbL, count_filter_map_eq_card]
  congr 1

open Classical in
theorem card_LO [Finite A] (α : GFact A) :
    Nat.card {y : LO Nd // y.label = α} =
      ∑ n ∈ (@Finset.univ _ (Fintype.ofFinite (Node q A))).filter Nd, (edbL q n).count α := by
  let : Fintype A := Fintype.ofFinite A
  have e : {y : LO Nd // y.label = α} ≃
      {y : Pos q × (Fin (NV q) → A) // (Nd (y.1.1, y.2) ∧ isIdb q (batom y.1) = false) ∧
        inst y.1 y.2 = α} :=
    { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [count_edbL]
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun y _ => ⟨(y.1.1, y.2), y.1.2⟩) (fun z _ => (⟨z.1.1, z.2⟩, z.1.2))
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩

open Classical in
theorem count_flatMap_nodup (c : List (Node q A)) (hc : c.Nodup) (α : GFact A) :
    (c.flatMap (edbL q)).count α = ∑ n ∈ c.toFinset, (edbL q n).count α := by
  rw [List.count_flatMap, List.sum_toFinset _ hc]
  rfl

end Count


/-! ### From a chain to a certificate -/

theorem linked_get : ∀ (ch : List (Node q A)), Linked q ch → ∀ k (hk : k < ch.length),
    (∀ hk' : k + 1 < ch.length, idbL q ch[k] = [hd q ch[k + 1] ]) ∧
      (k + 1 = ch.length → idbL q ch[k] = [])
  | [], _, k, hk => absurd hk (by simp)
  | [n], hL, k, hk => by
    have : k = 0 := by simpa using hk
    subst this
    exact ⟨fun h => absurd h (by simp), fun _ => hL⟩
  | n :: m :: rest, hL, k, hk => by
    cases k with
    | zero => exact ⟨fun _ => hL.1, fun h => absurd h (by simp)⟩
    | succ k =>
      have := linked_get (m :: rest) hL.2 k (by simpa using hk)
      simpa using this

theorem inst_mem_idbL {p : Pos q} (a : Fin (NV q) → A) (hi : isIdb q (batom p) = true) :
    inst p a ∈ idbL q (p.1, a) :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨batom_mem p, hi⟩)

theorem inst_mem_edbL {p : Pos q} (a : Fin (NV q) → A) (hi : isIdb q (batom p) = false) :
    inst p a ∈ edbL q (p.1, a) :=
  mem_edbL (batom_mem p) hi

theorem eq_of_mem_singleton_le {β : Type} {l : List β} {x y : β} (hl : l.length ≤ 1)
    (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  match l, hl with
  | [], _ => simp at hx
  | [z], _ => rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
  | _ :: _ :: _, h => simp at h

variable [(L q).Structure A]

theorem chain_to_cert [Finite A] (h : HoldsChain q A) :
    ∃ Nd Rt Lt Mt, Cert (q := q) (A := A) Nd Rt Lt Mt := by
  classical
  obtain ⟨x, hx, n, rest, hn, hL, hD, hN, hC⟩ := h
  set ch := n :: rest with hcdef
  have hnd : ch.Nodup := List.Nodup.of_map _ hN
  have hinj := List.inj_on_of_nodup_map hN
  let Nd : Node q A → Prop := fun m => m ∈ ch
  let Rt : Node q A → Prop := fun m => m = n
  let Lt : Node q A → Node q A → Prop := fun m m' =>
    ∃ (k k' : ℕ) (hk : k < ch.length) (hk' : k' < ch.length), k < k' ∧ ch[k] = m ∧ ch[k'] = m'
  have hcard : ∀ α, Nat.card {y : LO Nd // y.label = α} = Nat.card {u // MultOf q A α u} := by
    intro α
    rw [card_LO, ← hC α, count_flatMap_nodup ch hnd]
    congr 1
    ext m
    simp [Nd]
  have e : ∀ α, {y : LO Nd // y.label = α} ≃ {u // MultOf q A α u} :=
    fun α => Classical.choice (Finite.card_eq.mp (hcard α))
  let F : LO Nd → A := fun y => (e y.label ⟨y, rfl⟩).val
  have hF : ∀ α (y : {y : LO Nd // y.label = α}), (e α y).val = F y.val := by
    rintro α ⟨y, rfl⟩; rfl
  let Mt : Pos q → (Fin (NV q) → A) → A → Prop := fun p a u =>
    ∃ h : Nd (p.1, a) ∧ isIdb q (batom p) = false, F ⟨(p, a), h⟩ = u
  -- the successor of a rule application with an intensional body atom
  have hsucc : ∀ p a, Nd (p.1, a) → isIdb q (batom p) = true →
      ∃ (k k' : ℕ) (hk : k < ch.length) (hk' : k' < ch.length), k' = k + 1 ∧ ch[k] = (p.1, a) ∧
        inst p a = hd q ch[k'] := by
    intro p a hNd hi
    obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hNd
    have hmem := inst_mem_idbL a hi
    obtain ⟨h1, h2⟩ := linked_get ch hL k hk
    by_cases hk1 : k + 1 < ch.length
    · have := h1 hk1
      rw [hck] at this
      rw [this] at hmem
      exact ⟨k, k + 1, hk, hk1, rfl, hck, List.mem_singleton.mp hmem⟩
    · have := h2 (by omega)
      rw [hck] at this
      rw [this] at hmem
      simp at hmem
  refine ⟨Nd, Rt, Lt, Mt, ?_⟩
  refine
    { c1 := fun p a hNd hi => hD _ hNd _ (inst_mem_edbL a hi)
      c2 := ?_, c3 := fun n m hn hm h => hinj hn hm h, c4 := ?_, c5 := ?_, c6 := ?_
      c7 := ⟨n, List.mem_cons_self .., rfl, x, hx, hn⟩
      c8 := fun n m _ hn _ hm => hn.trans hm.symm
      c9 := ?_, c10 := ?_, c11 := ?_, c12 := ?_, c13 := ?_ }
  · intro p a hNd hi
    obtain ⟨k, k', hk, hk', -, -, he⟩ := hsucc p a hNd hi
    exact ⟨ch[k'], List.getElem_mem _, he.symm⟩
  · rintro m ⟨k, k', hk, hk', hlt, h1, h2⟩
    rw [← h2, hnd.getElem_inj_iff] at h1
    omega
  · rintro m m' m'' ⟨k, k', hk, hk', hlt, h1, h2⟩ ⟨l, l', hl, hl', hlt', h1', h2'⟩
    rw [← h1', hnd.getElem_inj_iff] at h2
    exact ⟨k, l', hk, hl', by omega, h1, h2'⟩
  · intro p a m hNd hi hm hhd
    obtain ⟨k, k', hk, hk', rfl, hck, he⟩ := hsucc p a hNd hi
    have : m = ch[k + 1] := hinj hm (List.getElem_mem _) (hhd.trans he)
    exact ⟨k, k + 1, hk, hk', by omega, hck, this.symm⟩
  · intro m hm
    obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hm
    cases k with
    | zero => left; rw [← hck]; rfl
    | succ k =>
      right
      have h1 := (linked_get ch hL k (by omega)).1 hk
      have hmem : hd q m ∈ idbL q ch[k] := by rw [h1, hck]; exact List.mem_singleton_self _
      obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
      obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht1
      exact ⟨⟨ch[k].1, j⟩, ch[k].2, List.getElem_mem _, ht2, hte⟩
  · intro p a hNd hi
    exact ⟨F ⟨(p, a), hNd, hi⟩, ⟨⟨hNd, hi⟩, rfl⟩, (e _ ⟨⟨(p, a), hNd, hi⟩, rfl⟩).prop⟩
  · intro α u hu
    set y := (e α).symm ⟨u, hu⟩ with hy
    have h1 : F y.val = u := by rw [← hF, hy, Equiv.apply_symm_apply]
    exact ⟨y.val.val.1, y.val.val.2, y.val.prop.1, y.val.prop.2, y.prop, y.val.prop, h1⟩
  · rintro p a p' b u hNd hNd' hi hi' heq ⟨h1, hF1⟩ ⟨h2, hF2⟩ -
    let y : LO Nd := ⟨(p, a), h1⟩
    let y' : LO Nd := ⟨(p', b), h2⟩
    have hlab : y.label = y'.label := heq
    have k1 : (e y'.label ⟨y, hlab⟩).val = u := by rw [hF]; exact hF1
    have k2 : (e y'.label ⟨y', rfl⟩).val = u := by rw [hF]; exact hF2
    have := (e y'.label).injective (Subtype.ext (k1.trans k2.symm))
    have hyy : y = y' := congrArg Subtype.val this
    have := congrArg Subtype.val hyy
    simp only [y, y', Prod.mk.injEq] at this
    exact this
  · rintro p a u u' - - ⟨_, h1⟩ ⟨_, h2⟩ - -
    exact h1.symm.trans h2


/-! ### From a certificate to a chain -/

section FromCert

variable {Nd Rt : Node q A → Prop} {Lt : Node q A → Node q A → Prop}
  {Mt : Pos q → (Fin (NV q) → A) → A → Prop}

theorem child_lt (hc : Cert Nd Rt Lt Mt) {n m : Node q A} (hn : Nd n) (hm : Nd m)
    (hmem : hd q m ∈ idbL q n) : Lt n m := by
  obtain ⟨t, ht, hte⟩ := List.mem_map.mp hmem
  obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht1
  exact hc.c6 ⟨n.1, k⟩ n.2 m hn ht2 hm hte.symm

theorem ncard_lt [Finite A] (hc : Cert Nd Rt Lt Mt) {n m : Node q A} (h : Lt n m) :
    {x | Lt m x}.ncard < {x | Lt n x}.ncard :=
  Set.ncard_lt_ncard ⟨fun x hx => hc.c5 _ _ _ h hx, fun hsub => hc.c4 m (hsub h)⟩
    (Set.toFinite _)

open Classical in
/-- The chain of rule applications starting at `n`, following the children. -/
noncomputable def chainFrom [Finite A] (hc : Cert Nd Rt Lt Mt) (n : Node q A) : List (Node q A) :=
  if h : Nd n ∧ ∃ m, Nd m ∧ hd q m ∈ idbL q n then
    n :: chainFrom hc (Classical.choose h.2)
  else [n]
termination_by {x | Lt n x}.ncard
decreasing_by
  exact ncard_lt hc (child_lt hc h.1 (Classical.choose_spec h.2).1
    (Classical.choose_spec h.2).2)

theorem lt_induction [Finite A] (hc : Cert Nd Rt Lt Mt) (P : Node q A → Prop)
    (step : ∀ n, (∀ m, Lt n m → P m) → P n) : ∀ n, P n := by
  intro n
  induction hk : {x | Lt n x}.ncard using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    exact step n fun m hm => ih _ (hk ▸ ncard_lt hc hm) m rfl

open Classical in
theorem chainFrom_eq [Finite A] (hc : Cert Nd Rt Lt Mt) (n : Node q A) :
    chainFrom hc n = if h : Nd n ∧ ∃ m, Nd m ∧ hd q m ∈ idbL q n then
      n :: chainFrom hc (Classical.choose h.2) else [n] := by
  rw [chainFrom]

theorem chainFrom_head [Finite A] (hc : Cert Nd Rt Lt Mt) (n : Node q A) :
    ∃ rest, chainFrom hc n = n :: rest := by
  classical
  rw [chainFrom_eq]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨[], rfl⟩

theorem chainFrom_lt [Finite A] (hc : Cert Nd Rt Lt Mt) :
    ∀ n, ∀ m ∈ chainFrom hc n, m = n ∨ (Lt n m ∧ Nd m) := by
  classical
  refine lt_induction hc _ fun n ih => ?_
  intro m hm
  rw [chainFrom_eq] at hm
  split_ifs at hm with h
  · rcases List.mem_cons.mp hm with rfl | hm
    · left; rfl
    · have hspec := Classical.choose_spec h.2
      have hlt := child_lt hc h.1 hspec.1 hspec.2
      rcases ih _ hlt m hm with rfl | ⟨h2, h3⟩
      · exact Or.inr ⟨hlt, hspec.1⟩
      · exact Or.inr ⟨hc.c5 _ _ _ hlt h2, h3⟩
  · left; exact List.mem_singleton.mp hm

theorem list_eq_singleton {β : Type} {l : List β} {x : β} (hl : l.length ≤ 1) (hx : x ∈ l) :
    l = [x] := by
  match l, hl with
  | [], _ => simp at hx
  | [z], _ => rw [List.mem_singleton.mp hx]
  | _ :: _ :: _, h => simp at h

theorem chainFrom_linked [Finite A] (hc : Cert Nd Rt Lt Mt) :
    ∀ n, Nd n → Linked q (chainFrom hc n) := by
  classical
  refine lt_induction hc _ fun n ih => ?_
  intro hn
  rw [chainFrom_eq]
  split_ifs with h
  · have hspec := Classical.choose_spec h.2
    have hlt := child_lt hc h.1 hspec.1 hspec.2
    have ih' := ih _ hlt hspec.1
    obtain ⟨rest, hrest⟩ := chainFrom_head hc (Classical.choose h.2)
    rw [hrest] at ih' ⊢
    exact ⟨list_eq_singleton (idbL_length_le q n) hspec.2, ih'⟩
  · show idbL q n = []
    by_contra hne
    obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hβ
    obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht1
    obtain ⟨m, hm, hme⟩ := hc.c2 ⟨n.1, k⟩ n.2 hn ht2
    exact h ⟨hn, m, hm, hme ▸ hβ⟩

theorem chainFrom_nodup [Finite A] (hc : Cert Nd Rt Lt Mt) : ∀ n, (chainFrom hc n).Nodup := by
  classical
  refine lt_induction hc _ fun n ih => ?_
  rw [chainFrom_eq]
  split_ifs with h
  · have hspec := Classical.choose_spec h.2
    have hlt := child_lt hc h.1 hspec.1 hspec.2
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih _ hlt⟩
    rcases chainFrom_lt hc _ n hmem with he | ⟨h2, -⟩
    · rw [← he] at hlt; exact hc.c4 _ hlt
    · exact hc.c4 _ (hc.c5 _ _ _ hlt h2)
  · simp

theorem chainFrom_succ [Finite A] (hc : Cert Nd Rt Lt Mt) :
    ∀ n, ∀ y ∈ chainFrom hc n, Nd y → ∀ x, Nd x → hd q x ∈ idbL q y → x ∈ chainFrom hc n := by
  classical
  refine lt_induction hc _ fun n ih => ?_
  intro y hy hNy x hNx hx
  rw [chainFrom_eq] at hy ⊢
  split_ifs at hy ⊢ with h
  · have hspec := Classical.choose_spec h.2
    have hlt := child_lt hc h.1 hspec.1 hspec.2
    rcases List.mem_cons.mp hy with rfl | hy
    · have h1 : hd q (Classical.choose h.2) = hd q x :=
        eq_of_mem_singleton_le (idbL_length_le q y) hspec.2 hx
      have h2 := hc.c3 _ _ hspec.1 hNx h1
      obtain ⟨rest, hrest⟩ := chainFrom_head hc (Classical.choose h.2)
      rw [hrest, h2]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (ih _ hlt y hy hNy x hNx hx)
  · rw [List.mem_singleton.mp hy] at hNy hx
    exact absurd ⟨hNy, x, hNx, hx⟩ h

theorem chainFrom_cover [Finite A] (hc : Cert Nd Rt Lt Mt) {r : Node q A} (hr : Nd r) (hRt : Rt r) :
    ∀ x, Nd x → x ∈ chainFrom hc r := by
  have : IsTrans (Node q A) Lt := ⟨hc.c5⟩
  have : Std.Irrefl Lt := ⟨hc.c4⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl Lt
  intro x
  refine hwf.induction (C := fun x => Nd x → x ∈ chainFrom hc r) x fun x ih hx => ?_
  rcases hc.c9 x hx with hR | ⟨p, a, hpa, hi, he⟩
  · rw [hc.c8 _ _ hx hR hr hRt]
    obtain ⟨rest, hrest⟩ := chainFrom_head hc r
    rw [hrest]; exact List.mem_cons_self ..
  · have hlt := hc.c6 p a x hpa hi hx he.symm
    have hy := ih _ hlt hpa
    exact chainFrom_succ hc r _ hy hpa x hx (he ▸ inst_mem_idbL a hi)

theorem card_match (hc : Cert Nd Rt Lt Mt) (α : GFact A) :
    Nat.card {y : LO Nd // y.label = α} = Nat.card {u // MultOf q A α u} := by
  classical
  have hex : ∀ y : {y : LO Nd // y.label = α}, ∃ u, Mt y.1.1.1 y.1.1.2 u ∧ MultOf q A α u := by
    rintro ⟨⟨⟨p, a⟩, hNd, hi⟩, rfl⟩
    exact hc.c10 p a hNd hi
  let f : {y : LO Nd // y.label = α} → {u // MultOf q A α u} := fun y =>
    ⟨Classical.choose (hex y), (Classical.choose_spec (hex y)).2⟩
  refine Nat.card_eq_of_bijective f ⟨fun y y' hyy => ?_, fun u => ?_⟩
  · have h1 := Classical.choose_spec (hex y)
    have h2 := Classical.choose_spec (hex y')
    have hu : Classical.choose (hex y) = Classical.choose (hex y') := congrArg Subtype.val hyy
    obtain ⟨⟨⟨p, a⟩, hNd, hi⟩, hla⟩ := y
    obtain ⟨⟨⟨p', b⟩, hNd', hi'⟩, hlb⟩ := y'
    have hlab : inst p a = inst p' b := hla.trans hlb.symm
    rw [hu] at h1
    have := hc.c12 p a p' b _ hNd hNd' hi hi' hlab h1.1 h2.1 (hla ▸ h2.2)
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · obtain ⟨p, a, hNd, hi, hla, hm⟩ := hc.c11 α u.1 u.2
    refine ⟨⟨⟨(p, a), hNd, hi⟩, hla⟩, Subtype.ext ?_⟩
    have h1 := Classical.choose_spec (hex ⟨⟨(p, a), hNd, hi⟩, hla⟩)
    subst hla
    exact hc.c13 p a _ _ hNd hi h1.1 hm h1.2 u.2

theorem cert_to_chain [Finite A] (hc : Cert Nd Rt Lt Mt) : HoldsChain q A := by
  classical
  obtain ⟨r, hr, hRt, x, hx, hhd⟩ := hc.c7
  obtain ⟨rest, hrest⟩ := chainFrom_head hc r
  have hL := chainFrom_linked hc r hr
  have hnd := chainFrom_nodup hc r
  have hcov := chainFrom_cover hc hr hRt
  have hin : ∀ m ∈ chainFrom hc r, Nd m := fun m hm => by
    rcases chainFrom_lt hc r m hm with rfl | ⟨_, h⟩
    · exact hr
    · exact h
  rw [hrest] at hL hnd hcov hin
  refine ⟨x, hx, r, rest, hhd, hL, ?_, ?_, ?_⟩
  · intro m hm α hα
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hα
    obtain ⟨ht1, ht2⟩ := List.mem_filter.mp ht
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht1
    exact hc.c1 ⟨m.1, k⟩ m.2 (hin m hm) (by simpa [batom] using ht2)
  · exact hnd.map_on fun a ha b hb h => hc.c3 a b (hin a ha) (hin b hb) h
  · intro α
    rw [count_flatMap_nodup _ hnd, ← card_match hc α, card_LO]
    congr 1
    ext m
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hin m, hcov m⟩

end FromCert

theorem holdsChain_iff_cert [Finite A] :
    HoldsChain q A ↔ ∃ Nd Rt Lt Mt, Cert (q := q) (A := A) Nd Rt Lt Mt :=
  ⟨chain_to_cert, fun ⟨_, _, _, _, hc⟩ => cert_to_chain hc⟩

end WM
