import Proof.Read
import Proof.Sem

/-!
# Membership: semantic lemmas on structures

For a finite nonempty structure whose `lt` is a strict linear order, we relate
homomorphisms between decoded queries and examples to the existence of a relation `H`
between atom positions and fact positions satisfying first-order conditions (`Kernel`).
-/

open FirstOrder Language Structure

namespace Spec

open Classical

variable {b : Problem.Param} {A : Type} [(L b).Structure A] [Finite A] [Nonempty A]

section Lists

variable (hl : LinLt b A)
include hl

theorem rank_lt_cnt_iff {P : A → Prop} (hP : DownClosed b P) (a : A) :
    rank b A a < cnt b P ↔ P a := (downClosed_iff_lt hl P hP a).symm

theorem cnt_eq_iff {P Q : A → Prop} (hP : DownClosed b P) (hQ : DownClosed b Q) :
    cnt b P = cnt b Q ↔ ∀ a, P a ↔ Q a := by
  constructor
  · intro h a
    rw [downClosed_iff_lt hl P hP, downClosed_iff_lt hl Q hQ, h]
  · intro h
    unfold cnt
    congr 1
    exact Finset.filter_congr fun i _ => h _

theorem lstE_eq_iff {α : Type} {P Q : A → Prop} (hP : DownClosed b P) (hQ : DownClosed b Q)
    (f g : A → α) :
    lstE b A P f = lstE b A Q g ↔ (∀ a, P a ↔ Q a) ∧ ∀ a, P a → f a = g a := by
  rw [lstE_of_downClosed hl P hP, lstE_of_downClosed hl Q hQ]
  constructor
  · intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_range] at hlen
    have hPQ := (cnt_eq_iff hl hP hQ).mp hlen
    refine ⟨hPQ, fun a ha => ?_⟩
    have hi : rank b A a < cnt b P := (rank_lt_cnt_iff hl hP a).mpr ha
    have := congrArg (fun l => l[rank b A a]?) h
    simp only [List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range (hlen ▸ hi), Option.map_some, Option.some.injEq] at this
    rwa [elt_rank hl] at this
  · rintro ⟨hPQ, hfg⟩
    have hc : cnt b P = cnt b Q := (cnt_eq_iff hl hP hQ).mpr hPQ
    rw [← hc]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    apply hfg
    rw [← rank_lt_cnt_iff hl hP, rank_elt hl (lt_of_lt_of_le hi' (cnt_le P))]
    exact hi'

omit hl in
theorem lstE_map {α β : Type} (P : A → Prop) (f : A → α) (g : α → β) :
    (lstE b A P f).map g = lstE b A P (g ∘ f) := by
  unfold lstE lst
  rw [List.map_map]
  rfl

theorem length_lstE {α : Type} {P : A → Prop} (hP : DownClosed b P) (f : A → α) :
    (lstE b A P f).length = cnt b P := by
  rw [lstE_of_downClosed hl P hP]
  simp

theorem getD_lstE {P : A → Prop} (hP : DownClosed b P) (f : A → ℕ) (a : A) (ha : P a) :
    (lstE b A P f).getD (rank b A a) 0 = f a := by
  rw [lstE_of_downClosed hl P hP]
  have hi : rank b A a < cnt b P := (rank_lt_cnt_iff hl hP a).mpr ha
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [elt_rank hl]

theorem mem_lstE_iff {α : Type} {P : A → Prop} (hP : DownClosed b P) (f : A → α) (y : α) :
    y ∈ lstE b A P f ↔ ∃ a, P a ∧ f a = y := mem_lstE hl P f y

/-- Every element of `range (cnt P)` is a rank of an element satisfying `P`. -/
theorem range_cnt_elt {P : A → Prop} (hP : DownClosed b P) {i : ℕ} (hi : i < cnt b P) :
    P (elt b i) ∧ rank b A (elt b i) = i := by
  have hiM : i < Nat.card A := lt_of_lt_of_le hi (cnt_le P)
  refine ⟨?_, rank_elt hl hiM⟩
  rw [← rank_lt_cnt_iff hl hP, rank_elt hl hiM]
  exact hi

end Lists

/-! ## Readers -/

/-- A family of decoded atoms (or facts) with a tuple: which positions are atoms (`T`), the
name bits (`N`), the arity (`Ar`), the argument bits (`G`), the tuple length (`TL`) and the
tuple bits (`TB`). -/
structure Rd (A : Type) where
  T : A → Prop
  N : A → A → Prop
  Ar : A → A → Prop
  G : A → A → A → Prop
  TL : A → Prop
  TB : A → A → Prop

variable (b) in
/-- The decoded atom at position `a`. -/
noncomputable def Rd.atom (r : Rd A) (a : A) : Problem.Atom :=
  (numE b A (r.N a), lstE b A (r.Ar a) fun k => numE b A (r.G a k))

variable (b) in
/-- The decoded tuple. -/
noncomputable def Rd.tup (r : Rd A) : List ℕ := lstE b A r.TL fun m => numE b A (r.TB m)

variable (b) in
/-- Well-formedness of a reader: arities and the tuple length are prefixes. -/
def Rd.WF (r : Rd A) : Prop := (∀ a, DownClosed b (r.Ar a)) ∧ DownClosed b r.TL

/-- Safety: every tuple entry is an argument of some atom. -/
def Rd.Safe (r : Rd A) : Prop :=
  ∀ m, r.TL m → ∃ a k, r.T a ∧ r.Ar a k ∧ ∀ j, r.TB m j ↔ r.G a k j

variable (b) in
/-- A homomorphism from the atoms of `s` to the atoms of `t`, sending the tuple of `s` to the
tuple of `t`. -/
def HomSem (s t : Rd A) : Prop :=
  ∃ g : ℕ → ℕ, (∀ a, s.T a → ∃ f, t.T f ∧ t.atom b f = ((s.atom b a).1, (s.atom b a).2.map g)) ∧
    (s.tup b).map g = t.tup b

/-- The first-order conditions on a guessed relation `H` between atoms of `s` and atoms of
`t`. -/
def Kernel (s t : Rd A) (H : A → A → Prop) : Prop :=
  (∀ a, s.T a → ∃ f, t.T f ∧ H a f) ∧
  (∀ a f, s.T a → H a f → t.T f ∧ (∀ j, s.N a j ↔ t.N f j) ∧ (∀ k, s.Ar a k ↔ t.Ar f k)) ∧
  (∀ a f a' f' k k', s.T a → s.T a' → H a f → H a' f' → s.Ar a k → s.Ar a' k' →
    (∀ j, s.G a k j ↔ s.G a' k' j) → ∀ j, t.G f k j ↔ t.G f' k' j) ∧
  (∀ m a f k, s.TL m → s.T a → H a f → s.Ar a k → (∀ j, s.TB m j ↔ s.G a k j) →
    ∀ j, t.TB m j ↔ t.G f k j) ∧
  (∀ m, s.TL m ↔ t.TL m)

section Hom

variable (hl : LinLt b A)
include hl

theorem homSem_iff_kernel (s t : Rd A) (hs : s.WF b) (ht : t.WF b) (hsafe : s.Safe) :
    HomSem b s t ↔ ∃ H, Kernel s t H := by
  constructor
  · rintro ⟨g, hb, hh⟩
    refine ⟨fun a f => s.T a ∧ t.T f ∧ t.atom b f = ((s.atom b a).1, (s.atom b a).2.map g),
      fun a ha => ?_, fun a f ha hH => ?_, ?_, ?_, ?_⟩
    · obtain ⟨f, hf, he⟩ := hb a ha
      exact ⟨f, hf, ha, hf, he⟩
    · obtain ⟨-, hf, he⟩ := hH
      simp only [Rd.atom, Prod.mk.injEq] at he
      refine ⟨hf, fun j => ((numE_eq_iff hl _ _).mp he.1 j).symm, ?_⟩
      rw [lstE_map, lstE_eq_iff hl (ht.1 f) (hs.1 a)] at he
      exact fun k => (he.2.1 k).symm
    · intro a f a' f' k k' ha ha' hH hH' hk hk' hbits
      obtain ⟨-, -, he⟩ := hH
      obtain ⟨-, -, he'⟩ := hH'
      simp only [Rd.atom, Prod.mk.injEq] at he he'
      rw [lstE_map, lstE_eq_iff hl (ht.1 f) (hs.1 a)] at he
      rw [lstE_map, lstE_eq_iff hl (ht.1 f') (hs.1 a')] at he'
      have e1 := he.2.2 k ((he.2.1 k).mpr hk)
      have e2 := he'.2.2 k' ((he'.2.1 k').mpr hk')
      have e3 : numE b A (s.G a k) = numE b A (s.G a' k') := (numE_eq_iff hl _ _).mpr hbits
      simp only [Function.comp_apply] at e1 e2
      rw [e3] at e1
      exact (numE_eq_iff hl _ _).mp (e1.trans e2.symm)
    · intro m a f k hm ha hH hk hbits
      obtain ⟨-, -, he⟩ := hH
      simp only [Rd.atom, Prod.mk.injEq] at he
      rw [lstE_map, lstE_eq_iff hl (ht.1 f) (hs.1 a)] at he
      have e1 := he.2.2 k ((he.2.1 k).mpr hk)
      unfold Rd.tup at hh
      rw [lstE_map, eq_comm, lstE_eq_iff hl ht.2 hs.2] at hh
      have e2 := hh.2 m ((hh.1 m).mpr hm)
      have e3 : numE b A (s.TB m) = numE b A (s.G a k) := (numE_eq_iff hl _ _).mpr hbits
      simp only [Function.comp_apply] at e1 e2
      rw [e3] at e2
      exact (numE_eq_iff hl _ _).mp (e2.trans e1.symm)
    · unfold Rd.tup at hh
      rw [lstE_map, lstE_eq_iff hl hs.2 ht.2] at hh
      exact hh.1
  · rintro ⟨H, k1, k2, k3, k4, k5⟩
    -- the chosen image of each atom
    have hch : ∀ a, ∃ f, s.T a → t.T f ∧ H a f := fun a => by
      by_cases ha : s.T a
      · obtain ⟨f, hf⟩ := k1 a ha
        exact ⟨f, fun _ => hf⟩
      · exact ⟨a, fun h => absurd h ha⟩
    choose φ hφ using hch
    -- the occurrences of a number
    let Occ : ℕ → A × A → Prop := fun n p => s.T p.1 ∧ s.Ar p.1 p.2 ∧ numE b A (s.G p.1 p.2) = n
    let g : ℕ → ℕ := fun n =>
      if h : ∃ p, Occ n p then numE b A (t.G (φ h.choose.1) h.choose.2) else 0
    have hg : ∀ a k, s.T a → s.Ar a k → g (numE b A (s.G a k)) = numE b A (t.G (φ a) k) := by
      intro a k ha hk
      have hex : ∃ p, Occ (numE b A (s.G a k)) p := ⟨(a, k), ha, hk, rfl⟩
      simp only [g, dif_pos hex]
      obtain ⟨h1, h2, h3⟩ := hex.choose_spec
      refine (numE_eq_iff hl _ _).mpr (k3 _ _ _ _ _ _ h1 ha (hφ _ h1).2 (hφ _ ha).2 h2 hk
        ((numE_eq_iff hl _ _).mp h3))
    refine ⟨g, fun a ha => ⟨φ a, (hφ a ha).1, ?_⟩, ?_⟩
    · obtain ⟨hf, hN, hAr⟩ := k2 a (φ a) ha (hφ a ha).2
      simp only [Rd.atom, Prod.mk.injEq]
      refine ⟨((numE_eq_iff hl _ _).mpr hN).symm, ?_⟩
      rw [lstE_map, lstE_eq_iff hl (ht.1 _) (hs.1 a)]
      refine ⟨fun k => (hAr k).symm, fun k hk => ?_⟩
      simp only [Function.comp_apply]
      exact (hg a k ha ((hAr k).mpr hk)).symm
    · unfold Rd.tup
      rw [lstE_map, lstE_eq_iff hl hs.2 ht.2]
      refine ⟨k5, fun m hm => ?_⟩
      obtain ⟨a, k, ha, hk, hbits⟩ := hsafe m hm
      simp only [Function.comp_apply]
      rw [(numE_eq_iff hl _ _).mpr hbits, hg a k ha hk]
      exact (numE_eq_iff hl _ _).mpr fun j => (k4 m a (φ a) k hm ha (hφ a ha).2 hk hbits j).symm

end Hom


/-! ## The product -/

variable (b) in
/-- The decoded query of a reader. -/
noncomputable def Rd.cq (r : Rd A) : Problem.CQ := ⟨r.tup b, lstE b A r.T (r.atom b)⟩

variable (b) in
/-- The decoded example of a reader. -/
noncomputable def Rd.ex (r : Rd A) : Problem.DataExample := (fsetE b A r.T (r.atom b), r.tup b)

/-- Same relation symbol. -/
def SameSym (r : Rd A) (a : A) (r' : Rd A) (f : A) : Prop :=
  (∀ j, r.N a j ↔ r'.N f j) ∧ (∀ k, r.Ar a k ↔ r'.Ar f k)

/-- A product fact: an atom of `rq` and facts of the `re i` with the same symbol. -/
def PPre {n : ℕ} (rq : Rd A) (re : Fin n → Rd A) (a : A) (fv : Fin n → A) : Prop :=
  rq.T a ∧ ∀ i, (re i).T (fv i) ∧ SameSym rq a (re i) (fv i)

/-- The first-order conditions on a guessed relation `F` from product facts to atoms of
`rq'`. -/
def PKernel {n : ℕ} (rq rq' : Rd A) (re : Fin n → Rd A) (F : A → (Fin n → A) → A → Prop) :
    Prop :=
  (∀ a fv, PPre rq re a fv → ∃ a', F a fv a') ∧
  (∀ a a' fv, PPre rq re a fv → F a fv a' → rq'.T a' ∧ SameSym rq a rq' a') ∧
  (∀ a a' c c' k l fv gv, PPre rq re a fv → PPre rq re c gv → F a fv a' → F c gv c' →
    rq.Ar a k → rq.Ar c l → (∀ j, rq.G a k j ↔ rq.G c l j) →
    (∀ i j, (re i).G (fv i) k j ↔ (re i).G (gv i) l j) → ∀ j, rq'.G a' k j ↔ rq'.G c' l j) ∧
  (∀ m a a' k fv, rq.TL m → PPre rq re a fv → F a fv a' → rq.Ar a k →
    (∀ j, rq.TB m j ↔ rq.G a k j) → (∀ i j, (re i).TB m j ↔ (re i).G (fv i) k j) →
    ∀ j, rq'.TB m j ↔ rq'.G a' k j) ∧
  (∀ m m', rq.TL m → rq.TL m' → (∀ j, rq.TB m j ↔ rq.TB m' j) →
    (∀ i j, (re i).TB m j ↔ (re i).TB m' j) → ∀ j, rq'.TB m j ↔ rq'.TB m' j)

section Prod

variable (hl : LinLt b A)
include hl

theorem relSym_iff (r r' : Rd A) (hr : r.WF b) (hr' : r'.WF b) (a f : A) :
    Problem.relSym (r'.atom b f) = Problem.relSym (r.atom b a) ↔ SameSym r a r' f := by
  simp only [Problem.relSym, Rd.atom, Prod.mk.injEq]
  rw [numE_eq_iff hl, length_lstE hl (hr'.1 f), length_lstE hl (hr.1 a),
    cnt_eq_iff hl (hr'.1 f) (hr.1 a)]
  exact ⟨fun h => ⟨fun j => (h.1 j).symm, fun k => (h.2 k).symm⟩,
    fun h => ⟨fun j => (h.1 j).symm, fun k => (h.2 k).symm⟩⟩

theorem prodArgs_eq {n : ℕ} (rq : Rd A) (re : Fin n → Rd A) (hq : rq.WF b)
    (a : A) (fv : Fin n → A) (hs : ∀ i, SameSym rq a (re i) (fv i)) :
    Problem.prodArgs (rq.atom b a) (fun i => (re i).atom b (fv i)) =
      lstE b A (rq.Ar a) fun k => (numE b A (rq.G a k), fun i => numE b A ((re i).G (fv i) k)) := by
  rw [lstE_of_downClosed hl _ (hq.1 a)]
  unfold Problem.prodArgs
  rw [show (rq.atom b a).2.length = cnt b (rq.Ar a) from by
    simp only [Rd.atom]; exact length_lstE hl (hq.1 a) _]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  obtain ⟨hP, hr⟩ := range_cnt_elt hl (hq.1 a) hi'
  simp only [Rd.atom]
  conv_lhs => rw [← hr]
  rw [getD_lstE hl (hq.1 a) _ _ hP]
  congr 1
  funext j
  have hP' : (re j).Ar (fv j) (elt b i) := ((hs j).2 _).mp hP
  have hwf : DownClosed b ((re j).Ar (fv j)) := by
    intro x y hy hxy
    rw [← (hs j).2] at hy ⊢
    exact (hq.1 a) x y hy hxy
  rw [getD_lstE hl hwf _ _ hP']

theorem prodHead_eq {n : ℕ} (rq : Rd A) (re : Fin n → Rd A) (hq : rq.WF b)
    (hTL : ∀ i m, (re i).TL m ↔ rq.TL m) :
    Problem.prodHead (rq.cq b) (fun i => (re i).ex b) =
      lstE b A rq.TL fun m => (numE b A (rq.TB m), fun i => numE b A ((re i).TB m)) := by
  rw [lstE_of_downClosed hl _ hq.2]
  unfold Problem.prodHead
  rw [show (rq.cq b).head.length = cnt b rq.TL from by
    simp only [Rd.cq, Rd.tup]; exact length_lstE hl hq.2 _]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  obtain ⟨hP, hr⟩ := range_cnt_elt hl hq.2 hi'
  simp only [Rd.cq, Rd.ex, Rd.tup]
  conv_lhs => rw [← hr]
  rw [getD_lstE hl hq.2 _ _ hP]
  congr 1
  funext j
  have hwf : DownClosed b (re j).TL := by
    intro x y hy hxy
    rw [hTL] at hy ⊢
    exact hq.2 x y hy hxy
  rw [getD_lstE hl hwf _ _ ((hTL j _).mpr hP)]

theorem prodHom_iff_pkernel {n : ℕ} (rq rq' : Rd A) (re : Fin n → Rd A) (hq : rq.WF b)
    (hq' : rq'.WF b) (he : ∀ i, (re i).WF b) (hTL : ∀ i m, (re i).TL m ↔ rq.TL m)
    (hTL' : ∀ m, rq'.TL m ↔ rq.TL m) :
    Problem.ProdHom (rq.cq b) (fun i => (re i).ex b) (rq'.cq b) ↔ ∃ F, PKernel rq rq' re F := by
  have hph := prodHead_eq hl rq re hq hTL
  -- membership in the decoded body and facts
  have memq : ∀ (r : Rd A) α, α ∈ (r.cq b).body ↔ ∃ a, r.T a ∧ r.atom b a = α :=
    fun r α => mem_lstE hl _ _ α
  have meme : ∀ i φ, φ ∈ ((re i).ex b).1 ↔ ∃ f, (re i).T f ∧ (re i).atom b f = φ :=
    fun i φ => mem_fsetE hl _ _ φ
  -- the atom equation, unfolded
  have atomEq : ∀ (a : A) (fv : Fin n → A) (a' : A) (g : ℕ × (Fin n → ℕ) → ℕ),
      (∀ i, SameSym rq a (re i) (fv i)) →
      (rq'.atom b a' = ((rq.atom b a).1,
        (Problem.prodArgs (rq.atom b a) (fun i => (re i).atom b (fv i))).map g) ↔
      (∀ j, rq'.N a' j ↔ rq.N a j) ∧ (∀ k, rq'.Ar a' k ↔ rq.Ar a k) ∧
        ∀ k, rq'.Ar a' k → numE b A (rq'.G a' k) =
          g (numE b A (rq.G a k), fun i => numE b A ((re i).G (fv i) k))) := by
    intro a fv a' g hs
    rw [prodArgs_eq hl rq re hq a fv hs, lstE_map]
    simp only [Rd.atom, Prod.mk.injEq]
    rw [numE_eq_iff hl, lstE_eq_iff hl (hq'.1 a') (hq.1 a)]
    rfl
  constructor
  · rintro ⟨g, hb, hh⟩
    rw [hph, lstE_map] at hh
    simp only [Rd.cq, Rd.tup] at hh
    rw [eq_comm, lstE_eq_iff hl hq'.2 hq.2] at hh
    obtain ⟨-, hh⟩ := hh
    refine ⟨fun a fv a' => rq'.T a' ∧ rq'.atom b a' = ((rq.atom b a).1,
        (Problem.prodArgs (rq.atom b a) (fun i => (re i).atom b (fv i))).map g),
      fun a fv hpre => ?_, fun a a' fv hpre hF => ?_, ?_, ?_, ?_⟩
    · obtain ⟨ha, hfv⟩ := hpre
      have := hb _ ((memq rq _).mpr ⟨a, ha, rfl⟩) (fun i => (re i).atom b (fv i))
        (fun i => (meme i _).mpr ⟨fv i, (hfv i).1, rfl⟩)
        (fun i => (relSym_iff hl rq (re i) hq (he i) a (fv i)).mpr (hfv i).2)
      obtain ⟨a', ha', he'⟩ := (memq rq' _).mp this
      exact ⟨a', ha', he'⟩
    · obtain ⟨ha', he'⟩ := hF
      obtain ⟨h1, h2, -⟩ := (atomEq a fv a' g (fun i => (hpre.2 i).2)).mp he'
      exact ⟨ha', fun j => (h1 j).symm, fun k => (h2 k).symm⟩
    · intro a a' c c' k l fv gv hpa hpc hF hF' hk hl' hb1 hb2
      have e1 := ((atomEq a fv a' g (fun i => (hpa.2 i).2)).mp hF.2).2
      have e2 := ((atomEq c gv c' g (fun i => (hpc.2 i).2)).mp hF'.2).2
      have x1 := e1.2 k ((e1.1 k).mpr hk)
      have x2 := e2.2 l ((e2.1 l).mpr hl')
      rw [(numE_eq_iff hl _ _).mpr hb1] at x1
      have : (fun i => numE b A ((re i).G (fv i) k)) = fun i => numE b A ((re i).G (gv i) l) :=
        funext fun i => (numE_eq_iff hl _ _).mpr (hb2 i)
      rw [this] at x1
      exact (numE_eq_iff hl _ _).mp (x1.trans x2.symm)
    · intro m a a' k fv hm hpa hF hk hb1 hb2
      have e1 := ((atomEq a fv a' g (fun i => (hpa.2 i).2)).mp hF.2).2
      have x1 := e1.2 k ((e1.1 k).mpr hk)
      have x2 := hh m ((hTL' m).mpr hm)
      simp only [Function.comp_apply] at x2
      rw [(numE_eq_iff hl _ _).mpr hb1] at x2
      have : (fun i => numE b A ((re i).TB m)) = fun i => numE b A ((re i).G (fv i) k) :=
        funext fun i => (numE_eq_iff hl _ _).mpr (hb2 i)
      rw [this] at x2
      exact (numE_eq_iff hl _ _).mp (x2.trans x1.symm)
    · intro m m' hm hm' hb1 hb2
      have x1 := hh m ((hTL' m).mpr hm)
      have x2 := hh m' ((hTL' m').mpr hm')
      simp only [Function.comp_apply] at x1 x2
      rw [(numE_eq_iff hl _ _).mpr hb1] at x1
      have : (fun i => numE b A ((re i).TB m)) = fun i => numE b A ((re i).TB m') :=
        funext fun i => (numE_eq_iff hl _ _).mpr (hb2 i)
      rw [this] at x1
      exact (numE_eq_iff hl _ _).mp (x1.trans x2.symm)
  · rintro ⟨F, k1, k2, k3, k4, k6⟩
    have hch : ∀ a fv, ∃ a', PPre rq re a fv → F a fv a' := fun a fv => by
      by_cases h : PPre rq re a fv
      · obtain ⟨a', h'⟩ := k1 a fv h
        exact ⟨a', fun _ => h'⟩
      · exact ⟨a, fun h' => absurd h' h⟩
    choose φ hφ using hch
    let elemA : A → (Fin n → A) → A → ℕ × (Fin n → ℕ) := fun a fv k =>
      (numE b A (rq.G a k), fun i => numE b A ((re i).G (fv i) k))
    let elemH : A → ℕ × (Fin n → ℕ) := fun m =>
      (numE b A (rq.TB m), fun i => numE b A ((re i).TB m))
    let OccA : ℕ × (Fin n → ℕ) → A × (Fin n → A) × A → Prop := fun p o =>
      PPre rq re o.1 o.2.1 ∧ rq.Ar o.1 o.2.2 ∧ elemA o.1 o.2.1 o.2.2 = p
    let OccH : ℕ × (Fin n → ℕ) → A → Prop := fun p m => rq.TL m ∧ elemH m = p
    let g : ℕ × (Fin n → ℕ) → ℕ := fun p =>
      if h : ∃ o, OccA p o then numE b A (rq'.G (φ h.choose.1 h.choose.2.1) h.choose.2.2)
      else if h' : ∃ m, OccH p m then numE b A (rq'.TB h'.choose) else 0
    have elemA_eq : ∀ a fv k c gv l, elemA a fv k = elemA c gv l →
        (∀ j, rq.G a k j ↔ rq.G c l j) ∧ ∀ i j, (re i).G (fv i) k j ↔ (re i).G (gv i) l j := by
      intro a fv k c gv l h
      simp only [elemA, Prod.mk.injEq] at h
      exact ⟨(numE_eq_iff hl _ _).mp h.1, fun i => (numE_eq_iff hl _ _).mp (congrFun h.2 i)⟩
    have elemH_eq : ∀ m a fv k, elemH m = elemA a fv k →
        (∀ j, rq.TB m j ↔ rq.G a k j) ∧ ∀ i j, (re i).TB m j ↔ (re i).G (fv i) k j := by
      intro m a fv k h
      simp only [elemH, elemA, Prod.mk.injEq] at h
      exact ⟨(numE_eq_iff hl _ _).mp h.1, fun i => (numE_eq_iff hl _ _).mp (congrFun h.2 i)⟩
    have elemHH : ∀ m m', elemH m = elemH m' →
        (∀ j, rq.TB m j ↔ rq.TB m' j) ∧ ∀ i j, (re i).TB m j ↔ (re i).TB m' j := by
      intro m m' h
      simp only [elemH, Prod.mk.injEq] at h
      exact ⟨(numE_eq_iff hl _ _).mp h.1, fun i => (numE_eq_iff hl _ _).mp (congrFun h.2 i)⟩
    have hg1 : ∀ a fv k, PPre rq re a fv → rq.Ar a k →
        g (elemA a fv k) = numE b A (rq'.G (φ a fv) k) := by
      intro a fv k hp hk
      have hex : ∃ o, OccA (elemA a fv k) o := ⟨(a, fv, k), hp, hk, rfl⟩
      simp only [g, dif_pos hex]
      obtain ⟨h1, h2, h3⟩ := hex.choose_spec
      obtain ⟨b1, b2⟩ := elemA_eq _ _ _ _ _ _ h3
      exact (numE_eq_iff hl _ _).mpr (k3 _ _ _ _ _ _ _ _ h1 hp (hφ _ _ h1) (hφ _ _ hp) h2 hk b1 b2)
    have hg2 : ∀ m, rq.TL m → g (elemH m) = numE b A (rq'.TB m) := by
      intro m hm
      by_cases hex : ∃ o, OccA (elemH m) o
      · simp only [g, dif_pos hex]
        obtain ⟨h1, h2, h3⟩ := hex.choose_spec
        obtain ⟨b1, b2⟩ := elemH_eq _ _ _ _ h3.symm
        exact (numE_eq_iff hl _ _).mpr fun j => (k4 _ _ _ _ _ hm h1 (hφ _ _ h1) h2 b1 b2 j).symm
      · have hex' : ∃ m', OccH (elemH m) m' := ⟨m, hm, rfl⟩
        simp only [g, dif_neg hex, dif_pos hex']
        obtain ⟨h1, h2⟩ := hex'.choose_spec
        obtain ⟨b1, b2⟩ := elemHH _ _ h2
        exact (numE_eq_iff hl _ _).mpr (k6 _ _ h1 hm b1 b2)
    refine ⟨g, fun α hα fs hfs hrs => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := (memq rq α).mp hα
      have hch' : ∀ i, ∃ f, (re i).T f ∧ (re i).atom b f = fs i := fun i => (meme i _).mp (hfs i)
      choose fv hfv1 hfv2 using hch'
      have hfs' : fs = fun i => (re i).atom b (fv i) := funext fun i => (hfv2 i).symm
      subst hfs'
      have hss : ∀ i, SameSym rq a (re i) (fv i) := fun i =>
        (relSym_iff hl rq (re i) hq (he i) a (fv i)).mp (hrs i)
      have hp : PPre rq re a fv := ⟨ha, fun i => ⟨hfv1 i, hss i⟩⟩
      obtain ⟨ha', hN, hAr⟩ := k2 a (φ a fv) fv hp (hφ a fv hp)
      refine (memq rq' _).mpr ⟨φ a fv, ha', ?_⟩
      refine (atomEq a fv (φ a fv) g hss).mpr ⟨fun j => (hN j).symm, fun k => (hAr k).symm,
        fun k hk => (hg1 a fv k hp ((hAr k).mpr hk)).symm⟩
    · rw [hph, lstE_map]
      simp only [Rd.cq, Rd.tup]
      rw [lstE_eq_iff hl hq.2 hq'.2]
      exact ⟨fun m => (hTL' m).symm, fun m hm => hg2 m hm⟩

end Prod

end Spec
