import Proof.WF

/-!
# The interpreted structure represents the query of the graph
-/

namespace Thm27

open FirstOrder Language Structure DescriptiveComplexity Problem

variable {V : Type} [Language.graph.Structure V] [LinearOrder V] [Finite V] [Nonempty V]

noncomputable instance instFintypeMap : Fintype (interp.Map V) :=
  have := Fintype.ofFinite V
  inferInstanceAs (Fintype (Tg × (Fin 2 → V)))

/-! ### Points and ranks -/

/-- The point of rank `k < 2`. -/
noncomputable def ptk (k : Fin 2) : interp.Map V := mk (Tg.pt k) (fun _ => bot V)

/-- The point of the vertex `v`. -/
noncomputable def ptv (v : V) : interp.Map V := mk .pv ![v, bot V]

theorem num_ptk (k : Fin 2) : Spec.Num (ptk (V := V) k) :=
  (num_iff _).mpr ⟨pt_kind k, proper_mk_single (pt_shape k)⟩

theorem num_ptv (v : V) : Spec.Num (ptv v) :=
  (num_iff _).mpr ⟨rfl, proper_mk_vert rfl v⟩

theorem eq_ptk {j : interp.Map V} {k : Fin 2} (hj : Proper j) (h : j.1 = Tg.pt k) : j = ptk k := by
  rw [proper_single (h ▸ pt_shape k)] at hj
  rw [hj, h]
  rfl

theorem rank_ptk0 : Spec.rank (ptk (V := V) 0) = 0 := by
  unfold Spec.rank
  rw [Nat.card_eq_zero]
  left
  refine ⟨fun ⟨i, _, hi⟩ => ?_⟩
  rw [lt_iff] at hi
  obtain ⟨-, -, h⟩ := hi
  simp [ptk, Tg.pt, Tg.ltTag] at h

theorem rank_ptk1 : Spec.rank (ptk (V := V) 1) = 1 := by
  unfold Spec.rank
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨ptk 0, num_ptk 0, (lt_iff _ _).mpr ⟨proper_mk_single rfl, proper_mk_single rfl,
    Or.inl (Or.inl ⟨rfl, rfl⟩)⟩⟩, fun ⟨i, _, hl⟩ => ?_⟩
  rw [lt_iff] at hl
  obtain ⟨hp, -, h⟩ := hl
  simp only [ptk, mk_fst, Tg.pt, Tg.ltTag] at h
  have : i.1 = Tg.pt 0 := by
    rcases h with (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h, -⟩
    · exact h
    all_goals exact Tg.noConfusion h
  exact Subtype.ext (eq_ptk hp this)

theorem rank_ptk (k : Fin 2) : Spec.rank (ptk (V := V) k) = k := by
  fin_cases k
  · exact rank_ptk0
  · exact rank_ptk1

theorem decodeFacts : Spec.DecodeFacts (interp.Map V) := Spec.decodeFacts_of_wf wf

theorem rank_ptv_pos (v : V) : 0 < Spec.rank (ptv v) := by
  have := Spec.rank_lt_of_lt decodeFacts (num_ptk 0) (num_ptv v)
    ((lt_iff _ _).mpr ⟨proper_mk_single rfl, proper_mk_vert rfl v, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
  rwa [rank_ptk] at this

theorem ptv_inj {v w : V} (h : Spec.rank (ptv v) = Spec.rank (ptv w)) : v = w := by
  have := Spec.rank_inj decodeFacts (num_ptv v) (num_ptv w) h
  exact congrArg (fun x : interp.Map V => x.2 0) this

variable (V) in
/-- The name of the variable `u_v`. -/
noncomputable def nm (v : V) : ℕ := 2 ^ Spec.rank (ptv v)

theorem nm_inj : (nm V).Injective := fun _ _ h =>
  ptv_inj (Nat.pow_right_injective (le_refl 2) h)

theorem nm_ge (v : V) : 2 ≤ nm V v := by
  have := rank_ptv_pos v
  unfold nm
  calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this

/-! ### Numbers -/

theorem encNum_small (R : interp.Map V → interp.Map V → Prop) (e : interp.Map V) (n : ℕ)
    (hn : n < 4) (hR : ∀ j, R e j ↔ ∃ k : Fin 2, j = ptk k ∧ n.testBit k = true) :
    Spec.EncodesNum R e n := by
  intro k
  constructor
  · intro hb
    have hk : k < 2 := by
      by_contra hk
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn ?_)] at hb
      · exact Bool.false_ne_true hb
      · calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨ptk ⟨k, hk⟩, num_ptk _, rank_ptk _, (hR _).mpr ⟨⟨k, hk⟩, rfl, hb⟩⟩
  · rintro ⟨j, -, hr, hj⟩
    obtain ⟨k', rfl, hb⟩ := (hR j).mp hj
    rw [rank_ptk] at hr
    rw [← hr]
    exact hb

theorem encNum_pow (R : interp.Map V → interp.Map V → Prop) (e p : interp.Map V)
    (hp : Spec.Num p) (hR : ∀ j, R e j ↔ j = p) : Spec.EncodesNum R e (2 ^ Spec.rank p) := by
  intro k
  rw [Nat.testBit_two_pow]
  simp only [decide_eq_true_eq]
  constructor
  · rintro rfl
    exact ⟨p, hp, rfl, (hR p).mpr rfl⟩
  · rintro ⟨j, -, hr, hj⟩
    rw [(hR j).mp hj] at hr
    exact hr

/-! ### The relations around entries and slots -/

theorem predBit_entry {a : interp.Map V} (ha : Proper a) (hk : a.1.kind = .posE ∨ a.1.kind = .negE)
    (j : interp.Map V) :
    Spec.PredBit a j ↔ ∃ k : Fin 2, j = ptk k ∧ a.1.predName.testBit k = true := by
  rw [predBit_iff]
  constructor
  · rintro ⟨-, hj, -, k, hjk, hb⟩
    exact ⟨k, eq_ptk hj hjk, hb⟩
  · rintro ⟨k, rfl, hb⟩
    exact ⟨ha, proper_mk_single (pt_shape k), hk, k, rfl, hb⟩

theorem nameBit_single {s : interp.Map V} (hs : Proper s) (hk : s.1.kind = .varS ∨ s.1.kind = .cstS)
    (hsu : s.1 ≠ .su) (j : interp.Map V) :
    Spec.NameBit s j ↔ ∃ k : Fin 2, j = ptk k ∧ s.1.slotName.testBit k = true := by
  rw [nameBit_iff]
  constructor
  · rintro ⟨-, hj, ⟨-, -, k, hjk, hb⟩ | ⟨h, -⟩⟩
    · exact ⟨k, eq_ptk hj hjk, hb⟩
    · exact absurd h hsu
  · rintro ⟨k, rfl, hb⟩
    exact ⟨hs, proper_mk_single (pt_shape k), Or.inl ⟨hk, hsu, k, rfl, hb⟩⟩

theorem nameBit_su {s : interp.Map V} (hs : Proper s) (hsu : s.1 = .su) (j : interp.Map V) :
    Spec.NameBit s j ↔ j = ptv (s.2 0) := by
  rw [nameBit_iff]
  constructor
  · rintro ⟨-, hj, ⟨-, h, -⟩ | ⟨-, hj1, he⟩⟩
    · exact absurd hsu h
    · rw [proper_vert (by rw [hj1]; rfl)] at hj
      rw [hj, hj1, he]
      rfl
  · rintro rfl
    exact ⟨hs, proper_mk_vert rfl _, Or.inr ⟨hsu, rfl, rfl⟩⟩

/-- The slot holding the argument `k` of the entry `a`, when its tag is `t`. -/
noncomputable def slotAt (a : interp.Map V) (k : Fin 2) (t : Tg) : interp.Map V :=
  mk t (if t = .su then ![a.2 (a.1.argCoord k), bot V] else fun _ => bot V)

theorem proper_slotAt {a : interp.Map V} {k : Fin 2} {t : Tg} (h : a.1.argTag k = some t) :
    Proper (slotAt a k t) := by
  obtain ⟨-, -, hsh, -, -, hsu⟩ := argTag_some h
  unfold slotAt
  by_cases ht : t = .su
  · simp only [ht, ite_true]
    exact proper_mk_vert rfl _
  · simp only [ht, ite_false]
    exact proper_mk_single (hsh.resolve_right ht)

theorem arg_entry {a : interp.Map V} (ha : Proper a) (j s : interp.Map V) :
    Spec.Arg a j s ↔ ∃ k : Fin 2, ∃ t, a.1.argTag k = some t ∧ j = ptk k ∧ s = slotAt a k t := by
  rw [arg_iff]
  constructor
  · rintro ⟨-, hj, hs, k, ⟨hjk, hk⟩, hc⟩
    refine ⟨k, s.1, hk, eq_ptk hj hjk, ?_⟩
    obtain ⟨-, -, hsh, -, -, hsu⟩ := argTag_some hk
    unfold slotAt
    by_cases ht : s.1 = .su
    · rw [proper_vert (hsu ht)] at hs
      rw [hs]
      simp only [mk_fst, ht, ite_true]
      rw [← hc (by rw [hs]; exact ht)]
    · rw [proper_single (hsh.resolve_right ht)] at hs
      rw [hs]
      simp [ht]
  · rintro ⟨k, t, hk, rfl, rfl⟩
    refine ⟨ha, proper_mk_single (pt_shape k), proper_slotAt hk, k, ⟨rfl, hk⟩, fun h => ?_⟩
    simp only [slotAt, mk_fst] at h
    simp [slotAt, h]

/-! ### Terms and atoms -/

/-- The term held by a slot. -/
noncomputable def termOf (s : interp.Map V) : QTerm :=
  match s.1 with
  | .sx => .var 0
  | .sy => .var 1
  | .sc j => .cst j.val
  | .su => .var (nm V (s.2 0))
  | _ => .var 0

theorem encodesTerm_slotAt {a : interp.Map V} {k : Fin 2} {t : Tg} (h : a.1.argTag k = some t) :
    Spec.EncodesTerm (slotAt a k t) (termOf (slotAt a k t)) := by
  have hp := proper_slotAt h
  obtain ⟨-, hkind, -⟩ := argTag_some h
  have hv : ∀ s : interp.Map V, s.1.kind = .varS → Proper s → Spec.IsVar s :=
    fun s h1 h2 => (isVar_iff _).mpr ⟨h1, h2⟩
  cases t with
  | sx =>
    refine ⟨hv _ rfl hp, encNum_small _ _ _ (by norm_num) fun j => ?_⟩
    exact nameBit_single hp (Or.inl rfl) (by simp [slotAt]) j
  | sy =>
    refine ⟨hv _ rfl hp, encNum_small _ _ _ (by norm_num) fun j => ?_⟩
    exact nameBit_single hp (Or.inl rfl) (by simp [slotAt]) j
  | sc i =>
    refine ⟨fun h' => ?_, encNum_small _ _ _ (by omega) fun j => ?_⟩
    · obtain ⟨h1, -⟩ := (isVar_iff _).mp h'
      exact Kind.noConfusion h1
    · exact nameBit_single hp (Or.inr rfl) (by simp [slotAt]) j
  | su =>
    refine ⟨hv _ rfl hp, ?_⟩
    have := encNum_pow (Spec.NameBit) (slotAt a k .su) (ptv ((slotAt a k .su).2 0))
      (num_ptv _) (nameBit_su hp rfl)
    exact this
  | _ => simp [Tg.kind] at hkind

theorem predName_lt (t : Tg) : t.predName < 4 := by cases t <;> simp [Tg.predName]

theorem encodesAtom_gen {a : interp.Map V} (ha : Proper a)
    (hk : a.1.kind = .posE ∨ a.1.kind = .negE) (args : List QTerm)
    (hlen : ∀ k : Fin 2, (a.1.argTag k).isSome ↔ (k : ℕ) < args.length)
    (hlen2 : args.length ≤ 2)
    (hterm : ∀ (k : Fin 2) t, a.1.argTag k = some t → ∀ hk : (k : ℕ) < args.length,
      termOf (slotAt a k t) = args[(k : ℕ)]) :
    Spec.EncodesAtom a ⟨a.1.predName, args⟩ := by
  refine ⟨encNum_small _ _ _ (predName_lt _) (predBit_entry ha hk), fun k => ?_,
    fun k hk' j s _ hr hs => ?_⟩
  · constructor
    · intro hkl
      have hk2 : k < 2 := lt_of_lt_of_le hkl hlen2
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((hlen ⟨k, hk2⟩).mpr hkl)
      exact ⟨ptk ⟨k, hk2⟩, slotAt a ⟨k, hk2⟩ t, num_ptk _, rank_ptk _,
        (arg_entry ha _ _).mpr ⟨_, t, ht, rfl, rfl⟩⟩
    · rintro ⟨j, s, -, hr, hs⟩
      obtain ⟨k', t, ht, rfl, rfl⟩ := (arg_entry ha _ _).mp hs
      rw [rank_ptk] at hr
      subst hr
      exact (hlen k').mp (by rw [ht]; rfl)
  · obtain ⟨k', t, ht, rfl, rfl⟩ := (arg_entry ha _ _).mp hs
    rw [rank_ptk] at hr
    subst hr
    simp only
    rw [← hterm k' t ht hk']
    exact encodesTerm_slotAt ht

/-- The arguments of an entry. -/
noncomputable def argsOf (a : interp.Map V) : List QTerm :=
  match a.1 with
  | .eR => [.var 0]
  | .eNR => [.var 1]
  | .eBc j => [.var 0, .cst j.val]
  | .eAc j => [.var 1, .cst j.val]
  | .eEc i j => [.cst i.val, .cst j.val]
  | .eBu => [.var 0, .var (nm V (a.2 0))]
  | .eAu => [.var 1, .var (nm V (a.2 0))]
  | .eEu => [.var (nm V (a.2 0)), .var (nm V (a.2 1))]
  | _ => []

/-- The atom of an entry. -/
noncomputable def atomOf (a : interp.Map V) : Atom QTerm := ⟨a.1.predName, argsOf a⟩

theorem encodesAtom_entry {a : interp.Map V} (ha : Proper a)
    (hk : a.1.kind = .posE ∨ a.1.kind = .negE) : Spec.EncodesAtom a (atomOf a) := by
  apply encodesAtom_gen ha hk
  · intro k
    rcases a with ⟨t, f⟩
    cases t <;> simp [Tg.kind] at hk <;> fin_cases k <;> simp [Tg.argTag, argsOf]
  · rcases a with ⟨t, f⟩
    cases t <;> simp [argsOf]
  · intro k t' h hk'
    rcases a with ⟨t, f⟩
    cases t <;> simp [Tg.kind] at hk <;> fin_cases k <;> simp [Tg.argTag] at h <;> subst h <;>
      simp [termOf, slotAt, argsOf, Tg.argCoord]

/-! ### The query -/

open Classical in
/-- The query represented by the interpreted structure. -/
noncomputable def theQuery (V : Type) [Language.graph.Structure V] [LinearOrder V] [Finite V]
    [Nonempty V] : Query :=
  ⟨(Finset.univ.filter (fun x : interp.Map V => Spec.PosAtom x)).toList.map atomOf, [ny]⟩

theorem mem_theQuery_pos (α : Atom QTerm) :
    α ∈ (theQuery V).pos ↔ ∃ a : interp.Map V, Spec.PosAtom a ∧ atomOf a = α := by
  classical
  simp only [theQuery, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]

theorem negAtom_unique (a : interp.Map V) : Spec.NegAtom a ↔ a = mk .eNR (fun _ => bot V) := by
  rw [negAtom_iff]
  constructor
  · rintro ⟨hk, hp⟩
    have : a.1 = .eNR := by
      rcases a with ⟨t, f⟩
      cases t <;> simp_all [Tg.kind]
    rw [proper_single (by rw [this]; rfl)] at hp
    rw [hp, this]
  · rintro rfl
    exact ⟨rfl, proper_mk_single rfl⟩

theorem represents : Spec.Represents (interp.Map V) (theQuery V) := by
  classical
  refine ⟨fun α => ?_, fun α => ?_, ?_, ?_⟩
  · rw [mem_theQuery_pos]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨hk, hp⟩ := (posAtom_iff a).mp ha
      exact ⟨a, ha, encodesAtom_entry hp (Or.inl hk)⟩
    · rintro ⟨a, ha, he⟩
      obtain ⟨hk, hp⟩ := (posAtom_iff a).mp ha
      exact ⟨a, ha, Spec.encodesAtom_unique (encodesAtom_entry hp (Or.inl hk)) he⟩
  · simp only [theQuery, List.mem_singleton]
    have hn : Spec.NegAtom (mk (V := V) .eNR (fun _ => bot V)) := (negAtom_unique _).mpr rfl
    have he : Spec.EncodesAtom (mk (V := V) .eNR (fun _ => bot V)) ny :=
      encodesAtom_entry (V := V) ((negAtom_iff _).mp hn).2 (Or.inr rfl)
    constructor
    · rintro rfl
      exact ⟨_, hn, he⟩
    · rintro ⟨a, ha, hae⟩
      rw [(negAtom_unique a).mp ha] at hae
      exact Spec.encodesAtom_unique hae he
  · simp only [theQuery, List.length_map, Finset.length_toList]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · simp only [theQuery, List.length_singleton]
    symm
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨_, (negAtom_unique _).mpr rfl⟩, fun ⟨a, ha⟩ => Subtype.ext ((negAtom_unique a).mp ha)⟩

theorem theQuery_pos (α : Atom QTerm) :
    α ∈ (theQuery V).pos ↔ InS (fun v w => RelMap adj ![v, w]) (nm V) α := by
  rw [mem_theQuery_pos]
  constructor
  · rintro ⟨⟨t, f⟩, ha, rfl⟩
    obtain ⟨hk, hp⟩ := (posAtom_iff _).mp ha
    cases t <;> simp [Tg.kind] at hk
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · rename_i i j
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, fun hij => ?_, rfl⟩)))
      simp [Proper, Tg.shape, hij, ShapeP] at hp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f 0, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f 0, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨f 0, f 1, hp, rfl⟩)))))
  · have hpe : ∀ t (f : Fin 2 → V), t.kind = .posE → Proper (mk t f) →
        Spec.PosAtom (mk t f) := fun t f h1 h2 => (posAtom_iff _).mpr ⟨h1, h2⟩
    rintro (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, w, hvw, rfl⟩)
    · exact ⟨_, hpe .eR _ rfl (proper_mk_single rfl), rfl⟩
    · exact ⟨_, hpe (.eBc j) _ rfl (proper_mk_single rfl), rfl⟩
    · exact ⟨_, hpe (.eAc j) _ rfl (proper_mk_single rfl), rfl⟩
    · exact ⟨_, hpe (.eEc i j) _ rfl (proper_mk_single (by simp [Tg.shape, hij])), rfl⟩
    · exact ⟨_, hpe .eBu _ rfl (proper_mk_vert rfl v), rfl⟩
    · exact ⟨_, hpe .eAu _ rfl (proper_mk_vert rfl v), rfl⟩
    · exact ⟨mk .eEu ![v, w], hpe .eEu _ rfl hvw, rfl⟩

/-- Correctness of the reduction. -/
theorem correct : ThreeColorable V ↔ (Spec.wellFormed ⊓ Spec.problem) (interp.Map V) := by
  have key := isYes_iff (adj := fun v w => RelMap adj ![v, w]) nm_inj nm_ge
    (q := theQuery V) theQuery_pos rfl
  rw [DecisionProblem.min_holds]
  constructor
  · intro h
    exact ⟨(Spec.realize_wfSentence _).mpr wf, theQuery V, represents, key.mpr h⟩
  · rintro ⟨-, q', hr, hy⟩
    exact key.mp ((Spec.isYes_of_represents represents hr).mpr hy)

end Thm27
