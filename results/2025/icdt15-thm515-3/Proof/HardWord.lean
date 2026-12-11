import Proof.HardSem
import Proof.WordProg

/-!
# The word side of the hardness reduction

The word program writing the instance of `Proof.HardSem` built from a
`Language.qbf 2`-structure, with numbers in binary: a name is given by a kind
`κ < 32` and a list of elements; it is written as the five bits of `κ`, then for
each element `a` as many zeros as there are elements below `a` followed by a
one, and a final one.
-/

open FirstOrder Language Structure Problem

set_option linter.unusedSectionVars false

namespace PF

namespace HW

open WP Hard

/-- The input vocabulary. -/
abbrev LQ : FirstOrder.Language.{0, 0} := Language.qbf 2

/-- The programs used: five loop coordinates and the padding coordinate. -/
abbrev Pg := Prog LQ 5

/-- The coordinate of the digit loops. -/
abbrev cD : Fin 6 := 5

/-! ### Codes of names -/

/-- The five bits of a kind, least significant first. -/
def bitsList (κ : ℕ) : List ℕ := (List.range 5).map fun i => if κ.testBit i then 1 else 0

/-- The blocks of zeros of a list of ranks. -/
def blocks (rs : List ℕ) : List ℕ := rs.flatMap fun r => List.replicate r 0 ++ [1]

/-- The digits of a name. -/
def code (κ : ℕ) (rs : List ℕ) : List ℕ := bitsList κ ++ blocks rs ++ [1]

/-- A name. -/
def enc (κ : ℕ) (rs : List ℕ) : ℕ := Nat.ofDigits 2 (code κ rs)

theorem ofDigits_bitsList : ∀ κ < 32, Nat.ofDigits 2 (bitsList κ) = κ := by decide

theorem length_bitsList (κ : ℕ) : (bitsList κ).length = 5 := by simp [bitsList]

theorem blocks_inj : ∀ (rs rs' : List ℕ), blocks rs = blocks rs' → rs = rs' := by
  intro rs
  induction rs with
  | nil =>
    intro rs' h
    cases rs' with
    | nil => rfl
    | cons r rs' => simp [blocks] at h
  | cons r rs ih =>
    intro rs' h
    cases rs' with
    | nil => simp [blocks] at h
    | cons r' rs' =>
      simp only [blocks, List.flatMap_cons, List.append_assoc] at h
      have key : ∀ (a b : ℕ) (l l' : List ℕ), List.replicate a 0 ++ 1 :: l =
          List.replicate b 0 ++ 1 :: l' → a = b ∧ l = l' := by
        intro a
        induction a with
        | zero =>
          intro b l l' h
          cases b with
          | zero => simpa using h
          | succ b => simp [List.replicate_succ] at h
        | succ a iha =>
          intro b l l' h
          cases b with
          | zero => simp [List.replicate_succ] at h
          | succ b =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
            obtain ⟨h1, h2⟩ := iha b l l' h
            exact ⟨by omega, h2⟩
      obtain ⟨h1, h2⟩ := key r r' _ _ (by simpa using h)
      subst h1
      rw [ih rs' h2]

theorem code_digits_lt (κ : ℕ) (rs : List ℕ) : ∀ d ∈ code κ rs, d < 2 := by
  intro d hd
  simp only [code, bitsList, blocks, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_replicate, List.mem_singleton] at hd
  rcases hd with ((⟨i, -, rfl⟩ | ⟨r, -, h | h⟩) | h)
  · split_ifs <;> omega
  · omega
  · omega
  · omega

theorem code_last (κ : ℕ) (rs : List ℕ) (h : code κ rs ≠ []) : (code κ rs).getLast h ≠ 0 := by
  simp [code]

theorem digits_enc (κ : ℕ) (rs : List ℕ) : Nat.digits 2 (enc κ rs) = code κ rs :=
  Nat.digits_ofDigits 2 (by norm_num) _ (code_digits_lt κ rs) (code_last κ rs)

theorem enc_inj {κ κ' : ℕ} {rs rs' : List ℕ} (hκ : κ < 32) (hκ' : κ' < 32)
    (h : enc κ rs = enc κ' rs') : κ = κ' ∧ rs = rs' := by
  have h' : code κ rs = code κ' rs' := by rw [← digits_enc, h, digits_enc]
  simp only [code, List.append_assoc] at h'
  obtain ⟨h1, h2⟩ := List.append_inj h' (by simp [length_bitsList])
  have h3 : blocks rs = blocks rs' := List.append_cancel_right h2
  refine ⟨?_, blocks_inj _ _ h3⟩
  rw [← ofDigits_bitsList κ hκ, ← ofDigits_bitsList κ' hκ', h1]

/-! ### Ranks -/

section Rank

variable {A : Type} [LQ.Structure A] [LinearOrder A] (sorted : List A)

/-- The number of elements below `b`. -/
def rank (b : A) : ℕ := (sorted.filter fun a => decide (a < b)).length

theorem rank_lt (hall : ∀ a, a ∈ sorted) {a b : A} (h : a < b) : rank sorted a < rank sorted b := by
  have hsub : (sorted.filter fun x => decide (x < a)).Sublist (sorted.filter fun x => decide (x < b)) :=
    List.monotone_filter_right sorted fun x hx => by simp at hx ⊢; exact hx.trans h
  refine lt_of_le_of_ne hsub.length_le fun he => ?_
  have := hsub.eq_of_length he
  have hm : a ∈ sorted.filter fun x => decide (x < b) := by simp [hall a, h]
  rw [← this] at hm
  simp at hm

theorem rank_inj (hall : ∀ a, a ∈ sorted) {a b : A} (h : rank sorted a = rank sorted b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (rank_lt sorted hall hab).ne
  · exact hab
  · exact absurd h (rank_lt sorted hall hab).ne'

theorem rank_map_inj (hall : ∀ a, a ∈ sorted) {l l' : List A}
    (h : l.map (rank sorted) = l'.map (rank sorted)) : l = l' :=
  List.map_injective_iff.mpr (fun _ _ h => rank_inj sorted hall h) h

/-- The name of a key: a kind and a list of elements. -/
def nameOf (k : ℕ × List A) : ℕ := enc k.1 (k.2.map (rank sorted))

theorem nameOf_inj (hall : ∀ a, a ∈ sorted) {k k' : ℕ × List A} (hk : k.1 < 32) (hk' : k'.1 < 32)
    (h : nameOf sorted k = nameOf sorted k') : k = k' := by
  obtain ⟨h1, h2⟩ := enc_inj hk hk' h
  exact Prod.ext h1 (rank_map_inj sorted hall h2)

end Rank

/-! ### Keys of values and symbols -/

section Keys

variable {A : Type}

/-- The kind of an item. -/
def ik : IK A → ℕ
  | .cl _ => 0
  | .oc _ _ => 1
  | .xx _ => 2

/-- The elements of an item. -/
def ic : IK A → List A
  | .cl c => [c]
  | .oc c v => [c, v]
  | .xx x => [x]

/-- The kind of a value of `e⁺`. -/
def pk : PK A → ℕ
  | .h => 0
  | .w _ => 1
  | .z _ => 2
  | .y _ => 3

/-- The elements of a value of `e⁺`. -/
def pc : PK A → List A
  | .h => []
  | .w c => [c]
  | .z v => [v]
  | .y v => [v]

/-- The key of a value. -/
def keyV : VK A → ℕ × List A
  | .pos k => (pk k, pc k)
  | .eta => (4, [])
  | .zero => (5, [])
  | .one => (6, [])
  | .om c v s => (if s then 7 else 8, [c, v])
  | .cp ι k => (9 + 4 * ik ι + pk k, ic ι ++ pc k)

/-- The key of a relation symbol. -/
def keyS : SK A → ℕ × List A
  | .cl c => (0, [c])
  | .oc c v => (1, [c, v])
  | .t x => (2, [x])
  | .f x => (3, [x])
  | .zz => (4, [])

/-- Decoding keys of values. -/
def decV : ℕ × List A → Option (VK A)
  | (0, []) => some (.pos .h)
  | (1, [c]) => some (.pos (.w c))
  | (2, [v]) => some (.pos (.z v))
  | (3, [v]) => some (.pos (.y v))
  | (4, []) => some .eta
  | (5, []) => some .zero
  | (6, []) => some .one
  | (7, [c, v]) => some (.om c v true)
  | (8, [c, v]) => some (.om c v false)
  | (9, [c]) => some (.cp (.cl c) .h)
  | (10, [c, c']) => some (.cp (.cl c) (.w c'))
  | (11, [c, v]) => some (.cp (.cl c) (.z v))
  | (12, [c, v]) => some (.cp (.cl c) (.y v))
  | (13, [c, v]) => some (.cp (.oc c v) .h)
  | (14, [c, v, c']) => some (.cp (.oc c v) (.w c'))
  | (15, [c, v, v']) => some (.cp (.oc c v) (.z v'))
  | (16, [c, v, v']) => some (.cp (.oc c v) (.y v'))
  | (17, [x]) => some (.cp (.xx x) .h)
  | (18, [x, c']) => some (.cp (.xx x) (.w c'))
  | (19, [x, v']) => some (.cp (.xx x) (.z v'))
  | (20, [x, v']) => some (.cp (.xx x) (.y v'))
  | _ => none

theorem decV_keyV (k : VK A) : decV (keyV k) = some k := by
  rcases k with k | _ | _ | _ | ⟨c, v, s⟩ | ⟨ι, k⟩
  · cases k <;> rfl
  · rfl
  · rfl
  · rfl
  · cases s <;> rfl
  · cases ι <;> cases k <;> rfl

theorem keyV_inj : Function.Injective (keyV : VK A → ℕ × List A) := fun a b h => by
  have := decV_keyV a; rw [h, decV_keyV] at this; exact (Option.some.inj this).symm

theorem keyV_lt (k : VK A) : (keyV k).1 < 32 := by
  rcases k with k | _ | _ | _ | ⟨c, v, s⟩ | ⟨ι, k⟩
  · cases k <;> simp [keyV, pk]
  · simp [keyV]
  · simp [keyV]
  · simp [keyV]
  · cases s <;> simp [keyV]
  · cases ι <;> cases k <;> simp [keyV, ik, pk]

theorem keyS_inj : Function.Injective (keyS : SK A → ℕ × List A) := by
  intro a b h
  cases a <;> cases b <;> simp_all [keyS]

theorem keyS_lt (k : SK A) : (keyS k).1 < 32 := by
  cases k <;> simp [keyS]

variable [LQ.Structure A] [LinearOrder A]

/-- The naming of the reduction. -/
def naming (sorted : List A) (hall : ∀ a, a ∈ sorted) : Naming A where
  nv k := nameOf sorted (keyV k)
  ns k := nameOf sorted (keyS k)
  nv_inj a b h := keyV_inj (nameOf_inj sorted hall (keyV_lt a) (keyV_lt b) h)
  ns_inj a b h := keyS_inj (nameOf_inj sorted hall (keyS_lt a) (keyS_lt b) h)

end Keys

/-! ### Programs writing numbers and atoms -/

/-- A key specification: a kind and the coordinates of the elements. -/
abbrev KSpec := ℕ × List (Fin 6)

/-- A loop writing one zero per element below the coordinate `c`. -/
noncomputable def digitLoop (c : Fin 6) : Pg := .loop cD (.guard (ltF cD c) (.tok .digit0))

/-- Concatenation of a list of programs. -/
def catL (ps : List Pg) : Pg := ps.foldr .cat .nil

/-- The five bits of a kind. -/
def bitsProg (κ : ℕ) : Pg := catL ((bitsList κ).map fun b => .tok (Spec.digitTok b))

/-- The blocks of a list of coordinates. -/
noncomputable def blocksProg : List (Fin 6) → Pg
  | [] => .nil
  | c :: cs => .cat (digitLoop c) (.cat (.tok .digit1) (blocksProg cs))

/-- A number. -/
noncomputable def numProg (sp : KSpec) : Pg :=
  .cat (bitsProg sp.1) (.cat (blocksProg sp.2) (.cat (.tok .digit1) (.tok .endNum)))

/-- A list of numbers. -/
noncomputable def numsProg (sps : List KSpec) : Pg := catL (sps.map numProg)

/-- An atom. -/
noncomputable def atomProg (sym : KSpec) (args : List KSpec) : Pg :=
  .cat (numProg sym) (.cat (numsProg args) (.tok .endList))

/-- Nested loops. -/
def loops : List (Fin 6) → Pg → Pg
  | [], p => p
  | k :: ks, p => .loop k (loops ks p)

/-- A family of facts: loop over some coordinates, filter by a guard, and write
an atom. -/
structure Fam where
  ks : List (Fin 6)
  g : (LQ.sum Language.order).Formula (Fin 6)
  sym : KSpec
  args : List KSpec

/-- The program of a family. -/
noncomputable def famProg (ff : Fam) : Pg := loops ff.ks (.guard ff.g (atomProg ff.sym ff.args))

/-- The program of a list of families. -/
noncomputable def exProg (ffs : List Fam) : Pg := catL (ffs.map famProg)

section Den

variable {A : Type} [LQ.Structure A] [LinearOrder A] (sorted : List A)

/-- A key at an environment. -/
def kAt (sp : KSpec) (e : Fin 6 → A) : ℕ × List A := (sp.1, sp.2.map e)

/-- The atom written by `atomProg` at an environment. -/
def atomAt (sym : KSpec) (args : List KSpec) (e : Fin 6 → A) : Atom :=
  ⟨nameOf sorted (kAt sym e), args.map fun sp => nameOf sorted (kAt sp e)⟩

/-- The serialization of a list of atoms (each closed by `endList`). -/
def atomsSer (l : List Atom) : List Spec.Tok :=
  (l.map fun α => Spec.serNums (Spec.atomNums α) ++ [.endList]).flatten

theorem atomsSer_append (l l' : List Atom) : atomsSer (l ++ l') = atomsSer l ++ atomsSer l' := by
  simp [atomsSer]

theorem atomsSer_flatMap {β : Type} (l : List β) (f : β → List Atom) :
    atomsSer (l.flatMap f) = l.flatMap fun b => atomsSer (f b) := by
  induction l with
  | nil => simp [atomsSer]
  | cons b l ih => simp only [List.flatMap_cons, atomsSer_append, ih]

theorem den_catL (ps : List Pg) (e : Fin 6 → A) :
    den sorted (catL ps) e = ps.flatMap fun p => den sorted p e := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [catL, den, ← ih]

theorem flatMap_ite_single {β γ : Type} (l : List β) (p : β → Prop) [DecidablePred p] (x : γ) :
    (l.flatMap fun a => if p a then [x] else []) = List.replicate (l.filter fun a => decide (p a)).length x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, ih, List.filter_cons]
    by_cases h : p a <;> simp [h, List.replicate_succ]

theorem den_digitLoop {c : Fin 6} (hc : c ≠ cD) (e : Fin 6 → A) :
    den sorted (digitLoop c) e = List.replicate (rank sorted (e c)) .digit0 := by
  classical
  simp only [digitLoop, den, rank]
  have : ∀ a, (ltF (L := LQ) cD c).Realize (Function.update e cD a) ↔ a < e c := by
    intro a
    rw [realize_ltF]; simp [Function.update_of_ne hc]
  simp_rw [this]
  convert flatMap_ite_single sorted (fun a => a < e c) Spec.Tok.digit0 using 2

theorem den_bitsProg (κ : ℕ) (e : Fin 6 → A) :
    den sorted (bitsProg κ) e = (bitsList κ).map Spec.digitTok := by
  rw [bitsProg, den_catL, List.flatMap_map]
  simp only [den]
  induction bitsList κ with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem digitTok_zero : Spec.digitTok 0 = .digit0 := rfl
theorem digitTok_one : Spec.digitTok 1 = .digit1 := rfl

theorem den_blocksProg (cs : List (Fin 6)) (hcs : ∀ c ∈ cs, c ≠ cD) (e : Fin 6 → A) :
    den sorted (blocksProg cs) e = (blocks (cs.map fun c => rank sorted (e c))).map Spec.digitTok := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [blocksProg, den, den_digitLoop sorted (hcs c (by simp)),
      ih (fun c' h => hcs c' (by simp [h])), blocks, List.map_cons, List.flatMap_cons,
      List.map_append, List.map_replicate, digitTok_zero, List.map_singleton, digitTok_one]
    simp [blocks]

theorem den_numProg (sp : KSpec) (hc : ∀ c ∈ sp.2, c ≠ cD) (e : Fin 6 → A) :
    den sorted (numProg sp) e = Spec.serNum (nameOf sorted (kAt sp e)) ++ [.endNum] := by
  simp only [numProg, den, den_bitsProg, den_blocksProg sorted sp.2 hc, Spec.serNum, nameOf,
    kAt, digits_enc, code, List.map_append, List.map_map]
  simp [Function.comp_def, digitTok_one]

theorem den_numsProg (sps : List KSpec) (hc : ∀ sp ∈ sps, ∀ c ∈ sp.2, c ≠ cD) (e : Fin 6 → A) :
    den sorted (numsProg sps) e = Spec.serNums (sps.map fun sp => nameOf sorted (kAt sp e)) := by
  rw [numsProg, den_catL, List.flatMap_map, Spec.serNums, Spec.termBy, List.map_map,
    List.map_map, List.flatten_eq_flatMap]
  simp only [List.flatMap_map]
  refine List.flatMap_congr fun sp hsp => ?_
  rw [den_numProg sorted sp (hc sp hsp)]
  rfl

theorem den_atomProg (sym : KSpec) (args : List KSpec) (hc : ∀ sp ∈ sym :: args, ∀ c ∈ sp.2, c ≠ cD)
    (e : Fin 6 → A) :
    den sorted (atomProg sym args) e = atomsSer [atomAt sorted sym args e] := by
  simp only [atomProg, den, den_numProg sorted sym (hc sym (by simp)),
    den_numsProg sorted args (fun sp h => hc sp (by simp [h])), atomsSer, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, atomAt, Spec.atomNums]
  simp [Spec.serNums, Spec.termBy]

/-- The environments enumerated by nested loops. -/
def assigns : List (Fin 6) → (Fin 6 → A) → List (Fin 6 → A)
  | [], e => [e]
  | k :: ks, e => sorted.flatMap fun a => assigns ks (Function.update e k a)

theorem den_loops (ks : List (Fin 6)) (p : Pg) (e : Fin 6 → A) :
    den sorted (loops ks p) e = (assigns sorted ks e).flatMap (den sorted p) := by
  induction ks generalizing e with
  | nil => simp [loops, assigns]
  | cons k ks ih =>
    simp only [loops, den, assigns, List.flatMap_assoc, ih]

theorem mem_assigns (hall : ∀ a, a ∈ sorted) (ks : List (Fin 6)) (hks : ks.Nodup) (e e' : Fin 6 → A) :
    e' ∈ assigns sorted ks e ↔ ∀ i ∉ ks, e' i = e i := by
  induction ks generalizing e with
  | nil => simp [assigns, funext_iff]
  | cons k ks ih =>
    simp only [assigns, List.mem_flatMap]
    rw [List.nodup_cons] at hks
    constructor
    · rintro ⟨a, -, h⟩ i hi
      rw [(ih hks.2 _).mp h i (fun h' => hi (List.mem_cons_of_mem _ h')),
        Function.update_of_ne (fun h' => hi (by rw [h']; exact List.mem_cons_self))]
    · intro h
      refine ⟨e' k, hall _, (ih hks.2 _).mpr fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik]; exact h i (by simp [hik, hi])

open Classical in
/-- The facts of a family. -/
noncomputable def famList (ff : Fam) (e : Fin 6 → A) : List Atom :=
  (assigns sorted ff.ks e).flatMap fun e' => if ff.g.Realize e' then [atomAt sorted ff.sym ff.args e'] else []

/-- A family is well-formed: its coordinates are distinct loop coordinates. -/
def Fam.Ok (ff : Fam) : Prop :=
  ff.ks.Nodup ∧ (∀ k ∈ ff.ks, k ≠ 0 ∧ k ≠ cD) ∧ ∀ sp ∈ ff.sym :: ff.args, ∀ c ∈ sp.2, c ≠ cD

theorem den_famProg (ff : Fam) (hff : ff.Ok) (e : Fin 6 → A) :
    den sorted (famProg ff) e = atomsSer (famList sorted ff e) := by
  classical
  rw [famProg, den_loops, famList, atomsSer_flatMap]
  refine List.flatMap_congr fun e' _ => ?_
  simp only [den]
  split_ifs
  · exact den_atomProg sorted _ _ hff.2.2 e'
  · rfl

theorem den_exProg (ffs : List Fam) (hffs : ∀ ff ∈ ffs, ff.Ok) (e : Fin 6 → A) :
    den sorted (exProg ffs) e = atomsSer (ffs.flatMap fun ff => famList sorted ff e) := by
  rw [exProg, den_catL, List.flatMap_map, atomsSer_flatMap]
  exact List.flatMap_congr fun ff hff => den_famProg sorted ff (hffs ff hff) e

theorem mem_famList (hall : ∀ a, a ∈ sorted) (ff : Fam) (hff : ff.Ok) (e : Fin 6 → A) (a : Atom) :
    a ∈ famList sorted ff e ↔
      ∃ e', (∀ i ∉ ff.ks, e' i = e i) ∧ ff.g.Realize e' ∧ a = atomAt sorted ff.sym ff.args e' := by
  classical
  simp only [famList, List.mem_flatMap]
  constructor
  · rintro ⟨e', he', ha⟩
    split_ifs at ha with hg
    · exact ⟨e', (mem_assigns sorted hall ff.ks hff.1 e e').mp he', hg, List.mem_singleton.mp ha⟩
    · simp at ha
  · rintro ⟨e', he', hg, rfl⟩
    exact ⟨e', (mem_assigns sorted hall ff.ks hff.1 e e').mpr he', by simp [hg]⟩

end Den

/-! ### Guards -/

/-- The input relation symbols, in the ordered expansion. -/
abbrev rCl : (LQ.sum Language.order).Relations 1 := Sum.inl qbfIsClause
abbrev rPos : (LQ.sum Language.order).Relations 2 := Sum.inl qbfPosIn
abbrev rNeg : (LQ.sum Language.order).Relations 2 := Sum.inl qbfNegIn
abbrev rX : (LQ.sum Language.order).Relations 1 := Sum.inl (qbfBlock 0)
abbrev rY : (LQ.sum Language.order).Relations 1 := Sum.inl (qbfBlock 1)

/-- Formulas of the guards. -/
def clF (i : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) := Relations.formula₁ rCl (Term.var i)
def posF (i j : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) :=
  Relations.formula₂ rPos (Term.var i) (Term.var j)
def negF (i j : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) :=
  Relations.formula₂ rNeg (Term.var i) (Term.var j)
def xF (i : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) := Relations.formula₁ rX (Term.var i)
def yF (i : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) := Relations.formula₁ rY (Term.var i)
def occF (i j : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) := clF i ⊓ (posF i j ⊔ negF i j)
def litF (s : Bool) (i j : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) :=
  clF i ⊓ (if s then posF i j else negF i j)
def boolF (b : Bool) : (LQ.sum Language.order).Formula (Fin 6) := if b then ⊤ else ⊥
def valBF (a b : Bool) (i : Fin 6) : (LQ.sum Language.order).Formula (Fin 6) :=
  (xF i ⊓ boolF a) ⊔ (yF i ⊓ boolF b)

section Guards

variable {A : Type} [LQ.Structure A] [LinearOrder A] (e : Fin 6 → A)

theorem realize_clF (i : Fin 6) : (clF i).Realize e ↔ isCl (e i) := by
  simp only [clF, Formula.realize_rel₁, Term.realize_var]; rfl
theorem realize_posF (i j : Fin 6) : (posF i j).Realize e ↔ posIn (e i) (e j) := by
  simp only [posF, Formula.realize_rel₂, Term.realize_var]; rfl
theorem realize_negF (i j : Fin 6) : (negF i j).Realize e ↔ negIn (e i) (e j) := by
  simp only [negF, Formula.realize_rel₂, Term.realize_var]; rfl
theorem realize_xF (i : Fin 6) : (xF i).Realize e ↔ inX (e i) := by
  simp only [xF, Formula.realize_rel₁, Term.realize_var]; rfl
theorem realize_yF (i : Fin 6) : (yF i).Realize e ↔ inY (e i) := by
  simp only [yF, Formula.realize_rel₁, Term.realize_var]; rfl
theorem realize_occF (i j : Fin 6) : (occF i j).Realize e ↔ occ (e i) (e j) := by
  simp [occF, realize_clF, realize_posF, realize_negF, occ]
theorem realize_litF (s : Bool) (i j : Fin 6) : (litF s i j).Realize e ↔ lit (e i) (e j) s := by
  cases s <;> simp [litF, realize_clF, realize_posF, realize_negF, lit]
theorem realize_boolF (b : Bool) : (boolF b).Realize e ↔ b = true := by
  cases b <;> simp [boolF]
theorem realize_valBF (a b : Bool) (i : Fin 6) : (valBF a b i).Realize e ↔ valB (e i) a b := by
  simp [valBF, realize_xF, realize_yF, realize_boolF, valB]

end Guards

/-! ### Schemas of facts -/

/-- Schemas of values of `e⁺`. -/
inductive PKs | h | w (i : Fin 6) | z (i : Fin 6) | y (i : Fin 6)

/-- Schemas of items. -/
inductive IKs | cl (i : Fin 6) | oc (i j : Fin 6) | xx (i : Fin 6)

/-- Schemas of skeletons. -/
inductive SKs | cl (i : Fin 6) | oc (i j : Fin 6) | t (i : Fin 6) | f (i : Fin 6) | zz

section Schemas

variable {A : Type}

def PKs.inst (e : Fin 6 → A) : PKs → PK A
  | .h => .h | .w i => .w (e i) | .z i => .z (e i) | .y i => .y (e i)
def PKs.kind : PKs → ℕ
  | .h => 0 | .w _ => 1 | .z _ => 2 | .y _ => 3
def PKs.cs : PKs → List (Fin 6)
  | .h => [] | .w i => [i] | .z i => [i] | .y i => [i]

def IKs.inst (e : Fin 6 → A) : IKs → IK A
  | .cl i => .cl (e i) | .oc i j => .oc (e i) (e j) | .xx i => .xx (e i)
def IKs.kind : IKs → ℕ
  | .cl _ => 0 | .oc _ _ => 1 | .xx _ => 2
def IKs.cs : IKs → List (Fin 6)
  | .cl i => [i] | .oc i j => [i, j] | .xx i => [i]

def SKs.inst (e : Fin 6 → A) : SKs → SK A
  | .cl i => .cl (e i) | .oc i j => .oc (e i) (e j) | .t i => .t (e i) | .f i => .f (e i)
  | .zz => .zz
def SKs.cs : SKs → List (Fin 6)
  | .cl i => [i] | .oc i j => [i, j] | .t i => [i] | .f i => [i] | .zz => []
def SKs.sym : SKs → KSpec
  | .cl i => (0, [i]) | .oc i j => (1, [i, j]) | .t i => (2, [i]) | .f i => (3, [i]) | .zz => (4, [])
def SKs.args : SKs → List PKs
  | .cl i => [.h, .w i] | .oc i j => [.w i, .z j, .y j] | .t i => [.h, .z i] | .f i => [.h, .z i]
  | .zz => [.h]

/-- The value specification of `e⁺`. -/
def posSpec (k : PKs) : KSpec := (k.kind, k.cs)
/-- The value specification of a copy. -/
def cpSpec (ι : IKs) (k : PKs) : KSpec := (9 + 4 * ι.kind + k.kind, ι.cs ++ k.cs)

theorem kAt_posSpec (e : Fin 6 → A) (k : PKs) : kAt (posSpec k) e = keyV (.pos (k.inst e)) := by
  cases k <;> rfl
theorem kAt_cpSpec (e : Fin 6 → A) (ι : IKs) (k : PKs) :
    kAt (cpSpec ι k) e = keyV (.cp (ι.inst e) (k.inst e)) := by
  cases ι <;> cases k <;> simp [kAt, cpSpec, keyV, IKs.kind, PKs.kind, IKs.cs, PKs.cs, IKs.inst,
    PKs.inst, ik, pk, ic, pc]
theorem kAt_sym (e : Fin 6 → A) (φ : SKs) : kAt φ.sym e = keyS (φ.inst e) := by
  cases φ <;> rfl
theorem args_inst (e : Fin 6 → A) (φ : SKs) : φ.args.map (PKs.inst e) = argsOf (φ.inst e) := by
  cases φ <;> rfl

variable [LQ.Structure A]

def validSkF : SKs → (LQ.sum Language.order).Formula (Fin 6)
  | .cl i => clF i | .oc i j => occF i j | .t i => xF i | .f i => xF i | .zz => ⊤
def validIF : IKs → (LQ.sum Language.order).Formula (Fin 6)
  | .cl i => clF i | .oc i j => occF i j | .xx i => xF i
def removedF : IKs → SKs → (LQ.sum Language.order).Formula (Fin 6)
  | .cl i, .cl j => eqF i j
  | .oc i j, .oc i' j' => eqF i i' ⊓ eqF j j'
  | .xx i, .t j => eqF i j
  | .xx i, .f j => eqF i j
  | _, _ => ⊥

variable [LinearOrder A] (e : Fin 6 → A)

theorem realize_validSkF (φ : SKs) : (validSkF φ).Realize e ↔ validSk (φ.inst e) := by
  cases φ <;> simp [validSkF, SKs.inst, validSk, realize_clF, realize_occF, realize_xF]
theorem realize_validIF (ι : IKs) : (validIF ι).Realize e ↔ validI (ι.inst e) := by
  cases ι <;> simp [validIF, IKs.inst, validI, realize_clF, realize_occF, realize_xF]
theorem realize_removedF (ι : IKs) (φ : SKs) :
    (removedF ι φ).Realize e ↔ removed (ι.inst e) (φ.inst e) := by
  cases ι <;> cases φ <;> simp [removedF, IKs.inst, SKs.inst, removed, realize_eqF, eq_comm]

variable (sorted : List A) (hall : ∀ a, a ∈ sorted)

theorem atomAt_pos (φ : SKs) :
    atomAt sorted φ.sym (φ.args.map posSpec) e =
      atomOf (naming sorted hall) (P (naming sorted hall)) (φ.inst e) := by
  simp only [atomAt, atomOf, kAt_sym, List.map_map]
  refine congrArg _ ?_
  rw [← args_inst, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp [kAt_posSpec, naming, P]

theorem atomAt_cp (ι : IKs) (φ : SKs) :
    atomAt sorted φ.sym (φ.args.map (cpSpec ι)) e =
      atomOf (naming sorted hall) ((naming sorted hall).nv ∘ VK.cp (ι.inst e)) (φ.inst e) := by
  simp only [atomAt, atomOf, kAt_sym, List.map_map]
  refine congrArg _ ?_
  rw [← args_inst, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp [kAt_cpSpec, naming]

end Schemas

/-! ### The families of facts -/

/-- The facts of `e⁺` with a given schema. -/
def posFam (φs : SKs) : Fam := ⟨φs.cs, validSkF φs, φs.sym, φs.args.map posSpec⟩

def posSchemas : List SKs := [.cl 1, .oc 1 2, .t 1, .f 1, .zz]
def candSchemas : List SKs := [.cl 1, .oc 1 2, .f 1, .zz]

/-- The facts of a copy. -/
def copyFam (ιs : IKs) (φs : SKs) : Fam :=
  ⟨ιs.cs ++ φs.cs, validIF ιs ⊓ validSkF φs ⊓ ∼(removedF ιs φs), φs.sym, φs.args.map (cpSpec ιs)⟩

def copySchemasI : List IKs := [.cl 1, .oc 1 2, .xx 1]
def copySchemasS : List SKs := [.cl 3, .oc 3 4, .t 3, .f 3, .zz]

/-- The key specification of a truth value. -/
def bitSpec (b : Bool) : KSpec := if b then (6, []) else (5, [])

/-- The core facts. -/
def n1 (s : Bool) : Fam := ⟨[1, 2], litF s 1 2, (0, [1]), [(4, []), (if s then 7 else 8, [1, 2])]⟩
def n2t : Fam := ⟨[1], xF 1, (2, [1]), [(4, []), (6, [])]⟩
def n2f : Fam := ⟨[1], xF 1, (3, [1]), [(4, []), (5, [])]⟩
def n3 (s a b : Bool) : Fam :=
  ⟨[1, 2, 3], occF 1 2 ⊓ litF s 1 3 ⊓ (eqF 3 2).imp (valBF a b 2 ⇔ boolF s), (1, [1, 2]),
    [(if s then 7 else 8, [1, 3]), bitSpec a, bitSpec b]⟩

def coreFams : List Fam :=
  [n1 true, n1 false, n2t, n2f] ++
    [true, false].flatMap fun s => [true, false].flatMap fun a => [true, false].map fun b => n3 s a b

def posFams : List Fam := posSchemas.map posFam
def candFams : List Fam := candSchemas.map posFam
def copyFams : List Fam := copySchemasI.flatMap fun ιs => copySchemasS.map (copyFam ιs)
def negFams : List Fam := coreFams ++ copyFams

/-- Well-formedness of a family, as a computation. -/
def Fam.okB (ff : Fam) : Bool :=
  decide (ff.ks.Nodup ∧ (∀ k ∈ ff.ks, k ≠ 0 ∧ k ≠ cD) ∧ ∀ sp ∈ ff.sym :: ff.args, ∀ c ∈ sp.2, c ≠ cD)

theorem Fam.ok_of_okB {ff : Fam} (h : ff.okB = true) : ff.Ok := by
  simpa [Fam.okB, Fam.Ok] using h

theorem ok_of_all {ffs : List Fam} (h : ffs.all Fam.okB = true) : ∀ ff ∈ ffs, ff.Ok :=
  fun ff hff => Fam.ok_of_okB (List.all_eq_true.mp h ff hff)

theorem posFams_ok : ∀ ff ∈ posFams, ff.Ok := ok_of_all (by decide)
theorem candFams_ok : ∀ ff ∈ candFams, ff.Ok := ok_of_all (by decide)
theorem negFams_ok : ∀ ff ∈ negFams, ff.Ok := ok_of_all (by decide)

section Members

variable {A : Type} [LQ.Structure A] [LinearOrder A] (sorted : List A) (hall : ∀ a, a ∈ sorted)
  (e0 : Fin 6 → A)

/-- Realizing a skeleton by a schema at coordinates `1, 2`. -/
def sk12 : SK A → SKs
  | .cl _ => .cl 1 | .oc _ _ => .oc 1 2 | .t _ => .t 1 | .f _ => .f 1 | .zz => .zz
def upd12 (e : Fin 6 → A) : SK A → (Fin 6 → A)
  | .cl c => Function.update e 1 c
  | .oc c v => Function.update (Function.update e 1 c) 2 v
  | .t x => Function.update e 1 x
  | .f x => Function.update e 1 x
  | .zz => e

theorem sk12_inst (e : Fin 6 → A) (φ : SK A) : (sk12 φ).inst (upd12 e φ) = φ := by
  cases φ <;> simp [sk12, upd12, SKs.inst, Function.update]

theorem upd12_out (e : Fin 6 → A) (φ : SK A) : ∀ i ∉ (sk12 φ).cs, upd12 e φ i = e i := by
  cases φ <;> intro i hi <;> simp_all [sk12, upd12, SKs.cs, Function.update]

theorem mem_posFam (φs : SKs) (hok : (posFam φs).Ok) (a : Atom) :
    a ∈ famList sorted (posFam φs) e0 ↔ ∃ e', (∀ i ∉ φs.cs, e' i = e0 i) ∧ validSk (φs.inst e') ∧
      a = atomOf (naming sorted hall) (P (naming sorted hall)) (φs.inst e') := by
  rw [mem_famList sorted hall _ hok]
  simp only [posFam, realize_validSkF]
  constructor <;> rintro ⟨e', h1, h2, h3⟩ <;> refine ⟨e', h1, h2, ?_⟩
  · rw [h3, atomAt_pos e' sorted hall]
  · rw [h3, atomAt_pos e' sorted hall]

theorem mem_posList (a : Atom) :
    a ∈ posFams.flatMap (fun ff => famList sorted ff e0) ↔
      ∃ φ, validSk φ ∧ a = atomOf (naming sorted hall) (P (naming sorted hall)) φ := by
  simp only [List.mem_flatMap, posFams, List.mem_map]
  constructor
  · rintro ⟨_, ⟨φs, hφs, rfl⟩, h⟩
    obtain ⟨e', -, h2, h3⟩ := (mem_posFam sorted hall e0 φs (posFams_ok _ (List.mem_map_of_mem hφs)) a).mp h
    exact ⟨_, h2, h3⟩
  · rintro ⟨φ, hφ, rfl⟩
    have hmem : sk12 φ ∈ posSchemas := by cases φ <;> simp [sk12, posSchemas]
    refine ⟨_, ⟨sk12 φ, hmem, rfl⟩, ?_⟩
    rw [mem_posFam sorted hall e0 _ (posFams_ok _ (List.mem_map_of_mem hmem))]
    exact ⟨upd12 e0 φ, upd12_out e0 φ, by rw [sk12_inst]; exact hφ, by rw [sk12_inst]⟩

theorem mem_candList (a : Atom) :
    a ∈ candFams.flatMap (fun ff => famList sorted ff e0) ↔
      ∃ φ, candSk φ ∧ a = atomOf (naming sorted hall) (P (naming sorted hall)) φ := by
  simp only [List.mem_flatMap, candFams, List.mem_map]
  constructor
  · rintro ⟨_, ⟨φs, hφs, rfl⟩, h⟩
    obtain ⟨e', -, h2, h3⟩ :=
      (mem_posFam sorted hall e0 φs (candFams_ok _ (List.mem_map_of_mem hφs)) a).mp h
    refine ⟨_, ?_, h3⟩
    simp only [candSchemas, List.mem_cons, List.not_mem_nil, or_false] at hφs
    rcases hφs with rfl | rfl | rfl | rfl <;> exact h2
  · rintro ⟨φ, hφ, rfl⟩
    have hmem : sk12 φ ∈ candSchemas := by cases φ <;> simp_all [sk12, candSchemas, candSk]
    refine ⟨_, ⟨sk12 φ, hmem, rfl⟩, ?_⟩
    rw [mem_posFam sorted hall e0 _ (candFams_ok _ (List.mem_map_of_mem hmem))]
    refine ⟨upd12 e0 φ, upd12_out e0 φ, ?_, by rw [sk12_inst]⟩
    rw [sk12_inst]
    cases φ <;> simp_all [candSk, validSk]

/-- Realizing an item by a schema at coordinates `1, 2`, and a skeleton at `3, 4`. -/
def ik12 : IK A → IKs
  | .cl _ => .cl 1 | .oc _ _ => .oc 1 2 | .xx _ => .xx 1
def updI (e : Fin 6 → A) : IK A → (Fin 6 → A)
  | .cl c => Function.update e 1 c
  | .oc c v => Function.update (Function.update e 1 c) 2 v
  | .xx x => Function.update e 1 x
def sk34 : SK A → SKs
  | .cl _ => .cl 3 | .oc _ _ => .oc 3 4 | .t _ => .t 3 | .f _ => .f 3 | .zz => .zz
def upd34 (e : Fin 6 → A) : SK A → (Fin 6 → A)
  | .cl c => Function.update e 3 c
  | .oc c v => Function.update (Function.update e 3 c) 4 v
  | .t x => Function.update e 3 x
  | .f x => Function.update e 3 x
  | .zz => e

theorem ik12_inst (e : Fin 6 → A) (ι : IK A) (φ : SK A) :
    (ik12 ι).inst (upd34 (updI e ι) φ) = ι := by
  cases ι <;> cases φ <;> simp [ik12, updI, upd34, IKs.inst, Function.update]

theorem sk34_inst (e : Fin 6 → A) (φ : SK A) : (sk34 φ).inst (upd34 e φ) = φ := by
  cases φ <;> simp [sk34, upd34, SKs.inst, Function.update]

theorem upd_out (e : Fin 6 → A) (ι : IK A) (φ : SK A) :
    ∀ i ∉ (ik12 ι).cs ++ (sk34 φ).cs, upd34 (updI e ι) φ i = e i := by
  cases ι <;> cases φ <;> intro i hi <;>
    simp_all [ik12, updI, sk34, upd34, IKs.cs, SKs.cs, Function.update]

theorem mem_copyFam (ιs : IKs) (φs : SKs) (hok : (copyFam ιs φs).Ok) (a : Atom) :
    a ∈ famList sorted (copyFam ιs φs) e0 ↔ ∃ e', (∀ i ∉ ιs.cs ++ φs.cs, e' i = e0 i) ∧
      validI (ιs.inst e') ∧ validSk (φs.inst e') ∧ ¬ removed (ιs.inst e') (φs.inst e') ∧
      a = atomOf (naming sorted hall) ((naming sorted hall).nv ∘ VK.cp (ιs.inst e')) (φs.inst e') := by
  rw [mem_famList sorted hall _ hok]
  simp only [copyFam, Formula.realize_inf, Formula.realize_not, realize_validIF, realize_validSkF,
    realize_removedF]
  constructor
  · rintro ⟨e', h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩
    exact ⟨e', h1, h2, h3, h4, by rw [h5, atomAt_cp e' sorted hall]⟩
  · rintro ⟨e', h1, h2, h3, h4, h5⟩
    exact ⟨e', h1, ⟨⟨h2, h3⟩, h4⟩, by rw [h5, atomAt_cp e' sorted hall]⟩

theorem mem_copyFams {ff : Fam} : ff ∈ copyFams ↔ ∃ ιs ∈ copySchemasI, ∃ φs ∈ copySchemasS,
    ff = copyFam ιs φs := by
  rw [copyFams, List.mem_flatMap]
  refine exists_congr fun ιs => and_congr_right fun _ => ?_
  rw [List.mem_map]
  exact exists_congr fun φs => and_congr_right fun _ => eq_comm

theorem mem_copyList (a : Atom) :
    a ∈ copyFams.flatMap (fun ff => famList sorted ff e0) ↔ copyFact (naming sorted hall) a := by
  have hok : ∀ ff ∈ copyFams, ff.Ok := fun ff h => negFams_ok ff (List.mem_append_right _ h)
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨ff, hff, h⟩
    obtain ⟨ιs, hιs, φs, hφs, rfl⟩ := mem_copyFams.mp hff
    obtain ⟨e', -, h2, h3, h4, h5⟩ := (mem_copyFam sorted hall e0 ιs φs (hok _ hff) a).mp h
    exact ⟨_, _, h2, h3, h4, h5⟩
  · rintro ⟨ι, φ, hι, hφ, hr, rfl⟩
    have hmι : ik12 ι ∈ copySchemasI := by cases ι <;> simp [ik12, copySchemasI]
    have hmφ : sk34 φ ∈ copySchemasS := by cases φ <;> simp [sk34, copySchemasS]
    have hff : copyFam (ik12 ι) (sk34 φ) ∈ copyFams := mem_copyFams.mpr ⟨_, hmι, _, hmφ, rfl⟩
    refine ⟨_, hff, ?_⟩
    rw [mem_copyFam sorted hall e0 _ _ (hok _ hff)]
    have e1 := ik12_inst e0 ι φ
    have e2 : (sk34 φ).inst (upd34 (updI e0 ι) φ) = φ := sk34_inst _ φ
    refine ⟨_, upd_out e0 ι φ, ?_, ?_, ?_, ?_⟩ <;> simp only [e1, e2]
    · exact hι
    · exact hφ
    · exact hr

theorem nv_eta : (naming sorted hall).nv .eta = nameOf sorted (4, []) := rfl
theorem nv_bit (b : Bool) : (naming sorted hall).nv (bitK b) = nameOf sorted (kAt (bitSpec b) e0) := by
  cases b <;> rfl

theorem mem_coreList (a : Atom) :
    a ∈ coreFams.flatMap (fun ff => famList sorted ff e0) ↔ coreFact (naming sorted hall) a := by
  have hok : ∀ ff ∈ coreFams, ff.Ok := fun ff h => negFams_ok ff (List.mem_append_left _ h)
  have mem : ∀ ff (h : ff ∈ coreFams), a ∈ famList sorted ff e0 ↔ ∃ e', (∀ i ∉ ff.ks, e' i = e0 i) ∧
      ff.g.Realize e' ∧ a = atomAt sorted ff.sym ff.args e' :=
    fun ff h => mem_famList sorted hall ff (hok ff h) e0 a
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨ff, hff, h⟩
    rw [mem ff hff] at h
    obtain ⟨e', -, hg, rfl⟩ := h
    simp only [coreFams, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hff
    rcases hff with (rfl | rfl | rfl | rfl) | ⟨s, -, a', -, b', -, rfl⟩
    · exact Or.inl ⟨e' 1, e' 2, true, (realize_litF e' true 1 2).mp hg, rfl⟩
    · exact Or.inl ⟨e' 1, e' 2, false, (realize_litF e' false 1 2).mp hg, rfl⟩
    · exact Or.inr (Or.inl ⟨e' 1, (realize_xF e' 1).mp hg, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e' 1, (realize_xF e' 1).mp hg, rfl⟩))
    · simp only [n3, Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, realize_occF,
        realize_litF, realize_eqF, realize_valBF, realize_boolF] at hg
      refine Or.inr (Or.inr (Or.inr ⟨e' 1, e' 2, e' 3, s, a', b', hg.1.1, hg.1.2, hg.2, ?_⟩))
      simp only [atomAt, n3, List.map_cons, List.map_nil]
      rw [← nv_bit sorted hall e' a', ← nv_bit sorted hall e' b']
      cases s <;> rfl
  · intro h
    rcases h with ⟨c, v, s, hl, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ |
      ⟨c, v, u, s, a', b', ho, hl, hv, rfl⟩
    · refine ⟨n1 s, by cases s <;> simp [coreFams], ?_⟩
      rw [mem _ (by cases s <;> simp [coreFams])]
      refine ⟨Function.update (Function.update e0 1 c) 2 v, fun i hi => ?_, ?_, ?_⟩
      · simp only [n1, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        simp [Function.update_of_ne hi.1, Function.update_of_ne hi.2]
      · simp only [n1]; rw [realize_litF]; simpa [Function.update] using hl
      · cases s <;> simp [atomAt, n1, kAt, Function.update] <;> exact ⟨rfl, rfl, rfl⟩
    · refine ⟨n2t, by simp [coreFams], ?_⟩
      rw [mem _ (by simp [coreFams])]
      refine ⟨Function.update e0 1 x, fun i hi => ?_, ?_, ?_⟩
      · simp only [n2t, List.mem_cons, List.not_mem_nil, or_false] at hi
        simp [Function.update_of_ne hi]
      · simp only [n2t]; rw [realize_xF]; simpa using hx
      · simp [atomAt, n2t, kAt]; exact ⟨rfl, rfl, rfl⟩
    · refine ⟨n2f, by simp [coreFams], ?_⟩
      rw [mem _ (by simp [coreFams])]
      refine ⟨Function.update e0 1 x, fun i hi => ?_, ?_, ?_⟩
      · simp only [n2f, List.mem_cons, List.not_mem_nil, or_false] at hi
        simp [Function.update_of_ne hi]
      · simp only [n2f]; rw [realize_xF]; simpa using hx
      · simp [atomAt, n2f, kAt]; exact ⟨rfl, rfl, rfl⟩
    · have hmem : n3 s a' b' ∈ coreFams := by cases s <;> cases a' <;> cases b' <;> simp [coreFams]
      refine ⟨n3 s a' b', hmem, ?_⟩
      rw [mem _ hmem]
      let e' := Function.update (Function.update (Function.update e0 1 c) 2 v) 3 u
      have h1 : e' 1 = c := by simp [e', Function.update]
      have h2 : e' 2 = v := by simp [e', Function.update]
      have h3 : e' 3 = u := by simp [e', Function.update]
      refine ⟨e', fun i hi => ?_, ?_, ?_⟩
      · simp only [n3, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        simp [e', Function.update_of_ne hi.1, Function.update_of_ne hi.2.1,
          Function.update_of_ne hi.2.2]
      · simp only [n3, Formula.realize_inf, Formula.realize_imp, Formula.realize_iff, realize_occF,
          realize_litF, realize_eqF, realize_valBF, realize_boolF, h1, h2, h3]
        exact ⟨⟨ho, hl⟩, hv⟩
      · simp only [atomAt, n3, List.map_cons, List.map_nil]
        rw [← nv_bit sorted hall e' a', ← nv_bit sorted hall e' b']
        simp only [kAt, List.map_cons, List.map_nil, h1, h2, h3]
        cases s <;> rfl

theorem mem_negList (a : Atom) :
    a ∈ negFams.flatMap (fun ff => famList sorted ff e0) ↔ negFact (naming sorted hall) a := by
  rw [negFams, List.flatMap_append, List.mem_append, mem_coreList, mem_copyList]
  rfl

end Members

/-! ### The whole program -/

/-- **The word program of the reduction.** -/
noncomputable def mainProg : Pg :=
  catL [.tok .endList, .tok .endItem, .tok .endGroup,
    .tok .endList, exProg candFams, .tok .endItem, .tok .endGroup,
    .tok .endList, exProg posFams, .tok .endItem, .tok .endGroup,
    .tok .endList, exProg negFams, .tok .endItem, .tok .endGroup]

section Inst

variable {A : Type} [LQ.Structure A] [LinearOrder A] (sorted : List A) (e0 : Fin 6 → A)

/-- The instance written by the program. -/
noncomputable def inst : Instance where
  query := qEmpty
  candidate := ⟨[], candFams.flatMap fun ff => famList sorted ff e0⟩
  pos := [⟨posFams.flatMap fun ff => famList sorted ff e0, []⟩]
  neg := [⟨negFams.flatMap fun ff => famList sorted ff e0, []⟩]

theorem serItem_nil (atoms : List Atom) : Spec.serItem [] atoms = .endList :: atomsSer atoms := by
  simp [Spec.serItem, Spec.termBy, Spec.serNums, atomsSer, List.map_map, Function.comp_def]

theorem den_mainProg : den sorted mainProg e0 = Spec.serialize (inst sorted e0) := by
  rw [mainProg, den_catL]
  simp only [List.flatMap_cons, List.flatMap_nil, den, den_exProg sorted _ candFams_ok,
    den_exProg sorted _ posFams_ok, den_exProg sorted _ negFams_ok]
  simp [Spec.serialize, Spec.termBy, Spec.serCQ, Spec.serEx, serItem_nil, inst, qEmpty, atomsSer]

end Inst

theorem wf_catL (B : Finset (Fin 6)) (ps : List Pg) (h : ∀ p ∈ ps, WF B p) : WF B (catL ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact ⟨h p (by simp), ih fun q hq => h q (by simp [hq])⟩

theorem wf_numProg (B : Finset (Fin 6)) (h : cD ∉ B) (sp : KSpec) : WF B (numProg sp) := by
  refine ⟨wf_catL _ _ fun p hp => ?_, ?_, trivial, trivial⟩
  · simp only [List.mem_map] at hp
    obtain ⟨b, -, rfl⟩ := hp; trivial
  · induction sp.2 with
    | nil => trivial
    | cons c cs ih => exact ⟨⟨h, trivial⟩, trivial, ih⟩

theorem wf_loops : ∀ (ks : List (Fin 6)) (B : Finset (Fin 6)) (p : Pg), ks.Nodup → (∀ k ∈ ks, k ∉ B) →
    (∀ B' : Finset (Fin 6), (∀ i ∈ B', i ∈ B ∨ i ∈ ks) → WF B' p) → WF B (loops ks p) := by
  intro ks
  induction ks with
  | nil => intro B p _ _ h; exact h B fun i hi => Or.inl hi
  | cons k ks ih =>
    intro B p hnd hk h
    rw [List.nodup_cons] at hnd
    refine ⟨hk k (by simp), ih (insert k B) p hnd.2 (fun k' hk' hin => ?_) fun B' hB' => h B' ?_⟩
    · rcases Finset.mem_insert.mp hin with rfl | hin
      · exact hnd.1 hk'
      · exact hk k' (by simp [hk']) hin
    · intro i hi
      rcases hB' i hi with h1 | h1
      · rcases Finset.mem_insert.mp h1 with rfl | h1
        · exact Or.inr (by simp)
        · exact Or.inl h1
      · exact Or.inr (by simp [h1])

theorem wf_exProg (ffs : List Fam) (hok : ∀ ff ∈ ffs, ff.Ok) : WF {0} (exProg ffs) := by
  refine wf_catL _ _ fun p hp => ?_
  simp only [List.mem_map] at hp
  obtain ⟨ff, hff, rfl⟩ := hp
  obtain ⟨hnd, hks, -⟩ := hok ff hff
  refine wf_loops _ _ _ hnd (fun k hk hin => (hks k hk).1 (Finset.mem_singleton.mp hin)) ?_
  intro B' hB'
  have hD : cD ∉ B' := fun h => by
    rcases hB' cD h with h' | h'
    · exact absurd (Finset.mem_singleton.mp h') (by decide)
    · exact (hks cD h').2 rfl
  exact ⟨wf_numProg B' hD _, wf_catL _ _ fun p hp => by
    simp only [List.mem_map] at hp
    obtain ⟨sp, -, rfl⟩ := hp; exact wf_numProg B' hD sp, trivial⟩

theorem wf_mainProg : WF {0} mainProg := by
  refine wf_catL _ _ fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals first | trivial | exact wf_exProg _ candFams_ok

end HW

end PF
