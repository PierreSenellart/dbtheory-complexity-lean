import Proof.Valid

/-!
# Queries, element-level (Theorem 6.1 of the paper)
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PGQ

open FirstOrder Language Structure DescriptiveComplexity Problem

variable (S : List ℕ)

/-- Well-formed structures standing for a database over `S`. -/
def WS : SPred L0 := fun A _ => WfFacts A ∧ Conforms S (decA A).db

/-- The query is defined on the database the structure stands for. -/
def QDef (q : Query) : SPred L0 := fun A _ => ∃ R, q.Denotes (decA A).db R

/-- The denotation of the query (empty when undefined). -/
def QSet (q : Query) (A : Type) [L0.Structure A] : Set (List ℕ) :=
  {l | ∃ R, q.Denotes (decA A).db R ∧ l ∈ R}

/-- Element-level membership in the denotation. -/
def QMem (q : Query) (n : ℕ) : SRel L0 (Fin n) := fun A _ _ v => InSet (QSet q A) v

variable {S}
variable {A : Type} [L0.Structure A]

theorem qset_eq {q : Query} {R : Set (List ℕ)} (h : q.Denotes (decA A).db R) : QSet q A = R := by
  ext l
  exact ⟨fun ⟨R', h', hl⟩ => denotes_unique _ q h' h ▸ hl, fun hl => ⟨R, h, hl⟩⟩

theorem list_rep [Finite A] (hF : WfFacts A) {l : List ℕ}
    (h : ∀ c ∈ l, ∃ v : A, IsVal v ∧ vlA v = c) :
    ∃ a : Fin l.length → A, AllVal a ∧ l = vals a := by
  have : ∀ j : Fin l.length, ∃ v : A, IsVal v ∧ vlA v = l[j] := fun j => h _ (List.getElem_mem _)
  choose a ha hae using this
  refine ⟨a, ha, List.ext_getElem (by simp) fun j h1 h2 => ?_⟩
  simp [vals, hae]

theorem qset_rep [Finite A] (hW : WS S A) {q : Query} {n : ℕ} (hq : q.HasArity S n) {l : List ℕ}
    (hl : l ∈ QSet q A) : ∃ a : Fin n → A, AllVal a ∧ l = vals a := by
  let _ := Fintype.ofFinite A
  obtain ⟨R, h, hl⟩ := hl
  obtain ⟨hlen, hc⟩ := denotes_good hW.2 q hq h l hl
  obtain ⟨a, ha, hla⟩ := list_rep hW.1 (l := l) fun c hcl => by
    obtain ⟨t, p, v, -, hv⟩ := (mem_adom_iff_el hW.1 c).mp (hc c hcl)
    exact ⟨v, hv⟩
  subst hlen
  exact ⟨a, ha, hla⟩

theorem vals_cast {n m : ℕ} (h : n = m) (v : Fin m → A) : vals (v ∘ Fin.cast h) = vals v := by
  subst h; rfl

theorem getElem?_vals {n : ℕ} (v : Fin n → A) (i : ℕ) :
    (vals v)[i]? = if h : i < n then some (vlA (v ⟨i, h⟩)) else none := by
  simp [vals, List.getElem?_ofFn]

/-! ### Relational operators -/

/-- Element-level selection conditions. -/
def SelEl {n : ℕ} : SelCond → SRel L0 (Fin n)
  | .eq i i' => fun A _ _ v => if h : 1 ≤ i ∧ 1 ≤ i' ∧ i - 1 < n ∧ i' - 1 < n then
      v ⟨i - 1, h.2.2.1⟩ = v ⟨i' - 1, h.2.2.2⟩ else False
  | .not θ => fun A i o v => ¬ SelEl θ A v
  | .or θ θ' => fun A i o v => SelEl θ A v ∨ SelEl θ' A v
  | .and θ θ' => fun A i o v => SelEl θ A v ∧ SelEl θ' A v

theorem selEl_iff [Finite A] [LinearOrder A] (hF : WfFacts A) {n : ℕ} {v : Fin n → A}
    (hv : AllVal v) : ∀ θ : SelCond, θ.Sat (vals v) ↔ SelEl θ A v
  | .eq i i' => by
    simp only [SelCond.Sat, SelEl, getElem?_vals]
    by_cases h : 1 ≤ i ∧ 1 ≤ i' ∧ i - 1 < n ∧ i' - 1 < n
    · rw [dif_pos h, dif_pos h.2.2.1, dif_pos h.2.2.2]
      simp only [h.1, h.2.1, true_and, Option.some.injEq]
      constructor
      · rintro ⟨x, h1, h2⟩; exact vlA_inj hF (hv _) (hv _) (h1.trans h2.symm)
      · intro he; exact ⟨_, rfl, by rw [he]⟩
    · rw [dif_neg h]
      simp only [iff_false, not_and, not_exists]
      intro h1 h2 x hx hx'
      apply h
      refine ⟨h1, h2, ?_, ?_⟩
      · by_contra hc; rw [dif_neg hc] at hx; exact absurd hx (by simp)
      · by_contra hc; rw [dif_neg hc] at hx'; exact absurd hx' (by simp)
  | .not θ => by simp only [SelCond.Sat, SelEl]; rw [selEl_iff hF hv θ]
  | .or θ θ' => by simp only [SelCond.Sat, SelEl]; rw [selEl_iff hF hv θ, selEl_iff hF hv θ']
  | .and θ θ' => by simp only [SelCond.Sat, SelEl]; rw [selEl_iff hF hv θ, selEl_iff hF hv θ']

theorem dec_selEl {W : SPred L0} {n : ℕ} : ∀ θ : SelCond, DecW W (Fin n) (SelEl θ)
  | .eq i i' => by
    by_cases h : 1 ≤ i ∧ 1 ≤ i' ∧ i - 1 < n ∧ i' - 1 < n
    · exact (DecW.eq ⟨i - 1, h.2.2.1⟩ ⟨i' - 1, h.2.2.2⟩).congr
        fun A _ _ _ _ _ v => by simp only [SelEl, dif_pos h]
    · exact (DecW.const False).congr fun A _ _ _ _ _ v => by simp only [SelEl, dif_neg h]
  | .not θ => (dec_selEl θ).not'.congr fun _ _ _ _ _ _ _ => Iff.rfl
  | .or θ θ' => ((dec_selEl θ).or' (dec_selEl θ')).congr fun _ _ _ _ _ _ _ => Iff.rfl
  | .and θ θ' => ((dec_selEl θ).and' (dec_selEl θ')).congr fun _ _ _ _ _ _ _ => Iff.rfl

/-! ### The cases of the induction -/

section Cases

theorem ws_wf : ∀ (A : Type) [L0.Structure A], WS S A → WF A := fun _ _ h => h.1

theorem case_rel (r n : ℕ) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.rel r) A) ∧ DecW (WS S) (Fin n) (QMem (.rel r) n) := by
  refine ⟨(DecW.const True).congr fun A _ _ _ _ _ _ => ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩, ?_⟩
  refine (((Dec.allVal id).and' (Dec.relTuple r id)).mono ws_wf).congr ?_
  intro A _ _ _ _ hW v
  let _ := Fintype.ofFinite A
  change (AllVal v ∧ RelTuple r v) ↔ AllVal v ∧ vals v ∈ QSet (.rel r) A
  rw [qset_eq (show Query.Denotes (decA A).db (.rel r) {t | t ∈ (decA A).db.getD r ∅} from rfl)]
  exact and_congr_right fun hv => (mem_db_iff_relTuple hW.1 r v hv).symm

theorem case_const (c n : ℕ) (hn : n = 1) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.const c) A) ∧
      DecW (WS S) (Fin n) (QMem (.const c) n) := by
  subst hn
  have hd : DecW (WS S) Empty (fun A _ _ _ => ∃ u : Fin 3 → A, Entry (u 0) (u 1) (u 2) ∧
      ValIs c (u 2)) :=
    DecW.ex (κ := Fin 3) ((Dec.entry (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)).and'
      ((Dec.valIs c (Sum.inr 2)).mono ws_wf))
  have hdef : ∀ (A : Type) [L0.Structure A] [Finite A], WS S A →
      (QDef (.const c) A ↔ ∃ u : Fin 3 → A, Entry (u 0) (u 1) (u 2) ∧ ValIs c (u 2)) := by
    intro A _ _ hW
    let _ := Fintype.ofFinite A
    simp only [QDef, Query.Denotes]
    rw [show (∃ R, c ∈ Database.adom (decA A).db ∧ R = {[c]}) ↔ c ∈ Database.adom (decA A).db from
      ⟨fun ⟨R, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩, mem_adom_iff_el hW.1]
    exact ⟨fun ⟨t, p, v, h⟩ => ⟨![t, p, v], h⟩, fun ⟨u, h⟩ => ⟨u 0, u 1, u 2, h⟩⟩
  refine ⟨hd.congr fun A _ _ _ _ hW _ => (hdef A hW).symm, ?_⟩
  refine ((hd.relabel (fun e => e.elim : Empty → Fin 1)).and' ((Dec.isVal 0).and'
    ((Dec.valIs c 0).mono ws_wf))).congr ?_
  intro A _ _ _ _ hW v
  have hF := hW.1
  rw [← hdef A hW]
  simp only [QMem, InSet, QSet, QDef, Query.Denotes]
  constructor
  · rintro ⟨⟨R, h, rfl⟩, h0, -, h1⟩
    refine ⟨fun i => by fin_cases i; exact h0, _, ⟨h, rfl⟩, ?_⟩
    simp [vals, h1]
  · rintro ⟨hv, R, ⟨h, rfl⟩, hm⟩
    simp only [Set.mem_singleton_iff, vals, List.ofFn_succ, List.ofFn_zero,
      List.cons.injEq, and_true] at hm
    exact ⟨⟨_, h, rfl⟩, hv 0, hv 0, hm⟩

theorem case_proj (is : List ℕ) (q : Query) (n' : ℕ) (hq : q.HasArity S n')
    (ihd : DecW (WS S) Empty (fun A _ _ _ => QDef q A)) (ihm : DecW (WS S) (Fin n') (QMem q n')) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.proj is q) A) ∧
      DecW (WS S) (Fin is.length) (QMem (.proj is q) is.length) := by
  refine ⟨ihd.congr fun A _ _ _ _ hW _ => ⟨fun ⟨R, h⟩ => ⟨_, R, h, rfl⟩,
    fun ⟨R, R', h, _⟩ => ⟨R', h⟩⟩, ?_⟩
  have key : ∀ (A : Type) [L0.Structure A] [LinearOrder A] [Finite A], WS S A →
      ∀ u : Fin is.length → A, AllVal u → (vals u ∈ QSet (.proj is q) A ↔
        ∃ t : Fin n' → A, QMem q n' A t ∧ ∀ j : Fin is.length, 1 ≤ is[j] ∧
          ∃ h : is[j] - 1 < n', u j = t ⟨is[j] - 1, h⟩) := by
    intro A _ _ _ hW u hu
    have hF := hW.1
    simp only [QSet, Query.Denotes, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨R, ⟨R', h1, rfl⟩, t, ht, hf⟩
      obtain ⟨tb, htb, rfl⟩ := qset_rep hW hq ⟨R', h1, ht⟩
      refine ⟨tb, ⟨htb, R', h1, ht⟩, fun j => ?_⟩
      have := (List.forall₂_iff_get.mp hf).2 j j.2 (by simp)
      simp only [List.get_eq_getElem, getElem?_vals] at this
      obtain ⟨h1, h2⟩ := this
      split_ifs at h2 with hlt
      · refine ⟨h1, hlt, ?_⟩
        simp only [vals, List.getElem_ofFn, Option.some.injEq] at h2
        exact vlA_inj hF (hu _) (htb _) h2.symm
    · rintro ⟨tb, ⟨htb, R', h1, ht⟩, hj⟩
      refine ⟨_, ⟨R', h1, rfl⟩, vals tb, ht, List.forall₂_iff_get.mpr ⟨by simp, fun j h1 h2 => ?_⟩⟩
      obtain ⟨hj1, hlt, he⟩ := hj ⟨j, h1⟩
      have hlt' : is[j] - 1 < n' := by simpa using hlt
      simp only [List.get_eq_getElem, getElem?_vals, dif_pos hlt']
      refine ⟨by simpa using hj1, ?_⟩
      simp only [vals, List.getElem_ofFn, he]
      rfl
  by_cases hidx : ∀ j : Fin is.length, 1 ≤ is[j] ∧ is[j] - 1 < n'
  · refine ((Dec.allVal id).and' (DecW.ex (κ := Fin n') ((ihm.relabel Sum.inr).and'
      (DecW.eqs (fun j => Sum.inl j) (fun j => Sum.inr ⟨is[j] - 1, (hidx j).2⟩))))).congr ?_
    intro A _ _ _ _ hW u
    change (AllVal u ∧ ∃ t : Fin n' → A, QMem q n' A t ∧ ∀ j, u j = t ⟨is[j] - 1, (hidx j).2⟩) ↔
      AllVal u ∧ vals u ∈ QSet (.proj is q) A
    refine and_congr_right fun hu => (key A hW u hu).trans ?_ |>.symm
    exact exists_congr fun t => and_congr_right fun _ =>
      ⟨fun h j => (h j).2.2, fun h j => ⟨(hidx j).1, (hidx j).2, h j⟩⟩
  · refine (DecW.const False).congr ?_
    intro A _ _ _ _ hW u
    simp only [false_iff]
    rintro ⟨hu, hm⟩
    obtain ⟨t, -, hj⟩ := (key A hW u hu).mp hm
    exact hidx fun j => ⟨(hj j).1, (hj j).2.1⟩

theorem case_sel (θ : SelCond) (q : Query) (n : ℕ)
    (ihd : DecW (WS S) Empty (fun A _ _ _ => QDef q A)) (ihm : DecW (WS S) (Fin n) (QMem q n)) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.sel θ q) A) ∧
      DecW (WS S) (Fin n) (QMem (.sel θ q) n) := by
  refine ⟨ihd.congr fun A _ _ _ _ hW _ => ⟨fun ⟨R, h⟩ => ⟨_, R, h, rfl⟩,
    fun ⟨R, R', h, _⟩ => ⟨R', h⟩⟩, ?_⟩
  refine (ihm.and' (dec_selEl θ)).congr ?_
  intro A _ _ _ _ hW v
  change (AllVal v ∧ vals v ∈ QSet q A) ∧ SelEl θ A v ↔ AllVal v ∧ vals v ∈ QSet (.sel θ q) A
  simp only [QSet, Query.Denotes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv, R, h, hm⟩, hs⟩
    exact ⟨hv, _, ⟨R, h, rfl⟩, hm, (selEl_iff hW.1 hv θ).mpr hs⟩
  · rintro ⟨hv, _, ⟨R, h, rfl⟩, hm, hs⟩
    exact ⟨⟨hv, R, h, hm⟩, (selEl_iff hW.1 hv θ).mp hs⟩

theorem case_prod (q q' : Query) (a b : ℕ) (ha : q.HasArity S a) (hb : q'.HasArity S b)
    (ihd : DecW (WS S) Empty (fun A _ _ _ => QDef q A)) (ihm : DecW (WS S) (Fin a) (QMem q a))
    (ihd' : DecW (WS S) Empty (fun A _ _ _ => QDef q' A))
    (ihm' : DecW (WS S) (Fin b) (QMem q' b)) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.prod q q') A) ∧
      DecW (WS S) (Fin (a + b)) (QMem (.prod q q') (a + b)) := by
  refine ⟨(ihd.and' ihd').congr fun A _ _ _ _ hW _ => ⟨fun ⟨⟨R, h⟩, ⟨R', h'⟩⟩ =>
    ⟨_, R, R', h, h', rfl⟩, fun ⟨_, R, R', h, h', _⟩ => ⟨⟨R, h⟩, ⟨R', h'⟩⟩⟩, ?_⟩
  refine ((ihm.relabel (fun i => Fin.castAdd b i)).and' (ihm'.relabel (fun j => Fin.natAdd a j))).congr ?_
  intro A _ _ _ _ hW v
  have hF := hW.1
  change InSet (QSet q A) (fun i => v (Fin.castAdd b i)) ∧
    InSet (QSet q' A) (fun j => v (Fin.natAdd a j)) ↔ InSet (QSet (.prod q q') A) v
  simp only [InSet, QSet, Query.Denotes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv1, R, h, hm⟩, ⟨hv2, R', h', hm'⟩⟩
    refine ⟨fun i => ?_, _, ⟨R, R', h, h', rfl⟩, _, hm, _, hm', vals_split v⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact hv1 i
    · exact hv2 i
  · rintro ⟨hv, _, ⟨R, R', h, h', rfl⟩, x, hx, y, hy, he⟩
    have hlx := (denotes_good hW.2 q ha h x hx).1
    rw [vals_split v] at he
    have := List.append_inj he (by simp [hlx])
    exact ⟨⟨fun i => hv _, R, h, this.1 ▸ hx⟩, ⟨fun i => hv _, R', h', this.2 ▸ hy⟩⟩

theorem case_union (q q' : Query) (n : ℕ)
    (ihd : DecW (WS S) Empty (fun A _ _ _ => QDef q A)) (ihm : DecW (WS S) (Fin n) (QMem q n))
    (ihd' : DecW (WS S) Empty (fun A _ _ _ => QDef q' A))
    (ihm' : DecW (WS S) (Fin n) (QMem q' n)) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.union q q') A) ∧
      DecW (WS S) (Fin n) (QMem (.union q q') n) := by
  refine ⟨(ihd.and' ihd').congr fun A _ _ _ _ hW _ => ⟨fun ⟨⟨R, h⟩, ⟨R', h'⟩⟩ =>
    ⟨_, R, R', h, h', rfl⟩, fun ⟨_, R, R', h, h', _⟩ => ⟨⟨R, h⟩, ⟨R', h'⟩⟩⟩, ?_⟩
  refine (((ihd.relabel (fun e => e.elim : Empty → Fin n)).and'
    (ihd'.relabel (fun e => e.elim : Empty → Fin n))).and' (ihm.or' ihm')).congr ?_
  intro A _ _ _ _ hW v
  change (QDef q A ∧ QDef q' A) ∧ (InSet (QSet q A) v ∨ InSet (QSet q' A) v) ↔
    InSet (QSet (.union q q') A) v
  simp only [InSet, QSet, QDef, Query.Denotes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨R, h⟩, ⟨R', h'⟩⟩, ⟨hv, R₁, h1, hm⟩ | ⟨hv, R₁, h1, hm⟩⟩
    · exact ⟨hv, _, ⟨R, R', h, h', rfl⟩, Or.inl (denotes_unique _ q h1 h ▸ hm)⟩
    · exact ⟨hv, _, ⟨R, R', h, h', rfl⟩, Or.inr (denotes_unique _ q' h1 h' ▸ hm)⟩
  · rintro ⟨hv, _, ⟨R, R', h, h', rfl⟩, hm | hm⟩
    · exact ⟨⟨⟨R, h⟩, ⟨R', h'⟩⟩, Or.inl ⟨hv, R, h, hm⟩⟩
    · exact ⟨⟨⟨R, h⟩, ⟨R', h'⟩⟩, Or.inr ⟨hv, R', h', hm⟩⟩

theorem case_diff (q q' : Query) (n : ℕ)
    (ihd : DecW (WS S) Empty (fun A _ _ _ => QDef q A)) (ihm : DecW (WS S) (Fin n) (QMem q n))
    (ihd' : DecW (WS S) Empty (fun A _ _ _ => QDef q' A))
    (ihm' : DecW (WS S) (Fin n) (QMem q' n)) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.diff q q') A) ∧
      DecW (WS S) (Fin n) (QMem (.diff q q') n) := by
  refine ⟨(ihd.and' ihd').congr fun A _ _ _ _ hW _ => ⟨fun ⟨⟨R, h⟩, ⟨R', h'⟩⟩ =>
    ⟨_, R, R', h, h', rfl⟩, fun ⟨_, R, R', h, h', _⟩ => ⟨⟨R, h⟩, ⟨R', h'⟩⟩⟩, ?_⟩
  refine (((ihd.relabel (fun e => e.elim : Empty → Fin n)).and'
    (ihd'.relabel (fun e => e.elim : Empty → Fin n))).and' (ihm.and' ihm'.not')).congr ?_
  intro A _ _ _ _ hW v
  change (QDef q A ∧ QDef q' A) ∧ (InSet (QSet q A) v ∧ ¬ InSet (QSet q' A) v) ↔
    InSet (QSet (.diff q q') A) v
  simp only [InSet, QSet, QDef, Query.Denotes, Set.mem_ofPred_eq, Set.mem_diff]
  constructor
  · rintro ⟨⟨⟨R, h⟩, ⟨R', h'⟩⟩, ⟨hv, R₁, h1, hm⟩, hn⟩
    refine ⟨hv, _, ⟨R, R', h, h', rfl⟩, denotes_unique _ q h1 h ▸ hm, fun hm' => hn ⟨hv, R', h', hm'⟩⟩
  · rintro ⟨hv, _, ⟨R, R', h, h', rfl⟩, hm, hn⟩
    refine ⟨⟨⟨R, h⟩, ⟨R', h'⟩⟩, ⟨hv, R, h, hm⟩, fun ⟨_, R₂, h2, hm'⟩ => hn ?_⟩
    exact denotes_unique _ q' h2 h' ▸ hm'

theorem ViewRep.mono' {W W' : SPred L0} {k : ℕ} {G : ∀ (A : Type) [L0.Structure A], View}
    (h : ViewRep W k G) (hW : ∀ (A : Type) [L0.Structure A], W' A → W A) : ViewRep W' k G :=
  ⟨fun A _ h' => h.wf A (hW A h'), h.dN.mono hW, h.dE.mono hW, h.dsrc.mono hW, h.dtgt.mono hW,
    h.dlab.mono hW, h.dprop.mono hW, fun A _ _ h' => h.rN A (hW A h'),
    fun A _ _ h' => h.rE A (hW A h'), fun A _ _ h' => h.rsrc A (hW A h'),
    fun A _ _ h' => h.rtgt A (hW A h'), fun A _ _ h' => h.rlab A (hW A h'),
    fun A _ _ h' => h.rprop A (hW A h')⟩

theorem inSet_cast {m n : ℕ} (h : m = n) (X : Set (List ℕ)) (v : Fin m → A) :
    InSet X (v ∘ Fin.cast h.symm) ↔ InSet X v := by
  subst h; rfl

theorem case_pm (kind : ViewKind) (ψ : Pattern) (Ω : List OutItem) (q₁ q₂ q₃ q₄ q₅ q₆ : Query)
    (k : ℕ) (hk : 1 ≤ k) (hku : kind = .unary → k = 1)
    (a3 : q₃.HasArity S (2 * k)) (a4 : q₄.HasArity S (2 * k))
    (a1 : q₁.HasArity S k) (a2 : q₂.HasArity S k)
    (a5 : q₅.HasArity S (k + 1)) (a6 : q₆.HasArity S (k + 2)) (hwf : ψ.WF)
    (d1 : DecW (WS S) Empty (fun A _ _ _ => QDef q₁ A)) (m1 : DecW (WS S) (Fin k) (QMem q₁ k))
    (d2 : DecW (WS S) Empty (fun A _ _ _ => QDef q₂ A)) (m2 : DecW (WS S) (Fin k) (QMem q₂ k))
    (d3 : DecW (WS S) Empty (fun A _ _ _ => QDef q₃ A))
    (m3 : DecW (WS S) (Fin (2 * k)) (QMem q₃ (2 * k)))
    (d4 : DecW (WS S) Empty (fun A _ _ _ => QDef q₄ A))
    (m4 : DecW (WS S) (Fin (2 * k)) (QMem q₄ (2 * k)))
    (d5 : DecW (WS S) Empty (fun A _ _ _ => QDef q₅ A))
    (m5 : DecW (WS S) (Fin (k + 1)) (QMem q₅ (k + 1)))
    (d6 : DecW (WS S) Empty (fun A _ _ _ => QDef q₆ A))
    (m6 : DecW (WS S) (Fin (k + 2)) (QMem q₆ (k + 2))) :
    DecW (WS S) Empty (fun A _ _ _ => QDef (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆) A) ∧
      DecW (WS S) (Fin (wsum k Ω)) (QMem (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆) (wsum k Ω)) := by
  let G : ∀ (A : Type) [L0.Structure A], View := fun A _ =>
    ⟨QSet q₁ A, QSet q₂ A, QSet q₃ A, QSet q₄ A, QSet q₅ A, QSet q₆ A⟩
  let AllDef : SPred L0 := fun A _ => QDef q₁ A ∧ QDef q₂ A ∧ QDef q₃ A ∧ QDef q₄ A ∧
    QDef q₅ A ∧ QDef q₆ A
  let W' : SPred L0 := fun A _ => WS S A ∧ AllDef A
  have hW' : ∀ (A : Type) [L0.Structure A], W' A → WS S A := fun _ _ h => h.1
  have hkk : k + k = 2 * k := by omega
  have hR : ViewRep W' k G := by
    refine ⟨fun A _ h => h.1.1, m1.mono hW', m2.mono hW', ?_, ?_, m5.mono hW', m6.mono hW',
      fun A _ _ h l hl => qset_rep h.1 a1 hl, fun A _ _ h l hl => qset_rep h.1 a2 hl, ?_, ?_,
      fun A _ _ h l hl => qset_rep h.1 a5 hl, fun A _ _ h l hl => qset_rep h.1 a6 hl⟩
    · exact ((m3.mono hW').relabel (Fin.cast hkk.symm)).congr fun A _ _ _ _ _ v =>
        (inSet_cast hkk _ v)
    · exact ((m4.mono hW').relabel (Fin.cast hkk.symm)).congr fun A _ _ _ _ _ v =>
        (inSet_cast hkk _ v)
    · intro A _ _ h l hl
      obtain ⟨a, ha, rfl⟩ := qset_rep h.1 a3 hl
      exact ⟨a ∘ Fin.cast hkk, fun i => ha _, (vals_cast hkk a).symm⟩
    · intro A _ _ h l hl
      obtain ⟨a, ha, rfl⟩ := qset_rep h.1 a4 hl
      exact ⟨a ∘ Fin.cast hkk, fun i => ha _, (vals_cast hkk a).symm⟩
  -- the denotation
  have hden : ∀ (A : Type) [L0.Structure A], ∀ R,
      Query.Denotes (decA A).db (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆) R ↔
        AllDef A ∧ kind.Defined (G A) ∧ R = outSem (G A) ψ Ω := by
    intro A _ R
    simp only [Query.Denotes]
    constructor
    · rintro ⟨R₁, R₂, R₃, R₄, R₅, R₆, h1, h2, h3, h4, h5, h6, hd, rfl⟩
      have e : (⟨R₁, R₂, R₃, R₄, R₅, R₆⟩ : View) = G A := by
        simp only [G, qset_eq h1, qset_eq h2, qset_eq h3, qset_eq h4, qset_eq h5, qset_eq h6]
      rw [e] at hd ⊢
      exact ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩⟩, hd, rfl⟩
    · rintro ⟨⟨⟨R₁, h1⟩, ⟨R₂, h2⟩, ⟨R₃, h3⟩, ⟨R₄, h4⟩, ⟨R₅, h5⟩, ⟨R₆, h6⟩⟩, hd, rfl⟩
      have e : (⟨R₁, R₂, R₃, R₄, R₅, R₆⟩ : View) = G A := by
        simp only [G, qset_eq h1, qset_eq h2, qset_eq h3, qset_eq h4, qset_eq h5, qset_eq h6]
      exact ⟨R₁, R₂, R₃, R₄, R₅, R₆, h1, h2, h3, h4, h5, h6, e ▸ hd, by rw [e]⟩
  have hAll : DecW (WS S) Empty (fun A _ _ _ => AllDef A) :=
    d1.and' (d2.and' (d3.and' (d4.and' (d5.and' d6))))
  have hValid : DecW W' Empty (fun A _ _ _ => kind.Defined (G A)) := by
    refine (dec_validEl hR).congr ?_
    intro A _ _ _ _ hW _
    rw [← valid_iff hR hW]
    cases kind with
    | unary => rw [hku rfl]; rfl
    | ext => exact (defined_ext_iff hR hW hk).symm
  have hDef : DecW (WS S) Empty (fun A _ _ _ => AllDef A ∧ kind.Defined (G A)) :=
    DecW.guard (C := AllDef) hAll hValid
  refine ⟨hDef.congr fun A _ _ _ _ hW _ => ?_, ?_⟩
  · simp only [QDef, hden]
    exact ⟨fun ⟨h1, h2⟩ => ⟨_, h1, h2, rfl⟩, fun ⟨R, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  · have hR' : ViewRep (fun A _ => WS S A ∧ (AllDef A ∧ kind.Defined (G A))) k G :=
      hR.mono' fun A _ h => ⟨h.1, h.2.1⟩
    have hout := dec_out hR' ψ hwf Ω
    refine (DecW.guard (C := fun A _ => AllDef A ∧ kind.Defined (G A))
      (hDef.relabel (fun e => e.elim : Empty → Fin (wsum k Ω))) hout).congr ?_
    intro A _ _ _ _ hW u
    change (AllDef A ∧ kind.Defined (G A)) ∧ (AllVal u ∧ vals u ∈ outSem (G A) ψ Ω) ↔
      AllVal u ∧ vals u ∈ QSet (.pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆) A
    simp only [QSet, hden, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hv, hm⟩
      exact ⟨hv, _, ⟨h1, h2, rfl⟩, hm⟩
    · rintro ⟨hv, _, ⟨h1, h2, rfl⟩, hm⟩
      exact ⟨⟨h1, h2⟩, hv, hm⟩

/-- **Theorem 6.1**: definedness and membership of every well-formed query are decided. -/
theorem query_dec : ∀ (q : Query) (n : ℕ), q.HasArity S n →
    DecW (WS S) Empty (fun A _ _ _ => QDef q A) ∧ DecW (WS S) (Fin n) (QMem q n)
  | .rel r, n, _ => case_rel r n
  | .const c, n, hn => case_const c n hn
  | .proj is q, n, ⟨⟨n', hq⟩, hn⟩ => by
    subst hn
    obtain ⟨d, m⟩ := query_dec q n' hq
    exact case_proj is q n' hq d m
  | .sel θ q, n, hq => by
    obtain ⟨d, m⟩ := query_dec q n hq
    exact case_sel θ q n d m
  | .prod q q', n, ⟨a, b, ha, hb, hn⟩ => by
    subst hn
    obtain ⟨d, m⟩ := query_dec q a ha
    obtain ⟨d', m'⟩ := query_dec q' b hb
    exact case_prod q q' a b ha hb d m d' m'
  | .union q q', n, ⟨ha, hb⟩ => by
    obtain ⟨d, m⟩ := query_dec q n ha
    obtain ⟨d', m'⟩ := query_dec q' n hb
    exact case_union q q' n d m d' m'
  | .diff q q', n, ⟨ha, hb⟩ => by
    obtain ⟨d, m⟩ := query_dec q n ha
    obtain ⟨d', m'⟩ := query_dec q' n hb
    exact case_diff q q' n d m d' m'
  | .pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆, n, ⟨k, hk, hku, a1, a2, a3, a4, a5, a6, hwf, _, hn⟩ => by
    obtain ⟨d1, m1⟩ := query_dec q₁ k a1
    obtain ⟨d2, m2⟩ := query_dec q₂ k a2
    obtain ⟨d3, m3⟩ := query_dec q₃ _ a3
    obtain ⟨d4, m4⟩ := query_dec q₄ _ a4
    obtain ⟨d5, m5⟩ := query_dec q₅ _ a5
    obtain ⟨d6, m6⟩ := query_dec q₆ _ a6
    rw [← wsum_eq] at hn
    subst hn
    exact case_pm kind ψ Ω q₁ q₂ q₃ q₄ q₅ q₆ k hk hku a3 a4 a1 a2 a5 a6 hwf d1 m1 d2 m2 d3 m3
      d4 m4 d5 m5 d6 m6

end Cases

end PGQ
