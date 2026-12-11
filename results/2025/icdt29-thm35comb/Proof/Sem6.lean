import Proof.Sem5

/-!
# The link between a frame and its parent atom; congruences
-/

namespace FCD

open Spec Problem

variable {l : List Token}

/-- All relations of the state vanish outside the positions. -/
def Bounded (l : List Token) (σ : St) : Prop :=
  (∀ p q, σ.D p q → p < l.length ∧ q < l.length) ∧
  (∀ a b c d, σ.E a b c d → a < l.length ∧ b < l.length ∧ c < l.length ∧ d < l.length) ∧
  (∀ p q, σ.T p q → p < l.length ∧ q < l.length) ∧
  (∀ p, σ.Act p → p < l.length) ∧
  (∀ p q, σ.Par p q → p < l.length ∧ q < l.length) ∧
  (∀ p, σ.Pend p → p < l.length) ∧
  (∀ a b c, σ.Th a b c → a < l.length ∧ b < l.length ∧ c < l.length)

theorem const_eq {σ σ' : St} (hb : Bounded l σ) (hb' : Bounded l σ') (hc : Const l σ σ') :
    σ'.D = σ.D ∧ σ'.E = σ.E ∧ σ'.T = σ.T := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨funext fun p => funext fun q => propext ?_, funext fun a => funext fun b => funext
    fun c => funext fun d => propext ?_, funext fun p => funext fun q => propext ?_⟩
  · constructor
    · intro h; obtain ⟨hp, hq⟩ := hb'.1 p q h; exact (h1 p hp q hq).mp h
    · intro h; obtain ⟨hp, hq⟩ := hb.1 p q h; exact (h1 p hp q hq).mpr h
  · constructor
    · intro h; obtain ⟨ha, hb2, hc2, hd⟩ := hb'.2.1 a b c d h
      exact (h2 a ha b hb2 c hc2 d hd).mp h
    · intro h; obtain ⟨ha, hb2, hc2, hd⟩ := hb.2.1 a b c d h
      exact (h2 a ha b hb2 c hc2 d hd).mpr h
  · constructor
    · intro h; obtain ⟨hp, hq⟩ := hb'.2.2.1 p q h; exact (h3 p hp q hq).mp h
    · intro h; obtain ⟨hp, hq⟩ := hb.2.2.1 p q h; exact (h3 p hp q hq).mpr h

/-- Two substitution relations agree on the slots of rule `x`. -/
def AgreeOn (l : List Token) (Th Th' : ℕ → ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ∀ o, InRule l x o → Th' o = Th o

theorem agreeOn_of_keep {Th Th' : ℕ → ℕ → ℕ → Prop} {x : ℕ}
    (hb : ∀ a b c, Th a b c → b < l.length ∧ c < l.length)
    (hb' : ∀ a b c, Th' a b c → b < l.length ∧ c < l.length)
    (h : ∀ o, o < l.length → InRule l x o → ∀ b, b < l.length → ∀ b', b' < l.length →
      (Th' o b b' ↔ Th o b b')) : AgreeOn l Th Th' x := by
  intro o ho
  funext b b'
  apply propext
  constructor
  · intro h'; obtain ⟨h1, h2⟩ := hb' o b b' h'; exact (h o (inRule_lt ho) ho b h1 b' h2).mp h'
  · intro h'; obtain ⟨h1, h2⟩ := hb o b b' h'; exact (h o (inRule_lt ho) ho b h1 b' h2).mpr h'

theorem slotWord_congr {Th Th' : ℕ → ℕ → ℕ → Prop} {o : ℕ} (h : Th' o = Th o) :
    slotWord l Th' o = slotWord l Th o := by
  have e1 : slotWord l Th' o = slotWord l (fun _ => Th' o) 0 := rfl
  have e2 : slotWord l Th o = slotWord l (fun _ => Th o) 0 := rfl
  rw [e1, e2, h]

theorem theta_congr {Th Th' : ℕ → ℕ → ℕ → Prop} {x : ℕ} (h : AgreeOn l Th Th' x) :
    theta l Th' x = theta l Th x := by
  funext y
  unfold theta
  split
  · rename_i hex
    exact slotWord_congr (h _ (Classical.choose_spec hex).2.1)
  · rfl

theorem frameOK_congr {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop}
    {Th Th' : ℕ → ℕ → ℕ → Prop} {x : ℕ} (h : AgreeOn l Th Th' x) (hF : FrameOK l D E Th x) :
    FrameOK l D E Th' x := by
  have h' : ∀ a s, InRule l x a → InAtom l a s → Th' s = Th s :=
    fun a s h1 h2 => h s (inRule_of_inAtom h1 h2)
  have hFT : ∀ o, InRule l x o → (FunTh l Th' o ↔ FunTh l Th o) := fun o ho => by
    unfold FunTh; rw [h o ho]
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF
  refine ⟨fun o ho1 ho2 ho3 => (hFT o ho2).mpr (f1 o ho1 ho2 ho3), ?_, ?_, ?_, ?_⟩
  · intro o1 h1 o2 h2 h3 h4 h5 h6 h7 b1 hb1 b2 hb2 b3 hb3 b4 hb4 hT1 hT2
    rw [h o1 h3] at hT1; rw [h o2 h4] at hT2
    exact f2 o1 h1 o2 h2 h3 h4 h5 h6 h7 b1 hb1 b2 hb2 b3 hb3 b4 hb4 hT1 hT2
  · intro o h1 h2 h3 u hu h4 h5 b hb b' hb' hT
    rw [h o h2] at hT
    exact f3 o h1 h2 h3 u hu h4 h5 b hb b' hb' hT
  · intro s h1 h2 h3 b hb b' hb' hT
    rw [h s h2] at hT
    exact f4 s h1 h2 h3 b hb b' hb' hT
  · intro a h1 h2 h3 b1 hb1 b2 hb2 hT
    rw [h a h2] at hT
    obtain ⟨e1, e2, e3, e4⟩ := f5 a h1 h2 h3 b1 hb1 b2 hb2 hT
    refine ⟨fun s hs i1 i2 i3 c hc c' hc' hT' => ?_, fun s hs s' hs' i1 i2 i3 i4 i5 i6 c hc c' hc'
      e he e' he' hT1 hT2 => ?_, fun s hs i1 i2 i3 c hc c' hc' hT' => ?_, e4⟩
    · rw [h' a s h2 i1] at hT'; exact e1 s hs i1 i2 i3 c hc c' hc' hT'
    · rw [h' a s h2 i1] at hT1; rw [h' a s' h2 i2] at hT2
      exact e2 s hs s' hs' i1 i2 i3 i4 i5 i6 c hc c' hc' e he e' he' hT1 hT2
    · rw [h' a s h2 i1] at hT'; exact e3 s hs i1 i2 i3 c hc c' hc' hT'

theorem heads_nodup {r : ℕ} : (heads l r).Nodup := posIn_nodup _ _ _
theorem args_nodup {a : ℕ} : (args l a).Nodup := posIn_nodup _ _ _

section WithGrammar

variable (hg : GrammarOK l) (hn : 0 < l.length)
include hg hn

theorem heads_args_len {D : ℕ → ℕ → Prop} (hD : DOK l D) {r' a : ℕ} (hr : kk l r' = .rule)
    (ha : kk l a = .relAtom)
    (h1 : ∀ h, h < l.length → kd l .head h → InRule l r' h →
      ∃ y, y < l.length ∧ kd l .arg y ∧ InAtom l a y ∧ D h y)
    (h2 : ∀ y, y < l.length → kd l .arg y → InAtom l a y →
      ∃ h, h < l.length ∧ kd l .head h ∧ InRule l r' h ∧ D h y) :
    (heads l r').length = (args l a).length ∧
      ∀ i (hi : i < (heads l r').length) (hj : i < (args l a).length),
        D ((heads l r')[i]) ((args l a)[i]) := by
  have hak : isAtomK (kk l a) = true := by rw [ha]; rfl
  by_cases hH : heads l r' = []
  · by_cases hA : args l a = []
    · rw [hH, hA]; simp
    · exfalso
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hA
      obtain ⟨⟨hyl, hyk⟩, hay⟩ := (mem_args hak).mp hy
      obtain ⟨h, -, hh, hrh, -⟩ := h2 y hyl ⟨hyl, hyk⟩ hay
      have := (mem_heads hr).mpr ⟨hh, hrh⟩; rw [hH] at this; simp at this
  · by_cases hA : args l a = []
    · exfalso
      obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ hH
      obtain ⟨hhk, hrh⟩ := (mem_heads hr).mp hh
      obtain ⟨y, -, hy, hay, -⟩ := h1 h hhk.1 hhk hrh
      have := (mem_args hak).mpr ⟨hy, hay⟩; rw [hA] at this; simp at this
    · have sH := sibList_heads hr hH
      have sA := sibList_args ha hA
      have hidx : ∀ i (hi : i < (heads l r').length), i < (args l a).length := by
        intro i hi
        have hmem := List.getElem_mem hi
        obtain ⟨hhk, hrh⟩ := (mem_heads hr).mp hmem
        obtain ⟨y, -, hy, hay, hDy⟩ := h1 _ hhk.1 hhk hrh
        have hymem := (mem_args hak).mpr ⟨hy, hay⟩
        rw [dok_mem hD sH sA hmem hymem, List.Nodup.idxOf_getElem heads_nodup _ _] at hDy
        rw [hDy]; exact List.idxOf_lt_length_of_mem hymem
      have hidx' : ∀ i (hi : i < (args l a).length), i < (heads l r').length := by
        intro i hi
        have hmem := List.getElem_mem hi
        obtain ⟨hyk, hay⟩ := (mem_args hak).mp hmem
        obtain ⟨h, -, hh, hrh, hDy⟩ := h2 _ hyk.1 hyk hay
        have hhmem := (mem_heads hr).mpr ⟨hh, hrh⟩
        rw [dok_mem hD sH sA hhmem hmem, List.Nodup.idxOf_getElem args_nodup _ _] at hDy
        rw [← hDy]; exact List.idxOf_lt_length_of_mem hhmem
      have hlen : (heads l r').length = (args l a).length := by
        apply le_antisymm
        · by_contra h; exact absurd (hidx _ (by omega : (args l a).length < _)) (lt_irrefl _)
        · by_contra h; exact absurd (hidx' _ (by omega : (heads l r').length < _)) (lt_irrefl _)
      refine ⟨hlen, fun i hi hj => ?_⟩
      rw [dok_mem hD sH sA (List.getElem_mem hi) (List.getElem_mem hj),
        List.Nodup.idxOf_getElem heads_nodup _ _,
        List.Nodup.idxOf_getElem args_nodup _ _]

/-- **The link**: the new frame's head tuple is the parent atom's argument tuple. -/
theorem link_tuple {D : ℕ → ℕ → Prop} {E : ℕ → ℕ → ℕ → ℕ → Prop} {Th Th' : ℕ → ℕ → ℕ → Prop}
    {r' a p : ℕ} (hD : DOK l D) (hE : EOK l E) (hr' : kd l .rule r') (ha : kd l .relAtom a)
    (hpa : InRule l p a) (hF' : FrameOK l D E Th' r') (hF : FrameOK l D E Th p)
    (hL : Link l D E Th Th' r' a) :
    nameAt l r' = nameAt l a ∧
      (heads l r').map (fun h => theta l Th' r' (nameAt l h)) =
        (args l a).map (fun y => theta l Th p (nameAt l y)) := by
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  have hak : isAtomK (kk l a) = true := by rw [ha.2]; rfl
  refine ⟨(nameEq_iff hD (by rw [hr'.2]; rfl) (by rw [ha.2]; rfl)).mp hL1, ?_⟩
  obtain ⟨hlen, hDi⟩ := heads_args_len hg hn hD hr'.2 ha.2 hL2 hL3
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp only [List.getElem_map]
  have hi1' : i < (heads l r').length := by simpa using hi1
  have hi2' : i < (args l a).length := by simpa using hi2
  have hh := List.getElem_mem hi1'
  have hy := List.getElem_mem hi2'
  obtain ⟨hhk, hrh⟩ := (mem_heads hr'.2).mp hh
  obtain ⟨hyk, hay⟩ := (mem_args hak).mp hy
  have hpy := inRule_of_inAtom hpa hay
  have hvh : kp l isVSlotK (heads l r')[i] := ⟨hhk.1, by rw [hhk.2]; rfl⟩
  have hvy : kp l isVSlotK (args l a)[i] := ⟨hyk.1, by rw [hyk.2]; rfl⟩
  rw [theta_slot hg hn hD hE hF' hrh hvh, theta_slot hg hn hD hE hF hpy hvy]
  have hsh : kp l isSlotK (heads l r')[i] := ⟨hhk.1, by rw [hhk.2]; rfl⟩
  have hsy : kp l isSlotK (args l a)[i] := ⟨hyk.1, by rw [hyk.2]; rfl⟩
  obtain ⟨j1, j2, hj2, hj12, hT1⟩ := funTh_get hg hn (hF'.1 _ hhk.1 hrh hsh)
  obtain ⟨k1, k2, hk2, hk12, hT2⟩ := funTh_get hg hn (hF.1 _ hyk.1 hpy hsy)
  rw [slotWord_eq hg hn (hF'.1 _ hhk.1 hrh hsh) hj2 hj12 hT1,
    slotWord_eq hg hn (hF.1 _ hyk.1 hpy hsy) hk2 hk12 hT2]
  have := hL4 _ hhk.1 _ hyk.1 hhk hrh hyk hay (hDi i hi1' hi2') _ (bnds_lt hg hn (by omega)) _
    (bnds_lt hg hn hj2) _ (bnds_lt hg hn (by omega)) _ (bnds_lt hg hn hk2) hT1 hT2
  exact (wordEq_get hg hn hD hE hj2 hk2 hj12 hk12).mp this

end WithGrammar

end FCD
