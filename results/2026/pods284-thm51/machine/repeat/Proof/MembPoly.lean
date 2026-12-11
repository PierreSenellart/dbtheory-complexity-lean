import Proof.RedIIQ
open Turing.MultiTapeTM Cslib.Complexity
namespace Problem


theorem ev_poly : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => ev p.1 p.2)
    (encPair encUnary (encPair encUnary encUnary)) encIntBin := by
  simp only [ev_eq]; polytime

theorem bv_poly : ComputableInPolyTime bv encUnary encIntBin := by
  rw [show bv = fun t => -((t + 1 : ℕ) : ℤ) from funext bv_eq]
  have h : ComputableInPolyTime (fun t : ℕ => t + 1) encUnary encNat := by polytime
  exact ComputableInPolyTime.intBin_neg.comp (ComputableInPolyTime.intBin_natCast.comp h)

/-- The members of the edges for a computed vertex choice. -/
theorem edgePart_poly {γ : Type} {encIn : γ ↪ List Bool} {n ρ : γ → ℕ} {EL : γ → List (ℕ × ℕ)}
    {el : γ → ℕ → ℕ → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary) (hρ : ComputableInPolyTime ρ encIn encUnary)
    (hEL : ComputableInPolyTime EL encIn (encList (encPair encUnary encUnary)))
    (hel : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => el q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encIntBin)
    (w : γ → ℕ × ℕ → ℕ) (hw : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => w p.1 p.2)
      (encPair encIn (encPair encUnary encUnary)) encUnary) :
    ComputableInPolyTime (fun g => (EL g).flatMap fun e => (List.range (ρ g)).map fun l =>
      (el g (w g e) l, ev (n g) e)) encIn (encList (encPair encIntBin encIntBin)) := by
  have hr : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => List.range (ρ p.1))
      (encPair encIn (encPair encUnary encUnary)) (encList encUnary) :=
    ComputableInPolyTime.range.comp (hρ.comp (ComputableInPolyTime.fst _ _))
  have h1 : ComputableInPolyTime (fun q : (γ × (ℕ × ℕ)) × ℕ => el q.1.1 (w q.1.1 q.1.2) q.2)
      (encPair (encPair encIn (encPair encUnary encUnary)) encUnary) encIntBin :=
    hel.comp (g := fun q : (γ × (ℕ × ℕ)) × ℕ => ((q.1.1, w q.1.1 q.1.2), q.2))
      ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (hw.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
  have h2 : ComputableInPolyTime (fun q : (γ × (ℕ × ℕ)) × ℕ => ev (n q.1.1) q.1.2)
      (encPair (encPair encIn (encPair encUnary encUnary)) encUnary) encIntBin :=
    ev_poly.comp (g := fun q : (γ × (ℕ × ℕ)) × ℕ => (n q.1.1, q.1.2))
      ((hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hm := ComputableInPolyTime.mapWithInput (f := fun (p : γ × (ℕ × ℕ)) (l : ℕ) =>
    (el p.1 (w p.1 p.2) l, ev (n p.1) p.2)) hr (h1.prod h2)
  exact ComputableInPolyTime.flatMapWithInput (f := fun g e => (List.range (ρ g)).map fun l =>
    (el g (w g e) l, ev (n g) e)) hEL hm

theorem membL_poly {γ : Type} {encIn : γ ↪ List Bool} {n ρ d P : γ → ℕ} {EL : γ → List (ℕ × ℕ)}
    {el : γ → ℕ → ℕ → ℤ} {padv : γ → ℕ → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary) (hρ : ComputableInPolyTime ρ encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hP : ComputableInPolyTime P encIn encUnary)
    (hEL : ComputableInPolyTime EL encIn (encList (encPair encUnary encUnary)))
    (hel : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => el q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encIntBin)
    (hpad : ComputableInPolyTime (fun q : γ × ℕ => padv q.1 q.2) (encPair encIn encUnary) encIntBin) :
    ComputableInPolyTime (fun g => membL (n g) (EL g) (ρ g) (d g) (P g) (el g) (padv g)) encIn
      (encList (encPair encIntBin encIntBin)) := by
  unfold membL
  -- part 1 and 2: edge members
  have hpart : ∀ (w : γ → ℕ × ℕ → ℕ), ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => w p.1 p.2)
      (encPair encIn (encPair encUnary encUnary)) encUnary →
      ComputableInPolyTime (fun g => (EL g).flatMap fun e => (List.range (ρ g)).map fun l =>
        (el g (w g e) l, ev (n g) e)) encIn (encList (encPair encIntBin encIntBin)) := by
    intro w hw
    have hr : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => List.range (ρ p.1))
        (encPair encIn (encPair encUnary encUnary)) (encList encUnary) :=
      ComputableInPolyTime.range.comp (hρ.comp (ComputableInPolyTime.fst _ _))
    have h1 : ComputableInPolyTime (fun q : (γ × (ℕ × ℕ)) × ℕ => el q.1.1 (w q.1.1 q.1.2) q.2)
        (encPair (encPair encIn (encPair encUnary encUnary)) encUnary) encIntBin :=
      hel.comp (g := fun q : (γ × (ℕ × ℕ)) × ℕ => ((q.1.1, w q.1.1 q.1.2), q.2))
        ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (hw.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _))
    have h2 : ComputableInPolyTime (fun q : (γ × (ℕ × ℕ)) × ℕ => ev (n q.1.1) q.1.2)
        (encPair (encPair encIn (encPair encUnary encUnary)) encUnary) encIntBin :=
      ev_poly.comp (g := fun q : (γ × (ℕ × ℕ)) × ℕ => (n q.1.1, q.1.2))
        ((hn.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hm := ComputableInPolyTime.mapWithInput (f := fun (p : γ × (ℕ × ℕ)) (l : ℕ) =>
      (el p.1 (w p.1 p.2) l, ev (n p.1) p.2)) hr (h1.prod h2)
    exact ComputableInPolyTime.flatMapWithInput (f := fun g e => (List.range (ρ g)).map fun l =>
      (el g (w g e) l, ev (n g) e)) hEL hm
  have hp1 := hpart (fun _ e => e.1) ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hp2 := hpart (fun g e => n g + e.2) (by
    have := hn.comp (ComputableInPolyTime.fst encIn (encPair encUnary encUnary))
    have := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encIn (encPair encUnary encUnary))
    polytime)
  -- part 3: star
  have hstarEl : ComputableInPolyTime (fun q : γ × ℕ => el q.1 (2 * n q.1) q.2)
      (encPair encIn encUnary) encIntBin :=
    hel.comp (g := fun q : γ × ℕ => ((q.1, 2 * n q.1), q.2)) (by
      have := hn.comp (ComputableInPolyTime.fst encIn encUnary)
      polytime)
  have hp3 : ComputableInPolyTime (fun g => (List.range (ρ g)).map fun l => (el g (2 * n g) l, (1 : ℤ)))
      encIn (encList (encPair encIntBin encIntBin)) :=
    ComputableInPolyTime.mapWithInput (f := fun g l => (el g (2 * n g) l, (1 : ℤ)))
      (ComputableInPolyTime.range.comp hρ) (hstarEl.prod (ComputableInPolyTime.const 1))
  -- part 4: blockers
  have hp4 : ComputableInPolyTime (fun g => (List.range (d g)).flatMap fun t =>
      (List.range (ρ g)).map fun l => (el g (2 * n g) l, bv t))
      encIn (encList (encPair encIntBin encIntBin)) := by
    have hr : ComputableInPolyTime (fun p : γ × ℕ => List.range (ρ p.1)) (encPair encIn encUnary)
        (encList encUnary) := ComputableInPolyTime.range.comp (hρ.comp (ComputableInPolyTime.fst _ _))
    have h1 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => el q.1.1 (2 * n q.1.1) q.2)
        (encPair (encPair encIn encUnary) encUnary) encIntBin :=
      hstarEl.comp (g := fun q : (γ × ℕ) × ℕ => (q.1.1, q.2))
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))
    have h2 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => bv q.1.2)
        (encPair (encPair encIn encUnary) encUnary) encIntBin :=
      bv_poly.comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hm := ComputableInPolyTime.mapWithInput (f := fun (p : γ × ℕ) (l : ℕ) =>
      (el p.1 (2 * n p.1) l, bv p.2)) hr (h1.prod h2)
    exact ComputableInPolyTime.flatMapWithInput (f := fun g t => (List.range (ρ g)).map fun l =>
      (el g (2 * n g) l, bv t)) (ComputableInPolyTime.range.comp hd) hm
  -- part 5: padding
  have hp5 : ComputableInPolyTime (fun g => (List.range (P g)).map fun j => (padv g j, (0 : ℤ)))
      encIn (encList (encPair encIntBin encIntBin)) :=
    ComputableInPolyTime.mapWithInput (f := fun g j => (padv g j, (0 : ℤ)))
      (ComputableInPolyTime.range.comp hP) (hpad.prod (ComputableInPolyTime.const 0))
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hp1 hp2) hp3) hp4) hp5
end Problem
