module
public import WeakUnits.VisibleFibreTests

@[expose] public section

/-! # Agreement of the explicit tests with recognition and with coherent restriction -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
theorem tests_iff (U : Tower w S n) (q : Family U Y) :
    Tests U q ↔ Covers U q := by
  induction U with
  | last A =>
    rw [Tests,Covers]
    unfold Recognition.Bijective
    refine forall_congr' fun a => ?_
    constructor
    · rintro ⟨l,r⟩
      refine ⟨fun x y t => r x y (connectedBy_iff.mpr t),?_⟩
      intro c
      obtain ⟨u,rfl⟩ := Quotient.exists_rep c
      obtain ⟨v,h⟩ := l u
      exact ⟨v,connectedBy_iff.mp h⟩
    rintro ⟨l,r⟩
    refine ⟨?_,fun _ _ e => l (connectedBy_iff.mp e)⟩
    intro y
    obtain ⟨v,h⟩ := r (((Y a).obj ()).cls y)
    exact ⟨v,connectedBy_iff.mpr h⟩
  | step h A U ih =>
    rw [Tests,Covers]
    constructor
    · rintro ⟨l,r,p,t⟩
      obtain rfl := (inside_iff q r).mp p
      refine ⟨?_,(ih _).mp t⟩
      intro a y
      obtain ⟨v,e⟩ := l a y
      exact ⟨v,connectedBy_iff.mp e⟩
    rintro ⟨l,r⟩
    refine ⟨?_,_,(inside_iff q _).mpr rfl,(ih _).mpr r⟩
    intro a y
    obtain ⟨v,e⟩ := l a y
    exact ⟨v,connectedBy_iff.mpr e⟩

theorem coherent (q : Family U Y) (k : ∀ a, Outer.CompleteSegal (Y a)) :
    Tests U q ↔ Rectangular.Covered (Rectangular.restrictLabel q) :=
  (tests_iff U q).trans (Rectangular.strict k q).symm

end
end WeakUnits.Cells.Native.Recognition.Visible
