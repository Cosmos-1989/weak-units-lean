module
public import WeakUnits.NerveGrade
public import WeakUnits.PlanarFibre
public import WeakUnits.SpatialFibre

@[expose] public section

/-! # The graded nerve of a free computad, with endpoints retained -/
namespace WeakUnits.Rewriting.Computad
open Theta Theta.Site Collapse Interval Stack Strict3
variable {P : Rules} {Z : Three P} (C : Computad Z)

noncomputable def grade₂ : Grade C.nerve₂ where
  wt s := planeWeight (Face₂.panel s).base.total
  leading := Weight.middle
  mono := by
    intro x y p q h
    simp only [planeWeight,Weight.lt] at *
    omega
  same f s u := congrArg planeWeight ((Face₂.panel s).principal u)
  inert f s h u v := decrease₂ (C := C) (f := f) s h u v

noncomputable def grade₃ : Grade C.nerve₃ where
  wt s := spaceWeight (Face₃.sheet s).principal
  leading := Weight.top
  mono := by
    intro x y p q h
    simp only [Weight.lt] at h
    omega
  same f s u := congrArg spaceWeight ((Face₃.sheet s).principal_pull u)
  inert f s h u v := decrease₃ (C := C) (f := f) s h u v

theorem lower₂ {X : Stack.Board} (p : C.Face₂ X) :
    C.grade₂.lower.has (x := X) p ↔ (Cell.count p.panel.base.total = 0) := Iff.rfl

theorem lower₃ {Y : Roof} (p : C.Face₃ Y) :
    C.grade₃.lower.has (x := Y) p ↔ (Cell3.count p.sheet.principal = 0) := Iff.rfl

end WeakUnits.Rewriting.Computad
