module
public import WeakUnits.ClassifyingPureSquares

@[expose] public section

/-! # Recognizing diagrams from arbitrary natural labels of strict cell data -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
open FourNerve
variable {J : Category.{0,0}} {R : Target J (siteCat 4)}
    {D : J.Obj → Four.{0}} {F : StrictAction D}

/-- Complete presentations of the objects, with a lift of each
transition up to homotopy. No compatibility between the lifts is used. -/
structure PresentedArrows (R : Target J (siteCat 4)) where
  model : J.Obj → Pre (theta 4)
  complete : ∀ a, Outer.CompleteSegal (model a)
  top : ∀ a, Rect.Multi.Top (model a)
  present : ∀ a, Presents (model a) (R.obj a)
  lifts : ∀ {a b} (j : J.Hom a b), ∃ g : Transform (model b) (model a),
    Over (present b) (present a) g (R.res j)

theorem Labelled.square (b : Labelled F R) {a d} (j : J.Hom a d) :
    PureSquare (F.res j) (R.res j) (b.mark d) (b.mark a) :=
  congrArg (chartSpace _ _).cls (Site.NatMap.ext fun s => (b.label.natural j s).symm)

namespace PresentedArrows
variable (P : PresentedArrows R) (b : Labelled F R)
    (c : ∀ a, ComponentComparison (b.mark a))
include c

theorem recognized (a : J.Obj) :
    Recursive (D a) ∧ ∃ f : Transform (real (D a)) (P.model a),
      Realization.Pointwise f ∧ InducesLabel (P.present a) (b.mark a) f :=
  (recognition_iff (P.present a) (P.complete a) (P.top a)).mp (c a)

omit c in
def mapAt (c : ∀ a, ComponentComparison (b.mark a)) (a : J.Obj) :=
  (P.recognized b c a).2.choose

theorem realizes (a : J.Obj) : Realization.Pointwise (P.mapAt b c a) :=
  (P.recognized b c a).2.choose_spec.1

theorem induces (a : J.Obj) : InducesLabel (P.present a) (b.mark a) (P.mapAt b c a) :=
  (P.recognized b c a).2.choose_spec.2

include P in
theorem source : InSource F := by
  refine ⟨fun a => (P.recognized b c a).1,?_⟩
  intro a d j
  obtain ⟨_,w⟩ := P.lifts j
  exact PureSquare.unital (P.complete d) (P.top d) (P.complete a) (P.top a)
    w (c d) (c a) (P.induces b c d) (P.induces b c a) (b.square j)

variable {a d : J.Obj} {g : Transform (P.model d) (P.model a)} (j : J.Hom a d)
    (e : Over (P.present d) (P.present a) g (R.res j))
include e

theorem natural :
    Related ((action ((P.source b c).unital j)).thenMap (P.mapAt b c a))
      ((P.mapAt b c d).thenMap g) :=
  ((PureSquare.natural_iff (P.complete a) e (P.induces b c d)
    (P.induces b c a) _).mp (b.square j)).symm

theorem weak_iff : StrictMap.Weak (F.res j) ↔ Realization.Pointwise g :=
  PureSquare.weak_iff (P.complete d) (P.top d) (P.complete a) (P.top a)
    e (c d) (c a) (P.induces b c d) (P.induces b c a) (b.square j)

end PresentedArrows

end
end WeakUnits.Theta.Indexed
