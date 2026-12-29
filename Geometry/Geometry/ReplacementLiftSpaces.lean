module
public import Geometry.RecursiveCylinder
public import Geometry.KanQuillenLifts

@[expose] public section

/-! # Continuous families of lifts of strict maps and of maps out of the chosen labels -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells.Native
variable {n : ℕ} {A B D : Globular.Model n}
namespace Recursive
variable (P : Globular.Display A) (Q : Globular.Display B) (R : Globular.Display D)

universe v

open Globular (Replacement)

theorem lift_arrows (X : Replacement A) (Y : Replacement B) :
    KanQuillen.LiftTest.{v} (Geometry.arrow (X.forget Y)) :=
  KanQuillen.lift_test _ ((Small.trivial_iff _).mpr (X.trivial Y))

theorem lift_labels (X : Replacement A) {T : Pre (theta n)} (h : Outer.CompleteSegal T) :
    KanQuillen.LiftTest.{v}
      (Geometry.arrow (Realization.test (weakUnits A) X.label X.valid T)) :=
  KanQuillen.lift_test _ ((Small.trivial_iff _).mpr (X.restricts h))

theorem contractible (f : Globular.Arrow A B) :
    ContractibleSpace (space (P.lifts Q f)) :=
  acyclic_space (P.contractible Q f)

theorem independence (f : Globular.Arrow A B) (u : (P.lifts Q f).obj 0) :
    component (transform (P.evaluate Q (f := f) u)) = component (act P Q f) :=
  same.mpr (P.unique Q (P.represents Q (f := f) u) (P.action_represents Q f))

theorem prescribed (f : Globular.Arrow A B) (u : obj P ⟶ obj Q) :
    component u = component (act P Q f) ↔
    (Globular.Display.labels A Q).cls (P.selected Q (readMap u)) =
      (Globular.Display.labels A Q).cls (Q.specified f) :=
  same.trans (Globular.characterized P Q f (readMap u))

end Recursive
end
end WeakUnits.Geometry.Sites.MarkedCompletion.GlobularCylinder
