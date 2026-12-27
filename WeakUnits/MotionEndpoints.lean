module
public import WeakUnits.ChangeLabels

@[expose] public section

/-! # The induced homotopy has the prescribed endpoints and fixes every lower simplex -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison


open Fold.Top
variable {X : Pre (theta 3)} {R : Pre (siteCat 3)} {q : Presents X R}
    {D : Fold.Top.Diagram q} {K : U.Ends → Type} {Q : Choices K}
    {b : Scene K (Lower.restrict R) 0}

namespace Labels
variable (F : Labels D Q b) (H : D.Deformation)

theorem start : atEnd (F.run H) 0 = Change.on (Change.sourceMap Q) b := by
  apply Site.Label.ext
  intro u s _
  exact ((H.hom u).natural (Pasting.Cylinder.const 0 0)
    ((D.space.obj u).constant (F.lab.app s) 1) (Pasting.Arrow.ident 1)).symm.trans
    (((H.hom u).start _).trans ((congrArg (D.start.val u).app
      (Pasting.Arc.constant (F.lab.app s) 0)).trans (F.left s)))

theorem finish : atEnd (F.run H) 1 = Change.on (Change.targetMap Q) b := by
  apply Site.Label.ext
  intro u s _
  exact ((H.hom u).natural (Pasting.Cylinder.const 1 0)
    ((D.space.obj u).constant (F.lab.app s) 1) (Pasting.Arrow.ident 1)).symm.trans
    (((H.hom u).finish _).trans ((congrArg (D.finish.val u).app
      (Pasting.Arc.constant (F.lab.app s) 1)).trans (F.right s)))

theorem still {u} (s : (pureNerve (two (Change Q))).obj u) (h : (Base (Change Q)).has s) :
    (F.run H).val s trivial =
      ((Lower.restrict R).obj u).constant ((atEnd (F.run H) 0).val s trivial) 1 := by
  rw [F.start]
  exact (H.fixed ((on_skeleton _).mp h) _ _).trans
    (((D.start.val u).natural _ _).trans
      (congrArg (fun x => ((Lower.restrict R).obj u).constant x 1) (F.left s)))

end Labels

end Comparison

end
end WeakUnits.Cells.Plane
