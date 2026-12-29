module
public import Geometry.PrescribedSection
public import Geometry.CylinderCellModel

@[expose] public section

/-! # The section for the cylinder realization on the recursive cell model -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open HomotopicalAlgebra
noncomputable section
open Theta Theta.Site Theta.Positive
namespace PrescribedFillers.Tower
open Rewriting.Construction
open Rewriting.Construction.Tower (Choices)
open Rewriting.Construction.Tower.Replacement (Index local_test choices)
open Presented (completeTheta topTheta)
variable {A B : Full (theta 4)}
open Ordinary (RelFun Leg)
open Rewriting.Construction.Tower.Replacement (Q)
open Rewriting.Construction.Tower.Replacement
open Cells.Native
variable {D E : Target ⥤ Ambient} {x y : Target}

open MarkedCompletion.GlobularCylinder (forward toPrescribed)

abbrev overCells := WeakUnits.Geometry.Localization.ByCylinders.choose.follow
  (WeakUnits.Geometry.Localization.ByCylinders.realize 4)

abbrev overTowers := Sites.choose.follow (MarkedCompletion.GlobularCylinder.forward 4)

theorem insert_equivalence {U V Z : Ordinary.Relative.{1,0}} (a : RelFun U V)
    (b : RelFun V Z) (c : RelFun Z V) (d : RelFun V U) (h : b.follow c = .identity V) :
    (a.follow b).follow (c.follow d) = a.follow d :=
  congrArg (fun f => (a.follow f).follow d) h

theorem same_realization : overCells = overTowers :=
  insert_equivalence Sites.choose CellModel.ofGlobular CellModel.toGlobular
    (MarkedCompletion.GlobularCylinder.forward 4) CellModel.of_to

def link : concrete overTowers ⟶ realised where
  app X := ((toPrescribed 4).val (Sites.choose.obj X)).hom
  naturality _ _ f := congrArg (fun a => a.hom)
    ((toPrescribed 4).natural (Sites.choose.map f))

def fromCylinder : concrete overCells ⟶ realised :=
  along same_realization link

theorem link_iso (X : Target) : IsIso (link.app X) := by
  let i := MarkedCompletion.iso (MarkedCompletion.GlobularCylinder.weakUnits (Sites.choose.obj X))
  exact i.isIso_hom

theorem link_weak (X : Target) : pointwise _ (link.app X) :=
  (toPrescribed 4).weak (Sites.choose.obj X)

theorem cylinder_weak (X : Target) : pointwise _ (fromCylinder.app X) :=
  along_weak same_realization link X (link_weak X)

end PrescribedFillers.Tower
end
end WeakUnits.Geometry.Sites
