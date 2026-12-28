module
public import Geometry.CylinderTamsamani
public import Geometry.EndpointRestriction

@[expose] public section

/-! # The value of restriction on each strict arrow before passing to components -/

namespace WeakUnits.Geometry.Localization.ByCylinders
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan hiding pre post
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Sites.Presented (allTheta thetaInclusion)
open Multi.Global (allComplete gridInclusion)
open Sites.MarkedCompletion.GlobularCylinder
open Joyal.Marked (IsLocalization)
variable {n : ℕ} {Y : SSet.{1}}

open Sites.Presented (topTheta)
open SegalFibre (Detected liftSmall)
open Sites (Mapping)
open SSet (π₀ mapπ₀)
open Large (upSet raiseComponents)
open Sites.MarkedCompletion (completed label labelled project derived forget rectangular)
abbrev C := CellModel.source 4

abbrev marks (U : C.Obj) := weakUnits (CellModel.toModel U)
abbrev value (U : C.Obj) := completed (marks U)
abbrev ordinaryMap (U V : C.Obj) := Mapping (value U) (value V)

theorem computes : (topTheta 4).Computes (realize 4) :=
  (topTheta 4).computes theta_comparison.diagrams.localized.higher.infinity
    theta_comparison.diagrams.localized.higher.ordinary.1

def test (U V : C.Obj) := project (marks U) (value V)

def strictProjection (U V : C.Obj) :=
  (topTheta 4).toMapping (realize 4) U V ≫ liftSmall (test U V)

theorem projection_exact {U V : C.Obj} (f : C.Hom U V) :
    (strictProjection U V).app (op ⦋0⦌) (originalVertex (C := C) f) =
      ULift.up ((test U V).app (op ⦋0⦌) (Sites.vertices _ _ ((realize 4).map f).hom)) :=
  congrArg (fun x => (liftSmall (test U V)).app (op ⦋0⦌) x) (computes.generators f)

theorem projection_label {U V : C.Obj} (f : C.Hom U V) :
    ((strictProjection U V).app (op ⦋0⦌) (originalVertex (C := C) f)).down.val =
      (((CellModel.toArrow f).read.onNerve.mor .unit).seq (label (marks V))).plain := by
  rw [projection_exact]
  have e := Sites.MarkedCompletion.natural_label
    (Sites.MarkedCompletion.GlobularCylinder.marked (CellModel.toArrow f))
  exact congrArg (fun q => q.plain) e

theorem compare (U V : C.Obj) : Sites.MarkedCompletion.Compared (marks U) (value V) :=
  Sites.MarkedCompletion.compare _ ((realize 4).obj V).property.1

theorem projection_detected (U V : C.Obj) : Detected (strictProjection U V) :=
  (computes.equivalence U V).comp (SegalFibre.lift_detected (compare U V).project.simplicial)

end
end WeakUnits.Geometry.Localization.ByCylinders
