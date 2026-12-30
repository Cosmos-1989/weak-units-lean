module
public import Geometry.DefinitionSevenNerve

@[expose] public section

/-! # The presentation functor is naturally isomorphic to completion by double mapping cylinders -/
namespace WeakUnits.Geometry.Localization.RecursiveSource
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Wreath (present extract presentation)
open Joyal.Marked (IsLocalization)
namespace Positive
open Cells.Native.FourNerve
open Cells.DefinitionSeven.Decode (encode decode)
open Sites.MarkedCompletion (PositiveDiagram)
open Sites.MarkedCompletion.Bivariant (ExactSource)
open Sites.MarkedCompletion (realization prescribedFunctor comparison kan insert)
open Theta (theta)
abbrev cylinders : Base source ⥤ Sites.Full (theta 4) :=
  markedNerve ⋙ Sites.MarkedCompletion.realization 4

/-- Forget the completeness and truncation witnesses of the very same
functor used in the localization square. -/
def realizedNerve : Base source ⥤ Sites.Full (theta 4) where
  obj X := (ambient.obj X.val).obj
  map f := (ambient.map f).hom
  map_id X := congrArg (fun k => k.hom) (ambient.one X.val)
  map_comp f g := congrArg (fun k => k.hom) (ambient.mul f g)

theorem strict_agreement : markedNerve ⋙ prescribedFunctor 4 = realizedNerve := rfl

def cylinderIso : cylinders ≅ realizedNerve :=
  Functor.isoWhiskerLeft markedNerve (Sites.MarkedCompletion.comparison 4)

/-- The labeling includes the whole left Kan extension and is natural
in every strict arrow preserving weak units up to equivalence. -/
def unit : markedNerve ⋙ kan 4 ⟶ realizedNerve :=
  Functor.whiskerLeft markedNerve (insert 4) ≫ cylinderIso.hom

theorem mono (X : Base source) : CategoryTheory.Mono (unit.app X) := by
  let _ := Sites.MarkedCompletion.insert_mono 4
  change CategoryTheory.Mono ((insert 4).app (markedNerve.obj X) ≫ cylinderIso.hom.app X)
  infer_instance

end Positive
end
end WeakUnits.Geometry.Localization.RecursiveSource
