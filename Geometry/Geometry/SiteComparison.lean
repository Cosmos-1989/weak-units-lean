module
public import Geometry.DirectUnit

@[expose] public section

/-! # Restriction agrees with the original row construction on complete presheaves -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
open WeakUnits.Geometry.Multi (Diagrams diagrams)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid indexed indexedMap)
open WeakUnits.Geometry.Multi.Global.Models (structureOn)
open Presented (completeTheta topTheta)
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented

abbrev topSource (n : ℕ) := (topTheta n).ambient
abbrev topTarget (n : ℕ) := (truncatedGrid n).ambient

def raw (n : ℕ) : RelFun (topSource n) (topTarget n) where
  obj := (pull (rho n).toFun).obj
  map := (pull (rho n).toFun).map
  one := (pull (rho n).toFun).map_id
  mul := (pull (rho n).toFun).map_comp
  weak f w := by
    let := Recognition.model (topTheta n)
    let := Recognition.model (truncatedGrid n)
    exact (Recognition.equivalences _ _).mp
      (((AtSites.standard (top n)).weak f).mp ((Recognition.equivalences _ f).mpr w))

def compareRows (n : ℕ) :
    Change ((topTheta n).forget.follow (raw n))
      ((Sites.fold n).follow (truncatedGrid n).forget) where
  val X := maps _ _ (Row.replace (Theta.Positive.Rect.multi (read X.obj)))
  weak X := by
    apply (truncatedGrid n).inverts_pointwise
    exact (pointwise_iff _).mpr fun t =>
      (Pasting.weakMap_iff _).mpr (Pasting.KanTest.of_equiv (Row.replace_equiv _ t))
  natural f := Sites.read_injective
    (Row.replace_natural ((readMap f.hom).pull (rho n).toFun)).symm

theorem replace_then_fold (n : ℕ) :
    Zigzag (raw n)
      (((topTheta n).toModels.follow (Sites.fold n)).follow (truncatedGrid n).forget) :=
  .join ((Zigzag.step (topTheta n).enlarge).post (raw n))
    ((Zigzag.step (compareRows n)).pre (topTheta n).toModels)

end
end WeakUnits.Geometry.Sites.Rectangular
