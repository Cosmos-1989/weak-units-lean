module
public import Geometry.DirectGridCorollary
public import Geometry.CellBoundaryTest

@[expose] public section

/-! # Testing arbitrary theta maps and strict arrows by iterated homs on the diagonal -/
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

open Cells.Native
open WeakUnits.Geometry.Localization
open Ordinary.Relative (Saturated)
open InnerTuples.Detection (Method Recursive)
open ByCylinders.Model (imageMap)

theorem theta_test {X Y : Full (theta n)} (f : X ⟶ Y) (b : Method) :
    (topTheta n).tested f ↔ Recursive b n
      (indexedMap ((reflect (truncatedGrid n)).map ((restrictGrid n).map f))) :=
  (restrict_iff (top n) f).trans (Models.all_dimensions _ b)

theorem strict_test {U V : CellModel.Model 4} (p : CellModel.Arrow U V) (b : Method) :
    p.read.cellDK ↔ Recursive b 4
      (indexedMap ((reflect (truncatedGrid 4)).map ((restrictGrid 4).map (imageMap p)))) :=
  (ByCylinders.Model.detection p).symm.trans
    ((Recognition.equivalences _ _).trans (theta_test (imageMap p) b))

theorem detects_sets : Tamsamani.DetectsWeak toSets :=
  Categories.reflects _ (Saturated.of_detects (saturated_theta 4) _ (ByCylinders.detect 4))
    cell_diagrams.adjoint.some.equivalence

theorem detects_cells : Tamsamani.DetectsWeak toCells :=
  Categories.reflects _ (saturated_tamsamani 4) cell_diagrams.adjoint.some.swap.equivalence

theorem transported_test {U V : CellModel.Model 4} (p : CellModel.Arrow U V) (b : Method) :
    p.read.cellDK ↔ Recursive b 4
      (indexedMap ((Multi.completion 4).map ((Multi.j 4).map (toSets.map p).hom))) :=
  (detects_sets p).symm.trans (Models.completion_test (toSets.map p) b)

theorem discrete_test {S T : (Multi.tamsamani 4).Obj}
    (q : (Multi.tamsamani 4).Hom S T) (b : Method) :
    (toCells.map q).read.cellDK ↔
      Recursive b 4 (indexedMap ((Multi.completion 4).map ((Multi.j 4).map q.hom))) :=
  (detects_cells q).trans (Models.completion_test q b)

end
end WeakUnits.Geometry.Sites.Rectangular
