module
public import Geometry.AllBoundaryReplacements
public import Geometry.SaturatedComparison
public import Geometry.GridModelCorollary

@[expose] public section

/-! # Corollary 15.2 detected by surjections and bijections on the completed iterated homs -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
open Sites.InnerTuples.Detection (Method Recursive)
open Sites.InnerTuples.Detection (dk Homs)
open Theta.Positive.Rect.Multi (Onto)
namespace Models
variable {n : ℕ} {F G : Diagrams n} (f : F ⟶ G)

open Cells.Native
open WeakUnits.Geometry.Localization
open Ordinary.Relative (Saturated)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented

theorem detects_sets : Tamsamani.DetectsWeak toSets :=
  Categories.reflects _ (Saturated.of_detects (saturated_theta 4) _ (ByCylinders.detect 4))
    cell_diagrams.adjoint.some.equivalence

theorem detects_cells : Tamsamani.DetectsWeak toCells :=
  Categories.reflects _ (saturated_tamsamani 4) cell_diagrams.adjoint.some.swap.equivalence

variable {U V : CellModel.Model 4} (p : CellModel.Arrow U V)

theorem cell_test (b : Method) :
    p.read.cellDK ↔ Recursive b 4
      (indexedMap ((completion 4).map ((j 4).map (toSets.map p).hom))) :=
  (detects_sets p).symm.trans (completion_test (toSets.map p) b)

theorem set_test {S T : (tamsamani 4).Obj} (q : (tamsamani 4).Hom S T) (b : Method) :
    (toCells.map q).read.cellDK ↔
      Recursive b 4 (indexedMap ((completion 4).map ((j 4).map q.hom))) :=
  (detects_cells q).trans (completion_test q b)

end Models
end
end WeakUnits.Geometry.Multi.Global
