module
public import Geometry.SourceCompositions

@[expose] public section

/-! # Composition in the mapping space descriptions of Theorem 1.2 and Proposition 15.1 -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open Cells Cells.Native
open Sites (Mapping component)
open Sites.Presented (topTheta)
open Multi.Global (completedInput truncatedGrid)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Global
open SSet (π₀ mapπ₀)
open Large (raiseComponents)

theorem strict_products : (topTheta 4).ComputesProducts (Sites.realize 4) :=
  Sites.Presented.Computes.products _ strict_mapping

theorem intrinsic_products : (topTheta 4).ComputesProducts Sites.intrinsic :=
  Sites.Presented.Computes.products _ intrinsic_mapping

theorem folded_products : (truncatedGrid 4).ComputesProducts (Sites.folded 4) :=
  Sites.Presented.Computes.products _ folded_mapping

theorem theta_grid_products (n : ℕ) : (truncatedGrid n).ComputesProducts (Sites.fold n) :=
  Sites.Presented.Computes.products _ (theta_grid_mapping n)

theorem tamsamani_products (n : ℕ) : (truncatedGrid n).ComputesProducts (completedInput n) :=
  Sites.Presented.Computes.products _ (tamsamani_mapping n)

theorem grid_products (n : ℕ) : (truncatedGrid n).ComputesProducts (Multi.toSites n) :=
  Sites.Presented.Computes.products _ (grids_mapping n)

end
end WeakUnits.Geometry.Localization
