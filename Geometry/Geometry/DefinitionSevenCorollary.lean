module
public import Geometry.DefinitionSevenSimultaneous

@[expose] public section

/-! # Corollary 15.2 for the recursive source and the iterated category of sets -/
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
open scoped WeakUnits.Geometry.Multi WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Multi.Iteration.Iterated (Level stages)
open Wreath.Tuples (Results results)
open Cells.DefinitionSeven (laws ids diagrams)
open Multi.Global (gridInclusion allComplete)
open Wreath.Successive (onTheta onGrid)
theorem grid_full : FullPresentation grid (gridCondition 4) :=
  (((grid_test 4).precompose (F := Multi.fromTheta 4)
    (Multi.theta_comparison 4).categorical.1).precompose (F := send)
      concrete.categorical.1).presentation

/-- The two comparison functors use the same realization as Theorem 1.1.
The inverse completes diagrams of sets before taking strict representatives. -/
theorem corollary_15_2 :
    let L := stages 4
    let F := toSets L
    let G := ofSets L
    LocalizedComparison F G ∧ Categories.Pair F G ∧ Independent F G ∧
    F = (send.follow (Multi.fromTheta 4)).follow L.components ∧
    Zigzag G (L.realize.follow ((Multi.toTheta 4).follow back)) ∧
    Zigzag ambient (F.follow (onTheta L)) ∧
    Zigzag (onTheta L) (G.follow ambient) ∧
    ∀ {I : Relative.{0,0}} (A B : RelFun I source),
      Ordinary.DiagramSpan A B ↔ Zigzag (A.follow F) (B.follow F) := by
  intro L F G
  have e := tuple_pair L
  exact ⟨e.localized,e.ordinary,e.any,components L,completion L,
    (Wreath.Successive.across_theta L Wreath.standard Wreath.standard).pre toCellular,
    Wreath.Successive.back_theta L Wreath.standard,
    fun _ _ => Cells.DefinitionSeven.refinement.through e.diagrams⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource
