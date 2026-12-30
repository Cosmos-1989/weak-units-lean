module
public import Geometry.IteratedGridInclusion

@[expose] public section

/-! # Completion on recursively defined objects and the map to the full image -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open Tamsamani (DetectsWeak)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
namespace Level
variable (L : Level n)
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent
  quasi inducedQuasi)
scoped instance multiplicative (L : Level n) : (Categories.weak L.relative).IsMultiplicative :=
  Strings.multiplicative L.laws L.identities

theorem detects_completion : DetectsWeak L.realize :=
  comp_detects L.detects_grid (Global.detects n)

theorem detects_components : DetectsWeak L.components :=
  comp_detects (D_detects n) L.detects_read

theorem inverses : DiagramInverses L.realize L.components :=
  L.grid_inverse.comp (Global.inverse n)

theorem comparison : Comparison L.realize L.components :=
  compared (Strings.both (L.inverses.localize_both L.laws (complete_laws n)
    L.identities (complete_ids n)))

open Joyal.Image (into incl Range)
open Global (gridInclusion truncateGrid weakGrid allComplete)

def intoGrid : quasi L.relative ⟶ weakGrid n :=
  inducedQuasi L.realize ≫ into (inducedQuasi (gridInclusion n))

def outOfGrid : weakGrid n ⟶ quasi L.relative :=
  incl (inducedQuasi (gridInclusion n)) ≫ inducedQuasi (truncateGrid n) ≫
    inducedQuasi L.components

theorem commutes :
    L.intoGrid ≫ incl (inducedQuasi (gridInclusion n)) =
      inducedQuasi L.realize ≫ inducedQuasi (gridInclusion n) := by
  rw [intoGrid,Category.assoc,Joyal.Image.into_incl]

theorem equivalence_on_image : SimplicialHo.Pair L.intoGrid L.outOfGrid :=
  (Global.gridImage n).compose L.comparison.localizedComparison.equivalence

end Level
end
end WeakUnits.Geometry.Multi.Iteration.Iterated
