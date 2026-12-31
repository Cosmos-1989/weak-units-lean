module
public import Geometry.WalkingCompleteSpaces
public import Geometry.PresheafImage
public import Geometry.DefinitionSevenNaturalModels

@[expose] public section

/-! # Testing arbitrary presheaves by any objectwise equivalent fibrant diagram -/
namespace WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels pointwise SinglePath Fibrant)
open Sites.Presented (topTheta completeTheta presheaves basic_iff fibrantDiagrams)
open scoped WeakUnits.Geometry.Sites.Presented
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells.DefinitionSeven (source toCellular fromCellular choose)
open scoped WeakUnits.Geometry.Localization.Wreath
open Joyal.Marked (IsLocalization)
open Theta (theta)
variable {n : ℕ}
abbrev Raw (n : ℕ) := presheaves (theta n)

/-- Completeness by the usual core and walking-isomorphism tests, and
zero truncation on the fibres at all parallel pairs. -/
def Criterion (X : Sites.Full (theta (n+1))) :=
  Sites.RezkTests.Model X ∧ Sites.Skeleton.freeTest X

theorem criterion (X : Sites.Full (theta (n+1))) :
    Criterion X ↔ (topTheta (n+1)).models X :=
  and_congr (Sites.RezkTests.model_iff X) Sites.Skeleton.test_iff.symm

def Eligible (X : Sites.Full (theta (n+1))) : Prop :=
  ∃ (Y : Sites.Full (theta (n+1))) (f : X ⟶ Y), pointwise _ f ∧ Criterion Y

theorem unit_iff (X : Sites.Full (theta (n+1))) :
    pointwise _ ((topTheta (n+1)).unit.app X) ↔ Eligible X :=
  ((topTheta (n+1)).unit_exists X).trans
    (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => (criterion _).symm)

theorem eligible_iff {X Y : Sites.Full (theta (n+1))} (f : X ⟶ Y) (w : pointwise _ f)
    (k : Fibrant Y) : Eligible X ↔ Criterion Y :=
  (unit_iff X).symm.trans (((topTheta (n+1)).pointwise_unit w k).trans (criterion Y).symm)

theorem by_any (X : Sites.Full (theta (n+1))) :
    Eligible X ↔ ∀ (Y : Sites.Full (theta (n+1))) (f : X ⟶ Y),
      pointwise _ f → Fibrant Y → Criterion Y := by
  refine ⟨fun h _ f w k => (eligible_iff f w k).mp h,fun h => ?_⟩
  let P := fibrantDiagrams (theta (n+1))
  have w := (basic_iff _).mp (P.unit_tested X)
  exact ⟨_,_,w,h _ _ w (P.replaced X)⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
