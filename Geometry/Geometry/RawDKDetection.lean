module
public import Geometry.RawRepresentativeNaturality

@[expose] public section

/-! # Detection on arbitrary presheaves by a single strict functor -/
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
abbrev P := topTheta 4
variable {X Y : Shape}

theorem detects_extract (n : ℕ) : Tamsamani.DetectsWeak (Wreath.extract n) := by
  intro A B f
  refine ⟨fun h => ?_,(Wreath.extract n).weak f⟩
  have e : (thetaModels n).weak (((Wreath.extract n).follow (Wreath.present n)).map f) :=
    (Wreath.present n).weak ((Wreath.extract n).map f) h
  rw [(Wreath.strict_present n).2] at e
  exact e

theorem detects_back : Tamsamani.DetectsWeak back := by
  intro A B f
  exact (Cells.DefinitionSeven.detects.2 ((Wreath.extract 4).map f)).trans (detects_extract 4 f)

/-- The strict functor between the chosen representatives detects exactly
the equivalences tested by all complete top-truncated models. -/
theorem tested_dk (f : X ⟶ Y) :
    P.tested f ↔ (representative.map f).property.DwyerKan :=
  (P.detect f).trans (detects_back (P.localize.map f)).symm

theorem mapping_dk (f : X ⟶ Y) :
    (representative.map f).property.DwyerKan ↔
      ∀ T, Sites.RezkTests.Model T ∧ Sites.Skeleton.freeTest T →
        Large.IsHomotopyEquivalence (Sites.pre f T) := by
  rw [← tested_dk,P.tested_iff]
  exact forall_congr' fun T => imp_congr (criterion T).symm Iff.rfl

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
