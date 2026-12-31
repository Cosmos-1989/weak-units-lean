module
public import Geometry.DiagramRepresentativeTest

@[expose] public section

/-! # Detecting DK for any simultaneous strict representative -/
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
open Sites.Presented (Projects)
open Wreath.Resolution (Lifts theta_families family_iff)
open Ordinary (Change)
universe i j
variable {J : Type i} [Category.{j} J]
theorem across_change {A D : J ⥤ Shape} (l : D ⟶ A)
    (h : ∀ j, pointwise _ (l.app j)) {x y : J} (f : x ⟶ y) :
    pointwise _ (D.map f) ↔ pointwise _ (A.map f) := by
  let Q := fibrantDiagrams (theta 4)
  have := Sites.Recognition.three Q
  have b := (basic_iff _).mpr (h x)
  have c := (basic_iff _).mpr (h y)
  rw [← basic_iff,← basic_iff (A.map f)]
  constructor
  · intro p
    apply Q.tested.of_precomp (l.app x) _ b
    rw [← l.naturality f]
    exact Q.tested.comp_mem _ _ p c
  intro p
  apply Q.tested.of_postcomp _ (l.app y) c
  rw [l.naturality f]
  exact Q.tested.comp_mem _ _ b p

/-- Every comparison span reflects DK, without a choice of functorial
representatives and without specifying the weak arrows in the index. -/
theorem Span.detects {A : J ⥤ Shape} {B : J ⥤ Base source} (s : Span A B)
    {x y : J} (f : x ⟶ y) :
    weak source (B.map f) ↔ pointwise _ (A.map f) := by
  obtain ⟨D,l,r,h,w⟩ := s
  exact (detects_realization (U := (B.obj x).val) (V := (B.obj y).val) (B.map f)).symm.trans
    ((across_change r w f).symm.trans (across_change l h.weak f))

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
