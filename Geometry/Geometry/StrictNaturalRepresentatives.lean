module
public import Geometry.SectionOnAllInputs
public import Geometry.RealizationEndpointTest

@[expose] public section

/-! # Strict naturality of comparison spans for every presheaf at once -/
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
open Sites.MarkedCompletion.Families (pointwise_comp)
variable {X Y : Shape}

theorem eligible_change (f : X ⟶ Y) (h : pointwise _ f) :
    Eligible X ↔ Eligible Y := by
  let Q := fibrantDiagrams (theta 4)
  have b := (basic_iff _).mp (Q.unit_tested Y)
  have a : Fibrant (Q.replacement.obj Y) := Q.replaced Y
  exact (eligible_iff (f ≫ Q.unit.app Y) (pointwise_comp h b) a).trans
    (eligible_iff (Q.unit.app Y) b a).symm

/-- A single strict common resolution over the category of all inputs.
The left leg lifts against every simplicial monomorphism at each shape.
On the right the unit is a local equivalence everywhere, and is an
objectwise weak equivalence precisely on the essential image. -/
theorem strict_natural :
    ∃ (D : Shape ⥤ Shape) (l : D ⟶ 𝟭 Shape) (r : D ⟶ strict), Projects l ∧
      ∀ X, P.tested (r.app X) ∧ (pointwise _ (r.app X) ↔ Eligible X) := by
  obtain ⟨_,p,q,h,k⟩ := resolved
  obtain ⟨D,l,r,b,e⟩ := Sites.Presented.lift_unit P.unit p q h k
  exact ⟨D,l,r,b,fun X => ⟨(e P X).mpr (P.unit_tested X),
    (basic_iff _).symm.trans ((e (fibrantDiagrams _) X).trans
      ((basic_iff _).trans (unit_iff X)))⟩⟩

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
