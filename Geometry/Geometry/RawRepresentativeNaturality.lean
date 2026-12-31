module
public import Geometry.RawStrictRepresentatives
public import Geometry.SolutionFamily

@[expose] public section

/-! # One family of representative arrows on all inputs and comparison paths for every map -/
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
open Sites.MarkedCompletion.Families (pointwise_comp)
abbrev Shape := Sites.Full (theta 4)

abbrev value (X : Shape) : Shape := object X

abbrev action {X Y : Shape} (f : X ⟶ Y) :
    value X ⟶ value Y := realize.map (representative.map f)

theorem universal_family :
    ∃ u : ∀ X : Shape, X ⟶ value X,
      (∀ X, (topTheta 4).tested (u X)) ∧
      (∀ X, Eligible X ↔ pointwise _ (u X)) ∧
      ∀ {X Y : Shape} (f : X ⟶ Y), SinglePath (f ≫ u Y) (u X ≫ action f) := by
  obtain ⟨p,q,h,k⟩ := natural_models
  let P := topTheta 4
  let T := P.localize
  have := Sites.Recognition.three P
  refine ⟨fun X => P.unit.app X ≫ q (T.obj X),
    fun X => P.tested.comp_mem _ _ (P.unit_tested X) (P.inverts_pointwise _ (h (T.obj X)).2.1),
    fun X =>
    ⟨fun g => pointwise_comp ((unit_iff X).mpr g) (h _).2.1,realizes X (U := representative.obj X) _⟩,?_⟩
  intro X Y f
  change SinglePath (f ≫ P.unit.app Y ≫ q (T.obj Y))
    ((P.unit.app X ≫ q (T.obj X)) ≫ action f)
  erw [← Category.assoc,P.unit.naturality f,Category.assoc,Category.assoc]
  apply Sites.SinglePath.of_component (send.obj (representative.obj Y)).property.1.1
  exact congrArg (SSet.mapπ₀ (Sites.pre (P.unit.app X) (value Y))) (k (T.map f)).2.same_component

theorem natural :
    ∃ u : ∀ X : Shape, X ⟶ value X,
      (∀ X, Eligible X ↔ pointwise _ (u X)) ∧
      ∀ {X Y : Shape} (f : X ⟶ Y), SinglePath (f ≫ u Y) (u X ≫ action f) := by
  obtain ⟨u,_,h,k⟩ := universal_family
  exact ⟨u,h,k⟩

theorem complete_image :
    FullPresentation realize (fun X => Represents X.val) := by
  have e : (fun X : Base (Raw 4) => Represents X.val) = property 3 :=
    funext fun X => propext (theorem_1_1 X.val)
  rw [e]
  exact theorem_1_2

end
end WeakUnits.Geometry.Localization.RecursiveSource.Unrestricted
