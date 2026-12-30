module
public import Geometry.DefinitionSevenFullImage

@[expose] public section

/-! # One functor gives the prescribed strict representatives and detects the entire image -/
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
def Represents (X : Sites.Full (Theta.theta 4)) : Prop :=
  ∃ A : source.Obj,
    ∃ (p : (ambient.obj A).obj ⟶ X) (q : X ⟶ (ambient.obj A).obj),
      SinglePath (p ≫ q) (𝟙 _) ∧ SinglePath (q ≫ p) (𝟙 _)

theorem represented (X : Sites.Full (Theta.theta 4)) :
    Represents X ↔ Wreath.Represented Wreath.standard X := by
  constructor
  · rintro ⟨A,p,q,h,k⟩
    exact ⟨toCellular.obj A,A.property,p,q,h,k⟩
  · rintro ⟨A,r,p,q,h,k⟩
    exact ⟨⟨A.val,r⟩,p,q,h,k⟩

theorem theorem_1_1 (X : Sites.Full (Theta.theta 4)) (c : Sites.Complete X)
    (t : Sites.Truncated X) : Represents X :=
  (represented X).mpr (Wreath.theorem_1_1 Wreath.standard X c t)

theorem globe_criterion {X : Sites.Full (Theta.theta 4)} (c : Sites.Complete X) :
    Represents X ↔ ∀ v, Small.ZeroType
      (Sites.Skeleton.AtShape.stratum (Theta.Collapse.topGlobe 4).obj X v : SSet) :=
  (represented X).trans (Wreath.globe_criterion Wreath.standard c)

theorem image_iff (X : Base (allTheta 4)) :
    Range (inducedQuasi ambient)
      ((quasiUnit (allTheta 4)).app _ (CategoryTheory.nerveEquiv.symm X)) ↔
      Represents X.val.obj :=
  (image.membership X).trans ((represented X.val.obj).trans
    (Wreath.represented_iff Wreath.standard X.val.property)).symm

end
end WeakUnits.Geometry.Localization.RecursiveSource
