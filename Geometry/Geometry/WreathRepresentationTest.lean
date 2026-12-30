module
public import Geometry.WreathRepresentations
public import Geometry.UnitPresentation
public import Geometry.WreathMarkedChoice

@[expose] public section

/-! # Detecting the image of the labelled realization by fixed boundary fibres -/
namespace WeakUnits.Geometry.Localization.Wreath
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Theta.Direct (spaces space_laws space_ids backward)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels theta_description intrinsic chooseIntrinsic)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells

open Sites (pointwise SinglePath)
open Cells.Native.FourNerve (Recursive)
variable (R : Theta.Direct.UniversalRealization)

def Represented (X : Sites.Full (Theta.theta 4)) : Prop :=
  ∃ U : Algebraic.source.Obj, Recursive U.val ∧
    ∃ (p : ((ambientOf R.functor).obj U).obj ⟶ X) (q : X ⟶ ((ambientOf R.functor).obj U).obj),
      SinglePath (p ≫ q) (𝟙 _) ∧ SinglePath (q ≫ p) (𝟙 _)

theorem theorem_1_1 (X : Sites.Full (Theta.theta 4)) (c : Sites.Complete X)
    (t : Sites.Truncated X) : Represented R X := by
  let F : (thetaModels 4).Obj := ⟨X,c,t⟩
  obtain ⟨p,q,h,_⟩ := natural_representatives _ R.compared
  exact ⟨model F,(h F).1,p F,q F,(h F).2.2.2⟩

/-- No weak-equivalence hypothesis is needed on the two maps. -/
theorem represented_iff {X : Sites.Full (Theta.theta 4)} (c : Sites.Complete X) :
    Represented R X ↔ Sites.Truncated X := by
  refine ⟨?_,theorem_1_1 R X c⟩
  rintro ⟨U,_,p,q,h,k⟩
  have w : pointwise _ q := Sites.Inverse.pointwise
    ⟨k.same_component,h.same_component⟩
  let Y := (present 4).obj (R.functor.obj U)
  exact (Sites.truncated_iff X).mpr
    (Theta.Positive.Rect.Multi.Top.reflect ((Sites.complete_iff X).mp c)
      ((Sites.complete_iff Y.obj).mp Y.property.1) (Sites.readMap q)
      ((Sites.pointwise_fibrant q c.1 Y.property.1.1).mp w)
      ((Sites.truncated_iff Y.obj).mp Y.property.2))

theorem image_iff_represented (X : Base (allTheta 4)) :
    Range (inducedQuasi (ambientOf R.functor))
      ((quasiUnit (allTheta 4)).app _ (CategoryTheory.nerveEquiv.symm X)) ↔
    Represented R X.val.obj :=
  ((marked_image R).membership X).trans (represented_iff R X.val.property).symm

theorem globe_criterion {X : Sites.Full (Theta.theta 4)} (c : Sites.Complete X) :
    Represented R X ↔ ∀ v, Small.ZeroType
      (Sites.Skeleton.AtShape.stratum (Theta.Collapse.topGlobe 4).obj X v : SSet) :=
  (represented_iff R c).trans (Sites.Skeleton.GlobeBoundary.detection X)

end
end WeakUnits.Geometry.Localization.Wreath
