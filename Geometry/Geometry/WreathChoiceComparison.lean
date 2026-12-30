module
public import Geometry.ArbitraryChanges
public import Geometry.WreathRepresentationTest

@[expose] public section

/-! # Independence inside the full subcategory for arbitrary localizations -/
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
open Theta.Direct (UniversalRealization)
open Cells.Native
open Joyal.Marked (IsLocalization)
open Ordinary.Relative (Saturated)
variable (R : UniversalRealization)

open SimplicialHo (Categorical)
variable (S : UniversalRealization)
variable {X Y : SSet.{1}} {i : original Algebraic.source ⟶ X}
    {j : original (allTheta 4) ⟶ Y}

theorem changes :
    Ordinary.Zigzag (ambientOf R.functor) (ambientOf S.functor) :=
  (((R.zigzag.rev.join S.zigzag).post (present 4)).post (thetaInclusion 4))

/-- The factor in the *full* target is determined up to an invertible
transformation, even with different choices on the two sides. -/
theorem independent_factors (a : IsLocalization (marked Algebraic.source) i)
    (b : IsLocalization (marked (allTheta 4)) j)
    {p q : X ⟶ targetOf j (thetaCondition 4)}
    (u : OverFunctor (ambientOf R.functor) i j (p ≫ forgetProperty j (thetaCondition 4)))
    (v : OverFunctor (ambientOf S.functor) i j (q ≫ forgetProperty j (thetaCondition 4))) :
    Related p q :=
  Joyal.Image.full_related (Changes.over (changes R S) a b u v)

theorem factors (a : IsLocalization (marked Algebraic.source) i)
    (b : IsLocalization (marked (allTheta 4)) j) :
    ∃ p : X ⟶ targetOf j (thetaCondition 4),
      Categorical p ∧
      OverFunctor (ambientOf R.functor) i j (p ≫ forgetProperty j (thetaCondition 4)) ∧
      ∀ (T : UniversalRealization) (q : X ⟶ targetOf j (thetaCondition 4)),
        OverFunctor (ambientOf T.functor) i j (q ≫ forgetProperty j (thetaCondition 4)) →
          Related p q := by
  obtain ⟨f,u⟩ := over_exists (ambientOf R.functor) a b
  obtain ⟨p,⟨k,e⟩,_⟩ := (marked_image R).factor a b u
  subst f
  exact ⟨p,k,u,fun T _ v => independent_factors R T a b u v⟩

theorem agreement :
    Pair (inclusionOf R.functor) outOfTheta ∧
    Pair (inclusionOf S.functor) outOfTheta ∧
    Related (inclusionOf R.functor) (inclusionOf S.functor) :=
  ⟨pair_of _ (Cylinders.theorem_1_2 R),pair_of _ (Cylinders.theorem_1_2 S),
    Joyal.related_post (Joyal.related_post (Changes.related (R.zigzag.rev.join S.zigzag))
      (inducedQuasi (present 4))) _⟩

end
end WeakUnits.Geometry.Localization.Wreath
