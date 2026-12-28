module
public import Geometry.EnrichedSkeletonKan

@[expose] public section

/-! # Functoriality of the enriched right extension and its unit -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}

variable {A : Full C} (c : res i ⋙ G ⟶ T)

theorem post_comp (F : Full C) {B : Full C} (f : G ⟶ A) (g : A ⟶ B) :
    post F f ≫ post F g = post F (f ≫ g) := rfl

theorem post_unit (F G : Full C) : post F (𝟙 G) = 𝟙 _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _t => Transform.ext fun _ _ _ => rfl

theorem restrict_pre (f : A ⟶ F) :
    pre f G ≫ restrictMap A c =
      restrictMap F c ≫ pre ((res i).whiskerLeft f) T := rfl

theorem restrict_post (e : res i ⋙ A ⟶ U) (f : G ⟶ A) (v : T ⟶ U)
    (h : (res i).whiskerLeft f ≫ e = c ≫ v) :
    post F f ≫ restrictMap F e = restrictMap F c ≫ post _ v := by
  refine Eq.trans ?_ ((congrArg (fun z => cut i F G ≫ post _ z) h).trans ?_)
  · rfl
  rfl

theorem restrict_ran (i : Theta.Fun D C) (F : Full C) (f : T ⟶ U) :
    post F ((ran i).map f) ≫ restrictMap F (counit i U) =
      restrictMap F (counit i T) ≫ post _ f :=
  restrict_post _ _ _ _ (ran_natural i f)

theorem restrict_unit (i : Theta.Fun D C) (F G : Full C) :
    post F (unit i G) ≫ restrictMap F (counit i (res i ⋙ G)) = cut i F G := by
  have h : (res i).whiskerLeft (unit i G) ≫ counit i (res i ⋙ G) = 𝟙 (res i ⋙ G) :=
    Functor.ranCounit_app_whiskerLeft_ranAdjunction_unit_app _ _
  refine Eq.trans ?_ (congrArg (fun r => cut i F G ≫ post _ r) h |>.trans ?_)
  · rfl
  rw [post_unit,Category.comp_id]

end
end WeakUnits.Geometry.Sites.Skeleton
