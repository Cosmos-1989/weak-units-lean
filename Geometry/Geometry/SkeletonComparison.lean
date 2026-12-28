module
public import Geometry.SkeletonRightKan

@[expose] public section

/-! # The coskeleton unit and its change of labels under the chosen Kan isomorphism -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

abbrev ran (i : Theta.Fun D C) : Full D ⥤ Full C :=
  Functor.ran (H := SSet.{0}) (res i)

abbrev counit (i : Theta.Fun D C) (F : Full D) : res i ⋙ (ran i).obj F ⟶ F :=
  ((res i).ranCounit (H := SSet.{0})).app F

abbrev unit (i : Theta.Fun D C) (G : Full C) : G ⟶ (ran i).obj (res i ⋙ G) :=
  ((res i).ranAdjunction SSet.{0}).unit.app G

theorem ran_natural (i : Theta.Fun D C) {F G : Full D} (f : F ⟶ G) :
    (res i).whiskerLeft ((ran i).map f) ≫ counit i G = counit i F ≫ f :=
  ((res i).ranCounit (H := SSet.{0})).naturality f

variable (b : Basis d H)

def comparison (b : Basis d H) (X : Pre C) :
    simplicial (d.right X) ≅ (ran H.i).obj (simplicial (X.pull H.i)) :=
  letI := isRightKanExtension b X
  Functor.rightKanExtensionUnique _ (evaluation b X) _ (counit H.i _)

theorem comparison_fac (X : Pre C) :
    (res H.i).whiskerLeft (comparison b X).hom ≫ counit H.i _ = evaluation b X := by
  have := isRightKanExtension b X
  unfold comparison
  rw [Functor.rightKanExtensionUnique_hom,Functor.liftOfIsRightKanExtension_fac]

theorem evaluate_unit (X : Pre C) :
    (res H.i).whiskerLeft (transform (d.unit X)) ≫ evaluation b X = 𝟙 _ :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun t => X.ident t)

theorem evaluate_map (f : Transform X Y) :
    (res H.i).whiskerLeft (transform (d.map f)) ≫ evaluation b Y =
      evaluation b X ≫ transform (f.pull H.i) :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem unit_comparison (X : Pre C) :
    transform (d.unit X) ≫ (comparison b X).hom = unit H.i (simplicial X) := by
  apply Functor.hom_ext_of_isRightKanExtension _ (counit H.i (simplicial (X.pull H.i)))
  erw [Functor.whiskerLeft_comp,Category.assoc,comparison_fac,evaluate_unit]
  exact (Functor.ranCounit_app_whiskerLeft_ranAdjunction_unit_app (res H.i) (simplicial X)).symm

theorem comparison_natural (f : Transform X Y) :
    transform (d.map f) ≫ (comparison b Y).hom =
      (comparison b X).hom ≫ (ran H.i).map (transform (f.pull H.i)) := by
  apply Functor.hom_ext_of_isRightKanExtension _ (counit H.i (simplicial (Y.pull H.i)))
  rw [Functor.whiskerLeft_comp,Category.assoc,comparison_fac,evaluate_map,
    Functor.whiskerLeft_comp,Category.assoc,ran_natural H.i (transform (f.pull H.i)),
    ← Category.assoc,comparison_fac]

end
end WeakUnits.Geometry.Sites.Skeleton
