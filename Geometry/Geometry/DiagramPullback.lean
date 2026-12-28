module
public import Geometry.SkeletonRightKan

@[expose] public section

/-! # Pullbacks of small simplicial presheaves satisfy the Mathlib universal property -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

variable {Z : Pre C} {G : Full C}

theorem from_post (u : G ⟶ simplicial X) (f : Transform X Y) :
    (fromDiagram G Y).symm (u ≫ transform f) =
      ((fromDiagram G X).symm u).thenMap f :=
  Transform.ext fun _ _ _ => rfl

theorem post_from (u : Transform (read G) X) (f : Transform X Y) :
    fromDiagram G X u ≫ transform f = fromDiagram G Y (u.thenMap f) :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem compose (u : Transform X Y) (f : Transform Y Z) :
    transform u ≫ transform f = transform (u.thenMap f) :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

theorem diagram_pullback (a : Transform X Z) (b : Transform Y Z) :
    IsPullback (transform (Theta.pullback.fst a b)) (transform (Theta.pullback.snd a b))
      (transform a) (transform b) := by
  apply IsPullback.mk'
  · rw [compose,compose,Theta.pullback.square]
  · intro G u v p q
    apply (fromDiagram _ _).symm.injective
    apply Theta.pullback.joint a b
    · rw [← from_post,p,from_post]
    rw [← from_post,q,from_post]
  intro G u v p
  have e := congrArg (fromDiagram G Z).symm p
  rw [from_post,from_post] at e
  obtain ⟨w,l,r,_⟩ := Theta.pullback.universal a b _ _ e
  exact ⟨fromDiagram G _ w,by rw [post_from,l,Equiv.apply_symm_apply],
    by rw [post_from,r,Equiv.apply_symm_apply]⟩

theorem fixed_square (d : Height S) (a : Transform Y X) :
    IsPullback (transform (d.forget a)) (transform (d.skeleton a))
      (transform (d.unit X)) (transform (d.map a)) :=
  diagram_pullback _ _

end
end WeakUnits.Geometry.Sites.Skeleton
