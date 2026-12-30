module
public import Geometry.BoundaryTestMaps
public import Geometry.HomotopyCartesianness
public import WeakUnits.ReflectedMappingTests

@[expose] public section

/-! # Naturality of the enriched fixed-boundary square in all variables -/
namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
open HomotopicalAlgebra SSet.modelCategoryQuillen
noncomputable section
variable {C D : Theta.Cat} {A B X Y : Full C} {K L : SSet.{0}}
    {i : Theta.Fun D C} (F : Full C)

variable {S : Support C} {d : Height S} {H : Reduction C D} (b : Basis d H)

theorem post_equiv {p : X ⟶ Y} (h : Fibrant X) (k : Fibrant Y) (w : pointwise C p) :
    Pasting.HEquiv (extract (post F p)) :=
  Rezk.Kan.Enriched.Reflection.out_equiv (f := readMap p)
    ((pointwise_fibrant p h k).mp w) ((fibrant_iff _).mp h) ((fibrant_iff _).mp k) (read F)

namespace Label
variable {P Q : Label i}

theorem pre_project (P : Label i) (u : A ⟶ F) :
    pre u P.apex ≫ project A P =
      project F P ≫ pre ((res i).whiskerLeft u) P.left := rfl

theorem ambient_change (f : P ⟶ Q) :
    post F (change f) ≫ post F Q.ambient = post F P.ambient ≫ post F f.right := by
  rw [post_comp,post_comp,change_ambient]

theorem project_change (f : P ⟶ Q) :
    post F (change f) ≫ project F Q = project F P ≫ post (res i ⋙ F) f.left := by
  unfold project
  rw [← Category.assoc,post_comp,change_boundary,← post_comp,Category.assoc,
    restrict_ran,Category.assoc]

theorem bottom_change (f : P ⟶ Q) :
    post (res i ⋙ F) P.hom ≫ post (res i ⋙ F) ((res i).whiskerLeft f.right) =
      post (res i ⋙ F) f.left ≫ post (res i ⋙ F) Q.hom := by
  rw [post_comp,post_comp]
  exact congrArg (fun p => post (res i ⋙ F) p) f.w.symm

end Label

end
end WeakUnits.Geometry.Sites.Skeleton
