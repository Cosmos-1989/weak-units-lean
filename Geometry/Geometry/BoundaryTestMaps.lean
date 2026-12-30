module
public import Geometry.TestedFibreSquares

@[expose] public section

/-! # The enriched universal property of the fixed-boundary construction -/
namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
open HomotopicalAlgebra SSet.modelCategoryQuillen
noncomputable section
variable {C D : Theta.Cat} {A B X Y : Full C} {K L : SSet.{0}}
    {i : Theta.Fun D C} (F : Full C)

variable {S : Support C} {d : Height S} {H : Reduction C D} (b : Basis d H)

theorem cut_kan (b : Basis d H) (k : Fibrant X) : Fibration (cut H.i F X) := by
  rw [← restrict_unit]
  apply (SSet.modelCategoryQuillen.fibration_iff _).mpr
  exact J.rlp.comp_mem _ _
    ((SSet.modelCategoryQuillen.fibration_iff _).mp (post_fibration F (unit_fibration b X k)))
    (J.rlp_of_isIso (enriched F (counit H.i (res H.i ⋙ X))).hom)

namespace Label
variable (P : Label i)

def project : Mapping F P.apex ⟶ Mapping (res i ⋙ F) P.left :=
  post F P.boundary ≫ restrictMap F (counit i P.left)

theorem mapping_square :
    IsPullback (post F P.ambient) (project F P) (cut i F P.right)
      (post (res i ⋙ F) P.hom) := by
  refine (post_square F P.square).of_iso (Iso.refl _) (Iso.refl _)
    (enriched F (counit i P.left)) (enriched F (counit i (res i ⋙ P.right))) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
  · rw [Iso.refl_hom,Category.id_comp]
    rfl
  · rw [Iso.refl_hom,Category.id_comp]
    exact restrict_unit i F P.right
  exact restrict_ran i F P.hom

include b in
theorem test_object (P : Label H.i) (a : Fibrant P.left) (k : Fibrant P.right) :
    Sites.FibrantSquare (post F P.ambient) (project F P) (cut H.i F P.right)
      (post (res H.i ⋙ F) P.hom) := by
  have t := cut_kan F b k
  exact ⟨mapping_square F P,Fibrant.mapping (apex_fibrant b P a k) F,k.mapping F,a.mapping _,
    Fibrant.mapping (restrict_fibrant H k) _,t,
    (SSet.modelCategoryQuillen.fibration_iff _).mpr (J.rlp.of_isPullback (mapping_square F P)
      ((SSet.modelCategoryQuillen.fibration_iff _).mp t))⟩

end Label

end
end WeakUnits.Geometry.Sites.Skeleton
