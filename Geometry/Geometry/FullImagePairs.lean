module
public import Geometry.FullRelativeImage

@[expose] public section

/-! # Transport of explicit inverse pairs to a full essential image -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn Same interval bit atBit)
variable {X Y Z T K : SSet.{u}}
namespace Image
open SSet.HomotopyCategory (mk)

theorem pair_comp {f : X ⟶ Y} {g : Y ⟶ X} {a : Y ⟶ Z} {b : Z ⟶ Y}
    (h : Pair f g) (k : Pair a b) : Pair (f ≫ a) (b ≫ g) := by
  let _ := h.source
  let _ := k.target
  refine ⟨⟨?_,?_⟩,h.source,k.target⟩
  · have t := related_pre (related_post k.unit g) f
    rw [Category.id_comp,Category.assoc] at t
    rw [Category.assoc]
    exact join h.unit t
  have t := related_pre (related_post h.counit a) b
  rw [Category.id_comp,Category.assoc] at t
  rw [Category.assoc]
  exact join k.counit t

theorem FullImage.compose {i : Y ⟶ X} {r : X ⟶ Y} {f : Z ⟶ Y} {g : Y ⟶ Z}
    (h : FullImage i r) (u : Pair f g) : Pair (f ≫ into i) (incl i ≫ r ≫ g) := by
  rw [← Category.assoc (incl i)]
  exact pair_comp u h

theorem FullImage.local {i : Y ⟶ X} {r : X ⟶ Y} (h : FullImage i r)
    (T : SSet.{u}) [T.Quasicategory] :
    Pair ((pre (into i)).app T) ((pre (incl i ≫ r)).app T) :=
  h.toInverses.restrict _

end Image
end
end WeakUnits.Geometry.Joyal
