module
public import Geometry.ReflectedArrows

@[expose] public section

/-! # The projection to the essential image is a localization -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn Same interval bit atBit)
variable {X Y Z T K : SSet.{u}}
namespace Image
open Marked (Inverts IsLocalization inverting restrict inclusion)
variable {r : X ⟶ Y} {i : Y ⟶ X} {W : X _⦋1⦌ → Prop}


theorem Reflection.image (h : Reflection W r i) (q : FullImage i r) :
    Reflection W (r ≫ into i) (incl i) := by
  refine ⟨h.inverts.post _,?_,?_⟩
  · rw [← Category.assoc]
    exact q.counit
  intro T t f k
  rw [Category.assoc,← Category.assoc (into i),into_incl]
  exact h.factors f k

theorem Reflection.local_image (h : Reflection W r i) (q : FullImage i r) :
    IsLocalization W (r ≫ into i) :=
  @Reflection.localization _ _ _ _ _ (h.image q) q.target

end Image
end
end WeakUnits.Geometry.Joyal
