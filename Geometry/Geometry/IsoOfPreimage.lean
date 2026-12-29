module
public import Geometry.ParameterIsomorphism
public import Mathlib.CategoryTheory.Subfunctor.Image

@[expose] public section

/-! # Restriction of an isomorphism to a subfunctor and its inverse image -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Subfunctor
variable {J : Type} [SmallCategory J] {F G : J ⥤ Type}

theorem into_inverse (P : Subfunctor G) (e : F ≅ G) :
    Subfunctor.range (P.ι ≫ e.inv) ≤ P.preimage e.hom := by
  rw [range_comp,range_ι,image_le_iff,← preimage_comp,e.inv_hom_id,preimage_id]

def restrictIso (P : Subfunctor G) (e : F ≅ G) :
    (P.preimage e.hom).toFunctor ≅ P.toFunctor where
  hom := P.fromPreimage e.hom
  inv := Subfunctor.lift (P.ι ≫ e.inv) (into_inverse P e)
  hom_inv_id := by
    apply (cancel_mono (P.preimage e.hom).ι).mp
    rw [Category.assoc,Subfunctor.lift_ι,fromPreimage_ι_assoc,e.hom_inv_id,
      Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono P.ι).mp
    rw [Category.assoc,fromPreimage_ι,Subfunctor.lift_ι_assoc,Category.assoc,e.inv_hom_id,
      Category.comp_id,Category.id_comp]

open Inert (discreteValues withValues actualInclusion Local)
variable {x y : Pos W} {T : PositiveDiagram W}

theorem preimage_local (P : Subfunctor (CategoryTheory.yoneda.obj y)) (e : x ≅ y)
    (h : Local (actualInclusion P) T) :
    Local (actualInclusion (P.preimage (CategoryTheory.yoneda.map e.hom))) T :=
  let f := CategoryTheory.yoneda.mapIso e
  transport (Functor.isoWhiskerRight (restrictIso P f) discreteValues)
    (Functor.isoWhiskerRight f discreteValues) rfl h

end Gluing
end
end WeakUnits.Geometry.Sites
