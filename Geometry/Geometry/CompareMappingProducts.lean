module
public import Geometry.SegalMappingProducts

@[expose] public section

/-! # Comparison with simplicial composition before and after local replacement -/

namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Rezk.Kan
open WeakUnits.Geometry.Localization (HomSpace)
open WeakUnits.Geometry.Localization.Enrichment (presents)
open WeakUnits.Geometry.Bisimplicial.SegalFibre (Detected)
open scoped WeakUnits.Geometry.Sites
open TupleFrame (enter leave)
variable {I : Theta.Cat} (P : Presented I) {X Y : (Sites.models P.models).Obj}

open scoped WeakUnits.Geometry.Sites.Presented
open Rezk.Kan.Enriched
variable {Z : (Sites.models P.models).Obj}

open MonoidalCategory
open WeakUnits.Geometry.Localization (product compare_product liftedProduct)

def originalProduct (X Y Z : (Sites.models P.models).Obj) :
    Large.upSet (Mapping X.obj Y.obj) ⊗ Large.upSet (Mapping Y.obj Z.obj) ⟶
      Large.upSet (Mapping X.obj Z.obj) :=
  liftedProduct (P.productMap X Y Z)

theorem original_composition (X Y Z : (Sites.models P.models).Obj) :
    Nonempty (SSet.Homotopy
      (P.originalProduct X Y Z ≫ P.mapToHomSpace X Z)
      ((P.mapToHomSpace X Y ⊗ₘ P.mapToHomSpace Y Z) ≫
        product (C := Sites.models P.models) X Y Z)) :=
  compare_product (C := Sites.models P.models) (P.original_square X Y Z)

theorem original_product_point (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    (P.originalProduct X Y Z).app (op ⦋0⦌)
      (ULift.up (vertices X.obj Y.obj f),ULift.up (vertices Y.obj Z.obj g)) =
        ULift.up (vertices X.obj Z.obj (f ≫ g)) := rfl

def derivedMul (A B D : Full I) :
    Large.upSet (P.derived A B) ⊗ Large.upSet (P.derived B D) ⟶ Large.upSet (P.derived A D) :=
  liftedProduct (P.derivedProduct A B D)

theorem derived_composition (A B D : Full I) :
    Nonempty (SSet.Homotopy
      (P.derivedMul A B D ≫ P.derivedToHomSpace A D)
      ((P.derivedToHomSpace A B ⊗ₘ P.derivedToHomSpace B D) ≫
        product (C := P.ambient) A B D)) :=
  compare_product (C := P.ambient) (P.derived_square A B D)

theorem derived_product_point {A B D : Full I}
    (f : A ⟶ P.replacement.obj B) (g : B ⟶ P.replacement.obj D) :
    (P.derivedMul A B D).app (op ⦋0⦌)
      (ULift.up (vertices _ _ f),ULift.up (vertices _ _ g)) =
        ULift.up (vertices A _ (f ≫ P.promote (B := D) g)) :=
  congrArg (fun u => ULift.up ((Sites.pre f (P.replacement.obj D)).app (op ⦋0⦌) u))
    (P.promote_vertex (B := D) g).symm

end
end WeakUnits.Geometry.Sites.Presented
