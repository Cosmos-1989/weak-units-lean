module
public import Geometry.CompareMappingProducts
public import Geometry.RealizedMappingSpaces
public import WeakUnits.LayeredExtension

@[expose] public section

/-! # The source mapping space calculation preserves the entire simplicial composition map -/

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

open Ordinary (Relative RelFun)
variable {C : Relative.{1,0}} [(Categories.weak C).IsMultiplicative]

theorem return_triangle (F : RelFun C (Sites.models P.models)) (x y : C.Obj) :
    Homotopic (MG.action F (WeakUnits.Geometry.Localization.identities C) (Sites.identities _) x y)
      ((P.pullToModels F x y).comp (P.originalMap (F.obj x) (F.obj y))) :=
  (P.originalEquivalence (F.obj x) (F.obj y)).choose_spec.2.pre
    (MG.action F (WeakUnits.Geometry.Localization.identities C) (Sites.identities _) x y)

theorem product_return (F : RelFun C (Sites.models P.models)) (x y z : C.Obj) :
    Homotopic ((MG.localizedProduct (WeakUnits.Geometry.Localization.identities C) x y z).comp
      (P.pullToModels F x z))
      ((prodMap (P.pullToModels F x y) (P.pullToModels F y z)).comp
        (P.productMap (F.obj x) (F.obj y) (F.obj z))) :=
  MG.Square.cancel (MG.product_action F (WeakUnits.Geometry.Localization.identities C)
    (Sites.identities _) x y z) (P.original_square _ _ _) _ _ _ (P.return_triangle F x y)
    (P.return_triangle F y z) (P.return_triangle F x z) (P.originalEquivalence _ _)

theorem toMapping_product (F : RelFun C (Sites.models P.models)) (x y z : C.Obj) :
    Nonempty (SSet.Homotopy (product (C := C) x y z ≫ P.toMapping F x z)
      ((P.toMapping F x y ⊗ₘ P.toMapping F y z) ≫
        P.originalProduct (F.obj x) (F.obj y) (F.obj z))) :=
  simplicial_homotopy ((P.product_return F x y z).post (enter _)) (Basis.up_fibrant
    (Reflection.kan P.theory (read (F.obj x).obj) ((P.agrees.objects _).mp (F.obj z).property)))

structure ComputesProducts (F : RelFun C (Sites.models P.models)) : Prop
    extends P.Computes F where
  products : ∀ (x y z : C.Obj),
    Nonempty (SSet.Homotopy (product (C := C) x y z ≫ P.toMapping F x z)
      ((P.toMapping F x y ⊗ₘ P.toMapping F y z) ≫
        P.originalProduct (F.obj x) (F.obj y) (F.obj z)))

theorem Computes.products {F : RelFun C (Sites.models P.models)} (h : P.Computes F) :
    P.ComputesProducts F := ⟨h,P.toMapping_product F⟩

end
end WeakUnits.Geometry.Sites.Presented
