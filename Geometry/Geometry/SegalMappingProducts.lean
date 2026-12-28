module
public import Geometry.PresentedProducts

@[expose] public section

/-! # Composition on the actual localization fibres and comparison by simplicial homotopies -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]

open MonoidalCategory
open TupleFrame (enter leave enlarge)
open WeakUnits.Geometry.Sites.Presented (simplicial_homotopy)

def product (x y t : C.Obj) :
    HomSpace (C := C) x y ⊗ HomSpace (C := C) y t ⟶ HomSpace (C := C) x t :=
  Large.induced (MG.localizedProduct (identities C) x y t)

theorem product_natural {D : Relative.{1,0}} [(weak D).IsMultiplicative]
    (F : RelFun C D) (x y t : C.Obj) :
    Nonempty (SSet.Homotopy (product (C := C) x y t ≫ onHom F x t)
      ((onHom F x y ⊗ₘ onHom F y t) ≫ product (C := D) (F.obj x) (F.obj y) (F.obj t))) :=
  simplicial_homotopy (MG.Square.equation (MG.product_action F (identities C) (identities D) x y t))
    (MG.maps_kan (identities D) _ _)

variable {K L S : Tamsamani.Space.{0} 0}

def liftedProduct (m : Tamsamani.Hom (Rezk.Kan.prod K L) S) :
    Large.lifted K ⊗ Large.lifted L ⟶ Large.lifted S :=
  Large.induced (((prodMap (leave K) (leave L)).comp m).comp (enter _))

theorem compare_product {x y t : C.Obj} {m : Tamsamani.Hom (Rezk.Kan.prod K L) S}
    {a : Tamsamani.Hom K (MG.maps (identities C) x y)}
    {b : Tamsamani.Hom L (MG.maps (identities C) y t)}
    {c : Tamsamani.Hom S (MG.maps (identities C) x t)}
    (h : MG.Square (identities C) x y t m a b c) :
    Nonempty (SSet.Homotopy (liftedProduct m ≫ Large.induced ((leave _).comp c))
      ((Large.induced ((leave _).comp a) ⊗ₘ Large.induced ((leave _).comp b)) ≫
        product (C := C) x y t)) :=
  simplicial_homotopy ((MG.Square.equation h).pre (prodMap (leave K) (leave L)))
    (MG.maps_kan (identities C) x t)

end
end WeakUnits.Geometry.Localization
