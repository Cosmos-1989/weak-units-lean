module
public import Geometry.DegenerateRowPushout
public import WeakUnits.CategoryObjectMaps

@[expose] public section

/-! # The algebra values in the functor category and the actual maps between them -/
namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
namespace ObjectRows
open Theta.Positive.Rect.Algebra
open Theta.Positive.Rect
variable {C : Theta.Cat} {X Y : Pre (delta C)} {P : Inner C}
variable (d : CategoryObject P X) (e : CategoryObject P Y) (f : Transform X Y)
variable {n : ℕ}

def atString (z : Tuple.Points X n) :
    simplicial (Algebra.Diagram.value d.values z) ≅ simplicial (Tuple.fibre X z) where
  hom := transform (d.atTuple z)
  inv := transform (d.inverse z)
  hom_inv_id := congrArg transform (d.at_inverse z)
  inv_hom_id := congrArg transform (d.inverse_at z)

theorem atString_natural (z : Tuple.Points X n) :
    (atString d z).hom ≫ transform (Tuple.induced f z) =
      transform ((Algebra.Diagram.induced (d.morphism e f) 0).val z) ≫
        (atString e (Tuple.send f z)).hom :=
  congrArg transform (d.at_natural e f z)

theorem atString_edges (z : Tuple.Points X n) :
    transform ((Algebra.Diagram.rows d.values 0).spine z) ≫ transform (d.onEdges z) =
      (atString d z).hom ≫ transform (Tuple.segal X z) :=
  congrArg transform (d.spine_at z)

end ObjectRows
end
end WeakUnits.Geometry.Sites
