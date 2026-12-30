module
public import WeakUnits.SuccessiveProjections
public import WeakUnits.EnrichedQuasiUnits

@[expose] public section

/-! # Intertwining the two actual multiplications for arbitrary input composition functors -/
namespace WeakUnits.Cells.Native.Enrichment.SuccessiveActions
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Products (binary first second)
open Cells.Native.Globular.Realized (Chosen Assigned ByLabels entry)
open Realization (Pointwise)
open RealizedProduct (Same Inverse together)
open Pasting (HEquiv)
noncomputable section
variable {n : Nat} {P : Chosen n} {M : Assigned P} (h : ByLabels M)
    {X Y Z : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
def multiply (x y z : O) :
    Transform ((P (H x y)).obj.prod (P (H y z)).obj) (P (H x z)).obj :=
  apply h (D.mul x y z)

theorem intertwines (x y z : O) :
    Same ((Actions.multiply D x y z).thenMap (P (H x z)).compare)
      ((together (P (H x y)).compare (P (H y z)).compare).thenMap (multiply h D x y z)) := by
  apply (Entire.into_equiv (f := Actions.projections (H x y) (H y z)) (product_equiv _ _)
    (P (H x z)).complete.fibrant.injective).one
  exact ((Actions.recovers D x y z).post (P (H x z)).compare).trans
    ((square h (D.mul x y z)).trans
      (((recovers h (D.mul x y z)).symm.pre (P (binary (H x y) (H y z))).compare).trans
        ((pair_square h (H x y) (H y z)).symm.post (multiply h D x y z))))

theorem inverse_square (x y z : O) :
    Same ((multiply h D x y z).thenMap (reverse P (H x z)).map)
      ((together (reverse P (H x y)).map (reverse P (H y z)).map).thenMap
        (Actions.multiply D x y z)) := by
  let a := binaryInverse (reverse P (H x y)) (reverse P (H y z))
  have r : Same (a.map.thenMap (together (P (H x y)).compare (P (H y z)).compare))
      (Transform.id _) := a.right
  have l : Same ((P (H x z)).compare.thenMap (reverse P (H x z)).map)
      (Transform.id _) := (reverse P (H x z)).left
  exact ((r.symm.post (multiply h D x y z)).post (reverse P (H x z)).map).trans
    ((((intertwines h D x y z).symm.pre a.map).post (reverse P (H x z)).map).trans
      (l.pre (a.map.thenMap (Actions.multiply D x y z))))

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
