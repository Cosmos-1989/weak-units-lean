module
public import WeakUnits.EnrichedRealComposition

@[expose] public section

/-! # The natural product on the input homs agrees with multiplication on the assembled fibres -/
namespace WeakUnits.Cells.Native.Enrichment.Actions
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
theorem comparison (x y z : O) :
    Same (((send (legOne D x y z)).pair (send (legTwo D x y z))).thenMap
      (Coherent.multiply (system D) x y z))
      ((D.mul x y z).send.thenMap (intoHom D x z)) := by
  refine (Coherent.computes (system D) (admissible D) (legOne D x y z) (legTwo D x y z)).trans ?_
  rw [show Coherent.combine (Coherent.closed (admissible D) (system D)) (legOne D x y z)
    (legTwo D x y z) = _ from combined D x y z,Realization.send_comp]
  exact Same.refl _

theorem intertwines (x y z : O) :
    Same ((multiply D x y z).thenMap (intoHom D x z))
      ((together (intoHom D x y) (intoHom D y z)).thenMap
        (Coherent.multiply (system D) x y z)) := by
  apply (Entire.into_equiv (f := projections (H x y) (H y z)) (product_equiv _ _)
    (Realization.complete (markedAt D x z)).fibrant.injective).one
  change Same (((projections (H x y) (H y z)).thenMap (multiply D x y z)).thenMap (intoHom D x z))
    ((((first (H x y) (H y z)).send.thenMap (intoHom D x y)).pair
      ((second (H x y) (H y z)).send.thenMap (intoHom D y z))).thenMap
        (Coherent.multiply (system D) x y z))
  refine Same.trans ((recovers D x y z).post (intoHom D x z)) ?_
  have e := (comparison D x y z).symm
  unfold legOne legTwo at e
  rw [Realization.send_comp,Realization.send_comp] at e
  exact e

end
end WeakUnits.Cells.Native.Enrichment.Actions
