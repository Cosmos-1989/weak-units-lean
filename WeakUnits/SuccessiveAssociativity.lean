module
public import WeakUnits.SuccessiveMultiplication

@[expose] public section

/-! # Associativity at arbitrary generalized points of the recursively realized homs -/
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
variable {K : Pre (theta n)}

def product (a : Transform K (P (H x y)).obj) (b : Transform K (P (H y z)).obj) :=
  (a.pair b).thenMap (multiply h D x y z)

theorem product_square (a : Transform K (P (H x y)).obj) (b : Transform K (P (H y z)).obj) :
    Same ((product h D a b).thenMap (reverse P (H x z)).map)
      (Actions.product D (a.thenMap (reverse P (H x y)).map) (b.thenMap (reverse P (H y z)).map)) :=
  (inverse_square h D x y z).pre (a.pair b)

theorem assoc (a : Transform K (P (H x y)).obj) (b : Transform K (P (H y z)).obj)
    (c : Transform K (P (H z w)).obj) :
    Same (product h D (product h D a b) c) (product h D a (product h D b c)) := by
  have r : Inverse (reverse P (H x w)).map :=
    ⟨(P (H x w)).compare,(reverse P _).right,(reverse P _).left⟩
  apply Actions.cancel _ r
  refine (product_square h D (product h D a b) c).trans ?_
  refine (((product_square h D a b).fst (c.thenMap (reverse P (H z w)).map)).post
    (Actions.multiply D x z w)).trans ?_
  refine (Actions.associative D (a.thenMap (reverse P (H x y)).map)
    (b.thenMap (reverse P (H y z)).map) (c.thenMap (reverse P (H z w)).map)).trans ?_
  exact (((product_square h D b c).symm.snd (a.thenMap (reverse P (H x y)).map)).post
    (Actions.multiply D x y w)).trans (product_square h D a (product h D b c)).symm

theorem associative (a : Transform K (P (H x y)).obj) (b : Transform K (P (H y z)).obj)
    (c : Transform K (P (H z w)).obj) :
    Theta.Direct.Interval (product h D (product h D a b) c) (product h D a (product h D b c)) :=
  Theta.Direct.Interval.of_related (P (H x w)).complete.fibrant.injective (assoc h D a b c)

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
