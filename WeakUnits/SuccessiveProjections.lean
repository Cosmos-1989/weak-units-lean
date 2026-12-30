module
public import WeakUnits.SuccessiveProductChange

@[expose] public section

/-! # Binary products for the assigned maps between successive realizations -/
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
abbrev projections (M : Assigned P) (X Y : Model n) :=
  (entry M (first X Y)).pair (entry M (second X Y))

include h in
theorem square (f : Arrow X Y) :
    Same (f.send.thenMap (P Y).compare) ((P X).compare.thenMap (entry M f)) :=
  Eq.symm (((P X).represents_iff (P Y) f (entry M f)).mpr (h f))

include h in
theorem pair_square (X Y : Model n) :
    Same ((Actions.projections X Y).thenMap (together (P X).compare (P Y).compare))
      ((P (binary X Y)).compare.thenMap (projections M X Y)) :=
  (square h (first X Y)).pair (square h (second X Y))

include h in
theorem products (X Y : Model n) : Pointwise (projections M X Y) :=
  (test_square (P (binary X Y)).weak (both P X Y) (pair_square h X Y)).mp (product_equiv X Y)

def inverse (X Y : Model n) : Inverse (projections M X Y) :=
  RealizedProduct.inverse (P (binary X Y)).complete.fibrant.injective
    (Assembly.binary_complete (P X).complete (P Y).complete).fibrant.injective (products h X Y)

def apply (f : Arrow (binary X Y) Z) : Transform ((P X).obj.prod (P Y).obj) (P Z).obj :=
  RealizedProduct.multiplication (inverse h X Y) (entry M f)

theorem recovers (f : Arrow (binary X Y) Z) :
    Same ((projections M X Y).thenMap (apply h f)) (entry M f) :=
  RealizedProduct.recovers (inverse h X Y) (entry M f)

theorem unique (f : Arrow (binary X Y) Z) (r : Transform ((P X).obj.prod (P Y).obj) (P Z).obj) :
    Same ((projections M X Y).thenMap r) (entry M f) ↔ Same r (apply h f) :=
  ⟨fun t => (Entire.into_equiv (f := projections M X Y) (products h X Y)
    (P Z).complete.fibrant.injective).one (t.trans (recovers h f).symm),
    fun t => (t.pre (projections M X Y)).trans (recovers h f)⟩

end
end WeakUnits.Cells.Native.Enrichment.SuccessiveActions
