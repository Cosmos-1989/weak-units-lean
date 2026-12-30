module
public import Geometry.LocalizedAssociativity
public import Geometry.StrictSegalMultiplication
public import WeakUnits.FibreCompositionSpan

@[expose] public section

/-! # Both comparisons for the strict multiplication are invertible in the localized target -/
namespace WeakUnits.Geometry.Units.Local.Composition
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower
open Cells.Native.Tower.Tensor (Binary)
open Cells.Native.Tower.Tensor.Coherent (Choices)
open Cells.Native.Shift.Homs (H comparePair multiply)
open Cells.Native.Globular (Model)
open RealizedProduct (underlying)
open Sites.Presented (allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (intoHo)
variable {C : Type} {n e v : ℕ} {T : Signature C e v} {L : Layer T}
    {V : Tower v L.next n} {j : e < v} {a : C}
    (r : (Tower.step j L V).Recursive) (b : e+1+n ≤ v)
    (D : Binary j V a) (x y z : L.X a)
theorem complete (X : Model n) : Outer.CompleteSegal (X.val.real PUnit.unit) :=
  Realization.complete _

theorem pairComplete (x y z : L.X a) :
    Outer.CompleteSegal ((V.real (bd x y)).prod (V.real (bd y z))) :=
  Assembly.binary_complete (homComplete V x y) (homComplete V y z)

abbrev source : Model n := Globular.Products.binary (H r b x y) (H r b y z)

theorem pair_inverted :
    Inverted (complete (source r b x y z)) (pairComplete (V := V) x y z)
      (comparePair r b x y z) :=
  (inverse_iff _ _ _).mpr ⟨RealizedProduct.inverse
    (complete (source r b x y z)).fibrant.injective
    (pairComplete (V := V) x y z).fibrant.injective (Shift.Homs.pair_comparison r b x y z)⟩

theorem hom_inverted :
    Inverted (complete (H r b x z)) (homComplete V x z) (Shift.compare b (bd x z) r.tail) :=
  (inverse_iff _ _ _).mpr ⟨RealizedProduct.inverse
    (complete (H r b x z)).fibrant.injective (homComplete V x z).fibrant.injective
    (Shift.comparison r.tail b (bd x z))⟩

end
end WeakUnits.Geometry.Units.Local.Composition
