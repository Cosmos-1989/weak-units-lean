module
public import Geometry.GeometricTranslations
public import Geometry.ExactLocalization
public import Geometry.FullThetaTarget
public import WeakUnits.NaturalUnitTest

@[expose] public section

/-! # Equivalence edges between complete hom presheaves -/
namespace WeakUnits.Geometry.Units.Local
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open Categories (Base weak)
open Sites (simplicial transform pointwise_fibrant)
open Sites.Presented (completeTheta allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit intoHo exact_marks iso_edge saturated_presheaves)
variable {n : ℕ} {M N : Pre (theta n)}

def object (c : Outer.CompleteSegal M) : Base (allTheta n) :=
  ⟨⟨simplicial M,(Sites.complete_iff _).mpr c⟩⟩

def arrow (c : Outer.CompleteSegal M) (d : Outer.CompleteSegal N)
    (f : Transform M N) : object c ⟶ object d := ObjectProperty.homMk (transform f)

def Inverted (c : Outer.CompleteSegal M) (d : Outer.CompleteSegal N)
    (f : Transform M N) : Prop :=
  Joyal.IsoEdge (X := quasi (allTheta n))
    ((quasiUnit (allTheta n)).app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow c d f)))

theorem inverse_iff (c : Outer.CompleteSegal M) (d : Outer.CompleteSegal N)
    (f : Transform M N) :
    Inverted c d f ↔ Nonempty (RealizedProduct.Inverse f) := by
  have h := (Sites.complete_iff (simplicial M)).mpr c
  have k := (Sites.complete_iff (simplicial N)).mpr d
  have e : Inverted c d f ↔ Sites.pointwise _ (transform f) :=
    ((exact_marks (saturated_presheaves (completeTheta n).agrees)).homotopy
      (arrow c d f) |>.trans (iso_edge (arrow c d f))).symm
  rw [e,pointwise_fibrant _ h.1 k.1]
  exact ⟨fun s => ⟨RealizedProduct.inverse c.fibrant.injective d.fibrant.injective s⟩,
    fun ⟨a⟩ => Coherent.pointwise a⟩

end
end WeakUnits.Geometry.Units.Local
