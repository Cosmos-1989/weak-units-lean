module
public import Geometry.LocalizedFibreComparisons

@[expose] public section

/-! # Every coherent choice of realized multiplication gives the strict product in the localization -/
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
variable (c : (Choices D x y z).obj 0)

theorem path :
    Joined (Geometry.vertex _ ((comparePair r b x y z).thenMap (underlying c)).plain)
      (Geometry.vertex _ ((multiply r b x y z).send.thenMap (Shift.compare b (bd x z) r.tail)).plain) :=
  ComponentsOfSpace.joined_iff.mpr (Shift.Homs.any_choice r b D c)

theorem commutes :
    (intoHo (allTheta n)).map (arrow (complete (source r b x y z)) (pairComplete (V := V) x y z)
      (comparePair r b x y z)) ≫
      (intoHo (allTheta n)).map (arrow (pairComplete (V := V) x y z)
        (homComplete V x z) (underlying c)) =
    (intoHo (allTheta n)).map (arrow (complete (source r b x y z)) (complete (H r b x z))
      (multiply r b x y z).send) ≫
      (intoHo (allTheta n)).map (arrow (complete (H r b x z)) (homComplete V x z)
        (Shift.compare b (bd x z) r.tail)) := by
  rw [← Functor.map_comp,← Functor.map_comp]
  exact (local_eq (complete (source r b x y z)) (homComplete V x z)
    (f := (comparePair r b x y z).thenMap (underlying c))
    (g := (multiply r b x y z).send.thenMap (Shift.compare b (bd x z) r.tail))).mpr
      (Shift.Homs.any_choice r b D c)

end
end WeakUnits.Geometry.Units.Local.Composition
