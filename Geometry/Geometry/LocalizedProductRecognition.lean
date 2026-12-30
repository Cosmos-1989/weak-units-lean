module
public import Geometry.LocalizedFibreMultiplication

@[expose] public section

/-! # Recognition of all maps in the component of the realized product by a single strict test -/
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
open WeakUnits.Geometry.Localization (iso_edge)
open RealizedProduct (Same)

theorem test (c : (Choices D x y z).obj 0)
    (f : Transform ((V.real (bd x y)).prod (V.real (bd y z))) (V.real (bd x z))) :
    Same ((comparePair r b x y z).thenMap f)
        ((multiply r b x y z).send.thenMap (Shift.compare b (bd x z) r.tail)) ↔
      Same f (underlying c) := by
  let Q := (intoHo (allTheta n)).map
    (arrow (complete (source r b x y z)) (pairComplete (V := V) x y z) (comparePair r b x y z))
  have : IsIso Q := (iso_edge _).mpr (pair_inverted r b x y z)
  have e (g : Transform ((V.real (bd x y)).prod (V.real (bd y z))) (V.real (bd x z))) :
      (intoHo (allTheta n)).map (arrow (complete (source r b x y z)) (homComplete V x z)
        ((comparePair r b x y z).thenMap g)) =
        Q ≫ (intoHo (allTheta n)).map (arrow (pairComplete (V := V) x y z)
          (homComplete V x z) g) :=
    Functor.map_comp (intoHo (allTheta n))
      (arrow (complete (source r b x y z)) (pairComplete (V := V) x y z) (comparePair r b x y z))
      (arrow (pairComplete (V := V) x y z) (homComplete V x z) g)
  have u : Same ((comparePair r b x y z).thenMap (underlying c))
      ((multiply r b x y z).send.thenMap (Shift.compare b (bd x z) r.tail)) :=
    Shift.Homs.any_choice r b D c
  constructor
  · intro t
    have h := (local_eq (complete (source r b x y z)) (homComplete V x z)).mpr
      (Same.trans t (Same.symm u))
    have a' := (e f).symm.trans (h.trans (e (underlying c)))
    exact (local_eq (pairComplete (V := V) x y z) (homComplete V x z)).mp
      ((cancel_epi Q).mp a')
  · exact fun s => Same.trans (Same.pre s _) u

end
end WeakUnits.Geometry.Units.Local.Composition
