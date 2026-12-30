module
public import WeakUnits.AssembledNaturality
public import WeakUnits.DenseSquare

@[expose] public section

/-! # The correspondence of enriched homs is stable under further complete equivalences -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Outer (CompleteSegal ob)
open Outer.DK (Dense onHom onHomAt sends)
open Pasting (Homotopic HEquiv)
variable {A B : Category n} {X Y : Pre (theta (n+1))}
structure Comparison (A : Category n) (X : Pre (theta (n+1))) where
  map : Transform ((built A).val.real .unit) X
  target : CompleteSegal X
  equiv : Pointwise map

namespace Comparison
variable (p : Comparison A X)

abbrev point (x : A.O) := sends p.map (named A x)

abbrev targetHom (x y : A.O) := Outer.Action.hom (C := theta n) X (p.point x) (p.point y)

abbrev passage (x y : A.O) := onHom p.map (named A x) (named A y)

def compare (x y : A.O) : Transform ((A.hom x y).val.real .unit) (p.targetHom x y) :=
  (compareHom A x y).thenMap (p.passage x y)

theorem covers : Dense (C := theta n) (X := X) p.point :=
  ((Outer.DK.dense_criterion p.map (named A) ((built A).val.complete .unit) p.target
    (dense A)).mp p.equiv).1

theorem correct (x y : A.O) : Pointwise (p.compare x y) :=
  fun t => (hom_equiv A x y t).comp
    (((Outer.DK.dense_criterion p.map (named A) ((built A).val.complete .unit) p.target
       (dense A)).mp p.equiv).2 x y t)
end Comparison

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
