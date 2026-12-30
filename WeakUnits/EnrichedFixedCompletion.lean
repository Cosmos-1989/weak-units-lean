module
public import WeakUnits.EnrichedFixedHomotopy

@[expose] public section

/-! # The enriched hom square remains fixed on all labels after a change of complete target -/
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
namespace Comparison
variable (p : Comparison A X) (q : Comparison B Y) (F : Functor A B)
    (g : Transform X Y) (h : p.map.thenMap g = (onFunctor F).send.thenMap q.map)
open Theta.Direct (Interval)
theorem post_labels {P : Space (site n)} {L M R S T U : Pre (theta n)}
    (i : Mor P (restrict (site n) L))
    (a : Transform L M) (b : Transform L R) (m : Transform M S) (v : Transform R S)
    (j : Transform M T) (k : Transform S U) (w : Transform T U)
    (l : i.seq (arrow (site n) (a.thenMap m)) = i.seq (arrow (site n) (b.thenMap v)))
    (r : j.thenMap w = m.thenMap k) :
    i.seq (arrow (site n) ((a.thenMap j).thenMap w)) =
    i.seq (arrow (site n) (b.thenMap (v.thenMap k))) := by
  rw [rearrange a j w,r]
  exact congrArg (fun u => Mor.seq u (arrow (site n) k)) l

include h
theorem labels (x y : A.O) :
    ((A.hom x y).val.label .unit).seq (arrow (site n)
      ((p.compare x y).thenMap (onPairs p q F g h x y))) =
    ((A.hom x y).val.label .unit).seq (arrow (site n)
      ((F.arr x y).send.thenMap (q.compare (F.obj x) (F.obj y)))) :=
  post_labels ((A.hom x y).val.label .unit)
    (compareHom A x y) (F.arr x y).send (homAction F x y) (compareHom B (F.obj x) (F.obj y))
    (p.passage x y) (q.passage (F.obj x) (F.obj y)) (onPairs p q F g h x y)
    (marked_square F x y)
    (Transform.ext fun t k u => congrArg (fun v => (Pasting.Map.app v (m := k) u))
      (square p q F g h x y t))

theorem fixed (x y : A.O) :
    Realization.Fixed (Decoding.weakUnits (A.hom x y))
      ((p.compare x y).thenMap (onPairs p q F g h x y))
      ((F.arr x y).send.thenMap (q.compare (F.obj x) (F.obj y))) :=
  Realization.unique _ (q.target.hom (q.point _) (q.point _))
    (labels p q F g h x y)

end Comparison
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
