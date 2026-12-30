module
public import WeakUnits.EnrichedLabelHomotopies

@[expose] public section

/-! # Change the source of a relative homotopy by a comparison respecting all labels -/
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
namespace Tracks
open Pasting (Simp Map)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)
theorem change_source {P : Space (site n)} {L M R S T : Pre (theta n)}
    (i : Mor P (restrict (site n) L)) (i' : Mor P (restrict (site n) M))
    (a : Transform L M) (b : Transform R S) (u : Transform L R) (v : Transform M S)
    (c : Transform M T) (d : Transform S T)
    (l : i.seq (arrow (site n) a) = i')
    (r : u.thenMap b = a.thenMap v)
    (e : i'.seq (arrow (site n) c) = i'.seq (arrow (site n) (v.thenMap d))) :
    i.seq (arrow (site n) (a.thenMap c)) =
      i.seq (arrow (site n) (u.thenMap (b.thenMap d))) := by
  subst i'
  rw [← rearrange u b d,r]
  exact e

variable (p : Comparison A X) (q : Comparison B Y) (F : Functor A B)
    (g : Transform X Y) (h : p.map.thenMap g = (onFunctor F).send.thenMap q.map)
include h

theorem acyclic_labels (x y : A.O) :
    Acyclic (homotopies (Decoding.weakUnits (A.hom x y))
      ((A.hom x y).val.label .unit) (Realization.marked _)
      ((p.compare x y).thenMap (Comparison.onPairs p q F g h x y))
      ((F.arr x y).send.thenMap (q.compare (F.obj x) (F.obj y)))) :=
  relative _ _ _ _ _ (Realization.lifting _ (q.target.hom (q.point _) (q.point _)))
    (Comparison.labels p q F g h x y)

end Tracks
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
