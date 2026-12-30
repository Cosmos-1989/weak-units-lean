module
public import WeakUnits.EnrichedBeadLabels

@[expose] public section

/-! # Naturality through a presheaf homotopy fixed on the entire positive hom nerve -/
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
open Realization (insert)
open Theta.Direct (Interval)
variable (F : Functor A B)
theorem two_routes {P Q : Space (site n)} {X Y S T : Pre (theta n)}
    (i : Mor P (restrict (site n) X)) (j : Mor Q (restrict (site n) Y))
    (a : Mor P (restrict (site n) S)) (b : Mor Q (restrict (site n) T))
    (u : Mor P Q) (f : Transform X Y) (g : Transform S T) (v : Transform X S) (w : Transform Y T)
    (l : i.seq (arrow (site n) v) = a) (r : j.seq (arrow (site n) w) = b)
    (s : i.seq (arrow (site n) f) = u.seq j) (d : a.seq (arrow (site n) g) = u.seq b) :
    i.seq (arrow (site n) (v.thenMap g)) = i.seq (arrow (site n) (f.thenMap w)) :=
  (congrArg (fun z => Mor.seq z (arrow (site n) g)) l).trans
    (d.trans (apply_comparison i j b u f w s r).symm)

theorem marked_square (x y : A.O) :
    ((A.hom x y).val.label .unit).seq
      (arrow (site n) ((compareHom A x y).thenMap (homAction F x y))) =
    ((A.hom x y).val.label .unit).seq
      (arrow (site n) ((F.arr x y).send.thenMap (compareHom B (F.obj x) (F.obj y)))) :=
  two_routes ((A.hom x y).val.label .unit) ((B.hom (F.obj x) (F.obj y)).val.label .unit)
    (labelling A x y) (labelling B (F.obj x) (F.obj y)) ((F.arr x y).read.onNerve.mor .unit)
    (F.arr x y).send (homAction F x y) (compareHom A x y) (compareHom B (F.obj x) (F.obj y))
    (agree A x y) (agree B (F.obj x) (F.obj y)) (F.arr x y).natural (labels_square F x y)

theorem fixed (x y : A.O) :
    Realization.Fixed (Decoding.weakUnits (A.hom x y))
      ((compareHom A x y).thenMap (homAction F x y))
      ((F.arr x y).send.thenMap (compareHom B (F.obj x) (F.obj y))) :=
  Realization.unique _ (((built B).val.complete .unit).hom (named B (F.obj x)) (named B (F.obj y)))
    (marked_square F x y)

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
