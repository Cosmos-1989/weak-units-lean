module
public import WeakUnits.AssembledCompletionTest
public import WeakUnits.PresheafIntervals

@[expose] public section

/-! # The comparison on enriched homs restricts to the original one-column labellings -/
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
abbrev beads (C : Category n) (x y : C.O) :=
  Labels.inner (A := front C.O n) (N := (baseModel C.op).system) (h := Nat.zero_lt_succ n)
    (bounds n x y) (insert (system C .unit))

def labelling (C : Category n) (x y : C.O) :=
  (fromHom C.op x y).map.seq (beads C x y)

theorem apply_comparison {P Q : Space (site n)} {X Y Z : Pre (theta n)}
    (i : Mor P (restrict (site n) X)) (j : Mor Q (restrict (site n) Y))
    (k : Mor Q (restrict (site n) Z)) (u : Mor P Q) (v : Transform X Y) (w : Transform Y Z)
    (a : i.seq (arrow (site n) v) = u.seq j) (b : j.seq (arrow (site n) w) = k) :
    i.seq (arrow (site n) (v.thenMap w)) = u.seq k :=
  (congrArg (fun t => Mor.seq t (arrow (site n) w)) a).trans (congrArg (Mor.seq u) b)

theorem apply_square {P Q R S : Space (site n)} {X Y : Pre (theta n)}
    (i : Mor R (restrict (site n) X)) (j : Mor S (restrict (site n) Y))
    (p : Mor P R) (q : Mor Q S) (u : Mor P Q) (w : Mor R S) (v : Transform X Y)
    (a : i.seq (arrow (site n) v) = w.seq j) (b : p.seq w = u.seq q) :
    (p.seq i).seq (arrow (site n) v) = u.seq (q.seq j) :=
  (congrArg (Mor.seq p) a).trans (congrArg (fun t => Mor.seq t j) b)

theorem agree (C : Category n) (x y : C.O) :
    ((C.hom x y).val.label .unit).seq (arrow (site n) (compareHom C x y)) =
      labelling C x y :=
  apply_comparison ((C.hom x y).val.label .unit) (insert (markedAt C.op x y))
    (beads C x y) (fromHom C.op x y).map (send (fromHom C.op x y)) (inc C x y)
    (Realization.natural (fromHom C.op x y))
    (Labels.inclusion_agrees (A := front C.O n) (N := (baseModel C.op).system)
      (h := Nat.zero_lt_succ n) (system C) (bounds n x y))

theorem beads_square (x y : A.O) :
    (beads A x y).seq (arrow (site n) (homAction F x y)) =
    (innerMap F x y).map.seq (beads B (F.obj x) (F.obj y)) :=
  Labels.labels (m := (component F).onNerve) (p := objectMap F)
    (h := Nat.zero_lt_succ n) (D := system A) (D' := system B)
    (a := PUnit.unit) (preserves F) x y

theorem labels_square (x y : A.O) :
    (labelling A x y).seq (arrow (site n) (homAction F x y)) =
      ((F.arr x y).read.onNerve.mor .unit).seq (labelling B (F.obj x) (F.obj y)) :=
  apply_square (beads A x y) (beads B (F.obj x) (F.obj y))
    (fromHom A.op x y).map (fromHom B.op (F.obj x) (F.obj y)).map
    ((F.arr x y).read.onNerve.mor .unit) (innerMap F x y).map (homAction F x y)
    (beads_square F x y) (congrArg Marking.Hom.map (square_marked F x y))

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
