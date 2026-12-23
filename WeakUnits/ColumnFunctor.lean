module
public import WeakUnits.MarkedHomColumns

@[expose] public section

/-! # Detecting equivalences on a named hom diagram -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Disks (globes)
open Realization (realize insert send Pointwise)
open Outer (CompleteSegal ob)
open Outer.Action (atPair hom)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)
open Assembly (pairMarks)
noncomputable section
namespace NamedColumn
variable {n : Nat} {P Q R : Space (site (n+1))} {X Y Z : Space (site n)}
  {M : Marking (globes (n+1)) P} {N : Marking (globes (n+1)) Q} {H : Marking (globes (n+1)) R}
  {A : Marking (globes n) X} {B : Marking (globes n) Y} {D : Marking (globes n) Z}
  {a b : (P.obj (theta (n+1)).pt).obj 0} {c d : (Q.obj (theta (n+1)).pt).obj 0}

variable (U : Column M a b A) (W : Column N c d B)
  (f : Marking.Hom M N) (g : Marking.Hom A B)
  (l : (f.map.val (theta (n+1)).pt).app a = c)
  (r : (f.map.val (theta (n+1)).pt).app b = d)

theorem map_vertex (l : (f.map.val (theta (n+1)).pt).app a = c) :
    sends (C := theta n) (send f) (vertex M a) = vertex N c :=
  (congrArg (fun q : Mor P (restrict (site (n+1)) (realize N)) =>
    (Mor.val q (theta (n+1)).pt).app (m := 0) a) (Realization.natural f)).trans
    (congrArg (((insert N).val _).app (m := 0)) l)

def induced (l : (f.map.val (theta (n+1)).pt).app a = c)
    (r : (f.map.val (theta (n+1)).pt).app b = d) :=
  onHomAt (send f) (map_vertex f l) (map_vertex f r)

def Edges :=
  ∀ t m (v : (X.obj t).obj m), (f.map.val (susp t)).app ((U.edge t).app v) =
    (W.edge t).app ((g.map.val t).app v)

variable (e : Edges U W f g)
include e

theorem labels :
    U.inner.seq (arrow (site n) (induced f l r)) = g.map.seq W.inner := by
  apply Mor.ext
  intro t m v
  have z := congrArg (fun q : Mor P (restrict (site (n+1)) (realize N)) =>
    (Mor.val q (susp t)).app (m := m) ((U.edge t).app v)) (Realization.natural f)
  exact Subtype.ext (z.trans (congrArg (((insert N).val (susp t)).app (m := m)) (e t m v)))

theorem square :
    (insert A).seq (arrow (site n) (U.lift.thenMap (induced f l r))) =
      (insert A).seq (arrow (site n) ((send g).thenMap W.lift)) := by
  refine (congrArg (fun s => Mor.seq s (arrow (site n) (induced f l r))) U.square).trans
    ((labels U W f g l r e).trans ?_)
  exact ((congrArg (fun s => Mor.seq s (arrow (site n) W.lift))
    (Realization.natural g)).trans (congrArg (fun s => g.map.seq s) W.square)).symm

theorem hom_iff (s : U.Good) (t : W.Good) :
    Pointwise (induced f l r) ↔ Pointwise (send g) :=
  Cells.Native.Labels.realization_square g _ (complete N c d) s t (square U W f g l r e)

end NamedColumn
end
end WeakUnits.Theta.Positive
