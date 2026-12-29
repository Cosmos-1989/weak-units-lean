module
public import WeakUnits.NamedGridStep

@[expose] public section

/-! # The square of object labels and its induced hom square -/

namespace WeakUnits.Tamsamani.Named
open Transfer Coordinates
open Recursive (inverse forth)
open Recursive.Essential (Obj Eqv eqv_map)
open Theta (Pre Transform theta)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (designate object_equiv)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Tamsamani.Fibres (Link Arrow)
open Theta.Positive.Outer (ob)
open Theta.Positive.Rect (rho)
open Cells (StrictMap)
noncomputable section
variable {n : Nat} {U V : Pre (grid (n+1))} {P Q : Pre (theta (n+1))}
  {X Y : Space.{0} (n+1)}

open Theta.Positive.Rect.Direct (Pair)
open Theta.Positive.Rect.Tuple (send)
open Theta.Direct.Grid.Fibres.Square (along)
open Tamsamani.Fibres (through)
open Theta.Positive.Unital.Extension.Pin (pair_cases)
open Recursive.Essential (pair)
open Theta.Positive.Outer.Action (hom)

open Theta.Positive.Rect (multi)
open Theta.Positive.Outer.DK (onHom sends)

structure Map {n} {P Q : Pre (theta n)} {X Y : Space.{0} n} (p : Stage P X) (q : Stage Q Y)
    (f : Transform P Q) (g : Hom X Y) where
  mid : Transform p.boxes q.boxes
  commute : p.rect.map.thenMap mid = (f.pull (rho n).toFun).thenMap q.rect.map
  cell : Arrow p.link q.link mid g

def Map.square {n} {P Q : Pre (theta n)} {X Y : Space.{0} n}
    {p : Stage P X} {q : Stage Q Y} {f : Transform P Q} {g : Hom X Y}
    (s : Map p q f g) : Theta.Direct.Grid.Fibres.Square p.rect q.rect :=
  ⟨f,s.mid,s.commute⟩

def induced {n} {P Q : (Theta.Direct.spaces n).Obj} (f : (Theta.Direct.spaces n).Hom P Q) :
    Map (stage P) (stage Q) f ((Theta.Direct.Grid.toSets n).map f) :=
  ⟨_,(Theta.Direct.Grid.Fibres.thetaSquare (X := P) (Y := Q) f).comm,
    Fibres.modelSquare ((Theta.Direct.Grid.restrictGrid n).map f)⟩

namespace Map
variable {p : Stage P X} {q : Stage Q Y} {f : Transform P Q} {g : Hom X Y}
    (s : Map p q f g) (x y : Vertex P)

include s in
theorem lifted :
    s.cell.row.app (lift p x) = lift q (sends (C := theta n) f x) :=
  q.link.chart.obj_one ((Square.atObj s.cell.gridMap _).trans
    ((congrArg (s.mid.val (0,(grid n).pt)).app (lift_value p x)).trans
      ((s.square.designate x).trans (lift_value q _).symm)))

include s in
theorem natural :
    g.app (read p x) = read q (sends (C := theta n) f x) :=
  (s.cell.setMap (dobj p.link.row (lift p x))).trans
    (congrArg q.link.vertex (s.lifted x))

include s in
theorem pair_map :
    (fun i => g.app (pair X (read p x) (read p y) i)) =
      pair Y (read q (sends (C := theta n) f x)) (read q (sends (C := theta n) f y)) :=
  funext (pair_cases (s.natural x) (s.natural y))

def step :
    Map (down p x y) (down q (sends (C := theta n) f x) (sends (C := theta n) f y))
      (onHom (C := theta n) f x y) (through g (s.pair_map x y)) :=
  ⟨_,(s.square.step x y).comm,reindexArrow s.cell (both p x y) (both q _ _)
    (chart_pair p x y) (chart_pair q _ _) (set_pair p x y) (set_pair q _ _)
    (funext (pair_cases (s.lifted x) (s.lifted y))) (s.square.pairs x y) (s.pair_map x y)⟩

end Map

end
end WeakUnits.Tamsamani.Named
