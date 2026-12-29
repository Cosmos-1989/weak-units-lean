module
public import WeakUnits.DiagonalRoute
public import WeakUnits.TupleComparison
public import WeakUnits.MoveTuples

@[expose] public section

/-! # Fibres of tuples after an arbitrary change of the inner site -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}
open Pasting (Arrow Map)

namespace Tuples
variable (F : Index V W) {X : Pre (delta C)} {Y : Pre (delta D)}
  (p : Transform (descend F X) Y) {a : Nat}
open Tuple (coords atPoints)

def points (z : Tuple.Points X a) : Tuple.Points Y a :=
  fun j => (p.val (0,D.pt)).app (Tuple.entry X (F.obj D.pt) (z j))

theorem vertices (t : D.Obj) (u : (X.obj (a,F.obj t)).obj n) :
    (coords Y a t).app ((p.val (a,t)).app u) =
      (atPoints p t a).app ((coords X a (F.obj t)).app u) := by
  refine funext fun j => ?_
  have e := p.natural (x := (0,t)) (y := (a,t)) (Arrow.pick j,D.unit t) u
  change ((p.val (0,t)).app ((X.act (x := (0,F.obj t)) (y := (a,F.obj t))
    (Arrow.pick j,F.map (D.unit t))).app u)) = _ at e
  rw [F.ident t] at e
  exact e.symm

theorem chosen (t : D.Obj) (z : Tuple.Points X a) :
    (atPoints p t a).app (Tuple.place X (F.obj t) z) = Tuple.place Y t (points F p z) := by
  refine funext fun j => ?_
  exact (congrArg (p.val (0,t)).app (Tuple.entry_natural (F.map (D.last t)) (z j)).symm).trans
    ((laneMap p 0).natural (D.last t) _)

def compare (z : Tuple.Points X a) : Transform ((Tuple.fibre X z).pull F.toFun) (Tuple.fibre Y (points F p z)) where
  val t := Pasting.Over.map (f := p.val (a,t)) (g := atPoints p t a)
    (coords X a (F.obj t)) (coords Y a t) (vertices F p t) (chosen F p t z)
  natural f v := Subtype.ext ((laneMap p a).natural f v.val)

end Tuples

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
