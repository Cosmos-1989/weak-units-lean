module
public import WeakUnits.TupleComparison
public import WeakUnits.VerticalEvaluation
public import WeakUnits.ProductComponents
public import WeakUnits.EquivalenceSpan

@[expose] public section

/-! # The diagram of lifts of a path of tuples -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)

namespace Tuple
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Pasting (discrete)
open Cartesian (prod)
variable {Y Z : Pre (delta C)} {A B L : Pre C} {a b d : Nat}


open Prolong (lattice)
open Prolong.Full (rows)
open Prolong.Fixed (vertices_kan)
open Pasting.Families (pi)

variable {z : Points Y a} {u : Points Z a}

open Pasting.PathObject (ev paths walk path endOn end_equiv)
open Pasting.Arc (atEnd)
variable (Y : Pre (delta C)) (s : Fin (a+1) → (Y.obj (0,C.pt)).obj 1)

def endsAt (i : Fin 2) : Points Y a := fun j => atEnd (s j) i

abbrev listAt (Y : Pre (delta C)) (a : Nat) (x : C.Obj) :=
  pi (fun _ : Fin (a+1) => Y.obj (0,x))

abbrev moveList (Y : Pre (delta C)) (a : Nat) (f : C.hom x y) :
    Map (listAt Y a y) (listAt Y a x) :=
  Pasting.Families.map (fun _ => (lane Y 0).act f)

def lineAt (x : C.Obj) : (listAt Y a x).obj 1 :=
  fun j => ((lane Y 0).act (C.last x)).app (s j)

theorem line_natural (f : C.hom x y) :
    (moveList Y a f).app (lineAt Y s y) = lineAt Y s x :=
  funext fun j => ((lane Y 0).comp f (C.last y) (s j)).trans
    (congrArg (fun g => ((lane Y 0).act (x := x) (y := C.pt) g).app (s j)) (C.unique _))

theorem path_natural (f : C.hom x y) :
    (paths (moveList Y a f)).app (walk (lineAt Y s y)) = walk (lineAt Y s x) :=
  Map.ext fun t => ((moveList Y a f).natural t.1 _).trans
    (congrArg ((listAt Y a x).act t.1) (line_natural Y s f))

theorem coords_move (f : C.hom x y) (t : (Y.obj (a,y)).obj n) :
    (coords Y a x).app (((lane Y a).act f).app t) =
      (moveList Y a f).app ((coords Y a y).app t) :=
  funext fun i => (atVertex Y i).natural f t

def pathsOver : Pre C where
  obj x := (Pasting.Arc.fibre (paths (coords Y a x)) (walk (lineAt Y s x))).toSimp
  act f := Pasting.Over.map (f := paths ((lane Y a).act f)) (g := paths (moveList Y a f))
    (paths (coords Y a _)) (paths (coords Y a _))
    (fun t => Map.ext fun z => coords_move Y f (t.app z)) (path_natural Y s f)
  ident t := Subtype.ext (Map.ext fun z => (lane Y a).ident (t.val.app z))
  comp f g t := Subtype.ext (Map.ext fun z => (lane Y a).comp f g (t.val.app z))

theorem endsAt_eq (i : Fin 2) (x : C.Obj) :
    (ev _ i).app (walk (lineAt Y s x)) = place Y x (endsAt Y s i) :=
  funext fun j => (((lane Y 0).act (C.last x)).natural (Arrow.pick i) (s j)).symm

def arrive (i : Fin 2) : Transform (pathsOver Y s) (fibre Y (endsAt Y s i)) where
  val x := endOn (coords Y a x) i (endsAt_eq Y s i x)
  natural _ _ := Subtype.ext rfl

theorem arrive_equiv (k : InjectiveFibrant Y) (i : Fin 2) (x) :
    HEquiv ((arrive Y s i).val x) :=
  end_equiv _ (coordinates_kan k a x) i (endsAt_eq Y s i x)

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
