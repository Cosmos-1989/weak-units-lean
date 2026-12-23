module
public import WeakUnits.TupleFibrant
public import WeakUnits.EquivalenceOnFibres

@[expose] public section

/-! # Functoriality of the inner presheaves on tuples and invariance of their fibres -/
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

variable (p : Transform Y Z)

def send (z : Points Y a) : Points Z a := fun j => (p.val (0,C.pt)).app (z j)

def atPoints (x : C.Obj) (a : Nat) :
    Map (pi (fun _ : Fin (a+1) => Y.obj (0,x))) (pi (fun _ : Fin (a+1) => Z.obj (0,x))) :=
  Pasting.Families.map (fun _ => p.val (0,x))

theorem coords_square (x : C.Obj) (t : (Y.obj (a,x)).obj n) :
    (coords Z a x).app ((p.val (a,x)).app t) = (atPoints p x a).app ((coords Y a x).app t) :=
  funext fun j => (p.natural (x := (0,x)) (y := (a,x)) (Arrow.pick j,C.unit x) t).symm

theorem points_square (x : C.Obj) (z : Points Y a) :
    (atPoints p x a).app (place Y x z) = place Z x (send p z) :=
  funext fun j => (laneMap p 0).natural (C.last x) (z j)

def induced (z : Points Y a) : Transform (fibre Y z) (fibre Z (send p z)) where
  val x := Pasting.Over.map (f := p.val (a,x)) (g := atPoints p x a)
    (coords Y a x) (coords Z a x) (coords_square p x) (points_square p x z)
  natural f t := Subtype.ext ((laneMap p a).natural f t.val)

theorem induced_equiv (k : InjectiveFibrant Y) (l : InjectiveFibrant Z)
    (w : ∀ t, HEquiv (p.val t)) (z : Points Y a) (x) :
    HEquiv ((induced p z).val x) :=
  Pasting.Over.equiv _ _ (coords_square p x) (points_square p x z)
    (coordinates_kan k a x) (coordinates_kan l a x)
    (Pasting.Families.kan (fun _ => object_kan k (0,x)))
    (Pasting.Families.kan (fun _ => object_kan l (0,x)))
    (w (a,x)) (Pasting.Families.equiv (f := fun _ : Fin (a+1) => p.val (0,x))
      (fun _ => w _) (fun _ => object_kan k _) (fun _ => object_kan l _))

theorem induced_id (z : Points Y a) :
    induced (Transform.id Y) z = Transform.id (fibre Y z) := rfl

theorem induced_comp {T : Pre (delta C)} (q : Transform Z T) (z : Points Y a) :
    induced (p.thenMap q) z = (induced p z).thenMap (induced q (send p z)) := rfl

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
