module
public import WeakUnits.RowBoundaryLift
public import WeakUnits.RowVertices

@[expose] public section

/-! # The inner presheaf on a fixed tuple of objects -/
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

abbrev Points (Y : Pre (delta C)) (a : Nat) := Fin (a+1) → (Y.obj (0,C.pt)).obj 0
abbrev coords (Y : Pre (delta C)) (a : Nat) (x) :=
  Prolong.Fixed.vertices (rows Y) a x

def entry (Y : Pre (delta C)) (x : C.Obj) (z : (Y.obj (0,C.pt)).obj 0) :=
  ((lane Y 0).act (C.last x)).app z

def place (Y : Pre (delta C)) (x : C.Obj) (z : Points Y a) :
    (pi (fun _ : Fin (a+1) => Y.obj (0,x))).obj 0 := fun i => entry Y x (z i)

abbrev fixed (Y : Pre (delta C)) (z : Points Y a) (x : C.Obj) :=
  Pasting.Arc.fibre (coords Y a x) (place Y x z)

variable {z : Points Y a}

theorem fixed_iff {x} {t : (Y.obj (a,x)).obj n} :
    (fixed Y z x).has t ↔ ∀ j, ((atVertex Y j).val x).app t =
      (Y.obj (0,x)).constant (entry Y x (z j)) n :=
  ⟨fun h i => congrFun h i,fun h => funext h⟩

theorem entry_natural (f : C.hom x y) (z : (Y.obj (0,C.pt)).obj 0) :
    ((lane Y 0).act f).app (entry Y y z) = entry Y x z :=
  ((lane Y 0).comp f (C.last y) z).trans
    (congrArg (fun g => ((lane Y 0).act (x := x) (y := C.pt) g).app z) (C.unique _))

def fibre (Y : Pre (delta C)) (z : Points Y a) : Pre C where
  obj x := (fixed Y z x).toSimp
  act {x _} f :=
    { app := fun t => ⟨((lane Y a).act f).app t.val, fixed_iff.mpr fun i =>
        ((atVertex Y i).natural f t.val).trans
          ((congrArg ((lane Y 0).act f).app (fixed_iff.mp t.property i)).trans
            ((((lane Y 0).act f).natural (Arrow.drop _) _).trans
              (congrArg (fun v => (Y.obj (0,x)).constant v _) (entry_natural f _))))⟩
      natural := fun u t => Subtype.ext (((lane Y a).act f).natural u t.val) }
  ident t := Subtype.ext ((lane Y a).ident t.val)
  comp f g t := Subtype.ext ((lane Y a).comp f g t.val)

def forget (Y : Pre (delta C)) (z : Points Y a) : Transform (fibre Y z) (lane Y a) where
  val x := (fixed Y z x).incl
  natural _ _ := rfl

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
