module
public import WeakUnits.RowCorners

@[expose] public section

/-! # An isomorphism of string diagrams induced by the small counit -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Unital.Extension (fromPoint)
open Unital.Extension.Pin (unitStep)
open Pasting (StringDiagram)

open Unital.Extension (node face)
open Unital.Extension.Pin (strings)

def forward (a : Nat) (t : C.Obj) :
    (Unital.Extension.Pin.graph (extended R) (block a t)).Hom (graph R a t) where
  base := (overObject O t).to
  arrow _ := (overArrow O t).to
  left _ z := (corner_square O (a := 1) 0 z).symm
  right _ z := (corner_square O (a := 1) 1 z).symm

theorem corner_back (i : Fin 2) (z : (R.obj (1,t)).obj n) :
    (node (extended R) (block 1 t) i).app ((overArrow O t).inv.app z) =
      (overObject O t).inv.app ((vread R t i).app z) :=
  (overObject O t).one _ ((corner_square O i _).trans
    ((congrArg (vread R t i).app ((overArrow O t).right z)).trans ((overObject O t).right _).symm))

def backward (a : Nat) (t : C.Obj) :
    (graph R a t).Hom (Unital.Extension.Pin.graph (extended R) (block a t)) where
  base := (overObject O t).inv
  arrow _ := (overArrow O t).inv
  left _ z := corner_back O 0 z
  right _ z := corner_back O 1 z

def graphIso (a : Nat) (t : C.Obj) :
    SimpIso (Unital.Extension.Pin.graph (extended R) (block a t)).strings
      (graph R a t).strings where
  to := (forward O a t).map
  inv := (backward O a t).map
  left _ := StringDiagram.Entry.ext (fun _ => (overObject O t).left _) (fun _ => (overArrow O t).left _)
  right _ := StringDiagram.Entry.ext (fun _ => (overObject O t).right _) (fun _ => (overArrow O t).right _)

abbrev boundary (R : Space (lattice C)) := Ran.ground (extended R)

def frame (a : Nat) (t : C.Obj) :
    SimpIso ((boundary R).spans (block a t)).space (graph R a t).strings :=
  (strings _ _).seq (graphIso O a t)

theorem spine_square (a : Nat) (t : C.Obj) :
    ((boundary R).spine (block a t)).map.thenMap (frame O a t).to =
      ((ε R).val (a,t)).thenMap (read R a t) :=
  Map.ext fun z => StringDiagram.Entry.ext (fun i => corner_square O i z)
    (fun j => evaluate_column O j z)

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
