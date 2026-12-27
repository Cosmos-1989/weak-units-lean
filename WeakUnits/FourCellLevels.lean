module
public import WeakUnits.CellGlobeFaces

@[expose] public section

/-! # The strict layer over each adjacent pair of pure sites -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
variable {A B D : Four.{0}}
open Bundle (Total move)
open Native.String (bead point)
open Collapse
namespace CellLevel

def at₁ : CellLevel 0 where
  lo := height₀
  hi := height₁
  rim := border₁
  wall A := (objects A.O).Ends
  sig A := (objects A.O).next
  layer A := A.one
  base f := (onObjects f.obj).next
  map f := f.one
  unit _ := rfl
  compose _ _ := rfl
  id_cell _ := rfl
  seq_cell _ _ _ := rfl
  side := fun {A} => side₁ A
  disk := fun {A} => cell₁ A
  face := fun {A} => faces₁ A
  onSide := edge₁
  onDisk := disk₁

def at₂ : CellLevel 1 where
  lo := height₁
  hi := height₂
  rim := border₂
  wall A := A.one.Ends
  sig A := A.one.next
  layer A := A.two
  base f := f.one.next
  map f := f.two
  unit _ := rfl
  compose _ _ := rfl
  id_cell _ := rfl
  seq_cell _ _ _ := rfl
  side := fun {A} => side₂ A
  disk := fun {A} => cell₂ A
  face := fun {A} => faces₂ A
  onSide := edge₂
  onDisk := disk₂

def at₃ : CellLevel 2 where
  lo := height₂
  hi := height₃
  rim := border₃
  wall A := A.two.Ends
  sig A := A.two.next
  layer A := A.three
  base f := f.two.next
  map f := f.three
  unit _ := rfl
  compose _ _ := rfl
  id_cell _ := rfl
  seq_cell _ _ _ := rfl
  side := fun {A} => side₃ A
  disk := fun {A} => cell₃ A
  face := fun {A} => faces₃ A
  onSide := edge₃
  onDisk := disk₃

def at₄ : CellLevel 3 where
  lo := height₃
  hi := height₄
  rim := border₄
  wall A := A.three.Ends
  sig A := A.three.next
  layer A := A.four
  base f := f.three.next
  map f := f.four
  unit _ := rfl
  compose _ _ := rfl
  id_cell _ := rfl
  seq_cell _ _ _ := rfl
  side := fun {A} => side₄ A
  disk := fun {A} => cell₄ A
  face := fun {A} => faces₄ A
  onSide := edge₄
  onDisk := disk₄

end CellLevel

end
end WeakUnits.Theta.Indexed
