module
public import WeakUnits.CellLevel
public import WeakUnits.NativeDiskMaps

@[expose] public section

/-! # The globular inclusions of strict cells through height four -/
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

def cell₁ (A : Four.{0}) (t : Total A.one) : (nerve₁ A).obj (peak 1) :=
  bead (N := constant A.one (site 0)) (x := (theta 0).pt) t.2

def cell₂ (A : Four.{0}) (t : Total A.two) : (nerve₂ A).obj (peak 2) :=
  bead (N := grow (by decide) (constant A.two (site 0)))
    (bead (N := constant A.two (site 0)) (x := (theta 0).pt) t.2)

def cell₃ (A : Four.{0}) (t : Total A.three) : (nerve₃ A).obj (peak 3) :=
  bead (N := AtThree.first A) (bead (N := AtThree.middle A)
    (bead (N := AtThree.last A) (x := (theta 0).pt) t.2))

abbrev cell₄ (A : Four.{0}) (t : Total A.four) : (nerve₄ A).obj (peak 4) :=
  FourNerve.j₄ A t.2

def side₁ (A : Four.{0}) (w : (objects A.O).Ends) (i : Bool) : (nerve₀ A).obj (peak 0) :=
  if i then w.tgt else w.src

theorem disk₁ (f : StrictMap A B) (t : Total A.one) :
    (on₁ f).app (cell₁ A t) = cell₁ B (move f.one t) := by
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro t0
  obtain rfl : t0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  rfl

def side₂ (A : Four.{0}) (w : A.one.Ends) (i : Bool) : (nerve₁ A).obj (peak 1) :=
  cell₁ A ⟨w.wall,if i then w.tgt else w.src⟩

theorem disk₂ (f : StrictMap A B) (t : Total A.two) :
    (on₂ f).app (cell₂ A t) = cell₂ B (move f.two t) := by
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro t0
  obtain rfl : t0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro t1
  obtain rfl : t1 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  rfl

def side₃ (A : Four.{0}) (w : A.two.Ends) (i : Bool) : (nerve₂ A).obj (peak 2) :=
  cell₂ A ⟨w.wall,if i then w.tgt else w.src⟩

theorem disk₃ (f : StrictMap A B) (t : Total A.three) :
    (on₃ f).app (cell₃ A t) = cell₃ B (move f.three t) := by
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro t0
  obtain rfl : t0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro t1
  obtain rfl : t1 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro t2
  obtain rfl : t2 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  rfl

def side₄ (A : Four.{0}) (w : A.three.Ends) (i : Bool) : (nerve₃ A).obj (peak 3) :=
  cell₃ A ⟨w.wall,if i then w.tgt else w.src⟩

theorem disk₄ (f : StrictMap A B) (t : Total A.four) :
    (on₄ f).app (cell₄ A t) = cell₄ B (move f.four t) := FourNerve.disk₄ f t.2

end CellLevel

end
end WeakUnits.Theta.Indexed
