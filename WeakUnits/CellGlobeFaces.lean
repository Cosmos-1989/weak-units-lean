module
public import WeakUnits.CellGlobe

@[expose] public section

/-! # The two boundary values of a cell in each strict nerve -/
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

theorem edge₁ (f : StrictMap A B) (w : (objects A.O).Ends) (i : Bool) :
    (on₀ f).app (side₁ A w i) = side₁ B ((onObjects f.obj).next.map w) i := by
  cases i <;> rfl

theorem faces₁ (A : Four.{0}) (t : Total A.one) (i : Bool) :
    (nerve₁ A).res (border₁.sides.face i) (cell₁ A t) = inc₀ A (side₁ A t.1 i) := by
  cases i <;> exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

theorem edge₂ (f : StrictMap A B) (w : A.one.Ends) (i : Bool) :
    (on₁ f).app (side₂ A w i) = side₂ B (f.one.next.map w) i := by
  cases i <;> exact disk₁ f ⟨_,_⟩

theorem faces₂ (A : Four.{0}) (t : Total A.two) (i : Bool) :
    (nerve₂ A).res (border₂.sides.face i) (cell₂ A t) = inc₁ A (side₂ A t.1 i) := by
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro t0
  obtain rfl : t0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  cases i <;> exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

theorem edge₃ (f : StrictMap A B) (w : A.two.Ends) (i : Bool) :
    (on₂ f).app (side₃ A w i) = side₃ B (f.two.next.map w) i := by
  cases i <;> exact disk₂ f ⟨_,_⟩

theorem faces₃ (A : Four.{0}) (t : Total A.three) (i : Bool) :
    (nerve₃ A).res (border₃.sides.face i) (cell₃ A t) = inc₂ A (side₃ A t.1 i) := by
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
  cases i <;> exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

theorem edge₄ (f : StrictMap A B) (w : A.three.Ends) (i : Bool) :
    (on₃ f).app (side₄ A w i) = side₄ B (f.three.next.map w) i := by
  cases i <;> exact disk₃ f ⟨_,_⟩

theorem faces₄ (A : Four.{0}) (t : Total A.four) (i : Bool) :
    (nerve₄ A).res (border₄.sides.face i) (cell₄ A t) = inc₃ A (side₄ A t.1 i) := by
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
  cases i <;> exact Native.String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)

end CellLevel

end
end WeakUnits.Theta.Indexed
