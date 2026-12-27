module
public import WeakUnits.LevelCoverage

@[expose] public section

/-! # The two rectangular recognition tests imply coverage on the whole boundary -/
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
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
open Pasting.Arc (Covers Separates Rel Joins Pairs)
open CellLevel

namespace CellLevel
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

open Native.String (bead point)
theorem label₁ {w} (x : A.one.X w) :
    (lab₁ v).app (cell₁ A ⟨w,x⟩) = AtThree.edge (lab₃ v) x := by
  apply congrArg (@(lab₃ v).app (Fold.small Fold.Top.short))
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  refine Native.String.ext ?_ (fun k => Fin.elim0 k)
  intro k e
  obtain rfl := Nat.eq_zero_of_le_zero e
  rfl

theorem label₂ {w} (x : A.two.X w) :
    (lab₂ v).app (cell₂ A ⟨w,x⟩) = AtThree.plane (lab₃ v) x := by
  apply congrArg (@(lab₃ v).app (Fold.small Fold.Top.three))
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  apply heq_of_eq
  refine Native.String.ext ?_ ?_
  · intro i h
    cases i <;> rfl
  intro k
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact heq_of_eq (Native.String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i))

theorem planes (c : AtThree.Coverage v) :
    at₂.CoversCells (Z := Presents.lower₂ Z) (lab₂ v) := by
  intro w y h
  obtain ⟨x,l⟩ := (c.planes_at w).at_value y (Prod.ext
    ((h false).trans (label₁ (v := v) w.src)) ((h true).trans (label₁ (v := v) w.tgt)))
  refine ⟨x,?_⟩
  change Rel (boundaryMap _) y ((lab₂ v).app (cell₂ A ⟨w,x⟩))
  erw [label₂ (v := v) x]
  unfold boundaryMap
  rw [top_boundary]
  exact (FixedCells.fixed l).symm

theorem cubes (c : AtThree.Coverage v) :
    at₃.CoversCells (Z := Presents.lower₃ Z) (lab₃ v) := by
  intro w y h
  obtain ⟨x,l⟩ := (c.cubes_at w).at_value y (Prod.ext
    ((h false).trans (label₂ (v := v) w.src)) ((h true).trans (label₂ (v := v) w.tgt)))
  refine ⟨x,?_⟩
  unfold boundaryMap
  rw [top_boundary]
  exact (FixedCells.fixed l).symm

end CellLevel

end
end WeakUnits.Theta.Indexed
