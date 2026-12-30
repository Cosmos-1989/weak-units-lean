module
public import Geometry.ModelForCoproducts
public import Geometry.CylinderRowsTheorem
public import WeakUnits.RowModelHorizontal

@[expose] public section

/-! # The positive outer diagram lifts to a semisimplicial object of lower strict models -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Sites.MarkedCompletion.Rows (OuterIndex)
open Rect.Prolong.Tables (Names MarkedTable entry)
open ModelFor.Rows (row piece face)
noncomputable section
variable {n : ℕ} {I J : Type} (F : J → MarkedCompletion.PositiveDiagram n)
    {q : I → I → J} (D : MarkedTable (MarkedCompletion.Family.tags F) q)
    (U : ∀ i, ModelFor (F i).marking)
def levels : OuterIndexᵒᵖ ⥤ Source n where
  obj m := object (row q U m.unop.val)
  map f := face D U f.unop
  map_id m := ModelFor.Rows.face_id D U m.unop.val
  map_comp f g := (ModelFor.Rows.face_comp D U g.unop f.unop).symm

def nerveLevels : levels F D U ⋙ GlobularCylinder.nerve n ≅
    MarkedCompletion.Rows.source F D :=
  NatIso.ofComponents (fun m => marked (row q U m.unop.val)) fun {_ _} u =>
    commute _ _ (ModelFor.Rows.restrict D u.unop)

def productLimit {m : ℕ} (z : Names I m) :
    IsLimit (fan (piece q U z) (fun i => U (entry q z i))) :=
  universal _ _

def sumColimit (q : I → I → J) (m : ℕ) :
    IsColimit (cofan (fun z : Names I m => piece q U z)) :=
  sumUniversal _

end
end WeakUnits.Geometry.GlobularRows
