module
public import Geometry.SemisimplicialModels

@[expose] public section

/-! # The marked nerve commutes naturally with the entire row functor -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Sites.MarkedCompletion.Rows (OuterIndex)
open ModelFor.Horizontal
open Cells.Native.Globular (Arrow)
noncomputable section
variable {n : ℕ} {X Y : Source (n+1)}
def horizontalDiagram (X : Source (n+1)) :
    OuterIndexᵒᵖ ⥤ MarkedCompletion.PositiveDiagram n where
  obj m := ⟨_,marks X.val m.unop.val⟩
  map u := face X.val u.unop
  map_id m := face_id X.val m.unop.val
  map_comp u v := (face_comp X.val v.unop u.unop).symm

def nerveDiagram (X : Source (n+1)) :
    (semisimplicial n).obj X ⋙ GlobularCylinder.nerve n ≅ horizontalDiagram X :=
  NatIso.ofComponents (fun m => marked (ModelFor.Horizontal.diagram X.val m.unop.val))
    fun {_ _} u => commute _ _ (face X.val u.unop)

def horizontalMap (p : X ⟶ Y) : horizontalDiagram X ⟶ horizontalDiagram Y where
  app m := pull (Decoding.marked (show Arrow X.val Y.val from p)) m.unop.val
  naturality _ _ u :=
    (ModelFor.Horizontal.natural (X := X.val) (Y := Y.val)
      (Decoding.marked (show Arrow X.val Y.val from p)) u.unop).symm

theorem nerve_natural (p : X ⟶ Y) :
    Functor.whiskerRight ((semisimplicial n).map p) (GlobularCylinder.nerve n) ≫
      (nerveDiagram Y).hom = (nerveDiagram X).hom ≫ horizontalMap p := by
  apply NatTrans.ext
  funext m
  exact commute (ModelFor.Horizontal.diagram X.val m.unop.val)
    (ModelFor.Horizontal.diagram Y.val m.unop.val)
    (pull (Decoding.marked (show Arrow X.val Y.val from p)) m.unop.val)

end
end WeakUnits.Geometry.GlobularRows
