module
public import Geometry.OuterStrictRowsTheorem
public import WeakUnits.RowModelExpression

@[expose] public section

/-! # The strict row construction as a functor on the whole source category -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Sites.MarkedCompletion.Rows (OuterIndex)
open ModelFor.Horizontal
open Cells.Native.Globular (Arrow)
noncomputable section
variable {n : ℕ} {X Y : Source (n+1)}
def diagramOf (X : Source (n+1)) : OuterIndexᵒᵖ ⥤ Source n where
  obj m := object (ModelFor.Horizontal.diagram X.val m.unop.val)
  map u := alongFace X.val u.unop
  map_id m := id_face X.val m.unop.val
  map_comp u v := (comp_face X.val v.unop u.unop).symm

def mapOf (p : X ⟶ Y) : diagramOf X ⟶ diagramOf Y where
  app m := action (show Arrow X.val Y.val from p) m.unop.val
  naturality _ _ u := (interchange (show Arrow X.val Y.val from p) u.unop).symm

def semisimplicial (n : ℕ) : Source (n+1) ⥤ OuterIndexᵒᵖ ⥤ Source n where
  obj := diagramOf
  map := mapOf
  map_id X := NatTrans.ext (funext fun m => action_id X.val m.unop.val)
  map_comp {X Y Z} p q := NatTrans.ext (funext fun m =>
    (action_comp (show Arrow X.val Y.val from p) (show Arrow Y.val Z.val from q) m.unop.val).symm)

section
variable {L : Cells.Layer (Cells.initial (n+1))} {V : Tower (n+1) L.next n} {j : 0 < n+1}
    (r : (Tower.step j L V).Recursive)

theorem refl_square {P Q : Source n} (u v : P ⟶ Q) (e : u = v) :
    u ≫ (Iso.refl Q).hom = (Iso.refl P).hom ≫ v :=
  (Category.comp_id u).trans (e.trans (Category.id_comp v).symm)

def expression : (semisimplicial n).obj ⟨root r⟩ ≅ strictRows r (by omega) PUnit.unit :=
  NatIso.ofComponents (F := (semisimplicial n).obj ⟨root r⟩)
    (G := strictRows r (by omega) PUnit.unit) (fun _ => Iso.refl _) fun {x y} u =>
    refl_square (P := object (ModelFor.Horizontal.diagram (root r) x.unop.val))
      (Q := object (ModelFor.Horizontal.diagram (root r) y.unop.val))
      _ _ (root_face r (l := y.unop.val) (m := x.unop.val) u.unop)

end

end
end WeakUnits.Geometry.GlobularRows
