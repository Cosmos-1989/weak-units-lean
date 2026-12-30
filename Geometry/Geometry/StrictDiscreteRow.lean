module
public import Geometry.StrictRowFibre
public import WeakUnits.RowZeroCoproduct

@[expose] public section

/-! # The actual vertex inclusions exhibit a coproduct of terminal strict models -/
namespace WeakUnits.Geometry.GlobularRows.DiscreteRow
open CategoryTheory Limits Theta Theta.Positive Cells.Native
open StrictProducts (Source obj)
open GlobularRows.Spine (level)
open Cells.Native.Globular (Arrow)
open ModelFor.Horizontal (root alongFace)
open ModelFor.Endpoints (hom name inc)
open Unital.Blocks (pick)
noncomputable section
variable {n : ℕ} {A : Cells.Layer (Cells.initial (n+1))} {W : Tower (n+1) A.next n}
    {h : 0 < n+1} (r : (Tower.step h A W).Recursive)
    {T : Source n}
open Ends (row)
abbrev points : A.X PUnit.unit → Source n := fun _ => Terminal.one n

def cofan : Cofan (points (A := A)) :=
  Cofan.mk (row r 0) (fun x => ModelFor.Endpoints.name r (J.singleton n) x)

def discrete : IsColimit (cofan r) :=
  Cofan.IsColimit.mk _ (fun S => ModelFor.DiscreteRow.desc r (U := S.pt.val) S.inj)
    (fun S x => ModelFor.DiscreteRow.restriction r (U := S.pt.val) S.inj x)
    (fun S _ e => ModelFor.DiscreteRow.joint r (U := S.pt.val)
      (fun x => (e x).trans (ModelFor.DiscreteRow.restriction r (U := S.pt.val) S.inj x).symm))

end
end WeakUnits.Geometry.GlobularRows.DiscreteRow
