module
public import Geometry.StrictDiscreteRow
public import WeakUnits.RowFunctorIdentification

@[expose] public section

/-! # The map between recursive hom models is precisely the restriction of the row action -/
namespace WeakUnits.Geometry.GlobularRows.Action
open CategoryTheory Limits Theta Theta.Positive Cells.Native
open StrictProducts (Source obj)
open GlobularRows.Spine (level)
open Cells.Native.Globular (Arrow)
open ModelFor.Horizontal (root alongFace)
open ModelFor.Endpoints (hom name inc)
open Unital.Blocks (pick)
noncomputable section
variable {n : ℕ} {A : Cells.Layer (Cells.initial (n+1))} {W : Tower (n+1) A.next n}
    {h : 0 < n+1} (r : (Tower.step h A W).Recursive) (x y : A.X PUnit.unit)
    {T : Source n} {B : Cells.Layer (Cells.initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
open Ends (row fibre inclusion)
open ModelFor.RowNaturality (objects homMap)
variable (u : (⟨root r⟩ : Source (n+1)) ⟶ ⟨root s⟩)
abbrev image : A.X PUnit.unit → B.X PUnit.unit := objects r s u

def atRow (m : ℕ) : row r m ⟶ row s m :=
  ((semisimplicial n).map u).app (Opposite.op ⟨m⟩)

def onHom : fibre r x y ⟶ fibre s (image r s u x) (image r s u y) :=
  homMap r s u x y

theorem on_vertex :
    (DiscreteRow.cofan r).inj x ≫ atRow r s u 0 = (DiscreteRow.cofan s).inj (image r s u x) :=
  ModelFor.RowNaturality.names r s u x

theorem on_edge :
    Ends.inclusion r x y ≫ atRow r s u 1 =
      onHom r x y s u ≫ Ends.inclusion s (image r s u x) (image r s u y) :=
  ModelFor.RowNaturality.map_inc r s u x y

theorem detects (m : T ⟶ fibre r x y) (p : T ⟶ fibre s (image r s u x) (image r s u y)) :
    p ≫ Ends.inclusion s (image r s u x) (image r s u y) =
        (m ≫ Ends.inclusion r x y) ≫ atRow r s u 1 ↔
      p = m ≫ onHom r x y s u := by
  refine ⟨ModelFor.RowNaturality.unique r s u m p, ?_⟩
  rintro rfl
  exact (ModelFor.RowNaturality.square r s u m).symm

end
end WeakUnits.Geometry.GlobularRows.Action
