module
public import Geometry.TowerPresentationSpaces
public import Geometry.Subdivisions
public import WeakUnits.TowerTableAlternatives
public import WeakUnits.PrimitiveCycle

@[expose] public section

/-! # Planar subdivisions in any tower of free adjoining steps -/
namespace WeakUnits.Geometry.FreeTowers
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Cell PresentationData presentations)
open Theta.Indexed Theta.Indexed.Computads Theta.Indexed.CellLevel
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Native.Levels
open Adjoin
open Cells.Plane Cells.Plane.Panel Cells.Plane.Ports Cells.Plane.Wiring.Address
open Cells.Plane.Tiling
variable {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out)
    (p : Cell (at₂.hi.nerve Y.out))

def tableHomeomorphism :
    displayed p ≃ₜ space (Bar.nerve (tableCategory (tile X Y p))) :=
  homeo (Pasting.Integral.isoOfInverse (tableRead X Y p) (tableWrite X Y p)
    (restore X Y p) (recover X Y p))

def wordHomeomorphism :
    displayed p ≃ₜ displayed (planeWord X Y p) :=
  homeo (Pasting.Integral.isoOfInverse (Term.change (planeNerve X Y).inv p)
    (Term.inverseChange (planeNerve X Y).symm p)
    (Term.strict_unchange (planeNerve X Y).symm p) (Term.strict_rechange (planeNerve X Y).symm p))

theorem lemma_10_1 {m R} (d : Draw (PathCode.widths X.E) (tile X Y p)
    (roots (PathCode.widths X.E) (tile X Y p)) m R) :
    (¬ Reachable R → ContractibleSpace (displayed p)) ∧
    (Reachable R → Nonempty
      (displayed p ≃ₜ space (Bar.nerve (Division.category (tile X Y p))))) := by
  obtain ⟨_,h,k⟩ := tower_columns X Y p d
  refine ⟨fun e => contracted_nerve (h e).some,fun e => ?_⟩
  obtain ⟨f,g,l,r⟩ := vertical_strings (k e)
  exact ⟨(wordHomeomorphism X Y p).trans (homeo (Pasting.Integral.isoOfInverse f g l r))⟩

theorem lemma_10_4 (a : ¬ Y.generator p) (b : number (PathCode.widths X.E) (tile X Y p) ≤ 1) :
    ContractibleSpace (displayed p) :=
  contracted_nerve (tower_small X Y p a b).some

end
end WeakUnits.Geometry.FreeTowers
