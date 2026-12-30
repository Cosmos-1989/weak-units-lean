module
public import Geometry.EnrichedDiagramSpan
public import WeakUnits.InducingPureMaps
public import WeakUnits.CellwiseSection

@[expose] public section

/-! # The strict realization unit restricted to the original pure site -/
namespace WeakUnits.Geometry.Sites.Diagrams.Free.Standard
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Cells Cells.Native Cells.Native.Levels
open Categories (Base weak)
open Theta.Indexed (ComponentComparison InducesLabel recognition_iff)
open CategoryTheory.ObjectProperty (homMk)
noncomputable section
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure}
abbrev Source := Base Algebraic.source

def toModels : Base Rewriting.Construction.Tower.Replacement.models ⥤ ThetaModels where
  obj A := ⟨⟨simplicial A.val.val, ((theta_description 4).objects _).mpr A.val.property⟩⟩
  map f := homMk (transform f)
  map_id _ := rfl
  map_comp _ _ := rfl

def realization := Categories.functor Algebraic.realize.toFun ⋙ toModels

def insertion (A : Source) : (forget ⋙ Free.nerve).obj A ⟶ (realization ⋙ toPure).obj A :=
  positiveMap ((Realization.insert (FourNerve.marks A.val.val)).pull (PureSite.incl 4))

def unit : forget ⋙ Free.nerve ⟶ realization ⋙ toPure where
  app := insertion
  naturality := by
    intro A B f
    exact congrArg (fun t => positiveMap (t.pull (PureSite.incl 4)))
      (Realization.natural (FourNerve.marked f.property)).symm

variable (A : J ⥤ Source) (X : J ⥤ ThetaModels)

def compare (f : A ⋙ realization ⟶ X) : Diagrams.pureNerve A ⟶ commonTarget X :=
  CategoryTheory.Functor.whiskerLeft A unit ≫ CategoryTheory.Functor.whiskerRight f toPure ≫
    commonUnit X

end
end WeakUnits.Geometry.Sites.Diagrams.Free.Standard
