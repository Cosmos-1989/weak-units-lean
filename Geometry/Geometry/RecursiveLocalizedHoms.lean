module
public import Geometry.RecursiveImageMaps

@[expose] public section

/-! # Homotopy groups of the comparison into recursive mapping complexes -/
namespace WeakUnits.Geometry.Localization.VertexTracks
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Ordinary (Relative RelFun)
open Bisimplicial.Ho (horizontal asEdge rawObject)
open Rectangular (hor diag embed vertical)
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk homMk_comp_homMk)
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1}
open MG (Ids Object)
open MG.Vertices (Transport)
open Rezk (WeakLaws)
open Bisimplicial.Ho (actual reps)
open Cells.Native.Globular (Model Arrow Display)
open Cells.Native.Globular.Realized (Chosen recursiveTargets target Lift)
open Theta.Positive (Related Theory)
open Theta.Positive.Rect.Multi (truncated)
variable {n : ℕ} {A B : Model n}
namespace Models

open Bisimplicial.SegalFibre (Detected)

abbrev source (A B : Model n) :=
  Large.nerve (MG.maps (Cells.Native.Globular.identities n) A B)

def induced {P : Chosen n} (T : Lift P) (A B : Model n) :
    source A B ⟶ Enrichment.complex (target P A) (target P B) :=
  Large.induced ((read T A B).comp (TupleFrame.enter _))

theorem induced_equivalence {P : Chosen 4} (T : Lift P) (A B : Model 4) :
    Detected (induced T A B) := by
  have j : Invertible (TupleFrame.enter (actualMaps P A B)) :=
    ⟨TupleFrame.leave _, .refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect ((equivalent T A B).comp j)

theorem value {P : Chosen n} (T : Lift P) (f : Arrow A B) :
    ((induced T A B).app (op ⦋0⦌) (point (Cells.Native.Globular.identities n)
      (a := A) (b := B) f)).down = (map T f).plain :=
  (Theta.Transform.plain_forget _).symm

end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
