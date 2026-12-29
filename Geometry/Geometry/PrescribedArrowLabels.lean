module
public import Geometry.RecursiveMapTheorem
public import WeakUnits.RecursiveAssignments

@[expose] public section

/-! # A necessary and sufficient test on labels for simultaneous exact arrow images -/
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

namespace Exact
open Cells.Native.Globular.Realized (Assigned lift entry ByLabels computed preferred
  preferred_labels Normal Choices by_labels)
open MG.Edges (Admissible Prescribes localized)
variable {P : Chosen n}

variable (M : Assigned P)

def Extends := ∃ T : Lift P, Prescribes T M

theorem test (T : Lift P) : Admissible T M ↔ ByLabels M := by
  constructor
  · intro h A B f
    exact (labels T f (entry M f)).mp (h (a := A) (b := B) f)
  intro h A B f
  exact (labels T (A := A) (B := B) f (entry M (A := A) (B := B) f)).mpr (h f)

theorem criterion : Extends M ↔ ByLabels M :=
  (MG.Edges.criterion (lift P) M).trans (test M (lift P))

theorem all_choices (q : Choices P) (u : Normal P q) :
    Extends (computed q u) :=
  (criterion _).mpr (by_labels q u)

theorem preferred_extends (P : Chosen n) : Extends (preferred P) :=
  (criterion _).mpr (preferred_labels P)

def exactLift (h : ByLabels M) : Lift P := ((criterion M).mpr h).choose

theorem exact_image (h : ByLabels M) (f : Arrow A B) :
    (exactLift M h).image (a := A) (b := B) f =
      point (MG.globular_ids n) (a := target P A) (b := target P B) (entry M f) :=
  ((criterion M).mpr h).choose_spec (a := A) (b := B) f

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
