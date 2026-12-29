module
public import Geometry.ExactRecursiveTheorem
public import WeakUnits.DiscreteRealizationMaps

@[expose] public section

/-! # Ordinary functions compute the entire localized mapping space at dimension zero -/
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

open Cells.Native.Globular
open Cells.Native.Globular.Ground (display assignment)
namespace Zero

def comparison := exactLift assignment Ground.labels

theorem equivalence : Invertible comparison.sent ∧ MG.DK comparison.sent :=
  ⟨comparison.invertible Ground.marked_inverses.infinity,
   comparison.dk Ground.marked_inverses.infinity⟩

theorem discrete_maps (A B : Model 0) : Invertible (constant assignment A B) :=
  Basis.hom_equiv (Pasting.HEquiv.of_iso (Ground.functions A B))

theorem localized_points (A B : Model 0) : Invertible (vertices A B) := by
  have e := comparison.mapping Ground.marked_inverses.infinity A B
  apply e.cancel_right
  rw [show (vertices A B).comp (comparison.action A B) = _ from
    boundary assignment Ground.labels A B]
  exact (discrete_maps A B).comp (enter_equiv display A B)

theorem exact_hom (A B : Model 0) : Invertible (hom assignment Ground.labels A B) := by
  apply (localized_points A B).cancel_left
  rw [on_strict]
  exact discrete_maps A B

end Zero
end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
