module
public import Geometry.ZeroRealizedFunctions
public import Geometry.DiscreteComponentContraction

@[expose] public section

/-! # The component homeomorphism sends each strict arrow to its underlying function -/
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

open scoped Topology Topology.Homotopy
open Large.Charts (disc)

def functions (A B : Model 0) :=
  disc (ULift.{1} (Ground.carrier A → Ground.carrier B))

instance (A B : Model 0) : DiscreteTopology (functions A B) := ⟨rfl⟩

def underlying (A B : Model 0) : disc (domain A B) ≃ₜ functions A B where
  toFun f := ULift.up (Ground.underlying f.down)
  invFun g := ULift.up (Ground.full (A := A) (B := B) g.down).choose
  left_inv _ := congrArg ULift.up (Ground.faithful (Ground.full (A := A) (B := B) _).choose_spec)
  right_inv g := congrArg ULift.up (Ground.full (A := A) (B := B) g.down).choose_spec
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def classes (A B : Model 0) : ZerothHomotopy (HomSpace A B) ≃ₜ functions A B :=
  (Based.Discrete.classes (equiv A B)).trans (underlying A B)

def representative {A B : Model 0} (f : Arrow A B) : HomSpace A B :=
  Large.Charts.vertex (MG.maps (units 0) A B) (point (units 0) (a := A) (b := B) f)

theorem class_of {A B : Model 0} (f : Arrow A B) :
    classes A B (.mk (representative f)) = ULift.up (Ground.underlying f) := by
  have r : (equiv A B).toFun (ULift.up f) = representative f := value_at f
  rw [← r]
  exact congrArg (underlying A B) (Based.Discrete.section_eq (equiv A B) (ULift.up f))

theorem components (A B : Model 0) (x : HomSpace A B) : ContractibleSpace (pathComponent x) :=
  Based.Discrete.contractible (equiv A B) x

end Zero
end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
