module
public import Geometry.ZeroLocalizedPoints
public import Geometry.DiscreteLargeSpace

@[expose] public section

/-! # The realized localized mapping spaces of zero-towers are homotopy discrete -/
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

open Large.Charts (disc discreteHomeo)
open Bisimplicial.SegalFibre (Detected detect)
open scoped Topology Topology.Homotopy

abbrev domain (A B : Model 0) := ULift.{1} (Arrow A B)

abbrev HomSpace (A B : Model 0) := Large.space (MG.maps (units 0) A B)

def send (A B : Model 0) :
    Tamsamani.Hom (Large.Charts.constant (domain A B)) (MG.maps (units 0) A B) :=
  (TupleFrame.leave (Tamsamani.Zero.pointwise (Arrow A B))).comp (vertices A B)

theorem detected (A B : Model 0) : Detected (Large.induced (send A B)) := by
  have r : Invertible (TupleFrame.leave (Tamsamani.Zero.pointwise (Arrow A B))) :=
    ⟨TupleFrame.enter _,.refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect (r.comp (localized_points A B))

def equiv (A B : Model 0) : ContinuousMap.HomotopyEquiv (disc (domain A B)) (HomSpace A B) :=
  (discreteHomeo _).symm.toHomotopyEquiv.trans (detected A B).realized.choose

theorem value_at {A B : Model 0} (f : Arrow A B) :
    (equiv A B).toFun (ULift.up f) =
      Large.Charts.vertex (MG.maps (units 0) A B) (point (units 0) (a := A) (b := B) f) := by
  change (detected A B).realized.choose.toFun _ = _
  rw [(detected A B).realized.choose_spec]
  exact Large.Charts.naturality (send A B) (n := 0) (ULift.up f) _

theorem vanishing (A B : Model 0) (x : HomSpace A B) (n : ℕ) :
    Subsingleton (π_ (n+1) (HomSpace A B) x) := by
  let E := (equiv A B).symm
  have := ComponentsOfSpace.discrete_group (disc (domain A B)) (Fin (n+1)) (E.toFun x)
  exact ⟨fun _ _ => (Based.bijective (Fin (n+1)) E x).injective (Subsingleton.elim _ _)⟩

end Zero
end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
