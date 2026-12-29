module
public import Geometry.ZeroRealizedClasses
public import WeakUnits.GroundedTargets

@[expose] public section

/-! # Strict functions, components and higher homotopy at the discrete base of Definition 7.1 -/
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

theorem definition_7_1 (A B : Model 0) :
    Rezk.Kan.RelativeIso Ground.forget ∧
    Ordinary.LocalizedInverses Ground.realization Ground.choose ∧
    Invertible (vertices A B) ∧
    (∃ e : ZerothHomotopy (HomSpace A B) ≃ₜ functions A B,
      ∀ f : Arrow A B, e (.mk (representative f)) = ULift.up (Ground.underlying f)) ∧
    (∀ x : HomSpace A B, ContractibleSpace (pathComponent x) ∧
      ∀ n : ℕ, Subsingleton (π_ (n+1) (HomSpace A B) x)) ∧
    (∀ f : Arrow A B, f.read.DK ↔ Function.Bijective (Ground.underlying f)) :=
  ⟨Ground.iso,Ground.inverses,localized_points A B,⟨classes A B,class_of⟩,
    fun x => ⟨components A B x,vanishing A B x⟩,fun f => Ground.weak f⟩

theorem same_four :
    let P := Ground.targets 4
    let M := preferred P
    let T := exactLift M (preferred_labels P)
    Invertible T.sent ∧ MG.DK T.sent ∧ Prescribes T M ∧
    Invertible (toSets M (preferred_labels P)) ∧
    ∀ A B : Model 4, Bisimplicial.SegalFibre.Detected (compareMap M (preferred_labels P) A B) :=
  recursive_comparison

end Zero
end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
