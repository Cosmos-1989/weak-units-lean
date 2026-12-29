module
public import Geometry.ExactGeometricMap

@[expose] public section

/-! # The prescribed arrow comparison survives discretization -/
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

open Cells.Native.Globular.Realized (toDiscrete discrete_equivalence)
variable {P : Chosen 4} (M : Assigned P) (h : ByLabels M)

def toSets := (exactLift M h).sent.comp (CSS.induced toDiscrete)

theorem object_value (A : Model 4) :
    (toSets M h).app (vertex A) =
      MG.objectOf (MG.tam_ids 4) (toDiscrete.obj (target P A)) :=
  (congrArg (fun x => (CSS.induced toDiscrete).app (p := MG.obj) (k := 0) x)
    ((exactLift M h).on_objects A)).trans (MG.on_objects _ _ _ _)

theorem arrow_value {A B : Model 4} (f : Arrow A B) :
    (toSets M h).app (p := MG.edge) (k := 0)
      (point (units 4) (a := A) (b := B) f).val =
      (point (MG.tam_ids 4) (a := toDiscrete.obj (target P A)) (b := toDiscrete.obj (target P B))
        (toDiscrete.map (a := target P A) (b := target P B) (entry M f))).val :=
  (congrArg (fun x => (CSS.induced toDiscrete).app (p := MG.edge) (k := 0) x)
    (on_arrow M h f)).trans
      (congrArg Subtype.val (MG.action_point toDiscrete (MG.globular_ids 4)
        (MG.tam_ids 4) (x := target P A) (y := target P B) (entry M f) 0))

theorem corollary_15_2 :
    Invertible (toSets M h) ∧ MG.DK (toSets M h) ∧
    Homotopic (toSets M h) (CSS.induced (Cells.Native.Globular.toSets 4)) ∧
    (∀ A : Model 4, (toSets M h).app (vertex A) =
      MG.objectOf (MG.tam_ids 4) (toDiscrete.obj (target P A))) ∧
    ∀ {A B : Model 4} (f : Arrow A B), (toSets M h).app (p := MG.edge) (k := 0)
      (point (units 4) (a := A) (b := B) f).val =
      (point (MG.tam_ids 4) (a := toDiscrete.obj (target P A)) (b := toDiscrete.obj (target P B))
        (toDiscrete.map (a := target P A) (b := target P B) (entry M f))).val := by
  have u := (equivalence M h).1.comp discrete_equivalence
  refine ⟨u,MG.dk (CSS.isComplete _) (CSS.isComplete _) u,?_,object_value M h,arrow_value M h⟩
  have r := (exactLift M h).compatible.symm.post (CSS.induced toDiscrete)
  rw [← CSS.compose] at r
  exact r

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
