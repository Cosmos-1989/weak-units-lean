module
public import Geometry.ExactHomLift

@[expose] public section

/-! # Comparing mapping complexes with the prescribed values on every strict functor -/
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

variable (M : Assigned P) (h : ByLabels M)

def hom (A B : Model n) := (lift_comparison M h A B).choose

theorem on_strict (A B : Model n) : (vertices A B).comp (hom M h A B) = constant M A B :=
  (lift_comparison M h A B).choose_spec.1

theorem point_value (f : Arrow A B) :
    (hom M h A B).app (p := ()) (k := 0) (point (units n) (a := A) (b := B) f) =
      (entry M f).plain :=
  app_eq (n := 0) (on_strict M h A B) (p := ()) (k := 0) f

theorem commutes (A B : Model n) :
    Homotopic ((hom M h A B).comp (enter P A B)) ((exactLift M h).action A B) :=
  (lift_comparison M h A B).choose_spec.2

theorem compare (T : Lift P) (A B : Model n) :
    Homotopic (hom M h A B) (read T A B) :=
  (enter_equiv P A B).reflect ((commutes M h A B).trans
    (((exactLift M h).action_independent T A B).trans (triangle T A B).symm))

theorem independent_choices (M' : Assigned P) (h' : ByLabels M') (A B : Model n) :
    Homotopic (hom M h A B) (hom M' h' A B) :=
  (compare M h (lift P) A B).trans (compare M' h' (lift P) A B).symm

theorem hom_equivalence {P : Chosen 4} (M : Assigned P) (h : ByLabels M) (A B : Model 4) :
    Invertible (hom M h A B) :=
  (equivalent (lift P) A B).replace (compare M h (lift P) A B).symm

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
