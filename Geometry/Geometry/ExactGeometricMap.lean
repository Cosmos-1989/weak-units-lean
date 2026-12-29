module
public import Geometry.ExactHomProducts

@[expose] public section

/-! # The actual comparison of simplicial sets and its geometric realization -/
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

open Bisimplicial.SegalFibre (Detected)
variable (M : Assigned P) (h : ByLabels M)

def compareMap (A B : Model n) :
    source A B ⟶ Enrichment.complex (target P A) (target P B) :=
  Large.induced ((hom M h A B).comp (TupleFrame.enter _))

theorem detected {P : Chosen 4} (M : Assigned P) (h : ByLabels M) (A B : Model 4) :
    Detected (compareMap M h A B) := by
  have j : Invertible (TupleFrame.enter (actualMaps P A B)) :=
    ⟨TupleFrame.leave _,.refl _,.refl _⟩
  exact Bisimplicial.SegalFibre.detect ((hom_equivalence M h A B).comp j)

theorem strict_value (f : Arrow A B) :
    ((compareMap M h A B).app (op ⦋0⦌) (point (units n) (a := A) (b := B) f)).down =
      (entry M f).plain := point_value M h f

theorem all_parameters (f : Arrow A B) (k : ℕ) :
    ((compareMap M h A B).app (op ⦋k⦌) ((vertices A B).app (p := ()) (k := k) f)).down =
      Theta.Positive.Parameters.const (Pasting.simplex k) (entry M f) :=
  app_eq (n := 0) (on_strict M h A B) (p := ()) (k := k) f

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
