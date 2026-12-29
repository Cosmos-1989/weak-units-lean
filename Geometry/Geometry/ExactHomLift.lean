module
public import Geometry.ExactRecursiveEdges
public import WeakUnits.LocalizedInclusions
public import WeakUnits.KanMappingSpaces

@[expose] public section

/-! # Lifting the comparison to the presheaf complex under the entire discrete hom set -/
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

abbrev units (n : ℕ) := Cells.Native.Globular.identities n
abbrev vertices (A B : Model n) := MG.localizedPoints (units n) A B

variable (M : Assigned P) (h : ByLabels M)

def constant (A B : Model n) :
    Tamsamani.Hom (Tamsamani.Zero.pointwise (Arrow A B)) (actualMaps P A B) :=
  ⟨fun {_ k} f => Theta.Positive.Parameters.const (Pasting.simplex k)
    (entry M (A := A) (B := B) f),fun _ _ _ => rfl⟩

theorem boundary (A B : Model n) :
    (vertices A B).comp ((exactLift M h).action A B) =
      (constant M A B).comp (enter P A B) := by
  let u := (vertices A B).comp ((exactLift M h).action A B)
  let v := (constant M A B).comp (enter P A B)
  have e (f : Arrow A B) : u.app (p := ()) (k := 0) f = v.app (p := ()) (k := 0) f :=
    (exact_image M h f).trans (Enriched.direct_point (Theory.truncated n)
      (Enrichment.presents (Theory.truncated n)) (X := target P A) (Y := target P B)
      (entry M f)).symm
  apply Tamsamani.Hom.ext
  rintro ⟨⟩ k f
  exact (u.nat (p := ()) (q := ()) () (Delta.drop k) f).trans
    ((congrArg ((MG.maps (MG.globular_ids n) (target P A) (target P B)).res ()
      (Delta.drop k)) (e f)).trans (v.nat (p := ()) (q := ()) () (Delta.drop k) f).symm)

theorem lift_comparison (A B : Model n) :
    ∃ r : Tamsamani.Hom (MG.maps (units n) A B) (actualMaps P A B),
      (vertices A B).comp r = constant M A B ∧
      Homotopic (r.comp (enter P A B)) ((exactLift M h).action A B) :=
  lift_under_mono (MG.localized_mono (units n) A B) _ _ _
    (Basis.kan_space (Theta.Positive.Entire.mapping_kan _ (P B).complete.fibrant.injective))
    (enter_equiv P A B) (boundary M h A B)

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
