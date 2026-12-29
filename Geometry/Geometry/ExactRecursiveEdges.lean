module
public import Geometry.PrescribedArrowLabels

@[expose] public section

/-! # Exact generator images with all higher coherences at the recursive vertices -/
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

theorem on_arrow (f : Arrow A B) :
    (exactLift M h).sent.app (p := MG.edge) (k := 0)
      ((MG.localize (Cells.Native.Globular.identities n)).app (p := MG.edge) (k := 0)
        (MG.segment (A := Cells.Native.Globular.source n) (a := A) (b := B) f)) =
      (MG.localize (MG.globular_ids n)).app (p := MG.edge) (k := 0)
        (MG.segment (A := (truncated n).source)
          (a := target P A) (b := target P B) (entry M f)) :=
  congrArg Subtype.val (exact_image M h f)

theorem string_test {P : Chosen 4} (M : Assigned P) (h : ByLabels M)
    {m : ℕ} (x : Fin (m+1) → Model 4) :
    Invertible ((exactLift M h).strings x) ∧
      ∀ T : Lift P, Homotopic ((exactLift M h).strings x) (T.strings x) :=
  ⟨(exactLift M h).tuple_test Cells.Native.Globular.theorem_1_2 x,
    fun T => (exactLift M h).independent T x⟩

theorem equivalence {P : Chosen 4} (M : Assigned P) (h : ByLabels M) :
    Invertible (exactLift M h).sent ∧ MG.DK (exactLift M h).sent :=
  ⟨(exactLift M h).invertible Cells.Native.Globular.theorem_1_2,
    (exactLift M h).dk Cells.Native.Globular.theorem_1_2⟩

theorem natural_on_classes (f : Arrow A B) :
    Related (map (exactLift M h) f) (entry M f) :=
  (determines (exactLift M h) f _).mpr (h f)

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
