module
public import Geometry.ExactDiscreteTarget

@[expose] public section

/-! # Theorem 1.2 with prescribed values on all objects and arrows and an equivalence on actual homs -/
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
open Theta.Positive.Realization (Pointwise)

theorem theorem_1_2 {P : Chosen 4} (M : Assigned P) (h : ByLabels M) :
    let T := exactLift M h
    Invertible T.sent ∧ MG.DK T.sent ∧
    (∀ A : Model 4, T.sent.app (vertex A) = MG.objectOf (MG.globular_ids 4) (target P A)) ∧
    Prescribes T M ∧
    (∀ {m : ℕ} (x : Fin (m+1) → Model 4), Invertible (T.strings x) ∧
      ∀ T' : Lift P, Homotopic (T.strings x) (T'.strings x)) ∧
    ∀ A B : Model 4, Detected (compareMap M h A B) ∧
      (∀ f : Arrow A B, (Pointwise (entry M f) ↔ f.read.DK) ∧
        ((compareMap M h A B).app (op ⦋0⦌) (point (units 4) (a := A) (b := B) f)).down =
          (entry M f).plain) ∧
      ∀ L : Model 4, Homotopic ((compose A B L).comp (hom M h A L))
        ((prodMap (hom M h A B) (hom M h B L)).comp (multiply P A B L)) := by
  intro T
  exact ⟨(equivalence M h).1,(equivalence M h).2,T.on_objects,((criterion M).mpr h).choose_spec,
    fun x => string_test M h x,fun A B => ⟨detected M h A B,
      fun f => ⟨h.detect M f,strict_value M h f⟩,product M h A B⟩⟩

abbrev recursive := preferred (recursiveTargets 4)
theorem correct : ByLabels recursive := preferred_labels _
abbrev realization := exactLift recursive correct

theorem recursive_comparison :
    Invertible realization.sent ∧ MG.DK realization.sent ∧ Prescribes realization recursive ∧
    Invertible (toSets recursive correct) ∧
    ∀ A B : Model 4, Detected (compareMap recursive correct A B) :=
  ⟨(theorem_1_2 recursive correct).1,(theorem_1_2 recursive correct).2.1,
    (theorem_1_2 recursive correct).2.2.2.1,(corollary_15_2 recursive correct).1,
    fun A B => ((theorem_1_2 recursive correct).2.2.2.2.2 A B).1⟩

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
