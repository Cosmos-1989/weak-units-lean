module
public import Geometry.RecursiveLocalizedHoms

@[expose] public section

/-! # Theorem 1.2 with literal recursive vertices and the induced maps of spaces -/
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

open Cells.Native.Globular.Realized (lift)
open Bisimplicial.SegalFibre (Detected)
open Theta.Positive.Realization (Pointwise)

theorem theorem_1_2 (A B : Model 4) :
    let P := recursiveTargets 4
    let T := lift P
    Invertible T.sent ∧ MG.DK T.sent ∧
    T.sent.app (vertex A) = MG.objectOf (MG.globular_ids 4) (target P A) ∧
    Detected (induced T A B) ∧
    (∀ f : Arrow A B, Related (map T f) ((P A).action (P B) f) ∧
      (Pointwise (map T f) ↔ f.read.DK) ∧
      ((induced T A B).app (op ⦋0⦌) (point (Cells.Native.Globular.identities 4)
        (a := A) (b := B) f)).down = (map T f).plain) ∧
    ∀ L : Model 4, Homotopic ((compose A B L).comp (read T A L))
      ((prodMap (read T A B) (read T B L)).comp (multiply P A B L)) := by
  intro P T
  exact ⟨Cells.Native.Globular.Realized.equivalence P,
    Cells.Native.Globular.Realized.fully_faithful P,T.on_objects A,
    induced_equivalence T A B,fun f => ⟨agrees T f,dk T f,value T f⟩,multiplication T A B⟩

end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
