module
public import Geometry.RecursiveHomComparison

@[expose] public section

/-! # The induced map to recursive mapping complexes respects composition of families -/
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

variable {P : Chosen n} (T : Lift P)

abbrev vertex (A : Model n) := MG.objectOf (Cells.Native.Globular.identities n) A

abbrev compose (A B L : Model n) := MG.Triangle.compose
  (CSS.isComplete (Cells.Native.Globular.source n)) (vertex A) (vertex B) (vertex L)

abbrev multiply (P : Chosen n) (A B L : Model n) :=
  Enriched.multiply (target P A) (target P B) (target P L)

theorem multiplication (A B L : Model n) :
    Homotopic ((compose A B L).comp (read T A L))
      ((prodMap (read T A B) (read T B L)).comp (multiply P A B L)) := by
  have a : MG.Triangle.Preserves (CSS.isComplete (truncated n).source)
      (compose A B L) (T.action A B) (T.action B L) (T.action A L) :=
    MG.Triangle.action T.sent (T.on_objects A) (T.on_objects B) (T.on_objects L) _ _
  have b := MG.Triangle.Composes.change a
    ((triangle T A B).symm.pre (MG.Triangle.fst _ _))
    ((triangle T B L).symm.pre (MG.Triangle.snd _ _))
    ((triangle T A L).symm.pre (compose A B L))
  have c := Enriched.direct_mul (Theory.truncated n) (Enrichment.presents (Theory.truncated n))
    (target P A) (target P B) (target P L)
  exact (enter_equiv P A L).reflect (b.trans (c.pre (prodMap (read T A B) (read T B L))).symm)

end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
