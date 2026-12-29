module
public import Geometry.ExactHomComparison

@[expose] public section

/-! # Composition on the adjusted mapping complexes with all simplicial parameters -/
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

theorem product (A B L : Model n) :
    Homotopic ((compose A B L).comp (hom M h A L))
      ((prodMap (hom M h A B) (hom M h B L)).comp (multiply P A B L)) := by
  let T := exactLift M h
  have w : MG.Triangle.Preserves (CSS.isComplete (truncated n).source)
      (compose A B L) (T.action A B) (T.action B L) (T.action A L) :=
    MG.Triangle.action T.sent (T.on_objects A) (T.on_objects B) (T.on_objects L) _ _
  have r := MG.Triangle.Composes.change w
    ((commutes M h A B).symm.pre (MG.Triangle.fst _ _))
    ((commutes M h B L).symm.pre (MG.Triangle.snd _ _))
    ((commutes M h A L).symm.pre (compose A B L))
  have u := Enriched.direct_mul (Theory.truncated n) (Enrichment.presents (Theory.truncated n))
    (target P A) (target P B) (target P L)
  exact (enter_equiv P A L).reflect (r.trans (u.pre (prodMap (hom M h A B) (hom M h B L))).symm)

theorem unit (A : Model n) :
    (hom M h A A).app (p := ()) (k := 0)
      (point (units n) (a := A) (b := A) (Arrow.id A)) = (Theta.Transform.id (P A).obj).plain :=
  (point_value M h (Arrow.id A)).trans
    (congrArg (fun f : Theta.Transform (P A).obj (P A).obj => f.plain) (M.unit A))

end Exact
end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
