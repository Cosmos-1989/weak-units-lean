module
public import Geometry.TransportImageCriterion
public import Geometry.DiagonalPresheafClasses

@[expose] public section

/-! # Positive labels compute the exact localized image of every strict functor -/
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

variable {P : Chosen n} (T : Lift P) (f : Arrow A B)

abbrev image (u : Theta.Transform (P A).obj (P B).obj) :=
  represents T (a := A) (b := B) f u

theorem represents_iff (u : Theta.Transform (P A).obj (P B).obj) :
    image T f u ↔ (P A).Represents (P B) f u :=
  (image_iff T (a := A) (b := B) f u).trans
    (classes (Theory.truncated n)
      (A := (Cells.Native.Globular.realization n).obj A) (B := target P B)
      ((P A).compare.thenMap u) (f.send.thenMap (P B).compare))

theorem labels (u : Theta.Transform (P A).obj (P B).obj) :
    image T f u ↔ (Display.labels A (P B)).cls ((P A).selected (P B) u) =
      (Display.labels A (P B)).cls ((P B).specified f) :=
  (represents_iff T f u).trans ((P A).represents_iff (P B) f u)

theorem action : image T f ((P A).action (P B) f) :=
  (represents_iff T f _).mpr ((P A).action_represents (P B) f)

theorem only (u : Theta.Transform (P A).obj (P B).obj) :
    image T f u ↔ Related u ((P A).action (P B) f) :=
  (labels T f u).trans (Cells.Native.Globular.characterized (P A) (P B) f u).symm

theorem reflects {u : Theta.Transform (P A).obj (P B).obj} (p : image T f u) :
    Theta.Positive.Realization.Pointwise u ↔ f.read.DK :=
  (P A).detects (P B) ((represents_iff T f u).mp p)

theorem all (q : ((P A).lifts (P B) f).obj 0) :
    image T f ((P A).evaluate (P B) (f := f) q) :=
  (represents_iff T f _).mpr ((P A).represents (P B) (f := f) q)

end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
