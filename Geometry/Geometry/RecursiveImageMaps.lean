module
public import Geometry.RecursiveProducts

@[expose] public section

/-! # The transformation obtained at a generator of the localization -/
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

def map (f : Arrow A B) : Theta.Transform (P A).obj (P B).obj :=
  Theta.Transform.forget ((read T A B).app (p := ()) (k := 0)
    (point (Cells.Native.Globular.identities n) (a := A) (b := B) f))

theorem mapped (f : Arrow A B) : image T f (map T f) := by
  apply (characterized T f _).mp
  unfold map
  exact congrArg ((P A).obj.maps (P B).obj).cls (Theta.Transform.plain_forget _).symm

theorem agrees (f : Arrow A B) : Related (map T f) ((P A).action (P B) f) :=
  (only T f _).mp (mapped T f)

theorem determines (f : Arrow A B) (u : Theta.Transform (P A).obj (P B).obj) :
    Related (map T f) u ↔
      (Display.labels A (P B)).cls ((P A).selected (P B) u) =
        (Display.labels A (P B)).cls ((P B).specified f) := by
  rw [← labels T f u,only]
  exact ⟨fun h => h.symm.trans (agrees T f),fun h => (agrees T f).trans h.symm⟩

theorem unit (A : Model n) : Related (map T (Arrow.id A)) (Theta.Transform.id _) :=
  (agrees T _).trans (P A).action_one

theorem pair {L : Model n} (f : Arrow A B) (g : Arrow B L) :
    Related (map T (f.seq g)) ((map T f).thenMap (map T g)) :=
  (P A).unique (P L) ((represents_iff T _ _).mp (mapped T _))
    ((P A).compose (P B) (P L) ((represents_iff T _ _).mp (mapped T f))
      ((represents_iff T _ _).mp (mapped T g)))

theorem dk (f : Arrow A B) :
    Theta.Positive.Realization.Pointwise (map T f) ↔ f.read.DK :=
  reflects T f (mapped T f)

end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
