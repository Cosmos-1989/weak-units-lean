module
public import Geometry.RecursiveArrowClasses
public import WeakUnits.PrescribedRecursiveTheorem
public import WeakUnits.EnrichedComparisonProducts

@[expose] public section

/-! # Maps of localized strict objects into the actual recursive mapping complexes -/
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

open MG (globular_ids)
open Enriched (asSpace)
abbrev actualMaps (P : Chosen n) (A B : Model n) :=
  asSpace ((P A).obj.maps (P B).obj)

abbrev enter (P : Chosen n) (A B : Model n) :=
  Enriched.direct (Theory.truncated n) (Enrichment.presents (Theory.truncated n))
    (target P A) (target P B)

theorem enter_equiv (P : Chosen n) (A B : Model n) : Invertible (enter P A B) :=
  Enriched.direct_equivalence _ _ _ _

variable {P : Chosen n} (T : Lift P)

def read (A B : Model n) :
    Tamsamani.Hom (MG.maps (Cells.Native.Globular.identities n) A B) (actualMaps P A B) :=
  (T.action A B).comp (enter_equiv P A B).choose

theorem triangle (A B : Model n) :
    Homotopic ((read T A B).comp (enter P A B)) (T.action A B) :=
  (enter_equiv P A B).choose_spec.2.symm.pre _

theorem equivalent {P : Chosen 4} (T : Lift P) (A B : Model 4) :
    Invertible (read T A B) :=
  (enter_equiv P A B).cancel_right
    ((T.mapping Cells.Native.Globular.theorem_1_2 A B).replace (triangle T A B).symm)

theorem independent (T' : Lift P) (A B : Model n) :
    Homotopic (read T A B) (read T' A B) :=
  (T.action_independent T' A B).post _

theorem characterized (f : Arrow A B) (u : Theta.Transform (P A).obj (P B).obj) :
    ((P A).obj.maps (P B).obj).cls
      ((read T A B).app (p := ()) (k := 0) (point (Cells.Native.Globular.identities n) (a := A) (b := B) f)) =
      ((P A).obj.maps (P B).obj).cls u.plain ↔ image T f u := by
  have r := (enter_equiv P A B).classes ()
  have e := congrFun ((triangle T A B).classes ())
    (cls (n := 0) (MG.maps (Cells.Native.Globular.identities n) A B) (p := ())
      (point (Cells.Native.Globular.identities n) (a := A) (b := B) f))
  have z := Enriched.direct_point (Theory.truncated n)
    (Enrichment.presents (Theory.truncated n)) (X := target P A) (Y := target P B) u
  have t := congrArg (cls (n := 0) (MG.maps (globular_ids n) (target P A) (target P B))
      (p := ())) z
  exact ⟨fun h => e.symm.trans ((congrArg (pcMap (n := 0) (enter P A B) ()) h).trans t),
    fun h => r.1 (e.trans (h.trans t.symm))⟩

end Models
end
end WeakUnits.Geometry.Localization.VertexTracks
