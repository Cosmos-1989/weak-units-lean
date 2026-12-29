module
public import Geometry.DiagonalArrowClasses

@[expose] public section

/-! # The diagonal homotopy class detects the component of a presheaf transformation -/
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

open Theta.Positive (Related Theory)
open Theta.Positive.Rect.Multi (diagrams)
variable {J : Theta.Cat} {M : Theta.Pre J → Prop}
  {A B : (diagrams M).Obj}

theorem classes (P : Theory M) (f g : (diagrams M).Hom A B) :
    homMk (edgeOf (Theory.model_ids M) f) = homMk (edgeOf (Theory.model_ids M) g) ↔
      Related f g := by
  let k := Theory.model_ids M
  let v := Enrichment.presents P
  let p := Enriched.direct P v A B
  have h := (Enriched.direct_equivalence P v A B).classes ()
  have t := detects (CSS.isComplete (diagrams M)) (x := MG.objectOf k A)
    (y := MG.objectOf k B) (point k f) (point k g)
  refine t.trans ?_
  unfold point
  rw [← Enriched.direct_point P v f, ← Enriched.direct_point P v g]
  exact ⟨fun e => h.1 e,fun e => congrArg (pcMap (n := 0) p ()) e⟩

end
end WeakUnits.Geometry.Localization.VertexTracks
