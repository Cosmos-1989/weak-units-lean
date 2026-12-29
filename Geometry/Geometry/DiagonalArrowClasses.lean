module
public import Geometry.DiagonalBoundaryFormula
public import Geometry.OriginalMappingSpaces
public import WeakUnits.RecursiveLocalizationMap

@[expose] public section

/-! # Reading fixed mapping-space components on the diagonal -/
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

open Bisimplicial
open Ho (actual reps)
open MG (Object)

abbrev node (X : Space.{1} 1) (x : Object X) := (embed X).app _ (actual x)
abbrev arrow {x y : Object X} (v : reps x y) : (diag X).Edge (node X x) (node X y) :=
  (asEdge (x := x) (y := y) v).map (embed X)

theorem detects (d : CSS.Complete X) {x y : Object X} (u v : reps x y) :
    homMk (arrow (x := x) (y := y) u) = homMk (arrow (x := x) (y := y) v) ↔
      cls (n := 0) (MG.fixedHom X x y) (p := ()) u =
        cls (n := 0) (MG.fixedHom X x y) (p := ()) v := by
  have l := faithful d.fibrant
  let F := mapHomotopyCategory (embed X)
  let a := Ho.descend d.fibrant x y
  have e (w : reps x y) : F.map (a (cls (n := 0) (MG.fixedHom X x y) (p := ()) w)) =
      homMk (arrow (x := x) (y := y) w) :=
    SSet.mapHomotopyCategory_map_homMk (embed X) (asEdge (x := x) (y := y) w)
  rw [← e,← e]
  refine ⟨fun h => ?_,fun h => congrArg (fun p => F.map (a p)) h⟩
  have h' := F.map_injective h
  have i : Function.Injective a := by
    intro p q r
    let g := Large.componentEquiv (MG.fixedHom X x y)
    apply g.injective
    apply (Ho.raw_bijective d x y).1
    exact (congrArg a (g.symm_apply_apply p)).trans
      (r.trans (congrArg a (g.symm_apply_apply q)).symm)
  exact i h'

abbrev atObj (h : MG.Ids C) (x : C.Obj) := node _ (MG.objectOf h x)

abbrev point (h : MG.Ids C) {a b : C.Obj} (f : C.Hom a b) :=
  (MG.localizedPoints h a b).app (p := ()) (k := 0) f

abbrev edgeOf (h : MG.Ids C) {a b : C.Obj} (f : C.Hom a b) :
    (diag (CSS.presentation C)).Edge (atObj h a) (atObj h b) :=
  arrow (x := MG.objectOf h a) (y := MG.objectOf h b) (point h f)

end
end WeakUnits.Geometry.Localization.VertexTracks
