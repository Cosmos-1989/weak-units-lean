module
public import Geometry.VerticalLocalizedEdges
public import Geometry.MixedNerve

@[expose] public section

/-! # The ordinary nerve in the diagonal and composition of its edge classes -/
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

open Categories (Base)
variable (h : Ids C) {a b c : C.Obj}

def enter : CategoryTheory.nerve (Base C) ⟶ horizontal (CSS.presentation C) where
  app p := ↾fun x => (MG.localize h).app (p := MG.key p.unop.len) (k := 0) (string x)
  naturality _ _ _ := rfl

def functor : Base C ⥤ (diag (CSS.presentation C)).HomotopyCategory :=
  NerveCodes.realize (enter h ≫ embed _)

theorem at_arrow (f : C.Hom a b) :
    (functor h).map (X := ⟨a⟩) (Y := ⟨b⟩) f = homMk (edgeOf h f) := by
  apply congrArg homMk
  apply Edge.ext
  let t := (CategoryTheory.nerve.edgeMk (C := Base C) (x := ⟨a⟩) (y := ⟨b⟩) f).edge
  exact congrArg (fun u => acrossRow (CSS.presentation C)
    ((MG.localize h).app (p := MG.edge) (k := 0) u)) (MG.recover (string t)).symm

theorem composite (f : C.Hom a b) (g : C.Hom b c) :
    homMk (edgeOf h f) ≫ homMk (edgeOf h g) = homMk (edgeOf h (C.mul f g)) := by
  rw [← at_arrow, ← at_arrow, ← at_arrow]
  exact ((functor h).map_comp (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) f g).symm

theorem isIso (w : C.Hom a b) (e : C.weak w) : IsIso (homMk (edgeOf h w)) := by
  have v := MG.image h (x := MG.segment (A := C) w) e
  have q := v.map (CSS.insert C)
  apply (Joyal.isIso_iff _).mpr
  exact (Rectangular.weak_diag (CSS.isComplete C) _).mp q

end
end WeakUnits.Geometry.Localization.VertexTracks
