module
public import WeakUnits.AmbientTransfer

@[expose] public section

/-! # Every ambient transfer defines a strict map on the selected four-category -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

open Enriched Boundary Theta.Strings Theta.Collapse.Wreath

open Cells
namespace Ambient
variable {U : Ambient C} {V : Ambient D} {W : Ambient E} {x : (theta 4).Obj}

namespace Transfer
variable (h : Transfer U V) (k : Transfer V W)

def grid (a : U.Boundary) (p : U.Diagram a) : V.Diagram (h.one.next.map a) where
  grid := h.gen.grid p.grid
  front := (h.gen.edge₂ _ false).trans (congrArg h.gen.word p.front)
  back := (h.gen.edge₂ _ true).trans (congrArg h.gen.word p.back)
  chosen := h.gen.selected p.chosen

theorem grid_eq (a : U.Boundary) (p : U.Diagram a) :
    (h.planes.app a).app (U.grid p) = V.grid (h.grid a p) :=
  Subtype.ext (Subtype.ext (h.grid_map (x := disk₂) p.grid))

def two : Cells.Step h.one.next U.diagrams.layer V.diagrams.layer :=
  Choice.restrict _ _ h.planes.vertex h.grid fun a p => (h.grid_eq a p).symm

def volumes : Family.Morphism h.two.next U.volumes V.volumes :=
  h.planes.higher U.diagrams.embed V.diagrams.embed h.two h.grid_eq

theorem volume (a : U.Shell) (p : U.volumes.vertices.X a) :
    V.volume ((h.volumes.app a).app p) = h.map.app (U.volume p) := rfl

theorem atom (a : U.Shell) (p : U.volumes.vertices.X a) (e : U.atomic a p) :
    V.atomic (h.two.next.map a) ((h.volumes.app a).app p) := by
  obtain ⟨j,w⟩ := e
  refine ⟨h.gen.cube j,?_⟩
  exact (h.volume a p).trans ((congrArg h.map.app w).trans
    ((h.lower _).trans (congrArg V.include₃.app (h.gen.generator j))))

def three : Cells.Step h.two.next U.changes.layer V.changes.layer :=
  Choice.onGenerated h.volumes.vertex h.atom

def top : Family.Morphism h.three.next U.top V.top :=
  h.volumes.higher U.changes.embed V.changes.embed h.three (fun _ _ => rfl)

def strictMap : StrictMap U.selected V.selected :=
  ⟨h.gen.obj,h.one,h.two,h.three,h.top.vertex⟩

theorem change (a : U.Shell) (p : U.changes.X a) :
    V.change (h.three.val a p) = h.map.app (U.change p) := rfl

theorem lowerCell (a : U.Shell) (p : U.changes.X a) :
    V.lowerCell (h.three.val a p) = h.gen.block (U.lowerCell p) := by
  apply V.inj Construction.Tower.low₃
  exact (V.lower_spec _).trans ((h.change a p).trans
    ((congrArg _ (U.lower_spec _).symm).trans (h.lower _)))

theorem tile (a : U.Frame) (p : U.selected.four.X a) :
    V.tile (h.strictMap.four.val a p) = h.map.app (U.tile p) := rfl
end Transfer
end Ambient
end
end WeakUnits.Rewriting.Computad
