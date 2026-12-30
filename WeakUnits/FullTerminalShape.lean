module
public import WeakUnits.AllVolumeFaces

@[expose] public section

/-! # The unlabelled computad with all parallel full sides -/
namespace WeakUnits.Rewriting.Unmarked
open Theta Site Collapse NerveStep GlobularTest Computad Computad.HorizontalScreen
open Construction Construction.Tower
noncomputable section
variable {P P' : Rules} {Z : Three P} {Z' : Three P'}
    {C : Computad Z} {D : Computad Z'}
/-- There is exactly one possible generating three-cell per pair of
parallel full diagrams over the unlabelled two-dimensional stage. -/
structure Pair where
  side : Bool → terminalEdges.plane.two.obj disk₂
  parallel : ∀ e, terminalEdges.plane.two.res (faces₂.face e) (side false) =
    terminalEdges.plane.two.res (faces₂.face e) (side true)
  full : ∀ e, row.Full terminalEdges.plane.first.inc terminalEdges.plane.second.inc (side e)

theorem Pair.ext {i j : Pair} (e : ∀ b, i.side b = j.side b) : i = j := by
  cases i
  cases j
  cases funext e
  rfl

theorem admissible :
    Admissible row faces₂ terminalEdges.plane.first.inc terminalEdges.plane.second.inc Pair.side :=
  ⟨fun i => i.parallel,fun i => i.full⟩

abbrev shape := IntrinsicTower.volume (C := terminalEdges.plane) admissible

def allShapes : Computad shape :=
  IntrinsicTower.stageThree (C := terminalEdges.plane) admissible

theorem side (i : Pair) (e) : i.side e = allShapes.cube_end i e :=
  IntrinsicTower.third_sides (C := terminalEdges.plane) admissible i e

def points (C : Computad Z) : Map₁ C allShapes :=
  Map₁.ofEdges (fun _ => ()) (fun _ => ()) (fun _ _ => rfl)

end
end WeakUnits.Rewriting.Unmarked
