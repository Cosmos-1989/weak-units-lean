module
public import WeakUnits.VerticalValue

@[expose] public section

/-! # Selected planar cells as a family over the selected paths -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

noncomputable abbrev Boundary := D.paths.layer.Ends

def left (a : D.Boundary) : Positive a.wall := a.src
def right (a : D.Boundary) : Positive a.wall := a.tgt

structure Diagram (a : D.Boundary) where
  grid : C.Globe₂
  front : C.edge₂ grid false = (D.left a).path
  back : C.edge₂ grid true = (D.right a).path
  chosen : grid.principal.val.Selected

namespace Diagram
variable {D} {a : D.Boundary}

theorem ext {p q : D.Diagram a} (h : p.grid = q.grid) : p = q := by
  cases p; cases q; cases h; rfl

theorem src (p : D.Diagram a) : p.grid.src = a.wall.src :=
  (congrArg (fun t : C.graph.Globe₁ => t.total.src) p.front).trans (D.left a).src

theorem dst (p : D.Diagram a) : p.grid.dst = a.wall.tgt :=
  (congrArg (fun t : C.graph.Globe₁ => t.total.dst) p.front).trans (D.left a).dst

theorem input (p : D.Diagram a) :
    p.grid.principal.val.src = (D.left a).path.total.word :=
  (C.edge₂_word p.grid false).symm.trans
    (congrArg (fun t : C.graph.Globe₁ => t.total.word) p.front)

theorem output (p : D.Diagram a) :
    p.grid.principal.val.dst = (D.right a).path.total.word :=
  (C.edge₂_word p.grid true).symm.trans
    (congrArg (fun t : C.graph.Globe₁ => t.total.word) p.back)

end Diagram

variable {a : D.Boundary}

end Ambient
end WeakUnits.Rewriting.Computad
