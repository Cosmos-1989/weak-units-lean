module
public import WeakUnits.GridFormula

@[expose] public section

/-! # Path boundaries of the two planar products -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

variable {i : Fin 4} {a b c : D.Boundary}

def entry (a : D.Boundary) (e : Bool) : Positive a.wall := if e then D.right a else D.left a

theorem boundary_product (h : D.paths.layer.Join i a b c) (k : i.val < 1) :
    (objects C.graph.Obj).Join i a.wall b.wall c.wall := by
  cases h with
  | low p => exact p
  | top t => exact (Nat.ne_of_lt k t).elim

theorem row_change (h : D.paths.layer.Join i a b c) (k : i.val < 1) (e) :
    D.entry c e = positiveJoin (D.boundary_product h k) (D.entry a e) (D.entry b e) := by
  cases h with
  | low p =>
    cases e
    · exact D.paths_mul p _ _
    exact D.paths_mul p _ _
  | top t => exact (Nat.ne_of_lt k t).elim

theorem meet (h : D.paths.layer.Join i a b c) (k : i.val < 1)
    (p : D.Diagram a) (q : D.Diagram b) : p.grid.dst = q.grid.src :=
  p.dst.trans ((compatible (D.boundary_product h k)).1.trans q.src.symm)

theorem edge_entry (p : D.Diagram a) (e) :
    C.edge₂ p.grid e = (D.entry a e).path := by
  cases e
  · exact p.front
  exact p.back

theorem row_edge (h : D.paths.layer.Join i a b c) (k : i.val < 1)
    (p : D.Diagram a) (q : D.Diagram b) (e) :
    C.edge₂ (C.across p.grid q.grid) e = (D.entry c e).path := by
  apply Chain.single_ext
  symm
  apply Incidence.Arrow.nonempty_ext (D.entry c e).ne
  rw [C.across_edges (D.meet h k p q),D.edge_entry p,D.edge_entry q,D.row_change h k]
  exact congrArg Incidence.Arrow.word (C.join₁_val _ _ _)

noncomputable def row (h : D.paths.layer.Join i a b c) (k : i.val < 1)
    (p : D.Diagram a) (q : D.Diagram b) : D.Diagram c where
  grid := C.across p.grid q.grid
  front := D.row_edge h k p q false
  back := D.row_edge h k p q true
  chosen := by rw [C.across_value (D.meet h k p q)]; exact .tensor p.chosen q.chosen

theorem on_row (h : D.paths.layer.Join i a b c) (k : i.val < 1)
    (p : D.Diagram a) (q : D.Diagram b) :
    D.grid (D.row h k p q) = D.planes.vertices.op h (D.grid p) (D.grid q) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [D.row_formula h k]
  exact ((C.across_triangle (D.meet h k p q)).map D.include₂).value _ |>.symm

end Ambient
end WeakUnits.Rewriting.Computad
