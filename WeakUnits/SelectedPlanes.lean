module
public import WeakUnits.DiagramJoins

@[expose] public section

/-! # Selected two-cells form a layer over nonempty paths -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} {C : Computad Z}
open Theta.Strings Theta.Collapse.Wreath Cells Construction.Tower
namespace Ambient
variable (D : Ambient C)

variable {i : Fin 4} {a b c : D.Boundary}

theorem stack_data (h : D.paths.layer.Join i a b c) (k : i.val = 1)
    (p : D.Diagram a) (q : D.Diagram b) :
    p.grid.principal.val.dst = q.grid.principal.val.src ∧
    p.grid.src = q.grid.src ∧ (D.left a).path = (D.left c).path ∧
    (D.right b).path = (D.right c).path := by
  cases h with
  | low f => exact (Nat.ne_of_lt ((objects C.graph.Obj).next.below f) k).elim
  | top => exact ⟨p.output.trans q.input.symm,p.src.trans q.src.symm,rfl,rfl⟩

noncomputable def stack (h : D.paths.layer.Join i a b c) (k : i.val = 1)
    (p : D.Diagram a) (q : D.Diagram b) : D.Diagram c :=
  let z := D.stack_data h k p q
  let r := C.along_edges z.1 z.2.1
  ⟨C.along _ _ z.1,r.1.trans (p.front.trans z.2.2.1),r.2.trans (q.back.trans z.2.2.2),
    by rw [C.along_value]; exact .seq z.1 p.chosen q.chosen⟩

theorem on_stack (h : D.paths.layer.Join i a b c) (k : i.val = 1)
    (p : D.Diagram a) (q : D.Diagram b) :
    D.grid (D.stack h k p q) = D.planes.vertices.op h (D.grid p) (D.grid q) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [D.column_formula h k]
  have z := D.stack_data h k p q
  exact ((C.along_triangle z.1 z.2.1).map (D.include₂.pull (suspension (theta 3)))).value _ |>.symm

noncomputable def diagrams : Choice D.planes.vertices where
  X := D.Diagram
  val _ := D.grid
  one _ := D.grid_one
  closed := by
    intro i a b c h p q
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (D.paths.layer.bound h)) with k|k
    · exact ⟨D.row h k p q,D.on_row h k p q⟩
    exact ⟨D.stack h k p q,D.on_stack h k p q⟩

noncomputable abbrev volumes := D.planes.after D.diagrams

end Ambient
end WeakUnits.Rewriting.Computad
